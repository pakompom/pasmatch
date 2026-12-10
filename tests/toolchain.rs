use anyhow::Result;
use pasmatch::{
    compiler::staging,
    inspect::{signatures, sizes},
    matching::session,
    project::Project,
};
use serde_json::json;
use std::{fs, path::PathBuf};

struct Fixture(PathBuf);
impl Fixture {
    fn new(name: &str) -> Result<Self> {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join(".local/tests")
            .join(format!("{name}-{}", std::process::id()));
        if root.exists() {
            fs::remove_dir_all(&root)?;
        }
        fs::create_dir_all(root.join("source"))?;
        fs::write(
            root.join("project.toml"),
            "[project]\nsource='source'\ncache='.local'\nbinary='native.exe'\ndatabase='native.i64'\n",
        )?;
        Ok(Self(root))
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn linked_programs_clear_the_recovered_exports_include_in_fresh_and_reused_builds() -> Result<()> {
    let fixture = Fixture::new("linked-exports-include")?;
    fs::write(
        fixture.0.join("source/Rangers.dpr"),
        "program Rangers; uses Partial; {$I RecoveredExports.inc} begin end.\n",
    )?;
    fs::write(
        fixture.0.join("source/Partial.pas"),
        "unit Partial; interface implementation end.\n",
    )?;
    let mut project = Project::open(&fixture.0)?;
    project.settings.analysis.match_linked_image = true;
    let output = fixture.0.join("linked");
    let include = output.join("RecoveredExports.inc");
    staging::project(&mut project, &output, false)?;
    assert_eq!(fs::read_to_string(&include)?, "");
    fs::write(&include, "exports SpareRoutine;")?;
    staging::project(&mut project, &output, false)?;
    assert_eq!(fs::read_to_string(include)?, "");
    Ok(())
}

#[test]
fn retention_honors_a_leading_fastmm4_project_import() -> Result<()> {
    let fixture = Fixture::new("retained-fastmm4-order")?;
    fs::write(
        fixture.0.join("source/Rangers.pas"),
        "unit Rangers; interface\nprocedure start; // @addr $2000\nimplementation end.\n",
    )?;
    fs::write(
        fixture.0.join("source/Extra.pas"),
        "unit Extra; interface implementation\n// @unit-initialization $1000\nend.\n",
    )?;
    for (declared, expected) in [
        ("FastMM4, System", "FastMM4,Extra,System"),
        ("System, FastMM4", "Extra,System,FastMM4"),
    ] {
        fs::write(
            fixture.0.join("source/Rangers.dpr"),
            format!(
                "program Rangers; uses {declared}; {{$I RecoveredExports.inc}}\n\
                 {{ @routine $2000 start }}\nbegin end.\n{{ @end $2000 }}\n"
            ),
        )?;
        let mut project = Project::open(&fixture.0)?;
        let output = fixture.0.join("generated");
        staging::project(&mut project, &output, true)?;
        let emitted = fs::read_to_string(output.join("Rangers.dpr"))?;
        let compact = emitted.split_whitespace().collect::<String>();
        assert!(compact.contains(&format!("uses{expected};")), "{emitted}");
    }
    Ok(())
}

#[test]
fn target_only_unit_lifecycle_uses_named_bindings() -> Result<()> {
    let fixture = Fixture::new("target-only-lifecycle")?;
    fs::write(
        fixture.0.join("project.toml"),
        "[project]\nsource='source'\ncache='.local'\nbinary='native.exe'\ndatabase='native.i64'\nbindings='bindings.json'\n",
    )?;
    fs::write(
        fixture.0.join("bindings.json"),
        serde_json::to_vec(&json!({
            "version": 1, "addresses": {}, "symbols": {"ExtraUnit.initialization": 0x520010, "ExtraUnit.finalization": 0x520030}
        }))?,
    )?;
    fs::write(
        fixture.0.join("source/Rangers.dpr"),
        "program Rangers; uses ExtraUnit; begin end.",
    )?;
    fs::write(
        fixture.0.join("source/ExtraUnit.pas"),
        "unit ExtraUnit; interface implementation\n// @unit-initialization @unbound\n// @unit-finalization @unbound\nend.\n",
    )?;
    let project = Project::open(&fixture.0)?;
    let selected = session::select(
        &project,
        &[
            "ExtraUnit.initialization".into(),
            "ExtraUnit.finalization".into(),
        ],
    )?;
    assert_eq!(
        selected.iter().map(|r| r.address).collect::<Vec<_>>(),
        [0x520010, 0x520030]
    );
    Ok(())
}

#[test]
fn owned_body_can_start_with_a_private_inline_helper() -> Result<()> {
    let fixture = Fixture::new("owned-inline-helper")?;
    fs::write(
        fixture.0.join("source/Partial.pas"),
        r#"unit Partial;
interface
procedure Update; // @addr $1000
implementation
{ @routine $1000 Update }
procedure Step; inline; begin end;
procedure Update; begin Step end;
{ @end $1000 }
end.
"#,
    )?;
    let bodies = Project::open(&fixture.0)?.bodies()?;
    assert_eq!(bodies[0].signature.as_ref().unwrap().name, "Update");
    assert!(bodies[0].text.contains("procedure Step; inline;"));
    Ok(())
}

#[test]
fn custom_program_and_unrecovered_form_bodies_keep_their_ownership() -> Result<()> {
    let fixture = Fixture::new("custom-form-project")?;
    let config = fixture.0.join("project.toml");
    let text = fs::read_to_string(&config)?
        .replace("source='source'", "source='source'\nprogram='general.dpr'");
    fs::write(config, text)?;
    fs::write(
        fixture.0.join("source/general.dpr"),
        "program general; uses DialogUnit; {$I RecoveredExports.inc} begin end.\n",
    )?;
    fs::write(
        fixture.0.join("source/DialogUnit.pas"),
        r#"unit DialogUnit;
interface
type
  TDialog = class // @size 4
  published
    procedure Click; // @addr $1000
  end;
implementation
{$R *.dfm}
{ @unrecovered $1000 TDialog.Click }
procedure TDialog.Click;
begin
  raise Exception.Create('Unrecovered native handler');
end;
end.
"#,
    )?;
    let mut project = Project::open(&fixture.0)?;
    let bodies = project.bodies()?;
    assert_eq!(bodies.len(), 1);
    assert!(!bodies[0].recovered);
    assert_eq!(bodies[0].address, 0x1000);
    assert!(session::select(&project, &[])?.is_empty());
    let output = fixture.0.join("build");
    let sources = staging::project(&mut project, &output, true)?;
    assert_eq!(sources.entry.file_name().unwrap(), "general.dpr");
    assert!(!output.join("Rangers.dpr").exists());
    let emitted = fs::read_to_string(output.join("DialogUnit.pas"))?;
    assert!(emitted.contains("{$R *.dfm}"));
    assert_eq!(emitted.matches("procedure TDialog.Click;").count(), 1);
    assert!(sources.bindings.unimplemented.contains_key(&0x1000));
    Ok(())
}

#[test]
fn signatures_distinguish_incoming_registers_from_clobbered_locals() -> Result<()> {
    let make = |prefix: &str| json!({"ea":4096,"name":"Test","source":"Test.pas","prefix":prefix,"returns":[[4112,4]],"type":{"callee_cleans":true,"args":[{"name":"A","loc":"al","size":1,"stack":null}]}});
    // mov [ebp-4],eax transports four bytes despite the declared byte; RET 4 also disagrees.
    let report = signatures::audit(&[make("558bec8945fcc20400")])?;
    assert_eq!(
        report["findings"][0]["problems"].as_array().unwrap().len(),
        2
    );
    // A zeroed EAX stored to a local is not an incoming argument home.
    let mut row = make("558bec31c08945fcc3");
    row["returns"] = json!([[4104, 0]]);
    assert!(
        signatures::audit(&[row])?["findings"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    Ok(())
}

#[test]
fn sizes_subtract_metadata_and_split_ownership() -> Result<()> {
    let snapshot = json!({"functions":[{"ea":100,"end":110,"size":10,"chunks":[[100,110]],"import_thunk":false}],"sections":[{"name":"code","low":100,"high":112,"instructions":[[100,4],[104,4],[108,2],[110,2]]}],"metadata":[[104,106,"table"]]});
    let report = json!({"conflicts":[],"issues":[],"units":[{"section":"code","low":100,"high":107,"unit":"aShip"}]});
    let evidence = json!({"ranges":[]});
    let measured = sizes::measure(&snapshot, &report, &evidence)?;
    assert_eq!(measured["total_bytes"], 10);
    assert_eq!(measured["counts"]["campaign"]["bytes"], 6);
    assert_eq!(measured["counts"]["unresolved"]["bytes"], 4);
    assert_eq!(measured["outside_function_code_bytes"], 2);
    assert_eq!(measured["metadata_corrections"][0]["removed_bytes"], 2);
    Ok(())
}

#[test]
fn character_sets_use_the_full_delphi_ansi_range() -> Result<()> {
    let fixture = Fixture::new("ansi-character-set")?;
    fs::write(
        fixture.0.join("source/Charsets.pas"),
        "unit Charsets; interface\ntype TSysCharSet = set of Char; // @size $20\nimplementation end.\n",
    )?;
    let mut project = Project::open(&fixture.0)?;
    let decl = project.compiler.lookup("TSysCharSet")?;
    assert_eq!(project.compiler.layout(&decl)?.size, Some(32));
    Ok(())
}

#[test]
fn declarations_must_follow_offset_and_slot_order() -> Result<()> {
    let fixture = Fixture::new("declaration-order")?;
    let config = fixture.0.join("project.toml");
    fs::write(
        &config,
        fs::read_to_string(&config)? + "\n[compiler]\nsource_method_order=true\n",
    )?;
    fs::write(
        fixture.0.join("source/Rangers.dpr"),
        "program Rangers; uses Shapes; {$I RecoveredExports.inc} begin end.\n",
    )?;
    let check = |members: &str| -> Result<String> {
        fs::write(
            fixture.0.join("source/Shapes.pas"),
            format!(
                "unit Shapes;\ninterface\ntype\n  TLayout = class // @size $0C\n{members}  end;\nimplementation\nend.\n"
            ),
        )?;
        let mut project = Project::open(&fixture.0)?;
        Ok(match project.compiler.build() {
            Ok(_) => String::new(),
            Err(error) => format!("{error:#}"),
        })
    };
    assert_eq!(
        check("    First: Integer; // @offset $04\n    Second: Integer; // @offset $08\n")?,
        ""
    );
    assert!(
        check("    Second: Integer; // @offset $08\n    First: Integer; // @offset $04\n")?
            .contains("TLayout.First: declare fields in offset order")
    );
    assert!(
        check(
            "    procedure Second; virtual; // @addr $1004 @slot $04\n    procedure First; virtual; // @addr $1000 @slot $00\n"
        )?
        .contains("declare virtual methods in slot order")
    );
    Ok(())
}

#[test]
fn native_only_nested_symbols_keep_lexical_scope_and_parent_ownership() -> Result<()> {
    let fixture = Fixture::new("nested-symbol-bindings")?;
    fs::write(
        fixture.0.join("project.toml"),
        "[project]\nsource='source'\ncache='.local'\nbinary='native.exe'\ndatabase='native.i64'\nbindings='bindings.json'\n",
    )?;
    fs::write(
        fixture.0.join("bindings.json"),
        serde_json::to_string(&json!({
            "version": 1, "addresses": {}, "symbols": {
                "Probe.First": 0x501000,
                "Probe.First_Check": 0x501010,
                "Probe.Second": 0x501020, "Probe.Second_Check": 0x501030,
                "Probe.Absent": null, "Probe.Absent_Check": 0x501040
            }
        }))?,
    )?;
    fs::write(
        fixture.0.join("source/Rangers.dpr"),
        "program Rangers; uses Probe; begin First; end.",
    )?;
    fs::write(
        fixture.0.join("source/Probe.pas"),
        r#"unit Probe;
interface
procedure First; // @unbound
procedure Second; // @unbound
procedure Absent; // @unbound
implementation
{ @scaffold First }
procedure First;
  { @nested-scaffold First_Check }
  procedure Check; // @unbound
  begin end;
begin Check; end;
{ @endscaffold First }
{ @scaffold Second }
procedure Second;
  { @nested-scaffold Second_Check }
  procedure Check; // @unbound
  begin end;
begin Check; end;
{ @endscaffold Second }
{ @scaffold Absent }
procedure Absent;
  { @nested-scaffold Absent_Check }
  procedure Check; // @unbound
  begin end;
begin Check; end;
{ @endscaffold Absent }
end.
"#,
    )?;
    let mut project = Project::open(&fixture.0)?;
    let bodies = project.bodies()?;
    for (child, parent) in [(0x501010, 0x501000), (0x501030, 0x501020)] {
        let body = bodies.iter().find(|b| b.address == child).unwrap();
        assert_eq!(body.parent, Some(parent));
        assert!(body.recovered);
    }
    let absent = bodies.iter().find(|b| b.address == 0x501040).unwrap();
    assert_eq!(absent.parent, Some(0));
    assert!(!absent.recovered);
    let selected = session::select(&project, &[])?;
    assert_eq!(selected.len(), 4);
    let first_check = selected.iter().find(|s| s.address == 0x501010).unwrap();
    assert_eq!(first_check.name, "First_Check");
    assert_eq!(first_check.linked_name, "Check");
    let second_check = selected.iter().find(|s| s.address == 0x501030).unwrap();
    assert_eq!(second_check.name, "Second_Check");
    assert_eq!(second_check.linked_name, "Check");
    assert_eq!(project.routine("First_Check")?.meta.addr, Some(0x501010));
    assert_eq!(project.routine("Second_Check")?.meta.addr, Some(0x501030));
    let out = fixture.0.join("generated");
    fs::create_dir_all(&out)?;
    staging::project(&mut project, &out, true)?;
    let generated = fs::read_to_string(out.join("Probe.pas"))?;
    assert_eq!(generated.matches("procedure Check;").count(), 3);
    assert!(!generated.contains("MissingImplementation"));
    Ok(())
}
