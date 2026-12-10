//! Declaration-backed identities shared by all comparisons in one invocation.
use crate::pascal::model::DeclKind;
use crate::pascal::{
    model::Field,
    types::{Parameter, TypeExpr},
};
use crate::{
    native::dccmap::{MapFile, Symbol},
    native::image::{Image, Import, ImportName},
    native::x86::Decoder,
    project::Project,
};
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
#[path = "array_index.rs"]
mod array_index;
use array_index::ArrayIndex;
pub(super) use array_index::ArrayLayout;
#[path = "identity.rs"]
mod identity;
use super::{Identity, LiteralKind};

const TOBJECT_EMPTY_ROLES: [(&str, u32); 3] = [
    ("System.TObject.DefaultHandler", 16),
    ("System.TObject.AfterConstruction", 28),
    ("System.TObject.BeforeDestruction", 24),
];

pub fn key(name: &str) -> String {
    name.replace('.', "_")
        .to_lowercase()
        .trim_start_matches('_')
        .into()
}
pub fn unit(source: &str) -> String {
    crate::pascal::model::source_unit(source).to_owned()
}
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
pub fn imported(import: &Import) -> Identity {
    Identity::Import(format!(
        "{}!{}",
        import.dll,
        match &import.name {
            ImportName::Name(name) => name.clone(),
            ImportName::Ordinal(ordinal) => ordinal.to_string(),
        }
    ))
}

fn procedure_pointer(image: &Image, slot: u32) -> Option<u32> {
    let target = image.u32(slot)?;
    if image.has_relocation(slot.checked_sub(3)?, 3) {
        return None;
    }
    if target == 0 {
        return (!image.has_relocation(slot, 4)).then_some(0);
    }
    (image.relocated(slot)
        && !image.has_relocation(slot.checked_add(1)?, 3)
        && image
            .section(target)
            .is_some_and(|s| s.flags & 0x20000000 != 0)
        && !image.read(target, 1).is_empty())
    .then_some(target)
}

fn c_string_parameter(parameter: &Parameter) -> Option<usize> {
    if !matches!(parameter.mode.as_str(), "value" | "const") {
        return None;
    }
    match parameter.typ.named()?.to_ascii_lowercase().as_str() {
        "pchar" | "pansichar" => Some(1),
        "pwidechar" => Some(2),
        _ => None,
    }
}

pub type Widths = BTreeMap<String, usize>;
pub struct FlowSymbols<'a, 'b> {
    pub symbols: &'a Symbols<'b>,
    pub image: usize,
}
impl crate::native::flow::Resolver for FlowSymbols<'_, '_> {
    fn code_entries(&self, start: u32) -> &[u32] {
        self.symbols.evidence.code_entries[self.image]
            .get(&start)
            .map_or(&[], Vec::as_slice)
    }

    fn name(&self, address: u32) -> String {
        let target = self.symbols.native_address(self.image, address);
        target
            .and_then(|t| self.symbols.evidence.names.get(&t))
            .map(|n| n.to_lowercase())
            .unwrap_or_default()
    }
    fn terminal(&self, address: u32) -> bool {
        let target = self.symbols.native_address(self.image, address);
        target.is_some_and(|t| self.symbols.evidence.terminal.contains(&t))
    }
    fn procedure_variable(&self, address: u32) -> bool {
        let target = self.symbols.native_address(self.image, address);
        target.is_some_and(|t| self.symbols.evidence.procedure_variables.contains(&t))
    }
    fn reviewed_case_layout(&self, address: u32) -> Option<crate::native::flow::CaseLayout> {
        self.symbols.evidence.stock_case_layouts[self.image]
            .get(&address)
            .copied()
            .flatten()
    }
    fn interface_exit(&self, start: u32, address: u32) -> bool {
        self.symbols.evidence.interface_exits[self.image].contains(&(start, address))
    }
}
pub use crate::project::config::DynamicArrayRtti;
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ConstantPointer {
    ImportedProcedure(String),
    AnsiLiteral(Vec<u8>),
    Procedure,
    Guid { target: u32, bytes: [u8; 16] },
    Managed(String),
}

pub(crate) type ConstantLayout = BTreeMap<usize, ConstantPointer>;

// Admit flat record initializers and fixed arrays of them. Every relocated
// field must still verify in both images and all scalar bytes must agree.
fn record_pointer_fields(
    fields: &[Field],
    initializer: &str,
    array: Option<(usize, usize)>,
) -> Option<ConstantLayout> {
    use crate::pascal::lexer::{Kind, scan};
    let tokens: Vec<_> = scan(initializer, "record initializer")
        .ok()?
        .into_iter()
        .filter(|t| !matches!(t.kind, Kind::Comment | Kind::Eof))
        .collect();
    if let Some((count, stride)) = array {
        let [open, rows @ .., close] = tokens.as_slice() else {
            return None;
        };
        if open.value != "(" || close.value != ")" || stride == 0 {
            return None;
        }
        let mut pointers = BTreeMap::new();
        let mut row_count = 0usize;
        for (i, row) in rows
            .split(|t| t.kind == Kind::Symbol && t.value == ",")
            .enumerate()
        {
            let base = i.checked_mul(stride)?;
            for (offset, pointer) in flat_record_pointers(fields, row)? {
                if offset.checked_add(4)? > stride {
                    return None;
                }
                pointers.insert(base.checked_add(offset)?, pointer);
            }
            row_count += 1;
        }
        return (row_count == count && !pointers.is_empty()).then_some(pointers);
    }
    flat_record_pointers(fields, &tokens)
}

fn flat_record_pointers(
    fields: &[Field],
    tokens: &[crate::pascal::lexer::Token],
) -> Option<ConstantLayout> {
    use crate::pascal::lexer::Kind;
    let [open, entries @ .., close] = tokens else {
        return None;
    };
    if open.value != "("
        || close.value != ")"
        || entries.iter().any(|t| {
            t.kind == Kind::Directive
                || t.kind == Kind::Symbol && matches!(t.value.as_str(), "(" | ")")
        })
    {
        return None;
    }
    let mut pointers = BTreeMap::new();
    for entry in entries.split(|t| t.kind == Kind::Symbol && t.value == ";") {
        let [name, colon, value @ ..] = entry else {
            return None;
        };
        if colon.value != ":" {
            return None;
        }
        let field = fields
            .iter()
            .find(|f| f.name.eq_ignore_ascii_case(&name.value))?;
        let ty = field.typ.named().unwrap_or("").to_ascii_lowercase();
        let pointer = match value {
            [at, name]
                if at.value == "@"
                    && name.kind == Kind::Identifier
                    && (ty == "pointer" || field.typ.callable().is_some_and(|s| !s.of_object)) =>
            {
                ConstantPointer::ImportedProcedure(name.value.clone())
            }
            [literal]
                if matches!(ty.as_str(), "pchar" | "pansichar")
                    && literal.kind == Kind::String
                    && literal.value.is_ascii()
                    && !literal.value.contains('\0') =>
            {
                ConstantPointer::AnsiLiteral(literal.value.bytes().chain([0]).collect())
            }
            _ => continue,
        };
        let offset = usize::try_from(field.offset?).ok()?;
        if pointers.insert(offset, pointer).is_some() {
            return None;
        }
    }
    (!pointers.is_empty()).then_some(pointers)
}

#[derive(Clone, Default)]
pub struct Evidence {
    /// Compiler source lines or reviewed native code entries, separate from guessed disassembly.
    pub code_entries: [BTreeMap<u32, Vec<u32>>; 2],
    pub dynamic_array_rtti: [DynamicArrayRtti; 2],
    pub names: BTreeMap<u32, String>,
    /// Byte-validated target redirects; MAP names still bind the canonical body only.
    pub native_aliases: BTreeMap<u32, u32>,
    pub dump_global_references: BTreeMap<u32, (u32, u32)>,
    pub aliases: BTreeMap<String, BTreeSet<u32>>,
    pub sizes: BTreeMap<u32, usize>,
    pub(super) arrays: BTreeMap<u32, ArrayLayout>,
    pub indexed_references: BTreeMap<u32, u32>,
    /// Signed source-array domains reviewed at specific stock instruction sites.
    pub stock_index_shapes: BTreeMap<u32, (i64, i64)>,
    pub interface_exits: [BTreeSet<(u32, u32)>; 2],
    /// Target-reviewed byte ranges occupied by data inside assembler routines.
    pub inline_data: BTreeMap<u32, Vec<(u32, u32)>>,
    pub constants: BTreeMap<u32, usize>,
    /// Pointer slots and their independent source/native contracts. None marks
    /// a declared layout whose initializer could not be established.
    pub(crate) constant_layouts: BTreeMap<u32, Option<ConstantLayout>>,
    pub literals: BTreeMap<u32, Widths>,
    pub strings: BTreeMap<u32, Widths>,
    pub register_only: BTreeSet<u32>,
    pub procedure_variables: BTreeSet<u32>,
    pub guids: BTreeSet<Vec<u8>>,
    pub c_strings: BTreeSet<Vec<u8>>,
    pub trailing_literals: BTreeMap<u32, (u32, Vec<u8>)>,
    pub resource_string_descriptors: BTreeSet<u32>,
    pub library_units: BTreeSet<String>,
    pub library_constants: BTreeMap<String, usize>,
    pub library_ends: BTreeMap<u32, u32>,
    pub library_owners: BTreeMap<u32, String>,
    /// Native routine identities proved against the current linked image.
    pub current_stock_routines: BTreeSet<u32>,
    pub(crate) fixed_tobject_roles: BTreeMap<&'static str, u32>,
    pub verified_stock_overloads: BTreeMap<u32, String>,
    /// Typed assembler dispatch tables reviewed for this stock comparison.
    pub stock_case_layouts: [BTreeMap<u32, Option<crate::native::flow::CaseLayout>>; 2],
    pub terminal: BTreeSet<u32>,
    pub wide_initializer: Option<u32>,
}

impl Evidence {
    fn symbol_targets(
        &self,
        name: &str,
        helpers: &BTreeMap<String, BTreeSet<u32>>,
    ) -> BTreeSet<u32> {
        let parts = name.split('.').collect::<Vec<_>>();
        for i in 0..parts.len() {
            let spelling = key(&parts[i..].join("."));
            let mut targets = self.aliases.get(&spelling).cloned().unwrap_or_default();
            if targets.is_empty()
                && spelling.contains('@')
                && let Some(aliases) = helpers
                    .get(spelling.replace('@', "").trim_start_matches('_'))
                    .filter(|v| v.len() == 1)
            {
                targets = aliases.clone();
            }
            if i != 0 {
                // Bare compiler-helper spellings are valid only in their
                // reviewed library unit. Class RTTI does not carry a unit name.
                targets.retain(|address| {
                    self.library_owners
                        .get(address)
                        .is_some_and(|owner| owner.eq_ignore_ascii_case(parts[0]))
                        || self
                            .names
                            .get(address)
                            .is_some_and(|name| name.starts_with("class:"))
                });
            }
            if !targets.is_empty() {
                return targets;
            }
        }
        BTreeSet::new()
    }

    fn add_class_identities(&mut self, image: &Image) {
        for (vmt, class) in image.classes() {
            let cell = vmt - 76;
            self.names.insert(cell, format!("class:{}", class.name));
            // A class-reference cell contains the public VMT address. Protected
            // code can embed that value directly, but it is a different operand
            // identity from the cell and must not erase the load instruction.
            self.names.insert(vmt, format!("vmt:{}", class.name));
            for alias in [key(&format!("ClassRef_{}", class.name)), key(&class.name)] {
                self.aliases.entry(alias).or_default().insert(cell);
            }
        }
    }
    fn collect_dump_global_references(
        &mut self,
        native: &Image,
        ranges: &crate::native::index::NativeRanges,
        decoder: &Decoder,
    ) -> Result<()> {
        if !native.is_memory_dump() || !native.relocations.is_empty() {
            return Ok(());
        }
        let flow_symbols = crate::native::flow::Symbols {
            names: self.names.clone(),
            terminal_calls: self.terminal.clone(),
            procedure_variables: self.procedure_variables.clone(),
        };
        for (&start, function) in ranges {
            let chunks = crate::native::intervals::merge(function.spans())?;
            // Linear disassembly stops at inline data and can also mistake it
            // for a load. Follow owned control flow, as the routine matcher does.
            for ins in crate::native::flow::decode(native, decoder, start, &chunks, &flow_symbols)?
                .instructions
            {
                use capstone::arch::x86::{X86Insn, X86OperandType};
                if !ins.is(X86Insn::X86_INS_MOV) || ins.disp_size != 4 {
                    continue;
                }
                let [destination, source] = ins.operands.as_slice() else {
                    continue;
                };
                if !matches!(destination.op_type, X86OperandType::Reg(_))
                    || destination.size != 4
                    || source.size != 4
                {
                    continue;
                }
                let X86OperandType::Mem(memory) = &source.op_type else {
                    continue;
                };
                if memory.base().0 != 0 || memory.index().0 != 0 || memory.segment().0 != 0 {
                    continue;
                }
                let cell = memory.disp() as u32;
                if !cell.is_multiple_of(4) || native.read_exact(cell, 4).is_err() {
                    continue;
                }
                let Some(target) = native.u32(cell) else {
                    continue;
                };
                let Some((&base, &size)) = self.sizes.range(..=target).next_back() else {
                    continue;
                };
                if (target - base) as usize >= size {
                    continue;
                }
                // A declared global/constant is its own storage, never an
                // inferred compiler reference cell merely because it holds an address.
                if self
                    .sizes
                    .range(..=cell)
                    .next_back()
                    .is_some_and(|(&base, &size)| ((cell - base) as usize) < size)
                    || self
                        .sizes
                        .range(cell..=cell.saturating_add(3))
                        .next()
                        .is_some()
                {
                    continue;
                }
                self.dump_global_references
                    .insert(cell, (base, target - base));
            }
        }
        Ok(())
    }

    pub fn canonical(&self, address: u32) -> u32 {
        self.native_aliases
            .get(&address)
            .copied()
            .unwrap_or(address)
    }

    fn refresh_native_aliases(&mut self) -> Result<()> {
        for (&alias, &body) in &self.native_aliases {
            if let (Some(alias_name), Some(body_name)) =
                (self.names.get(&alias), self.names.get(&body))
            {
                ensure!(
                    key(alias_name) == key(body_name),
                    "Native alias {alias:#x} conflicts with canonical identity {body:#x}: {alias_name} vs {body_name}"
                );
            }
        }
        for (&alias, &body) in &self.native_aliases {
            let Some(name) = self.names.get(&body).cloned() else {
                continue;
            };
            self.names.insert(alias, name);
            if self.register_only.contains(&body) {
                self.register_only.insert(alias);
            }
            if self.terminal.contains(&body) {
                self.terminal.insert(alias);
            }
            if let Some(widths) = self.literals.get(&body).cloned() {
                self.literals.insert(alias, widths);
            }
            if let Some(widths) = self.strings.get(&body).cloned() {
                self.strings.insert(alias, widths);
            }
        }
        Ok(())
    }

    fn add_native_aliases(
        &mut self,
        aliases: BTreeMap<u32, u32>,
        routines: &BTreeSet<u32>,
    ) -> Result<()> {
        for (&alias, &body) in &aliases {
            ensure!(
                !self.names.contains_key(&body) || routines.contains(&body),
                "Native alias {alias:#x} targets a named non-routine {body:#x}"
            );
        }
        self.native_aliases = aliases;
        self.refresh_native_aliases()
    }
    pub(super) fn is_short_string_pos(&self, target: u32) -> bool {
        (self.library_ends.contains_key(&target) || self.current_stock_routines.contains(&target))
            && self
                .names
                .get(&target)
                .is_some_and(|n| n.eq_ignore_ascii_case("System.@Pos"))
    }

    fn add_c_strings(&mut self, d: &crate::pascal::model::Decl) {
        if d.kind == DeclKind::Constant
            && d.data.typ.is_untyped()
            && let Some(text) = d
                .data
                .constant_value
                .as_str()
                .filter(|s| s.len() > 1 && s.is_ascii() && !s.contains('\0'))
        {
            // Complete untyped literals can be emitted directly as PChar or
            // PWideChar. Typed managed constants retain their header checks.
            self.c_strings.insert(text.bytes().chain([0]).collect());
            self.c_strings.insert(
                text.encode_utf16()
                    .chain([0])
                    .flat_map(u16::to_le_bytes)
                    .collect(),
            );
        }
    }

    fn add_guid_pointer(
        &mut self,
        decl: &crate::pascal::model::Decl,
        address: u32,
        declarations: &[crate::pascal::model::Decl],
    ) {
        let Some(initializer) = decl
            .data
            .initializer
            .as_deref()
            .and_then(|s| s.strip_prefix('@'))
        else {
            return;
        };
        let owner = unit(&decl.source);
        let (owner, name) = initializer
            .trim()
            .split_once('.')
            .unwrap_or((&owner, initializer.trim()));
        let mut definitions = declarations.iter().filter(|candidate| {
            candidate.kind == DeclKind::Constant
                && candidate.name.eq_ignore_ascii_case(name)
                && unit(&candidate.source).eq_ignore_ascii_case(owner)
        });
        let Some(target) = definitions.next() else {
            return;
        };
        if definitions.next().is_some()
            || !target
                .data
                .typ
                .named()
                .is_some_and(|s| s.eq_ignore_ascii_case("TGUID"))
        {
            return;
        }
        if let Some(target_address) = target.meta.addr.filter(|&a| a != 0)
            && let Some(guid) = target
                .data
                .constant_value
                .as_str()
                .and_then(|s| uuid::Uuid::parse_str(s).ok())
        {
            self.constant_layouts.insert(
                address,
                Some(BTreeMap::from([(
                    0,
                    ConstantPointer::Guid {
                        target: target_address,
                        bytes: guid.to_bytes_le(),
                    },
                )])),
            );
        }
    }
    fn add_library_globals(
        &mut self,
        rows: &[crate::project::library::Global],
        native: &Image,
    ) -> Result<()> {
        for row in rows {
            let name = row.symbol.as_str();
            ensure!(
                name.contains('.'),
                "library global needs a qualified symbol"
            );
            let address = row.address;
            let size = row.size;
            ensure!(size > 0, "library global size must be positive");
            let section = native.section(address).context("unmapped library global")?;
            let end = u64::from(address)
                .checked_add(u64::try_from(size)?)
                .context("library global range overflow")?;
            ensure!(
                section.flags & 0x80000000 != 0
                    && end
                        <= u64::from(section.address)
                            + u64::from(section.virtual_size.max(section.raw_size)),
                "library global must fit writable mapped storage"
            );
            ensure!(
                self.sizes.get(&address).is_none_or(|&known| known == size),
                "conflicting library global size at {address:#x}"
            );
            self.aliases.entry(key(name)).or_default().insert(address);
            self.names.entry(address).or_insert(name.into());
            self.sizes.insert(address, size);
        }
        Ok(())
    }

    pub(super) fn new(
        project: &mut Project,
        native: &Image,
        ranges: &crate::native::index::NativeRanges,
        stock: bool,
    ) -> Result<Self> {
        let mut e = Self {
            dynamic_array_rtti: [
                project
                    .settings
                    .target
                    .dynamic_array_rtti
                    .unwrap_or_default(),
                project.settings.compiler.dynamic_array_rtti,
            ],
            ..Self::default()
        };
        let source_uses = array_index::source_uses(project)?;
        // Implementation/local untyped constants remain in maintained source
        // without native-address declarations or standalone MAP symbols.
        for doc in project.documents.iter().chain(project.program.iter()) {
            doc.tree.visit(&mut |node| {
                if let Some(d) = &node.declaration {
                    e.add_c_strings(d);
                }
            });
        }
        for d in project.compiler.decls.clone() {
            e.add_c_strings(&d);
            if d.kind == DeclKind::Interface
                && let Some(guid) = d.data.guid_value.as_deref()
            {
                e.guids
                    .insert(uuid::Uuid::parse_str(guid)?.to_bytes_le().to_vec());
            }
            let Some(addr) = d
                .meta
                .addr
                .map(u64::from)
                .filter(|a| *a != 0)
                .map(|a| a as u32)
            else {
                continue;
            };
            if !matches!(
                d.kind,
                DeclKind::Routine | DeclKind::Global | DeclKind::Constant
            ) {
                continue;
            }
            let qualified = format!("{}.{}", unit(&d.source), d.source_routine_name());
            let name = if d.is_storage()
                && project
                    .compiler
                    .duplicate_storage_names
                    .contains(&d.name.to_lowercase())
            {
                qualified.clone()
            } else {
                d.name.clone()
            };
            e.names.insert(addr, name);
            for alias in [key(&d.name), key(&qualified)] {
                e.aliases.entry(alias).or_default().insert(addr);
            }
            // Smart linking can leave only one public entry from an overload set.
            // Its Pascal spelling still names every addressed implementation.
            if let Some(spelling) = d.data.pascal_name.as_deref() {
                let owner = d
                    .data
                    .owner
                    .as_deref()
                    .map_or(String::new(), |c| format!("{c}."));
                e.aliases
                    .entry(key(&format!("{}.{owner}{spelling}", unit(&d.source))))
                    .or_default()
                    .insert(addr);
            }
            if let Some(local_name) = d.data.local_name.as_deref() {
                // DCC32's map omits the enclosing routine for nested helpers.
                e.aliases
                    .entry(key(&format!("{}.{}", unit(&d.source), local_name)))
                    .or_default()
                    .insert(addr);
            }
            if d.kind == DeclKind::Routine {
                let signature = project.compiler.native_prototype(&d)?;
                if signature.as_ref().is_some_and(|s| s.register_only)
                    && d.meta.countedstack.is_none()
                {
                    e.register_only.insert(addr);
                }
                for p in &d.data.params {
                    let name = p.name.as_str();
                    let spec = p.typ.named().unwrap_or("");
                    let mode = p.mode.as_str();
                    let parameter = signature
                        .as_ref()
                        .and_then(|s| s.parameters.get(&name.to_lowercase()));
                    if let Some(parameter) = parameter {
                        let loc = parameter.location.to_string();
                        if let Some(width) = c_string_parameter(p) {
                            e.strings
                                .entry(addr)
                                .or_default()
                                .insert(loc.clone(), width);
                        }
                        let is_set = project
                            .compiler
                            .types
                            .get(&spec.to_lowercase())
                            .is_some_and(|t| {
                                t.kind == DeclKind::Alias && matches!(t.data.typ, TypeExpr::Set(_))
                            });
                        if mode == "value" && is_set {
                            let size = project.compiler.size(&p.typ)? as usize;
                            if size > 4
                                && parameter
                                    .pointee
                                    .as_ref()
                                    .and_then(TypeExpr::named)
                                    .is_some_and(|t| t.eq_ignore_ascii_case(spec))
                            {
                                e.literals.entry(addr).or_default().insert(loc, size);
                            }
                        }
                    }
                }
            }
            if d.kind == DeclKind::Global {
                e.sizes
                    .insert(addr, project.compiler.size(&d.data.typ)? as usize);
            }
            let mut procedure_array = false;
            let mut spec = d.data.typ.clone();
            if d.kind == DeclKind::Global || d.kind == DeclKind::Constant {
                let mut seen = BTreeSet::new();
                while let Some(name) = spec.named() {
                    let name = name.to_lowercase();
                    if !seen.insert(name.clone()) {
                        break;
                    }
                    let Some(alias) = project
                        .compiler
                        .types
                        .get(&name)
                        .filter(|t| t.kind == DeclKind::Alias)
                    else {
                        break;
                    };
                    spec = alias.data.typ.clone();
                }
                if d.kind == DeclKind::Global
                    && spec
                        .pointee()
                        .and_then(TypeExpr::named)
                        .is_some_and(|s| s.eq_ignore_ascii_case("TGUID"))
                {
                    e.add_guid_pointer(&d, addr, &project.compiler.decls);
                }
                if d.kind == DeclKind::Global
                    && let Some(callable) = spec.callable().filter(|s| !s.of_object)
                    && e.sizes.get(&addr) == Some(&4)
                {
                    e.procedure_variables.insert(addr);
                    if matches!(callable.abi.as_deref(), Some("stdcall" | "cdecl")) {
                        let strings: Vec<_> = callable
                            .params
                            .iter()
                            .filter_map(|p| {
                                let width = c_string_parameter(p)?;
                                Some((p.name.to_lowercase(), width))
                            })
                            .collect();
                        if !strings.is_empty() {
                            let offsets =
                                project.compiler.callable_stack_arguments(&d, callable)?;
                            for (name, width) in strings {
                                if let Some(offset) = offsets.get(&name) {
                                    e.strings
                                        .entry(addr)
                                        .or_default()
                                        .insert(format!("^{offset}"), width);
                                }
                            }
                        }
                    }
                }
                if spec.element().is_some() {
                    let mut dimensions = Vec::new();
                    let mut child = spec.clone();
                    let mut aliases = BTreeSet::new();
                    loop {
                        if let Some(element) = child.element() {
                            let (low, high) = project.compiler.array_bounds(&child)?;
                            dimensions.push((low, high, project.compiler.size(element)?));
                            child = element.clone();
                        } else if let Some(name) = child.named() {
                            let key = name.to_lowercase();
                            if !aliases.insert(key.clone()) {
                                break;
                            }
                            let Some(alias) = project
                                .compiler
                                .types
                                .get(&key)
                                .filter(|d| d.kind == DeclKind::Alias)
                            else {
                                break;
                            };
                            child = alias.data.typ.clone();
                        } else {
                            break;
                        }
                    }
                    e.arrays.insert(
                        addr,
                        ArrayLayout::from_dimensions(&dimensions, source_uses.get(&addr))?,
                    );
                    procedure_array = d.kind == DeclKind::Constant
                        && child.callable().is_some_and(|s| !s.of_object);
                }
            }
            if d.kind == DeclKind::Constant
                || d.kind == DeclKind::Global && d.data.initializer.is_some()
            {
                let size = project.compiler.size(&d.data.typ)? as usize;
                e.constants.insert(addr, size);
                e.sizes.insert(addr, size);
                let managed = project.compiler.managed_storage(&d.data.typ)?;
                let unmanaged = managed.is_empty();
                if !unmanaged {
                    e.constant_layouts.insert(
                        addr,
                        Some(
                            managed
                                .into_iter()
                                .map(|(offset, kind)| {
                                    Ok((usize::try_from(offset)?, ConstantPointer::Managed(kind)))
                                })
                                .collect::<Result<_>>()?,
                        ),
                    );
                }
                let element = spec.element();
                let record = element.unwrap_or(&spec);
                if let Some(initializer) = d.data.initializer.as_deref()
                    && let Some(ty) = record
                        .named()
                        .and_then(|name| project.compiler.types.get(&name.to_lowercase()).cloned())
                    && ty.kind == DeclKind::Record
                    && unmanaged
                {
                    let layout = project.compiler.layout(&ty)?;
                    let array = if element.is_some() {
                        let (lo, hi) = project.compiler.array_bounds(&spec)?;
                        Some((
                            usize::try_from(hi - lo + 1)?,
                            usize::try_from(project.compiler.size(record)?)?,
                        ))
                    } else {
                        None
                    };
                    if let Some(slots) = record_pointer_fields(layout.fields(), initializer, array)
                    {
                        e.constant_layouts.insert(addr, Some(slots));
                    }
                }
                if procedure_array {
                    let slots = (0..size)
                        .step_by(4)
                        .map(|offset| {
                            let slot = addr.checked_add(u32::try_from(offset).ok()?)?;
                            let target = procedure_pointer(native, slot)?;
                            (target == 0 || ranges.contains_key(&target))
                                .then_some((offset, ConstantPointer::Procedure))
                        })
                        .collect();
                    e.constant_layouts.insert(addr, slots);
                }
            }
        }
        let decoder = Decoder::new()?;
        for d in &project.compiler.decls {
            for &site in &d.meta.indexrefs {
                let base = d
                    .meta
                    .addr
                    .map(u64::from)
                    .context("@indexrefs needs @addr")? as u32;
                let (bias, stride) = e
                    .arrays
                    .get(&base)
                    .context("@indexrefs needs a static array")?
                    .outer;
                let code = decoder.decode_prefix(site, native.read(site, 15))?;
                let ins = code.first().context("@indexrefs needs an instruction")?;
                let matching = ins
                    .operands
                    .iter()
                    .filter(|op| {
                        if let capstone::arch::x86::X86OperandType::Mem(m) = op.op_type {
                            m.base().0 == 0
                                && m.index().0 != 0
                                && m.segment().0 == 0
                                && m.scale() as i64 == stride
                                && op.size as i64 <= stride
                                && m.disp() as u32 == base.wrapping_sub(bias as u32)
                                && native.absolute_pointer(site + ins.disp_offset as u32)
                        } else {
                            false
                        }
                    })
                    .count();
                ensure!(
                    matching == 1,
                    "{}: @indexrefs {site:#x} is not the declared array's indexed base",
                    d.name
                );
                ensure!(
                    e.indexed_references.insert(site, base).is_none(),
                    "duplicate @indexrefs {site:#x}"
                );
            }
        }
        e.library_constants
            .extend(project.library.constants.clone());
        for row in project.library.routines(stock) {
            let addr = row.address;
            let end = row.end;
            let name = row.symbol.as_str();
            let owner = row.unit.to_lowercase();
            e.library_units.insert(owner.clone());
            e.library_owners.insert(addr, owner);
            e.library_ends.insert(addr, end);
            e.aliases.entry(key(name)).or_default().insert(addr);
            e.names.entry(addr).or_insert(name.into());
            if row.register_only {
                e.register_only.insert(addr);
            }
            if name == "System.@Halt0" {
                e.terminal.insert(addr);
            }
            if name == "System.@InitWideStrings" {
                e.wide_initializer = Some(addr);
            }
        }
        e.add_library_globals(&project.library.globals, native)?;
        for row in &project.library.resourcestrings {
            let address = row.address;
            ensure!(
                row.symbol.contains('.'),
                "resourcestring needs a reviewed qualified symbol"
            );
            ensure!(
                native.read_exact(address, 8).is_ok()
                    && native.constant_storage(address, true)
                    && native.absolute_pointer(address)
                    && !native.has_relocation(
                        address
                            .checked_add(1)
                            .context("resourcestring address overflow")?,
                        7
                    ),
                "Malformed resourcestring descriptor"
            );
            let module = native.u32(address).context("resourcestring module")?;
            ensure!(
                e.names
                    .get(&module)
                    .is_some_and(|name| name.eq_ignore_ascii_case("SysInit.HInstance")),
                "resourcestring module must resolve to SysInit.HInstance"
            );
            let identifier = native
                .u32(address + 4)
                .context("resourcestring identifier")?;
            ensure!(
                identifier <= u16::MAX as u32
                    && native
                        .resource_strings
                        .range((identifier, 0)..=(identifier, u32::MAX))
                        .next()
                        .is_some(),
                "resourcestring identifier lacks a complete RT_STRING payload"
            );
            e.resource_string_descriptors.insert(address);
        }
        for d in &project.compiler.decls {
            let owner = unit(&d.source).to_lowercase();
            if d.kind == DeclKind::Routine
                && e.library_units.contains(&owner)
                && let Some(addr) = d.meta.addr
            {
                // A named runtime tail has an owner even when IDA gives it no
                // separate function entry. Keep extent evidence independent.
                e.library_owners.insert(addr, owner);
                if let Some(chunk) = ranges.get(&addr).and_then(|r| r.chunks.first()) {
                    e.library_ends.entry(addr).or_insert(chunk.end);
                }
            }
        }
        e.add_class_identities(native);
        for (name, _) in TOBJECT_EMPTY_ROLES {
            let mut rows = project
                .library
                .routines(true)
                .filter(|r| r.symbol.eq_ignore_ascii_case(name));
            if let Some(row) = rows.next()
                && rows.next().is_none()
                && row.unit.eq_ignore_ascii_case("System")
                && row.address.checked_add(1) == Some(row.end)
            {
                let address = row.address;
                e.fixed_tobject_roles.insert(name, address);
            }
        }
        if let Some(bindings) = &project.target_bindings {
            let mut routines: BTreeSet<u32> = project
                .compiler
                .decls
                .iter()
                .filter(|d| d.kind == DeclKind::Routine)
                .filter_map(|d| d.meta.addr)
                .collect();
            routines.extend(e.library_ends.keys().copied());
            e.add_native_aliases(bindings.native_aliases(native)?, &routines)?;
        }
        e.collect_dump_global_references(native, ranges, &decoder)?;
        e.code_entries[0] =
            crate::native::index::reviewed_code(&project.root, native, &decoder, ranges)?;
        Ok(e)
    }
}

#[cfg(test)]
mod class_identity_tests {
    use super::*;
    use crate::matching::{ExactBody, function};

    fn class_image(base: u32, indirect: bool, dump: bool) -> Image {
        let cell = base + 0x40;
        let vmt = cell + 76;
        let mut bytes = vec![0; 0xd0];
        let operand = if indirect {
            bytes[..2].copy_from_slice(&[0x8b, 0x15]); // mov edx,[class cell]
            bytes[2..6].copy_from_slice(&cell.to_le_bytes());
            bytes[6] = 0xc3;
            base + 2
        } else {
            bytes[0] = 0xba; // mov edx,public VMT
            bytes[1..5].copy_from_slice(&vmt.to_le_bytes());
            bytes[5] = 0xc3;
            base + 1
        };
        bytes[0x40..0x44].copy_from_slice(&vmt.to_le_bytes());
        bytes[0x60..0x64].copy_from_slice(&(base + 0xc0).to_le_bytes());
        bytes[0x64..0x68].copy_from_slice(&88u32.to_le_bytes());
        bytes[0xc0..0xc6].copy_from_slice(b"\x05THull");
        if dump {
            Image::fixture_memory_dump(base, bytes)
        } else {
            Image::fixture(base, bytes, vec![operand, cell, cell + 32])
        }
    }

    #[test]
    fn public_vmt_identity_resolves_without_equating_class_cell_loads() -> Result<()> {
        let native = class_image(0x1000, false, true);
        let decoder = Decoder::new()?;
        for indirect in [false, true] {
            let rebuilt = class_image(0x2000, indirect, false);
            let mut evidence = Evidence::default();
            evidence.add_class_identities(&native);
            assert_eq!(evidence.names[&0x1040], "class:THull");
            assert_eq!(evidence.names[&0x108c], "vmt:THull");
            let mut symbols = Symbols {
                evidence,
                linked: [(0x2040, 0x1040)].into(),
                ..Symbols::fixture(&native, &rebuilt)
            };
            symbols.bind_public_vmt(0x2040, 0x1040)?;
            assert_eq!(symbols.linked[&0x208c], 0x108c);
            let original = function(0, 0x1000, &[(0x1000, 0x1006)], &symbols, &decoder, true)?;
            let end = if indirect { 0x2007 } else { 0x2006 };
            let linked = function(1, 0x2000, &[(0x2000, end)], &symbols, &decoder, true)?;
            assert!(original.issues.is_empty(), "{:?}", original.issues);
            assert!(linked.issues.is_empty(), "{:?}", linked.issues);
            assert_eq!(
                original.instructions[0].token == linked.instructions[0].token,
                !indirect
            );
            let exact = ExactBody::from_function(&original)
                .and_then(|body| body.compare("fixture", 0x1000, 0x2000, end, &symbols));
            assert_eq!(exact.is_some(), !indirect);
            assert!(symbols.bind_public_vmt(0x2044, 0x1040).is_err());
        }
        Ok(())
    }

    #[test]
    fn duplicate_class_cells_require_validated_owners_and_unique_linked_roles() -> Result<()> {
        use serde_json::json;

        let image = |base: u32, duplicates: usize| {
            let mut bytes = vec![0; 0x300];
            let mut relocations = Vec::new();
            for offset in [0x40, 0x140, 0x240].into_iter().take(2 + duplicates) {
                let mut write = |field: usize, value: u32| {
                    bytes[offset + field..offset + field + 4].copy_from_slice(&value.to_le_bytes());
                };
                let cell = base + offset as u32;
                write(0, cell + 76);
                write(32, cell + 76);
                write(36, 12);
                if offset != 0x40 {
                    write(40, base + 0x40);
                }
                let name = if offset == 0x40 {
                    b"\x05TBase"
                } else {
                    b"\x05THull"
                };
                bytes[offset + 76..offset + 82].copy_from_slice(name);
                relocations.extend([cell, cell + 32]);
                if offset != 0x40 {
                    relocations.push(cell + 40);
                }
            }
            Image::fixture(base, bytes, relocations)
        };
        let original = image(0x1000, 1);
        let decoder = Decoder::new()?;
        for (owner, duplicates, witness, expected) in [
            ("HullView", 0, true, true),
            ("OtherView", 0, true, false),
            ("HullView", 1, true, false),
            ("HullView", 0, false, false),
        ] {
            let rebuilt = image(0x2000, duplicates);
            let mut evidence = Evidence::default();
            evidence.add_class_identities(&original);
            let mut symbols = Symbols::from_evidence(&original, &rebuilt, &[], &decoder, evidence)?;
            let catalog = json!({
                "input_sha256": if witness { original.file_sha256() } else { String::new() },
                "classes": [{"name": "THull", "unit": "HullView", "vmt_header_va": "0x1240", "size": 12}]
            });
            let map = MapFile {
                contributions: vec![(0x2100, 0x2300, owner.into())],
                symbols: vec![],
                storage: vec![],
            };
            symbols.bind_owned_class_cells(&map, &catalog)?;
            assert_eq!(symbols.linked.get(&0x2140), expected.then_some(&0x1240));
            if expected {
                assert_eq!(symbols.evidence.names[&0x1240], "class:HullView.THull");
                assert_ne!(
                    symbols.evidence.names[&0x1140],
                    symbols.evidence.names[&0x1240]
                );
                assert_eq!(symbols.linked[&0x218c], 0x128c);
            }
        }
        Ok(())
    }

    #[test]
    fn fixed_tobject_slots_distinguish_separate_named_returns() -> Result<()> {
        fn object_image(base: u32, called: u32, shared_slot: bool) -> Image {
            let mut data = vec![0; 0x160];
            let cell = 0x80;
            let vmt = base + cell + 76;
            let mut write = |offset: u32, value: u32| {
                data[offset as usize..offset as usize + 4].copy_from_slice(&value.to_le_bytes());
            };
            write(1, called.wrapping_sub(base + 5));
            write(cell, vmt);
            write(cell + 32, base + 0x140);
            write(cell + 36, 4);
            let mut relocations = vec![base + cell, base + cell + 32];
            for (index, (_, offset)) in TOBJECT_EMPTY_ROLES.iter().enumerate() {
                let slot = cell + 76 - offset;
                let method = if shared_slot {
                    0x20
                } else {
                    0x20 + index as u32 * 4
                };
                write(slot, base + method);
                relocations.push(base + slot);
            }
            data[0] = 0xe8;
            for offset in [5, 0x20, 0x24, 0x28, 0x2c, 0x30] {
                data[offset] = 0xc3;
            }
            data[0x140..0x148].copy_from_slice(b"\x07TObject");
            relocations.sort_unstable();
            Image::fixture(base, data, relocations)
        }

        let native = object_image(0x1000, 0x1020, false);
        let decoder = Decoder::new()?;
        for (reference, shared_slot, duplicate_label, expected) in [
            (0x2020, false, false, true),
            (0x202c, false, false, false),
            (0x2020, true, false, false),
            (0x2020, false, true, false),
        ] {
            let rebuilt = object_image(0x2000, reference, shared_slot);
            let mut evidence = Evidence::default();
            evidence.add_class_identities(&native);
            let mut map = Vec::new();
            for (index, (name, _)) in TOBJECT_EMPTY_ROLES.iter().enumerate() {
                let offset = index as u32 * 4;
                evidence.fixed_tobject_roles.insert(name, 0x1020 + offset);
                map.push(Symbol {
                    address: 0x2020 + offset,
                    section: 1,
                    name: (*name).into(),
                });
            }
            let before = TOBJECT_EMPTY_ROLES[2].0;
            evidence.names.insert(0x1028, before.into());
            evidence.aliases.insert(key(before), [0x1028].into());
            evidence.library_ends.insert(0x1028, 0x1029);
            evidence.library_owners.insert(0x1028, "system".into());
            evidence.library_units.insert("system".into());
            let unrelated = "System.Unrelated";
            evidence.names.insert(0x102c, unrelated.into());
            evidence.aliases.insert(key(unrelated), [0x102c].into());
            map.push(Symbol {
                address: 0x202c,
                section: 1,
                name: unrelated.into(),
            });
            map.push(Symbol {
                address: 0x2030,
                section: 1,
                name: "System.Unreviewed".into(),
            });
            if duplicate_label {
                map.push(Symbol {
                    address: 0x202c,
                    section: 1,
                    name: TOBJECT_EMPTY_ROLES[0].0.into(),
                });
            }
            let mut symbols = Symbols::from_evidence(&native, &rebuilt, &map, &decoder, evidence)?;
            symbols.resolve_overloads(&map, &decoder)?;
            if !shared_slot && !duplicate_label {
                assert_eq!(symbols.linked.get(&0x2020), Some(&0x1020));
                assert_eq!(symbols.linked.get(&0x2024), Some(&0x1024));
                assert_eq!(symbols.linked.get(&0x2028), Some(&0x1028));
                assert_eq!(symbols.linked.get(&0x202c), Some(&0x102c));
                assert!(!symbols.linked.contains_key(&0x2030));
            }
            let original = function(0, 0x1000, &[(0x1000, 0x1006)], &symbols, &decoder, true)?;
            let linked = function(1, 0x2000, &[(0x2000, 0x2006)], &symbols, &decoder, true)?;
            assert_eq!(
                crate::matching::compare("caller", &original, &linked).exact,
                expected
            );
        }
        Ok(())
    }
}

#[cfg(test)]
mod library_global_tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn stripped_dump_reference_cells_require_native_reads_and_typed_referents() -> Result<()> {
        let mut bytes = vec![0; 256];
        bytes[..5].copy_from_slice(&[0xa1, 0x40, 0x10, 0, 0]);
        bytes[5] = 0xc3;
        bytes[0x40..0x44].copy_from_slice(&0x1084u32.to_le_bytes());
        bytes[0x44..0x48].copy_from_slice(&0x1084u32.to_le_bytes()); // unreferenced lookalike
        let image = Image::fixture_memory_dump(0x1000, bytes.clone());
        let ranges =
            serde_json::from_value(json!({"4096":{"chunks":[{"start":0x1000,"end":0x1006}]}}))?;
        let decoder = Decoder::new()?;
        let mut evidence = Evidence::default();
        evidence.sizes.insert(0x1080, 8);
        evidence.collect_dump_global_references(&image, &ranges, &decoder)?;
        assert_eq!(
            evidence.dump_global_references,
            [(0x1040, (0x1080, 4))].into()
        );
        let mut inline = bytes.clone();
        inline[..6].copy_from_slice(&[0xeb, 4, 0x0f, 0x0b, 0x0f, 0x0b]);
        inline[6..12].copy_from_slice(&bytes[..6]);
        evidence.dump_global_references.clear();
        evidence.collect_dump_global_references(
            &Image::fixture_memory_dump(0x1000, inline),
            &serde_json::from_value(json!({"4096":{"chunks":[{"start":0x1000,"end":0x100c}]}}))?,
            &decoder,
        )?;
        assert_eq!(
            evidence.dump_global_references,
            [(0x1040, (0x1080, 4))].into()
        );
        let mut ordinary = Evidence {
            sizes: evidence.sizes.clone(),
            ..Evidence::default()
        };
        ordinary.collect_dump_global_references(
            &Image::fixture(0x1000, bytes.clone(), vec![]),
            &ranges,
            &decoder,
        )?;
        assert!(ordinary.dump_global_references.is_empty());
        evidence.dump_global_references.clear();
        evidence.sizes.insert(0x1040, 4);
        evidence.collect_dump_global_references(&image, &ranges, &decoder)?;
        assert!(evidence.dump_global_references.is_empty());
        evidence.sizes.remove(&0x1040);
        bytes[0] = 0xa3; // store eax,[1040] does not establish a reference cell read
        evidence.collect_dump_global_references(
            &Image::fixture_memory_dump(0x1000, bytes.clone()),
            &ranges,
            &decoder,
        )?;
        assert!(evidence.dump_global_references.is_empty());
        bytes[0] = 0xa1;
        bytes[0x40..0x44].copy_from_slice(&0x1088u32.to_le_bytes()); // exclusive end is not owned
        evidence.collect_dump_global_references(
            &Image::fixture_memory_dump(0x1000, bytes),
            &ranges,
            &decoder,
        )?;
        assert!(evidence.dump_global_references.is_empty());
        Ok(())
    }

    #[test]
    fn native_redirects_share_identity_without_becoming_map_candidates() -> Result<()> {
        let mut evidence = Evidence::default();
        evidence.names.insert(0x1020, "Handler".into());
        evidence.aliases.insert("handler".into(), [0x1020].into());
        evidence.register_only.insert(0x1020);
        evidence.terminal.insert(0x1020);
        evidence.strings.insert(0x1020, [("eax".into(), 2)].into());
        evidence.add_native_aliases([(0x1000, 0x1020)].into(), &[0x1020].into())?;
        assert_eq!(evidence.names[&0x1000], "Handler");
        assert_eq!(evidence.aliases["handler"], [0x1020].into());
        assert!(evidence.register_only.contains(&0x1000));
        assert!(evidence.terminal.contains(&0x1000));
        assert_eq!(evidence.strings[&0x1000]["eax"], 2);
        let image = Image::fixture(0x1000, vec![0xc3; 64], vec![]);
        let symbols = Symbols {
            evidence,
            linked: [(0x1030, 0x1020)].into(),
            ..Symbols::fixture(&image, &image)
        };
        assert_eq!(
            symbols.identity(0, 0x1000, 0, false, 0),
            symbols.identity(1, 0x1030, 0, false, 0)
        );
        Ok(())
    }

    #[test]
    fn native_aliases_reject_conflicting_canonical_functions_and_data() {
        let aliases = [(0x1000, 0x1020)].into();
        let mut evidence = Evidence::default();
        evidence.names.extend([
            (0x1000, "DifferentHandler".into()),
            (0x1020, "Handler".into()),
        ]);
        assert!(
            evidence
                .add_native_aliases(aliases, &[0x1000, 0x1020].into())
                .is_err()
        );
        let mut evidence = Evidence::default();
        evidence.names.insert(0x1020, "Global".into());
        assert!(
            evidence
                .add_native_aliases([(0x1000, 0x1020)].into(), &BTreeSet::new())
                .is_err()
        );
        let mut evidence = Evidence::default();
        evidence
            .add_native_aliases([(0x1000, 0x1020)].into(), &BTreeSet::new())
            .unwrap();
        assert!(!evidence.names.contains_key(&0x1000));
    }

    #[test]
    fn source_c_strings_keep_complete_values_and_exclude_typed_or_ambiguous_literals() {
        let mut e = Evidence::default();
        for (text, typ, accepted) in [
            ("General", TypeExpr::Untyped, true),
            ("POST", TypeExpr::Untyped, true),
            ("Header\r\n", TypeExpr::Untyped, true),
            ("", TypeExpr::Untyped, false),
            ("A", TypeExpr::Untyped, false),
            ("AB\0CD", TypeExpr::Untyped, false),
            ("Карта", TypeExpr::Untyped, false),
            ("Typed", "AnsiString".into(), false),
        ] {
            let d = crate::pascal::model::Decl {
                name: "Constant".into(),
                kind: DeclKind::Constant,
                source: "unit.pas".into(),
                meta: Default::default(),
                data: Box::new(crate::pascal::model::DeclData {
                    typ,
                    constant_value: json!(text),
                    ..Default::default()
                }),
                start: 0,
                end: 0,
                closing: None,
                type_span: None,
            };
            e.add_c_strings(&d);
            let ansi = text.bytes().chain([0]).collect::<Vec<_>>();
            let wide = text
                .encode_utf16()
                .chain([0])
                .flat_map(u16::to_le_bytes)
                .collect::<Vec<_>>();
            assert_eq!(e.c_strings.contains(&ansi), accepted);
            assert_eq!(e.c_strings.contains(&wide), accepted);
        }
    }

    fn add_globals(evidence: &mut Evidence, rows: &Value, native: &Image) -> Result<()> {
        let rows: Vec<crate::project::library::Global> = serde_json::from_value(rows.clone())?;
        evidence.add_library_globals(&rows, native)
    }
    #[test]
    fn mutable_library_global_has_an_identity_without_code_or_literal_evidence() {
        let mut native = Image::fixture(0x1000, vec![0; 8], vec![]);
        native.sections[0].flags = 0xc0000040;
        let mut evidence = Evidence::default();
        add_globals(
            &mut evidence,
            &json!([{"symbol":"Forms.Application","address":"0x1004","size":4}]),
            &native,
        )
        .unwrap();
        assert_eq!(
            evidence.aliases["forms_application"],
            BTreeSet::from([0x1004])
        );
        assert_eq!(evidence.sizes[&0x1004], 4);
        assert!(!evidence.constants.contains_key(&0x1004));
        assert!(!evidence.library_ends.contains_key(&0x1004));
    }

    #[test]
    fn malformed_or_conflicting_library_globals_are_rejected() {
        let mut native = Image::fixture(0x1000, vec![0; 8], vec![]);
        native.sections[0].flags = 0xc0000040;
        for rows in [
            json!({"Forms.Application":"0x1000"}),
            json!([{"symbol":"Application","address":"0x1000","size":4}]),
            json!([{"symbol":"Forms.Application","address":"0x1000","size":0}]),
            json!([{"symbol":"Forms.Application","address":"0x1008","size":4}]),
        ] {
            assert!(add_globals(&mut Evidence::default(), &rows, &native).is_err());
        }
        let mut evidence = Evidence::default();
        evidence.sizes.insert(0x1000, 8);
        assert!(
            add_globals(
                &mut evidence,
                &json!([{"symbol":"Forms.Application","address":"0x1000","size":4}]),
                &native,
            )
            .is_err()
        );
    }

    #[test]
    fn mutable_library_global_accepts_bss_but_rejects_read_only_or_overrunning_storage() {
        let mut native = Image::fixture(0x1000, vec![0; 8], vec![]);
        native.sections[0].flags = 0xc0000040;
        native.sections[0].virtual_size = 16;
        let rows = json!([{"symbol":"Forms.Application","address":"0x100c","size":4}]);
        assert!(native.read(0x100c, 4).is_empty());
        let mut evidence = Evidence::default();
        add_globals(&mut evidence, &rows, &native).unwrap();
        assert_eq!(evidence.sizes[&0x100c], 4);
        assert!(!evidence.constants.contains_key(&0x100c));
        assert!(
            add_globals(
                &mut Evidence::default(),
                &json!([{"symbol":"Forms.Application","address":"0x100c","size":5}]),
                &native,
            )
            .is_err()
        );
        native.sections[0].flags &= !0x80000000;
        assert!(add_globals(&mut Evidence::default(), &rows, &native).is_err());
    }
}
#[derive(Default)]
pub struct ImageSymbols {
    pub raising_stubs: BTreeMap<u32, u32>,
    pub constants: BTreeMap<u32, usize>,
    pub(super) arrays: ArrayIndex,
    pub globals: BTreeMap<u32, (u32, u32)>,
    pub initializers: Option<BTreeMap<u32, Vec<u8>>>,
}
pub struct Symbols<'a> {
    pub images: [&'a Image; 2],
    pub evidence: Evidence,
    pub linked: BTreeMap<u32, u32>,
    pub link_names: BTreeMap<u32, String>,
    pub states: [ImageSymbols; 2],
    pub pending: Vec<(Symbol, BTreeSet<u32>)>,
    pub short_comparisons: BTreeSet<u32>,
    pub short_copies: BTreeSet<u32>,
    pub literal_calls: BTreeSet<u32>,
}

fn prove_fixed_tobject_roles(
    classes: [&BTreeMap<u32, crate::native::image::Class>; 2],
    images: [&Image; 2],
    linked: &[Symbol],
    evidence: &mut Evidence,
) -> BTreeMap<u32, u32> {
    fn slots(
        image: &Image,
        classes: &BTreeMap<u32, crate::native::image::Class>,
    ) -> Option<[u32; 3]> {
        let mut objects = classes.values().filter(|class| class.name == "TObject");
        let object = objects.next()?;
        if objects.next().is_some()
            || object.size != 4
            || image.u32(object.vmt.checked_sub(36)?) != Some(0)
        {
            return None;
        }
        let mut targets = [0; 3];
        for (target, (_, offset)) in targets.iter_mut().zip(TOBJECT_EMPTY_ROLES) {
            let cell = object.vmt.checked_sub(offset)?;
            if !image.relocated(cell) {
                return None;
            }
            *target = image.u32(cell)?;
        }
        (targets[0] != targets[1] && targets[0] != targets[2] && targets[1] != targets[2])
            .then_some(targets)
    }

    let mut bindings = BTreeMap::new();
    if evidence.fixed_tobject_roles.is_empty() {
        return bindings;
    }
    let (Some(native), Some(rebuilt)) =
        (slots(images[0], classes[0]), slots(images[1], classes[1]))
    else {
        return bindings;
    };
    for (index, (name, _)) in TOBJECT_EMPTY_ROLES.iter().enumerate() {
        let (old, new) = (native[index], rebuilt[index]);
        if evidence.fixed_tobject_roles.get(name) != Some(&old)
            || evidence.canonical(old) != old
            || evidence
                .names
                .get(&old)
                .is_some_and(|existing| !existing.eq_ignore_ascii_case(name))
        {
            continue;
        }
        // A shared opcode cannot prove which VMT role a call reaches.
        // Require independent names, distinct slots and an exact leaf body.
        if !linked.iter().any(|symbol| {
            symbol.section == 1 && symbol.address == new && symbol.name.eq_ignore_ascii_case(name)
        }) || linked.iter().any(|symbol| {
            symbol.section == 1 && (symbol.address == new) != symbol.name.eq_ignore_ascii_case(name)
        }) || !images.into_iter().zip([old, new]).all(|(image, target)| {
            image
                .section(target)
                .is_some_and(|section| section.flags & 0x20000000 != 0)
                && image.read(target, 1) == [0xc3]
                && !image.has_relocation(target, 1)
        }) {
            continue;
        }
        evidence.names.entry(old).or_insert_with(|| (*name).into());
        bindings.insert(new, old);
    }
    bindings
}

impl<'a> Symbols<'a> {
    #[cfg(test)]
    pub(crate) fn fixture(native: &'a Image, rebuilt: &'a Image) -> Self {
        Self {
            images: [native, rebuilt],
            evidence: Evidence::default(),
            linked: BTreeMap::new(),
            link_names: BTreeMap::new(),
            states: Default::default(),
            pending: Vec::new(),
            short_comparisons: BTreeSet::new(),
            short_copies: BTreeSet::new(),
            literal_calls: BTreeSet::new(),
        }
    }

    /// Project an address without inventing a binding for an unlinked symbol.
    /// Callers separately establish the role and extent of the native referent.
    pub(super) fn native_address(&self, image: usize, address: u32) -> Option<u32> {
        if image == 0 {
            Some(address)
        } else {
            self.linked.get(&address).copied()
        }
    }

    /// All declared regions containing the complete requested access. Overlaps
    /// remain separate candidates so each consumer can enforce its identity rule.
    pub(super) fn storage_regions(
        &self,
        image: usize,
        address: u32,
        width: usize,
    ) -> impl Iterator<Item = (u32, u32)> + '_ {
        self.evidence
            .sizes
            .range(..=address)
            .take_while(move |_| image == 0)
            .map(|(&base, &size)| (base, base, size))
            .chain(
                self.linked
                    .range(..=address)
                    .take_while(move |_| image != 0)
                    .filter_map(|(&base, &target)| {
                        Some((base, target, *self.evidence.sizes.get(&target)?))
                    }),
            )
            .filter(move |&(base, _, size)| u64::from(address - base) + width as u64 <= size as u64)
            .map(move |(base, target, _)| (target, address - base))
    }

    pub(super) fn overload_candidates(
        &self,
        symbol: &Symbol,
        mut named: BTreeSet<u32>,
        prefixes: &BTreeMap<(String, Vec<u8>), BTreeSet<u32>>,
        decoder: &Decoder,
    ) -> Result<BTreeSet<u32>> {
        // A dump can lack native relocations, leaving absolute operands in its
        // prefix while the linked PE masks them. Reviewed names must still reach
        // complete-body proof; prefixes only nominate additional candidates.
        if let Some(prefix) = self.images[1].prefix(decoder, symbol.address, 1, 1)?
            && let Some(candidates) = prefixes.get(&(
                symbol.name.split('.').next().unwrap().to_lowercase(),
                prefix,
            ))
        {
            named.extend(candidates);
        }
        Ok(named)
    }

    fn bind_public_vmt(&mut self, address: u32, target: u32) -> Result<()> {
        let rebuilt_vmt = address.checked_add(76).context("linked VMT address")?;
        let native_vmt = target.checked_add(76).context("native VMT address")?;
        ensure!(
            self.images[1].u32(address) == Some(rebuilt_vmt)
                && self.images[0].u32(target) == Some(native_vmt)
                && self
                    .evidence
                    .names
                    .get(&native_vmt)
                    .is_some_and(|n| n.starts_with("vmt:")),
            "Class-reference binding lacks validated VMT self pointers"
        );
        self.bind(rebuilt_vmt, native_vmt, None)
    }

    pub(super) fn bind_owned_class_cells(
        &mut self,
        map: &MapFile,
        ownership: &Value,
    ) -> Result<()> {
        use crate::util::{array, string};
        let [native, rebuilt] = self.images;
        if !string(ownership, "input_sha256").eq_ignore_ascii_case(&native.file_sha256()) {
            return Ok(());
        }
        let original = native.classes();
        let mut counts = BTreeMap::<_, usize>::new();
        for class in original.values() {
            *counts.entry(class.name.as_str()).or_default() += 1;
        }
        let compiled = rebuilt.classes();
        let valid_cell = |image: &Image, cell, has_parent| {
            image.constant_storage(cell, false)
                && image.relocated(cell)
                && image.relocated(cell + 32)
                && if has_parent {
                    image.relocated(cell + 40)
                } else {
                    !image.relocated(cell + 40) && image.u32(cell + 40) == Some(0)
                }
        };
        let mut pairs = BTreeMap::new();
        for row in array(ownership, "classes") {
            let name = string(row, "name");
            let owner = string(row, "unit");
            if owner.is_empty() || counts.get(name).copied().unwrap_or(0) < 2 {
                continue;
            }
            let cell = row["vmt_header_va"]
                .as_u64()
                .and_then(|v| u32::try_from(v).ok())
                .or_else(|| {
                    u32::from_str_radix(string(row, "vmt_header_va").trim_start_matches("0x"), 16)
                        .ok()
                });
            let Some((cell, left)) =
                cell.and_then(|cell| Some((cell, original.get(&cell.checked_add(76)?)?)))
            else {
                continue;
            };
            if left.name != name
                || row["size"].as_u64() != Some(u64::from(left.size))
                || !valid_cell(native, cell, left.parent.is_some())
            {
                continue;
            }
            for right in compiled.values() {
                let linked_cell = right.vmt - 76;
                if right.name != name
                    || right.size != left.size
                    || !valid_cell(rebuilt, linked_cell, right.parent.is_some())
                {
                    continue;
                }
                let Some(name_start) = rebuilt.u32(linked_cell + 32) else {
                    continue;
                };
                let Some(name_end) = name_start.checked_add(1 + right.name.len() as u32) else {
                    continue;
                };
                // Require a uniquely owning, detailed MAP code contribution for the
                // entire class header. Delphi need not publish the class symbol.
                let mut owners = map.contributions.iter().filter(|(start, end, _)| {
                    *start <= linked_cell
                        && *start <= name_start
                        && right.vmt < *end
                        && name_end <= *end
                });
                if !owners
                    .next()
                    .is_some_and(|(_, _, u)| u.eq_ignore_ascii_case(owner))
                    || owners.next().is_some()
                    || match (left.parent, right.parent) {
                        (None, None) => false,
                        (Some(a), Some(b)) => self.linked.get(&b) != Some(&a),
                        _ => true,
                    }
                {
                    continue;
                }
                pairs.insert((cell, linked_cell), (owner, name));
            }
        }
        for (&(cell, linked_cell), &(owner, name)) in &pairs {
            if pairs
                .keys()
                .any(|&(a, b)| (a == cell) != (b == linked_cell))
                || self.linked.get(&linked_cell).is_some_and(|&a| a != cell)
                || self
                    .linked
                    .get(&(linked_cell + 76))
                    .is_some_and(|&a| a != cell + 76)
                || self.linked.iter().any(|(&b, &a)| {
                    (a == cell && b != linked_cell) || (a == cell + 76 && b != linked_cell + 76)
                })
            {
                continue;
            }
            self.evidence
                .names
                .insert(cell, format!("class:{owner}.{name}"));
            self.evidence
                .names
                .insert(cell + 76, format!("vmt:{owner}.{name}"));
            self.bind(linked_cell, cell, None)?;
            self.bind_public_vmt(linked_cell, cell)?;
        }
        Ok(())
    }

    pub fn resolve_overloads(&mut self, linked: &[Symbol], decoder: &Decoder) -> Result<()> {
        use crate::matching::{ExactBody, compare, function};
        let mut sections: BTreeMap<u16, Vec<u32>> = BTreeMap::new();
        for symbol in linked {
            sections
                .entry(symbol.section)
                .or_default()
                .push(symbol.address);
        }
        for addresses in sections.values_mut() {
            addresses.sort_unstable();
        }
        let mut pending = std::mem::take(&mut self.pending);
        while !pending.is_empty() {
            let mut remaining = Vec::new();
            let mut progress = false;
            for (symbol, candidates) in pending {
                let mut exact = Vec::new();
                for &address in &candidates {
                    let Some(&end) = self.evidence.library_ends.get(&address) else {
                        continue;
                    };
                    let size = end - address;
                    let addresses = &sections[&symbol.section];
                    let next = addresses.partition_point(|a| *a <= symbol.address);
                    if addresses
                        .get(next)
                        .is_some_and(|a| *a < symbol.address + size)
                    {
                        continue;
                    }
                    let saved = self.states[0].constants.clone();
                    let rebuilt = self.images[1];
                    let native = self.images[0];
                    for &relocation in &rebuilt.relocations[rebuilt
                        .relocations
                        .partition_point(|a| *a < symbol.address)
                        ..rebuilt
                            .relocations
                            .partition_point(|a| *a < symbol.address + size)]
                    {
                        if let Some(width) = rebuilt
                            .u32(relocation)
                            .and_then(|v| self.states[1].constants.get(&v))
                            .copied()
                        {
                            let counterpart = address + relocation - symbol.address;
                            if native.absolute_pointer(counterpart)
                                && let Some(target) = native.u32(counterpart)
                                && !self.evidence.names.contains_key(&target)
                            {
                                self.states[0].constants.insert(target, width);
                            }
                        }
                    }
                    let original = function(0, address, &[(address, end)], self, decoder, false)?;
                    let fast_exact = ExactBody::from_function(&original)
                        .and_then(|body| {
                            body.compare(
                                &symbol.name,
                                address,
                                symbol.address,
                                symbol.address + size,
                                self,
                            )
                        })
                        .is_some();
                    // The fast proof has additional relocation-layout constraints.
                    // Use the same complete-byte/reference comparison as ordinary
                    // matching before rejecting an otherwise unique overload.
                    let full_exact = if fast_exact {
                        true
                    } else {
                        let output = function(
                            1,
                            symbol.address,
                            &[(symbol.address, symbol.address + size)],
                            self,
                            decoder,
                            false,
                        )?;
                        compare(&symbol.name, &original, &output).exact
                    };
                    if full_exact {
                        exact.push((address, self.states[0].constants.clone()));
                    }
                    self.states[0].constants = saved;
                }
                if exact.len() == 1 {
                    let (address, constants) = exact.pop().unwrap();
                    self.states[0].constants = constants;
                    self.linked.insert(symbol.address, address);
                    progress = true;
                } else {
                    remaining.push((symbol, candidates));
                }
            }
            pending = remaining;
            if !progress {
                break;
            }
        }
        self.pending = pending;
        self.refresh();
        Ok(())
    }
    pub fn new(
        project: &mut Project,
        native: &'a Image,
        rebuilt: &'a Image,
        linked: &[Symbol],
        decoder: &Decoder,
        ranges: &crate::native::index::NativeRanges,
    ) -> Result<Self> {
        let evidence = Evidence::new(project, native, ranges, false)?;
        Self::from_evidence(native, rebuilt, linked, decoder, evidence)
    }
    pub(super) fn from_evidence(
        native: &'a Image,
        rebuilt: &'a Image,
        linked: &[Symbol],
        decoder: &Decoder,
        mut e: Evidence,
    ) -> Result<Self> {
        let native_classes = native.classes();
        let rebuilt_classes = rebuilt.classes();
        let fixed = prove_fixed_tobject_roles(
            [&native_classes, &rebuilt_classes],
            [native, rebuilt],
            linked,
            &mut e,
        );
        let fixed_native: BTreeSet<_> = fixed.values().copied().collect();
        let fixed_linked: BTreeSet<_> = fixed.keys().copied().collect();
        let mut helper_aliases: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        for (name, targets) in &e.aliases {
            helper_aliases
                .entry(name.replace('@', ""))
                .or_default()
                .extend(targets);
        }
        let mut s = Self {
            images: [native, rebuilt],
            evidence: e,
            linked: fixed,
            link_names: linked.iter().map(|s| (s.address, s.name.clone())).collect(),
            states: Default::default(),
            pending: Vec::new(),
            short_comparisons: BTreeSet::new(),
            short_copies: BTreeSet::new(),
            literal_calls: BTreeSet::new(),
        };
        for (&a, n) in &s.evidence.names {
            if ["astrcmp", "system_@astrcmp"].contains(&key(n).as_str()) {
                s.short_comparisons.insert(a);
            }
            if ["pstrcpy", "pstrncat", "system_@pstrcpy", "system_@pstrncat"]
                .contains(&key(n).as_str())
            {
                s.short_copies.insert(a);
            }
        }
        s.literal_calls.extend(s.evidence.literals.keys());
        s.literal_calls.extend(s.evidence.strings.keys());
        s.literal_calls.extend(&s.evidence.register_only);
        s.literal_calls.extend(&s.short_comparisons);
        s.literal_calls.extend(&s.short_copies);
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        for sym in linked.iter().filter(|s| s.section == 1) {
            *counts.entry(&sym.name).or_default() += 1;
        }
        let mut prefixes: BTreeMap<(String, Vec<u8>), BTreeSet<u32>> = BTreeMap::new();
        for &a in s.evidence.library_ends.keys() {
            if !fixed_native.contains(&a)
                && let Some(p) = native.prefix(decoder, a, 1, 1)?
            {
                prefixes
                    .entry((s.evidence.library_owners[&a].clone(), p))
                    .or_default()
                    .insert(a);
            }
        }
        for sym in linked {
            if let Some(&width) = s.evidence.library_constants.get(&sym.name) {
                s.states[1].constants.insert(sym.address, width);
            }
            if fixed_linked.contains(&sym.address) {
                continue;
            }
            let targets = s.evidence.symbol_targets(&sym.name, &helper_aliases);
            if targets.is_empty() {
                continue;
            }
            if targets.len() == 1 && counts.get(sym.name.as_str()).copied().unwrap_or(0) <= 1 {
                s.linked.insert(sym.address, *targets.first().unwrap());
            } else if sym.section == 1 {
                let valid = s.overload_candidates(sym, targets, &prefixes, decoder)?;
                s.pending.push((sym.clone(), valid));
            }
        }
        for sym in linked {
            if sym.section == 1
                && !s.linked.contains_key(&sym.address)
                && !s.pending.iter().any(|(p, _)| p == sym)
                && s.evidence
                    .library_units
                    .contains(&sym.name.split('.').next().unwrap().to_lowercase())
                && let Some(p) = rebuilt.prefix(decoder, sym.address, 1, 1)?
                && let Some(c) =
                    prefixes.get(&(sym.name.split('.').next().unwrap().to_lowercase(), p))
            {
                s.pending.push((sym.clone(), c.clone()));
            }
        }
        // Delphi 7 MAPs omit class-reference labels. Recover those labels from
        // the linked VMT metadata itself. SR1 contains both Contnrs.TObjectList
        // and aMyFunction.TObjectList with the same instance size. A reviewed
        // destructor binding distinguishes them without relying on address order.
        let class_refs = |classes: BTreeMap<u32, crate::native::image::Class>| {
            let mut names: BTreeMap<String, Vec<(u32, u32)>> = BTreeMap::new();
            for (vmt, class) in classes {
                names
                    .entry(class.name)
                    .or_default()
                    .push((vmt - 76, class.size));
            }
            names
        };
        let original_classes = class_refs(native_classes);
        for (name, candidates) in class_refs(rebuilt_classes) {
            let Some(original) = original_classes.get(&name) else {
                continue;
            };
            for (address, size) in &candidates {
                let destructor = rebuilt
                    .u32(address + 72)
                    .and_then(|method| s.linked.get(&method).copied());
                let compatible: Vec<_> = original
                    .iter()
                    .filter(|(target, native_size)| {
                        size == native_size
                            && (candidates.len() == 1 && original.len() == 1
                                || destructor.is_some_and(|method| {
                                    native
                                        .u32(target + 72)
                                        .map(|native| s.evidence.canonical(native))
                                        == Some(method)
                                }))
                    })
                    .collect();
                if let [candidate] = compatible.as_slice() {
                    let target = *s.linked.entry(*address).or_insert(candidate.0);
                    if target == candidate.0 {
                        s.bind_public_vmt(*address, target)?;
                    }
                }
            }
        }
        s.states[0].constants = s.evidence.constants.clone();
        for (&base, &target) in &s.linked {
            if let Some(&width) = s.evidence.constants.get(&target) {
                s.states[1].constants.insert(base, width);
            }
        }
        s.refresh();
        Ok(s)
    }
    pub fn refresh(&mut self) {
        for image in 0..2 {
            self.states[image].arrays = if image == 0 {
                ArrayIndex::new(
                    self.evidence
                        .arrays
                        .iter()
                        .map(|(&a, layout)| (a, a, layout)),
                )
            } else {
                ArrayIndex::new(self.linked.iter().filter_map(|(&a, &t)| {
                    self.evidence.arrays.get(&t).map(|layout| (a, t, layout))
                }))
            };
            let sizes = if image == 0 {
                self.evidence.sizes.clone()
            } else {
                self.linked
                    .iter()
                    .filter_map(|(a, t)| self.evidence.sizes.get(t).map(|n| (*a, *n)))
                    .collect()
            };
            self.states[image].globals = self.images[image]
                .global_references(&sizes)
                .into_iter()
                .map(|(cell, (base, offset))| {
                    (
                        cell,
                        (if image == 0 { base } else { self.linked[&base] }, offset),
                    )
                })
                .collect();
            if image == 0 {
                self.states[image].globals.extend(
                    self.evidence
                        .dump_global_references
                        .iter()
                        .map(|(&cell, &referent)| (cell, referent)),
                );
            }
            let helpers = if image == 0 {
                self.evidence.wide_initializer.into_iter().collect()
            } else {
                self.linked
                    .iter()
                    .filter(|(_, t)| Some(**t) == self.evidence.wide_initializer)
                    .map(|(a, _)| *a)
                    .collect()
            };
            self.states[image].initializers = self.images[image].wide_string_initializers(&helpers);
        }
    }
    pub fn bind(&mut self, address: u32, target: u32, name: Option<&str>) -> Result<()> {
        let target = self.evidence.canonical(target);
        if let Some(n) = name {
            self.evidence.names.entry(target).or_insert(n.into());
        }
        if let Some(old) = self.linked.insert(address, target) {
            ensure!(
                old == target,
                "Conflicting native identities for {address:#x}"
            );
        }
        self.evidence.refresh_native_aliases()?;
        Ok(())
    }
    pub fn bind_indirect(&mut self, name: &str, address: u32, native: u32) -> Result<()> {
        let mut cells = self.images[1].references_to(address);
        // A unit can access its own variable directly while other units use a
        // linker cell. Both generate relocations, but only the cell is in data.
        if self.images[0]
            .section(native)
            .is_some_and(|s| s.flags & 0x20000000 == 0)
        {
            cells.retain(|&a| {
                self.images[1]
                    .section(a)
                    .is_some_and(|s| s.flags & 0x20000000 == 0)
            });
        }
        ensure!(
            cells.len() == 1,
            "Expected one cross-unit reference cell for {name}, found {}",
            cells.len()
        );
        let target = self.images[0]
            .u32(native)
            .context("native cross-unit pointer")?;
        ensure!(
            self.linked.get(&address).is_none_or(|t| *t == target),
            "Cross-unit reference {name} has wrong target"
        );
        self.bind(cells[0], native, Some(name))
    }
}

#[cfg(test)]
mod symbol_scope_tests {
    use super::*;

    #[test]
    fn qualified_aliases_keep_their_unit_except_for_native_class_metadata() {
        let mut evidence = Evidence::default();
        for (address, name, aliases) in [
            (0x1000, "RGB", &["RGB", "Local.RGB"][..]),
            (0x1010, "Counter", &["Counter", "Local.Counter"]),
            (0x1020, "class:TShape", &["TShape", "ClassRef_TShape"]),
            (0x1030, "System.@Helper", &["System.@Helper"]),
            (0x1040, "_Dispose", &["_Dispose", "System._Dispose"]),
        ] {
            evidence.names.insert(address, name.into());
            for alias in aliases {
                evidence
                    .aliases
                    .entry(key(alias))
                    .or_default()
                    .insert(address);
            }
        }
        evidence.library_owners.insert(0x1040, "system".into());
        let helpers = BTreeMap::from([
            ("system_helper".into(), BTreeSet::from([0x1030])),
            ("dispose".into(), BTreeSet::from([0x1040])),
        ]);
        for (name, expected) in [
            ("RGB", Some(0x1000)),
            ("Local.RGB", Some(0x1000)),
            ("Windows.RGB", None),
            ("Counter", Some(0x1010)),
            ("Local.Counter", Some(0x1010)),
            ("Other.Counter", None),
            ("Local..TShape", Some(0x1020)),
            ("Local.ClassRef_TShape", Some(0x1020)),
            ("System.@Helper", Some(0x1030)),
            ("System.@@Helper", Some(0x1030)),
            ("Other.@Helper", None),
            ("System.@Dispose", Some(0x1040)),
            ("Other.@Dispose", None),
        ] {
            assert_eq!(
                evidence.symbol_targets(name, &helpers),
                expected.into_iter().collect(),
                "{name}"
            );
        }
    }
}
