//! Source ownership, typed constants and scoped array references used by matching.
use crate::pascal::model::DeclKind;
use crate::pascal::types::TypeExpr;
use crate::{
    pascal::{
        annotations,
        lexer::{self, Kind},
        model::{Decl, Node},
    },
    project::{Document, Project},
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

#[derive(Clone, Serialize, Deserialize)]
pub struct Body {
    /// Zero for an explicitly unbound scaffold or target binding; never a native address.
    pub address: u32,
    pub name: String,
    pub text: String,
    pub parent: Option<u32>,
    pub recovered: bool,
    pub start: usize,
    pub end: usize,
    pub signature: Option<Decl>,
    pub program: bool,
}

impl Document {
    pub fn parse(
        path: std::path::PathBuf,
        text: String,
        source: &str,
        library: &crate::project::library::Library,
    ) -> Result<Self> {
        let mut parser = crate::pascal::parser::Parser::new(&text, source, true, Some(library))?;
        let tree = parser.document(false)?;
        let (tokens, active) = parser.into_tokens();
        let mut document = Self {
            path,
            text,
            tree,
            owned_bodies: Vec::new(),
            source_facts: Facts::default(),
        };
        document.owned_bodies = document.collect_bodies(&tokens)?;
        document.source_facts = document.collect_facts(&active)?;
        Ok(document)
    }
    pub fn bodies(&self) -> &[Body] {
        &self.owned_bodies
    }
    pub fn nested_declarations(&self) -> Vec<Decl> {
        fn visit(node: &Node, scope: &str, declarations: &mut Vec<Decl>) {
            let mut scope = scope.to_owned();
            if node.kind == "routine"
                && let Some(d) = &node.declaration
            {
                scope = if scope.is_empty() {
                    d.name.clone()
                } else {
                    format!("{scope}_{}", d.name)
                };
                if d.data.nested && (d.meta.addr.is_some() || d.meta.unbound) {
                    let mut nested = d.clone();
                    nested.data.local_name = Some(d.pascal_routine_name().to_owned());
                    nested.name = scope.clone();
                    declarations.push(nested);
                }
            }
            for child in &node.children {
                visit(child, &scope, declarations);
            }
        }
        let mut declarations = Vec::new();
        visit(&self.tree, "", &mut declarations);
        declarations
    }
    /// Addressed local constants retain their lexical scope in generated Pascal.
    /// Give their annotated local types unique analysis names for storage checks.
    pub fn local_data_declarations(&self) -> Vec<Decl> {
        fn visit(node: &Node, scope: &str, out: &mut Vec<Decl>) {
            if node.kind == "routine" {
                let scope = format!(
                    "{scope}_{}",
                    node.declaration.as_ref().unwrap().name.replace('.', "_")
                );
                let names: BTreeMap<_, _> = node
                    .children
                    .iter()
                    .filter_map(|n| n.declaration.as_ref())
                    .filter(|d| {
                        matches!(d.kind, DeclKind::Record | DeclKind::Alias | DeclKind::Enum)
                            && d.meta.size.is_some()
                    })
                    .map(|d| (d.name.to_lowercase(), format!("{scope}_{}", d.name)))
                    .collect();
                for child in &node.children {
                    if let Some(d) = &child.declaration {
                        let typ = names.get(&d.name.to_lowercase());
                        if typ.is_some()
                            || d.kind == DeclKind::Constant
                                && (d.meta.addr.is_some() || d.meta.unbound)
                        {
                            let mut d = d.clone();
                            if let Some(name) = typ {
                                d.name = name.clone();
                            }
                            let mut qualify = |name: &mut String| {
                                if let Some(target) = names.get(&name.to_lowercase()) {
                                    name.clone_from(target);
                                }
                                Ok(())
                            };
                            for typ in std::iter::once(&mut d.data.typ)
                                .chain(d.data.fields.iter_mut().map(|f| &mut f.typ))
                            {
                                typ.resolve_names(&mut qualify)
                                    .expect("qualifying local names is infallible");
                            }
                            d.data.source_local = true;
                            out.push(d);
                        }
                    }
                    visit(child, &scope, out);
                }
            } else {
                for child in &node.children {
                    visit(child, scope, out);
                }
            }
        }
        let mut declarations = Vec::new();
        visit(
            &self.tree,
            &self.path.file_stem().unwrap().to_string_lossy(),
            &mut declarations,
        );
        declarations
    }
    pub fn facts(&self) -> &Facts {
        &self.source_facts
    }

    pub fn routine_insert_offset(&self) -> Result<usize> {
        let section = self
            .tree
            .children
            .iter()
            .find(|n| n.kind == "implementation")
            .context("missing implementation section")?;
        Ok(section
            .children
            .iter()
            .find(|n| matches!(n.kind.as_str(), "initialization" | "finalization" | "block"))
            .map_or(section.last.start, |n| n.first.start))
    }
    fn collect_bodies(&self, tokens: &[lexer::Token]) -> Result<Vec<Body>> {
        let mut headings = BTreeMap::new();
        self.tree.visit(&mut |node| {
            if node.kind == "routine"
                && let Some(d) = &node.declaration
            {
                headings.insert(d.start, (d.clone(), node.last.end));
            }
        });
        let heading = |start: usize, end: usize, name: &str| {
            headings
                .range(start..end)
                .map(|(_, entry)| entry)
                .find(|(d, _)| {
                    if d.data.nested {
                        return false;
                    }
                    d.name.eq_ignore_ascii_case(name)
                        || d.data.pascal_name.as_deref().is_some_and(|pascal| {
                            let qualified = d.data.owner.as_deref().map_or_else(
                                || pascal.to_owned(),
                                |owner| format!("{owner}_{pascal}"),
                            );
                            qualified.eq_ignore_ascii_case(name)
                        })
                })
        };
        let (mut result, mut nested, mut opened) =
            (Vec::new(), Vec::new(), None::<(lexer::Token, u32, String)>);
        for comment in tokens.iter().filter(|t| t.kind == Kind::Comment) {
            let parts: Vec<_> = comment.value.split_whitespace().collect();
            let Some(&marker) = parts.first() else {
                continue;
            };
            if !matches!(
                marker,
                "@routine"
                    | "@end"
                    | "@nested"
                    | "@nested-scaffold"
                    | "@unrecovered"
                    | "@scaffold"
                    | "@endscaffold"
            ) {
                continue;
            }
            let scaffold = matches!(marker, "@scaffold" | "@endscaffold" | "@nested-scaffold");
            ensure!(
                parts.len() == if scaffold || marker == "@end" { 2 } else { 3 },
                "Malformed source ownership marker"
            );
            let address = if scaffold {
                0
            } else {
                u32::try_from(annotations::integer(parts[1])?)?
            };
            ensure!(
                scaffold || address != 0,
                "Native ownership requires a nonzero address; use @scaffold for donor bodies"
            );
            let name = *parts.last().unwrap();
            if matches!(marker, "@routine" | "@scaffold") {
                ensure!(opened.is_none(), "Source ownership markers cannot overlap");
                opened = Some((comment.clone(), address, name.into()));
                nested.clear();
            } else if matches!(marker, "@end" | "@endscaffold") {
                let (start, own, opened_name) =
                    opened.take().context("Unpaired source ownership marker")?;
                // Scaffolds have no address, so their names identify the closing
                // marker. Native bodies pair by address even when names change.
                ensure!(
                    own == address && (!scaffold || name == opened_name),
                    "Unpaired source ownership marker"
                );
                let signature =
                    heading(start.end, comment.start, &opened_name).map(|(d, _)| d.clone());
                result.push(Body {
                    address,
                    name: if scaffold {
                        signature.as_ref().map_or(opened_name, |d| d.name.clone())
                    } else {
                        opened_name
                    },
                    text: self.text[start.end..comment.start].trim().into(),
                    parent: None,
                    recovered: !scaffold,
                    start: start.start,
                    end: comment.end,
                    signature,
                    program: false,
                });
                result.append(&mut nested);
            } else {
                if marker == "@unrecovered" && opened.is_none() {
                    let name = name.replace('.', "_");
                    // An unpaired marker claims only the following implementation.
                    let next_end = headings
                        .range(comment.end..)
                        .next()
                        .map_or(comment.end, |(&start, _)| start + 1);
                    let (signature, end) = heading(comment.end, next_end, &name)
                        .context("Unrecovered routine needs its following implementation")?
                        .clone();
                    result.push(Body {
                        address,
                        name,
                        text: self.text[comment.end..end].trim().into(),
                        parent: None,
                        recovered: false,
                        start: comment.start,
                        end,
                        signature: Some(signature),
                        program: false,
                    });
                    continue;
                }
                let parent = opened.as_ref().context("Nested routine has no parent")?.1;
                nested.push(Body {
                    address,
                    name: name.into(),
                    text: String::new(),
                    parent: Some(parent),
                    recovered: marker == "@nested",
                    start: comment.start,
                    end: comment.end,
                    signature: None,
                    program: false,
                });
            }
        }
        ensure!(opened.is_none(), "Unclosed source ownership marker");
        let mut seen = BTreeSet::new();
        for body in &result {
            ensure!(
                body.address == 0 || seen.insert(body.address),
                "Duplicated source ownership markers"
            );
        }
        Ok(result)
    }
    fn collect_facts(&self, active: &[lexer::Token]) -> Result<Facts> {
        let unit = self.tree.kind == "unit";
        let tree = if unit {
            self.tree
                .children
                .iter()
                .find(|n| n.kind == "implementation")
                .context("missing implementation")?
        } else {
            &self.tree
        };
        // The parser has already excluded directives, comments and inactive branches.
        let start = active.partition_point(|t| t.start < tree.first.start);
        let end = active.partition_point(|t| t.end <= tree.last.end);
        let tokens = &active[start..end];
        let mut facts = Facts::default();
        for pair in tokens.windows(2) {
            if pair[0].kind == Kind::Keyword
                && (pair[0].value.eq_ignore_ascii_case("is")
                    || pair[0].value.eq_ignore_ascii_case("as"))
                && pair[1].kind == Kind::Identifier
            {
                facts.tested_classes.insert(pair[1].value.clone());
            }
        }
        tree.visit(&mut |n| {
            if n.kind == "constant"
                && let Some(d) = &n.declaration
                && d.data.typ.named().is_some()
            {
                facts.constants.push((d.name.clone(), d.data.typ.clone()));
            }
        });
        // Only unit-level storage can later acquire an indexed identity. Addresses
        // may come from a target binding applied after this document is parsed.
        if unit {
            let names = self
                .tree
                .children
                .iter()
                .filter_map(|n| n.declaration.as_ref())
                .filter(|d| {
                    d.is_storage()
                        && (d.data.typ.named().is_some() || d.data.typ.element().is_some())
                })
                .map(|d| d.name.to_lowercase())
                .collect();
            facts.array_uses(tree, tokens, &names, &[])?;
        }
        Ok(facts)
    }
}

impl Project {
    pub fn body_declaration(&self, body: &Body) -> Result<Decl> {
        if body.address == 0 {
            let d = if let Some(signature) = &body.signature {
                self.routine(&format!("{}.{}", signature.source_unit(), body.name))
                    .or_else(|_| self.routine(&body.name))?
            } else {
                self.routine(&body.name)?
            };
            ensure!(
                d.meta.unbound,
                "Scaffold body requires an @unbound declaration"
            );
            Ok(d)
        } else {
            self.routine(&format!("{:x}", body.address))
        }
    }
    pub fn routine(&self, selector: &str) -> Result<Decl> {
        let address = u32::from_str_radix(
            selector.trim_start_matches("0x").trim_start_matches('$'),
            16,
        )
        .ok();
        let name = selector.to_lowercase();
        let mut found = BTreeSet::<usize>::new();
        if let Some(entries) = address.and_then(|a| self.routines_by_address.get(&a)) {
            found.extend(entries.iter().copied());
        }
        if let Some(entries) = self
            .routines_by_name
            .get(&name)
            .or_else(|| self.routines_by_name.get(&name.replace('.', "_")))
        {
            found.extend(entries.iter().copied());
        }
        ensure!(
            found.len() == 1,
            "Expected one declared routine for {selector:?}; found {}",
            found.len()
        );
        Ok(self.compiler.decls[*found.first().unwrap()].clone())
    }
    pub fn bodies(&self) -> Result<Vec<Body>> {
        let mut bodies = Vec::new();
        for document in self.documents.iter().chain(self.program.iter()) {
            for mut body in document.bodies().iter().cloned() {
                let d = self.body_declaration(&body)?;
                let file = d.source.rsplit_once(':').unwrap().0;
                ensure!(
                    Path::new(file).file_stem() == document.path.file_stem(),
                    "{} belongs in {}, not {}",
                    body.name,
                    file,
                    document.path.display()
                );
                ensure!(
                    body.name == d.data.local_name.as_deref().unwrap_or(&d.name)
                        || (body.parent.is_some()
                            && d.data.binding_symbol.is_some()
                            && body.name == d.name),
                    "{}: routine body {} at ${:08X} has declaration {}",
                    d.source,
                    body.name,
                    body.address,
                    d.name
                );
                if document.tree.kind == "program"
                    && body.parent.is_none()
                    && body.signature.is_none()
                {
                    let block = document
                        .tree
                        .children
                        .last()
                        .context("missing main block")?;
                    ensure!(
                        d.data.params.as_slice().is_empty()
                            && d.data.result.is_untyped()
                            && d.data.owner.is_none()
                            && block.kind == "block"
                            && body.start < block.first.start
                            && block.last.end < body.end,
                        "Program ownership must enclose its parameterless main begin/end block"
                    );
                    body.program = true;
                } else if body.parent.is_none() {
                    let parsed = body.signature.as_ref().with_context(|| {
                        format!(
                            "{}: expected an implementation signature for {} at 0x{:X}",
                            document.path.display(),
                            body.name,
                            body.address
                        )
                    })?;
                    ensure!(
                        parsed.name.eq_ignore_ascii_case(d.source_routine_name()),
                        "implementation name differs from interface"
                    );
                    let left = &parsed.data;
                    let right = &d.data;
                    let abi = right.abi.as_deref().unwrap_or("register");
                    for (key, matches) in [
                        ("routine kind", left.routine_kind == right.routine_kind),
                        ("method kind", left.class_method == right.class_method),
                        ("result", left.result.same_signature(&right.result)),
                        (
                            "Pascal name",
                            left.pascal_name.as_deref().map(str::to_lowercase)
                                == right.pascal_name.as_deref().map(str::to_lowercase),
                        ),
                        (
                            "abi",
                            left.abi.as_deref().unwrap_or(abi).eq_ignore_ascii_case(abi),
                        ),
                        (
                            "params",
                            left.params.len() == right.params.len()
                                && left
                                    .params
                                    .iter()
                                    .zip(&right.params)
                                    .all(|(a, b)| a.same_signature(b)),
                        ),
                    ] {
                        ensure!(
                            matches,
                            "{}: implementation {key} differs from its interface",
                            body.name
                        );
                    }
                }
                if d.unit_routine_name().is_some() {
                    body.name = d.name;
                }
                bodies.push(body);
            }
        }
        ensure!(
            bodies.iter().filter(|b| b.program).count() <= 1,
            "The program may own at most one entry body"
        );
        let mut seen = BTreeSet::new();
        for body in &bodies {
            ensure!(
                body.address == 0 || seen.insert(body.address),
                "Duplicated source ownership across units"
            );
        }
        Ok(bodies)
    }
}

#[derive(Default, Clone)]
pub struct Facts {
    pub tested_classes: BTreeSet<String>,
    pub constants: Vec<(String, TypeExpr)>,
    pub arrays: BTreeMap<(Vec<String>, String), ArrayUses>,
}
#[derive(Default, Clone)]
pub struct ArrayUses {
    pub offsets: BTreeSet<i64>,
    pub prefixes: BTreeSet<Vec<i64>>,
}
impl Facts {
    fn code_references(
        &mut self,
        tokens: &[lexer::Token],
        visible: &BTreeSet<String>,
        owners: &[String],
    ) -> Result<()> {
        // Exception variables bind only their handler statement, including any
        // nested compound statements. A later use of the same name is external.
        let mut handlers = Vec::<(String, usize)>::new();
        let mut assembly = false;
        for (i, token) in tokens.iter().enumerate() {
            if token.kind == Kind::Keyword {
                if token.value.eq_ignore_ascii_case("asm") {
                    assembly = true;
                } else if token.value.eq_ignore_ascii_case("end") {
                    assembly = false;
                }
            }
            handlers.retain(|(_, end)| i < *end);
            if !assembly && token.kind == Kind::Keyword && token.value.eq_ignore_ascii_case("on") {
                let tail = &tokens[i + 1..];
                if let [variable, colon, ..] = tail
                    && variable.kind == Kind::Identifier
                    && colon.value == ":"
                    && visible.contains(&variable.value.to_lowercase())
                    && let Some(body) = tail.iter().position(|t| t.value.eq_ignore_ascii_case("do"))
                {
                    let first = i + 2 + body;
                    let mut nesting = Vec::new();
                    let mut end = tokens.len();
                    for (j, t) in tokens.iter().enumerate().skip(first) {
                        let word = t.value.to_ascii_lowercase();
                        if nesting.is_empty() && matches!(word.as_str(), ";" | "end" | "on") {
                            end = j;
                            break;
                        }
                        if nesting.last() == Some(&"asm") {
                            if word == "end" {
                                nesting.pop();
                            }
                        } else if t.kind == Kind::Keyword {
                            match word.as_str() {
                                "begin" | "case" | "try" => nesting.push("end"),
                                "asm" => nesting.push("asm"),
                                "repeat" => nesting.push("until"),
                                "end" | "until" => {
                                    nesting.pop();
                                }
                                _ => {}
                            }
                        }
                    }
                    handlers.push((variable.value.to_lowercase(), end));
                }
            }
            if assembly
                || token.kind != Kind::Identifier
                || !tokens.get(i + 1).is_some_and(|t| t.value == "[")
                || i > 0 && tokens[i - 1].value == "."
            {
                continue;
            }
            let name = token.value.to_lowercase();
            if !visible.contains(&name) || handlers.iter().any(|(variable, _)| *variable == name) {
                continue;
            }
            let indices = &tokens[i + 2..];
            if let [index, operator, value, close, ..] = indices
                && index.kind == Kind::Identifier
                && matches!(operator.value.as_str(), "+" | "-")
                && value.kind == Kind::Number
                && close.value == "]"
            {
                let offset = annotations::integer(&value.value)?;
                self.arrays
                    .entry((owners.to_vec(), name))
                    .or_default()
                    .offsets
                    .insert(if operator.value == "-" {
                        -offset
                    } else {
                        offset
                    });
                continue;
            }
            let mut prefix = Vec::new();
            let mut rest = indices;
            while let [value, comma, tail @ ..] = rest {
                if value.kind != Kind::Number || comma.value != "," {
                    break;
                }
                let Ok(value) = annotations::integer(&value.value) else {
                    break;
                };
                prefix.push(value);
                rest = tail;
            }
            // All-literal subscripts have no runtime row bias to establish.
            if !prefix.is_empty()
                && !matches!(rest, [value, close, ..] if value.kind == Kind::Number && close.value == "]")
            {
                self.arrays
                    .entry((owners.to_vec(), name))
                    .or_default()
                    .prefixes
                    .insert(prefix);
            }
        }
        Ok(())
    }

    fn array_uses(
        &mut self,
        node: &Node,
        tokens: &[lexer::Token],
        visible: &BTreeSet<String>,
        owners: &[String],
    ) -> Result<()> {
        if visible.is_empty() {
            return Ok(());
        }
        match node.kind.as_str() {
            "implementation" | "routine" => {
                let mut visible = std::borrow::Cow::Borrowed(visible);
                let mut hide = |name: &str| {
                    let name = name.to_lowercase();
                    if visible.contains(&name) {
                        visible.to_mut().remove(&name);
                    }
                };
                for d in node.children.iter().filter_map(|n| n.declaration.as_ref()) {
                    hide(&d.name);
                }
                let mut owners = std::borrow::Cow::Borrowed(owners);
                if let Some(d) = &node.declaration {
                    for p in &d.data.params {
                        hide(&p.name);
                    }
                    hide("self");
                    hide("result");
                    if let Some(owner) = &d.data.owner {
                        owners.to_mut().push(owner.clone());
                    }
                }
                for child in &node.children {
                    self.array_uses(child, tokens, &visible, &owners)?;
                }
            }
            "block" | "initialization" | "finalization" => {
                let first = tokens.partition_point(|t| t.start < node.first.start);
                let end = tokens.partition_point(|t| t.end <= node.last.end);
                self.code_references(&tokens[first..end], visible, owners)?;
            }
            _ => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_routines_precede_the_unit_entry_statements() -> Result<()> {
        for ending in [
            "end.",
            "initialization end.",
            "finalization end.",
            "begin end.",
        ] {
            let text = format!("unit Probe; interface implementation {ending}");
            let parse = |text| {
                Document::parse(
                    "Probe.pas".into(),
                    text,
                    "Probe.pas",
                    &crate::project::library::Library::default(),
                )
            };
            let document = parse(text.clone())?;
            let at = document.routine_insert_offset()?;
            assert_eq!(&text[at..], ending);
            parse(format!(
                "{}procedure Added; begin end; {}",
                &text[..at],
                &text[at..]
            ))?;
        }
        Ok(())
    }

    #[test]
    fn array_rows_require_literal_leading_indices_and_unshadowed_storage() -> Result<()> {
        let document = Document::parse(
            "Probe.pas".into(),
            "unit Probe; interface var Rows: array[1..2,1..3] of Integer; // @addr $402000\n\
             procedure F(I: Integer); // @addr $401000\n\
             procedure Shadow(I: Integer); // @addr $401100\n\
             implementation procedure F(I: Integer); begin Rows[1,I] := Rows[2,I]; Rows[I,1] := 0; Rows[9,2] := 0; \
             Rows[I-2] := 0; Local.Rows[I+3] := 0; MissingArray[I+7] := 0; asm mov eax, Rows[edx+4] end; \
             try F(I) except on Rows: Exception do begin Rows[I+5] := 0; end; end; Rows[I+6] := 1; end; \
             procedure Shadow(I: Integer); var Rows: array[1..2,1..3] of Integer; begin Rows[7,I] := 0; end; end."
                .into(),
            "Probe.pas",
            &crate::project::library::Library::default(),
        )?;
        let facts = document.facts();
        assert_eq!(facts.arrays.len(), 1);
        let uses = &facts.arrays[&(vec![], "rows".into())];
        assert_eq!(uses.prefixes, BTreeSet::from([vec![1], vec![2]]));
        assert_eq!(uses.offsets, BTreeSet::from([-2, 6]));
        Ok(())
    }

    #[test]
    fn local_typed_constants_keep_addresses() {
        let document = Document::parse(
            "Probe.pas".into(),
            "unit Probe;\ninterface\nprocedure F; // @addr $401000\nimplementation\n\
             procedure F;\nconst\n  Table: array[0..1] of Integer = (\n    1,\n    2); // @addr $402000\n\
             begin\nend;\nend."
                .into(),
            "Probe.pas",
            &crate::project::library::Library::default(),
        )
        .unwrap();
        let locals = document.local_data_declarations();
        assert_eq!(locals.len(), 1);
        assert_eq!(locals[0].meta.addr, Some(0x402000));
    }
}
