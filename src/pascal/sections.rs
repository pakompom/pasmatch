//! Declaration trees and lossless executable spans, including nested routines.
use super::{
    annotations,
    lexer::Kind,
    model::Node,
    parser::{Parser, constant},
};
use crate::pascal::model::{DeclData, DeclKind};
use anyhow::{Result, bail, ensure};
use serde_json::Value;

impl Parser<'_> {
    fn export_list(&mut self) -> Result<Vec<Node>> {
        let mut exports = Vec::new();
        loop {
            let start = self.current()?;
            let mut children = vec![self.expression(0)?];
            let mut directives = std::collections::BTreeSet::new();
            while matches!(self.value()?.as_str(), "name" | "index" | "resident") {
                let directive = self.take()?;
                let kind = directive.value.to_lowercase();
                ensure!(directives.insert(kind.clone()), "duplicate export {kind}");
                let values = if kind == "resident" {
                    Vec::new()
                } else {
                    vec![self.expression(0)?]
                };
                children.push(self.node(&kind, directive, values, None, None));
            }
            exports.push(self.node("export", start, children, None, None));
            if !self.accept(",")? {
                self.expect(";")?;
                return Ok(exports);
            }
        }
    }

    /// Preserve executable text as a span. Matching consumes declarations and
    /// lexical references; the selected Pascal compiler validates statements.
    fn code_until(&mut self, endings: &[&str]) -> Result<()> {
        let mut nesting = Vec::new();
        loop {
            let token = self.current()?;
            let word = token.value.to_ascii_lowercase();
            ensure!(
                token.kind != Kind::Eof,
                "{}: unterminated executable block",
                self.source
            );
            if token.kind == Kind::Keyword {
                if nesting.is_empty() && endings.contains(&word.as_str()) {
                    return Ok(());
                }
                if nesting.last() == Some(&"asm") {
                    if word == "end" {
                        nesting.pop();
                    }
                } else {
                    match word.as_str() {
                        "begin" | "case" | "try" => nesting.push("end"),
                        "asm" => nesting.push("asm"),
                        "repeat" => nesting.push("until"),
                        "end" | "until" => {
                            ensure!(
                                nesting.pop() == Some(word.as_str()),
                                "{}:{}: unbalanced {}",
                                self.source,
                                token.line,
                                word
                            );
                        }
                        _ => {}
                    }
                }
            }
            self.take()?;
        }
    }

    pub(super) fn statement(&mut self) -> Result<Node> {
        let start = self.take()?;
        let assembly = start.value.eq_ignore_ascii_case("asm");
        ensure!(
            assembly || start.value.eq_ignore_ascii_case("begin"),
            "{}:{}: expected begin or asm",
            self.source,
            start.line
        );
        if assembly {
            while !self.peek("end")? {
                ensure!(self.current()?.kind != Kind::Eof, "unterminated asm block");
                self.take()?;
            }
        } else {
            self.code_until(&["end"])?;
        }
        self.expect("end")?;
        Ok(self.node(
            if assembly { "asm" } else { "block" },
            start,
            vec![],
            None,
            None,
        ))
    }
    fn source_declarations(
        &mut self,
        ending: &[&str],
        bodies: bool,
        depth: usize,
    ) -> Result<Vec<Node>> {
        let mut nodes = Vec::new();
        let mut section = String::new();
        while self.current()?.kind != Kind::Eof
            && !(self.current()?.kind == Kind::Keyword && ending.contains(&self.value()?.as_str()))
        {
            let start = self.current()?;
            let kind = start.value.to_lowercase();
            if matches!(
                kind.as_str(),
                "type" | "var" | "threadvar" | "const" | "resourcestring" | "label"
            ) {
                section = self.take()?.value.to_lowercase();
            } else if matches!(kind.as_str(), "uses" | "exports") {
                self.take()?;
                let children = if kind == "exports" {
                    self.export_list()?
                } else {
                    self.expression_list(";")?
                };
                nodes.push(self.node(&kind, start, children, None, None));
                section.clear();
            } else if matches!(
                kind.as_str(),
                "procedure" | "function" | "constructor" | "destructor" | "class"
            ) {
                let mut declaration = self.routine(
                    None,
                    bodies || !self.annotated && !self.targeting_fpc(),
                    false,
                )?;
                let has_body = bodies
                    && !declaration
                        .data
                        .directives
                        .iter()
                        .any(|v| matches!(v.as_str(), "forward" | "external" | "abstract"));
                if has_body {
                    declaration.data.nested = depth > 0;
                }
                let heading = self.node(
                    "heading",
                    start.clone(),
                    vec![],
                    Some(declaration.clone()),
                    None,
                );
                let mut children = vec![heading];
                if has_body {
                    let annotated = self.annotated;
                    self.annotated = false;
                    children.extend(self.source_declarations(
                        &["begin", "asm"],
                        true,
                        depth + 1,
                    )?);
                    children.push(self.statement()?);
                    self.expect(";")?;
                    self.annotated = annotated;
                }
                nodes.push(self.node("routine", start, children, Some(declaration), None));
                section.clear();
            } else if section == "type" {
                let declaration = self.type_decl()?;
                nodes.push(self.node("type", start, vec![], Some(declaration), None));
            } else if matches!(
                section.as_str(),
                "var" | "threadvar" | "const" | "resourcestring"
            ) {
                let mut names = vec![self.ident()?];
                while self.accept(",")? {
                    names.push(self.ident()?);
                }
                let mut type_span = None;
                let typ = if self.accept(":")? {
                    let first = self.current()?.start;
                    let typ = self.type_expr(false)?;
                    type_span = Some((first, self.last().end));
                    typ
                } else {
                    super::types::TypeExpr::Untyped
                };
                self.hints()?;
                let initialized = self.accept("=")?;
                let absolute = !initialized && self.accept("absolute")?;
                let children = if initialized || absolute {
                    vec![self.expression(0)?]
                } else {
                    vec![]
                };
                if !children.is_empty()
                    && section == "const"
                    && let Ok(value) = constant(&children[0], &self.constants, &Default::default())
                {
                    for name in &names {
                        self.constants.insert(name.to_lowercase(), value.clone());
                    }
                }
                self.hints()?;
                self.expect(";")?;
                for name in names {
                    let kind = if matches!(section.as_str(), "const" | "resourcestring") {
                        "constant"
                    } else {
                        "global"
                    };
                    let annotated = self.annotated;
                    if bodies && depth == 0 && kind == "global" {
                        self.annotated = self.native_annotations;
                    }
                    // Stack locals have no address; local typed constants are static data.
                    let meta = if depth == 0 || kind == "constant" {
                        self.meta(
                            &start,
                            &["addr", "unbound", "indirect", "indexrefs", "note"],
                            false,
                        )?
                    } else {
                        Default::default()
                    };
                    self.annotated = annotated;
                    ensure!(
                        !self.annotated
                            || kind != "global"
                            || meta.contains_key("addr")
                            || meta.contains_key("unbound")
                            || (self.program_scope && depth == 0),
                        "global {name} needs @addr"
                    );
                    let expression =
                        || self.text[children[0].first.start..children[0].last.end].to_owned();
                    let data = DeclData {
                        typ: typ.clone(),
                        resourcestring: section == "resourcestring",
                        implementation: bodies
                            && depth == 0
                            && !annotated
                            && (meta.contains_key("addr") || meta.contains_key("unbound")),
                        initializer: initialized.then(expression),
                        absolute: absolute.then(expression),
                        constant_value: if initialized && kind == "constant" {
                            self.constants
                                .get(&name.to_lowercase())
                                .cloned()
                                .unwrap_or_default()
                        } else {
                            Value::Null
                        },
                        ..Default::default()
                    };
                    let mut declaration = self.decl(
                        &start,
                        name,
                        if kind == "constant" {
                            DeclKind::Constant
                        } else {
                            DeclKind::Global
                        },
                        meta,
                        data,
                    )?;
                    declaration.type_span = type_span;
                    nodes.push(self.node(
                        kind,
                        start.clone(),
                        children.clone(),
                        Some(declaration),
                        None,
                    ));
                }
            } else if section == "label" {
                let children = self.expression_list(";")?;
                nodes.push(self.node("labels", start, children, None, None));
            } else {
                bail!(
                    "{}:{}:{}: expected type, var, or routine declaration, got {:?}",
                    self.source,
                    start.line,
                    start.column,
                    start.value
                )
            }
        }
        Ok(nodes)
    }
    pub fn document(&mut self, interface_only: bool) -> Result<Node> {
        let start = self.current()?;
        if start.kind == Kind::Keyword
            && matches!(self.value()?.as_str(), "unit" | "program" | "library")
        {
            let kind = self.take()?.value.to_lowercase();
            self.ident()?;
            self.expect(";")?;
            let mut children;
            if kind == "unit" {
                self.expect("interface")?;
                children = self.source_declarations(&["implementation"], false, 0)?;
                let boundary = self.current()?;
                self.expect("implementation")?;
                if self.annotated {
                    for comment in &self.comments {
                        if comment.start >= boundary.start {
                            break;
                        }
                        if !self.used_comments.contains(&comment.start) {
                            ensure!(
                                annotations::parse(comment, self.source, false)?.is_empty(),
                                "{}:{}: unattached annotation",
                                self.source,
                                comment.line
                            );
                        }
                    }
                }
                if interface_only {
                    self.resolve_unbound_overloads(&mut children)?;
                    return Ok(self.node(&kind, start, children, None, None));
                }
                let annotated = self.annotated;
                self.annotated = false;
                let mut implementation = self.source_declarations(
                    &["initialization", "finalization", "begin", "end"],
                    true,
                    0,
                )?;
                if self.peek("begin")? {
                    implementation.push(self.statement()?);
                } else {
                    for section in ["initialization", "finalization"] {
                        if self.accept(section)? {
                            let token = self.last();
                            self.code_until(&["finalization", "end"])?;
                            implementation.push(self.node(section, token, vec![], None, None));
                        }
                    }
                    self.expect("end")?;
                }
                let closing = self.last();
                self.expect(".")?;
                children.push(Node {
                    kind: "implementation".into(),
                    first: boundary,
                    last: closing,
                    children: implementation,
                    declaration: None,
                    value: None,
                });
                self.annotated = annotated;
            } else {
                self.program_scope = kind == "program";
                children = self.source_declarations(&["begin"], true, 0)?;
                self.annotated = false;
                children.push(self.statement()?);
                self.expect(".")?;
            }
            ensure!(
                self.current()?.kind == Kind::Eof,
                "unexpected text after unit end"
            );
            self.resolve_unbound_overloads(&mut children)?;
            return Ok(self.node(&kind, start, children, None, None));
        }
        if self.annotated {
            self.expect("unit")?;
        }
        self.annotated = false;
        let children = self.source_declarations(&[], true, 0)?;
        Ok(self.node("fragment", start, children, None, None))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn executable_blocks_preserve_spans_without_statement_trees() -> Result<()> {
        let source = "unit Probe; interface implementation procedure Run; begin try repeat case X of 1: begin asm mov eax, [eax] end; end; else X := 2; end; until X = 0; except on E: Exception do begin X := 3; end; end; end; initialization if X then begin X := 0; end; finalization X := 1; end.";
        let tree = Parser::new(source, "Probe.pas", false, None)?.document(false)?;
        let implementation = tree.children.last().unwrap();
        let routine = &implementation.children[0];
        let body = routine.children.last().unwrap();
        assert_eq!(body.kind, "block");
        assert!(body.children.is_empty());
        assert!(source[body.first.start..body.last.end].starts_with("begin try"));
        assert_eq!(implementation.children[1].kind, "initialization");
        assert_eq!(implementation.children[2].kind, "finalization");
        Ok(())
    }

    #[test]
    fn executable_blocks_reject_unbalanced_nesting() {
        for body in [
            "begin case X of 1: begin end; end",
            "begin repeat X := 1; end",
            "asm mov eax, 0",
        ] {
            let source = format!("program Probe; {body}.");
            assert!(
                Parser::new(&source, "Probe.dpr", false, None)
                    .unwrap()
                    .document(false)
                    .is_err()
            );
        }
    }

    #[test]
    fn exports_preserve_aliases_ordinals_and_qualified_targets() -> Result<()> {
        let source = "program ExportProbe; exports Plain, Game.Load name 'GameLoadExt' index 1, Game.Save index 2 name 'GameSaveExt' resident; begin end.";
        let tree = Parser::new(source, "Exports.dpr", false, None)?.document(false)?;
        let exports = &tree.children[0];
        assert_eq!(exports.kind, "exports");
        assert_eq!(exports.children.len(), 3);
        assert_eq!(exports.children[0].children.len(), 1);
        let load = &exports.children[1];
        assert_eq!(
            &source[load.first.start..load.last.end],
            "Game.Load name 'GameLoadExt' index 1"
        );
        assert_eq!(load.children[1].kind, "name");
        assert_eq!(load.children[2].kind, "index");
        assert_eq!(exports.children[2].children[3].kind, "resident");
        Ok(())
    }

    #[test]
    fn malformed_export_directives_fail() {
        for exports in [
            "Load name ;",
            "Load index ;",
            "Load name 'A' name 'B';",
            "Load index 1 index 2;",
        ] {
            let source = format!("program ExportProbe; exports {exports} begin end.");
            assert!(
                Parser::new(&source, "ExportProbe.dpr", false, None)
                    .unwrap()
                    .document(false)
                    .is_err()
            );
        }
    }
}
