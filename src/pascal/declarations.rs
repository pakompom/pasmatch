//! Declaration grammar and annotation attachment; statements live separately.
use super::{
    lexer::{Kind, Token},
    model::{Decl, Node},
    parser::Parser,
};
use crate::pascal::{
    model::{DeclData, DeclKind, Field, Property},
    types::{ArrayIndex, Bounds, Callable, FixedArray, Parameter, Range, SetDomain, TypeExpr},
};
use anyhow::{Result, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeMap, path::Path};

fn ordinal_type_name(bound: &Node) -> Option<String> {
    match (bound.kind.as_str(), bound.children.as_slice()) {
        ("name", []) => bound.value.clone(),
        ("member", [unit, name]) => Some(format!(
            "{}.{}",
            ordinal_type_name(unit)?,
            name.value.as_ref()?
        )),
        _ => None,
    }
}

impl Parser<'_> {
    /// Give target-only overloads distinct catalog names while preserving the Pascal spelling.
    /// Resolve the implementation by parameter types, independently of declaration order.
    pub(super) fn resolve_unbound_overloads(&self, nodes: &mut [Node]) -> Result<()> {
        type Families = BTreeMap<String, BTreeMap<Vec<String>, String>>;
        fn types(data: &super::model::DeclData) -> Vec<String> {
            data.params
                .iter()
                .map(|p| {
                    let typ = &p.typ;
                    typ.named()
                        .map(str::to_owned)
                        .unwrap_or_else(|| typ.to_string())
                        .to_lowercase()
                })
                .collect()
        }
        let mut families = Families::new();
        for (name, group) in &self.declared {
            let eligible = |d: &Decl| {
                d.meta.unbound
                    && d.is_overload()
                    && matches!(
                        d.data.routine_kind.as_deref(),
                        Some("procedure" | "function" | "constructor")
                    )
                    && d.meta.identity.is_none()
                    && d.meta.slot.is_none()
                    && d.meta.dmt.is_none()
                    && !d
                        .data
                        .directives
                        .iter()
                        .any(|v| matches!(v.as_str(), "virtual" | "override" | "dynamic"))
            };
            if group.len() < 2 || !group.iter().any(eligible) {
                continue;
            }
            let primary = group.iter().position(|d| !eligible(d)).unwrap_or(0);
            let entries = families.entry(name.clone()).or_default();
            for (i, d) in group.iter().enumerate() {
                let params = types(&d.data);
                let mut identity = d.name.clone();
                if i != primary && eligible(d) {
                    identity.push_str("__");
                    let parts: Vec<String> = params
                        .iter()
                        .map(|typ| {
                            typ.bytes()
                                .map(|b| {
                                    if b.is_ascii_alphanumeric() {
                                        (b as char).to_string()
                                    } else {
                                        format!("_{b:02x}")
                                    }
                                })
                                .collect()
                        })
                        .collect();
                    identity.push_str(&parts.join("__"));
                }
                ensure!(
                    entries.insert(params, identity).is_none(),
                    "{}: duplicate overload parameter types for {}",
                    d.source,
                    d.name
                );
            }
        }
        fn apply(name: &mut String, data: &mut super::model::DeclData, families: &Families) {
            if let Some(group) = families.get(&name.to_lowercase())
                && let Some(identity) = group.get(&types(data))
                && !identity.eq_ignore_ascii_case(name)
            {
                let spelling = data.method_name.as_deref().unwrap_or(name).to_owned();
                if let Some(owner) = data.owner.as_deref() {
                    data.method_name = Some(identity[owner.len() + 1..].to_owned());
                }
                data.pascal_name = Some(spelling);
                *name = identity.clone();
            }
        }
        fn visit(nodes: &mut [Node], families: &Families) {
            for node in nodes {
                if let Some(d) = &mut node.declaration {
                    if d.kind == DeclKind::Routine && !d.data.nested {
                        apply(&mut d.name, &mut d.data, families);
                    }
                    for method in &mut d.data.methods {
                        apply(&mut method.name, &mut method.data, families);
                    }
                }
                // The heading repeats the enclosing routine. Its local declarations have their own scope.
                if node.kind == "routine" {
                    if let Some(heading) = node.children.first_mut() {
                        heading.declaration = node.declaration.clone();
                    }
                } else if node.kind == "implementation" {
                    visit(&mut node.children, families);
                }
            }
        }
        if !families.is_empty() {
            visit(nodes, &families);
        }
        Ok(())
    }

    fn enum_members(&mut self) -> Result<Vec<(String, i64)>> {
        let mut members = Vec::new();
        let mut value = 0i64;
        while !self.peek(")")? {
            let member = self.ident()?;
            if self.accept("=")? {
                if self.annotated {
                    value = self.integer()?;
                } else {
                    self.expression(0)?;
                }
            }
            members.push((member, value));
            value += 1;
            if !self.accept(",")? {
                break;
            }
        }
        self.expect(")")?;
        Ok(members)
    }

    pub(super) fn type_expr(&mut self, parameter: bool) -> Result<TypeExpr> {
        let start = self.current()?;
        if self.accept("shortstring")? {
            return Ok(TypeExpr::ShortString {
                shortstring: 255,
                source_type: Some("ShortString".into()),
            });
        }
        if self.peek("string")? && self.ahead(1)?.value == "[" {
            self.take()?;
            self.take()?;
            let capacity = self.integer()?;
            self.expect("]")?;
            ensure!(
                (0..=255).contains(&capacity),
                "short string capacity must be 0..255"
            );
            return Ok(TypeExpr::ShortString {
                shortstring: capacity as u8,
                source_type: None,
            });
        }
        if self.accept("type")? || self.accept("packed")? {
            return self.type_expr(parameter);
        }
        if self.peek("record")? || self.peek("object")? {
            let d = self.aggregate(start.clone(), String::new(), false)?;
            return Ok(TypeExpr::Source(self.text[start.start..d.end].into()));
        }
        if self.accept("class")? {
            self.expect("of")?;
            return Ok(TypeExpr::ClassRef(self.qualified()?));
        }
        if self.accept("^")? {
            return Ok(TypeExpr::Pointer(Box::new(self.type_expr(false)?)));
        }
        if self.accept("file")? {
            let element = if self.accept("of")? {
                self.type_expr(false)?
            } else {
                TypeExpr::Untyped
            };
            return Ok(TypeExpr::File(Box::new(element)));
        }
        if self.accept("array")? {
            if self.accept("[")? {
                let mut dimensions = Vec::new();
                let mut known = true;
                loop {
                    if self.annotated {
                        if self.current()?.kind == Kind::Identifier {
                            let lower = self.qualified()?;
                            let index = if self.accept("..")? {
                                TypeExpr::Range(Range::Names(Bounds {
                                    lower,
                                    upper: self.qualified()?,
                                }))
                            } else {
                                TypeExpr::Named(lower)
                            };
                            dimensions.push(ArrayIndex::Type {
                                index: Box::new(index),
                            });
                        } else {
                            let lo = self.integer()?;
                            self.expect("..")?;
                            let hi = self.integer()?;
                            dimensions.push(ArrayIndex::inclusive(lo, hi)?);
                        }
                    } else {
                        let bound = self.expression(0)?;
                        if bound.kind == "binary" && bound.value.as_deref() == Some("..") {
                            match (
                                super::parser::constant(
                                    &bound.children[0],
                                    &self.constants,
                                    &Default::default(),
                                ),
                                super::parser::constant(
                                    &bound.children[1],
                                    &self.constants,
                                    &Default::default(),
                                ),
                            ) {
                                (Ok(lo), Ok(hi)) if lo.is_i64() && hi.is_i64() => {
                                    dimensions.push(ArrayIndex::inclusive(
                                        lo.as_i64().unwrap(),
                                        hi.as_i64().unwrap(),
                                    )?)
                                }
                                _ => {
                                    if let (Some(lower), Some(upper)) = (
                                        ordinal_type_name(&bound.children[0]),
                                        ordinal_type_name(&bound.children[1]),
                                    ) {
                                        dimensions.push(ArrayIndex::Type {
                                            index: Box::new(TypeExpr::Range(Range::Names(
                                                Bounds { lower, upper },
                                            ))),
                                        });
                                    } else {
                                        known = false;
                                    }
                                }
                            }
                        } else if let Some(name) = ordinal_type_name(&bound) {
                            dimensions.push(ArrayIndex::Type {
                                index: Box::new(TypeExpr::Named(name)),
                            });
                        } else {
                            known = false
                        }
                    }
                    if !self.accept(",")? {
                        break;
                    }
                }
                self.expect("]")?;
                self.expect("of")?;
                let mut typ = self.type_expr(false)?;
                if !known {
                    return Ok(TypeExpr::Source(
                        self.text[start.start..self.last().end].into(),
                    ));
                }
                for bounds in dimensions.into_iter().rev() {
                    typ = TypeExpr::Array(FixedArray {
                        array: Box::new(typ),
                        bounds,
                    });
                }
                return Ok(typ);
            }
            self.expect("of")?;
            return Ok(if parameter {
                TypeExpr::OpenArray(Box::new(self.type_expr(parameter)?))
            } else {
                TypeExpr::DynamicArray(Box::new(self.type_expr(parameter)?))
            });
        }
        if self.accept("set")? {
            self.expect("of")?;
            if !self.annotated && !self.peek("(")? {
                self.expression(0)?;
                return Ok(TypeExpr::Source(
                    self.text[start.start..self.last().end].into(),
                ));
            }
            if self.current()?.kind == Kind::Number || self.peek("-")? || self.peek("+")? {
                let lo = self.integer()?;
                self.expect("..")?;
                return Ok(TypeExpr::Set(SetDomain::Ordinals(Bounds {
                    lower: lo,
                    upper: self.integer()?,
                })));
            }
            if self.accept("(")? {
                if !self.annotated {
                    self.expression_list(")")?;
                    return Ok(TypeExpr::Source(
                        self.text[start.start..self.last().end].into(),
                    ));
                }
                let open = self.last().start;
                let members = self.enum_members()?;
                return Ok(TypeExpr::Set(SetDomain::Members {
                    members,
                    spelling: self.text[open..self.last().end].into(),
                }));
            }
            return Ok(TypeExpr::Set(SetDomain::Named(self.qualified()?)));
        }
        if self.peek("procedure")? || self.peek("function")? {
            let kind = self.take()?.value.to_lowercase();
            let params = self.parameters(!self.annotated, "(", ")")?;
            let result = if kind == "function" {
                self.expect(":")?;
                self.type_expr(false)?
            } else {
                TypeExpr::Untyped
            };
            let method = self.accept("of")?;
            if method {
                self.expect("object")?;
            }
            let mut abi = None;
            loop {
                let convention = self.value()?;
                let ahead = if self.peek(";")? {
                    self.ahead(1)?.value.to_lowercase()
                } else {
                    String::new()
                };
                if !is_convention(&convention) && !is_convention(&ahead) {
                    break;
                }
                self.accept(";")?;
                ensure!(abi.is_none(), "duplicate calling convention");
                abi = Some(self.take()?.value.to_lowercase());
            }
            return Ok(TypeExpr::Callable(Box::new(Callable {
                routine_kind: kind,
                params,
                result,
                abi,
                of_object: method,
            })));
        }
        if matches!(self.current()?.kind, Kind::Number | Kind::String)
            || self.peek("-")?
            || self.peek("+")?
        {
            let bounds = self.expression(0)?;
            if bounds.kind == "binary" && bounds.value.as_deref() == Some("..") {
                let lower = super::parser::constant(
                    &bounds.children[0],
                    &self.constants,
                    &Default::default(),
                );
                let upper = super::parser::constant(
                    &bounds.children[1],
                    &self.constants,
                    &Default::default(),
                );
                if let (Ok(lower), Ok(upper)) = (lower, upper)
                    && let (Some(lower), Some(upper)) = (lower.as_i64(), upper.as_i64())
                {
                    ensure!(upper >= lower, "empty/reversed subrange");
                    return Ok(TypeExpr::Range(Range::Ordinals(Bounds { lower, upper })));
                }
            }
            return Ok(TypeExpr::Source(
                self.text[start.start..self.last().end].into(),
            ));
        }
        if parameter && self.accept("const")? {
            return Ok("const".into());
        }
        let name = self.qualified()?;
        if self.accept("(")? {
            self.expression_list(")")?;
            self.expect("..")?;
            self.expression(0)?;
            return Ok(TypeExpr::Source(
                self.text[start.start..self.last().end].into(),
            ));
        }
        if self.accept("..")? {
            if self.annotated {
                return Ok(TypeExpr::Range(Range::Names(Bounds {
                    lower: name,
                    upper: self.qualified()?,
                })));
            }
            self.expression(0)?;
            return Ok(TypeExpr::Source(
                self.text[start.start..self.last().end].into(),
            ));
        }
        if self.accept("[")? {
            self.expression_list("]")?;
            return Ok(TypeExpr::Source(
                self.text[start.start..self.last().end].into(),
            ));
        }
        Ok(TypeExpr::Named(name))
    }
    pub(super) fn parameters(
        &mut self,
        source: bool,
        opening: &str,
        closing: &str,
    ) -> Result<Vec<Parameter>> {
        let mut params: Vec<Parameter> = Vec::new();
        if !self.accept(opening)? {
            return Ok(params);
        }
        while !self.peek(closing)? {
            let mode = if matches!(self.value()?.as_str(), "var" | "out" | "const")
                || self.targeting_fpc()
                    && self.peek("constref")?
                    && self.ahead(1)?.kind == Kind::Identifier
            {
                self.take()?.value.to_lowercase()
            } else {
                "value".into()
            };
            let mut names = vec![self.ident()?];
            while self.accept(",")? {
                names.push(self.ident()?);
            }
            let typ = if matches!(mode.as_str(), "var" | "out" | "const" | "constref")
                && !self.peek(":")?
            {
                TypeExpr::Untyped
            } else if source && !self.peek(":")? {
                "Pointer".into()
            } else {
                self.expect(":")?;
                self.type_expr(true)?
            };
            let default = if self.accept("=")? {
                ensure!(
                    !matches!(mode.as_str(), "var" | "out")
                        && !typ.is_untyped()
                        && names.len() == 1,
                    "a default requires one typed value or const parameter"
                );
                let start = self.current()?.start;
                self.expression(0)?;
                Some(self.text[start..self.last().end].to_owned())
            } else {
                ensure!(
                    params.last().is_none_or(|p| p.default.is_none()),
                    "a required parameter cannot follow a default parameter"
                );
                None
            };
            for name in names {
                params.push(Parameter {
                    name,
                    typ: typ.clone(),
                    mode: mode.clone(),
                    default: default.clone(),
                });
            }
            if !self.accept(";")? {
                break;
            }
        }
        self.expect(closing)?;
        Ok(params)
    }
    pub(super) fn routine(
        &mut self,
        mut owner: Option<String>,
        implementation: bool,
        interface_method: bool,
    ) -> Result<Decl> {
        let start = self.current()?;
        let class_method = self.accept("class")?;
        ensure!(
            !class_method
                || (owner.is_some() || implementation)
                    && (self.peek("function")? || self.peek("procedure")?),
            "class methods require a function or procedure inside a class"
        );
        let kind = self.take()?.value.to_lowercase();
        let mut name = self.ident()?;
        if implementation && self.accept(".")? {
            owner = Some(name);
            name = self.ident()?;
        } else if !self.annotated {
            while self.accept(".")? {
                name.push('.');
                name.push_str(&self.ident()?);
            }
        }
        let alias = if !self.annotated && self.accept("=")? {
            Some(self.qualified()?)
        } else {
            None
        };
        ensure!(
            !matches!(kind.as_str(), "constructor" | "destructor") || owner.is_some(),
            "constructors and destructors are supported only in classes"
        );
        let mut params = self.parameters(implementation || !self.annotated, "(", ")")?;
        ensure!(
            kind != "destructor" || params.is_empty(),
            "destructors cannot have parameters"
        );
        let mut result = TypeExpr::Untyped;
        if kind == "function" {
            if self.annotated && !implementation {
                self.expect(":")?;
                result = self.type_expr(false)?;
            } else if self.accept(":")? {
                result = self.type_expr(false)?;
            }
        }
        self.hints()?;
        self.accept(";")?;
        let (mut abi, mut directives, mut external, mut message) =
            (None, Vec::<String>::new(), None, None);
        loop {
            let directive = self.value()?;
            if !(is_routine_directive(&directive)
                || owner.is_some() && is_method_directive(&directive))
            {
                break;
            }
            let ds = self.take()?.start;
            if is_convention(&directive) {
                ensure!(abi.is_none(), "duplicate calling convention");
                abi = Some(directive.clone());
            } else {
                ensure!(
                    !(directives.contains(&directive)
                        || matches!(directive.as_str(), "virtual" | "override")
                            && directives
                                .iter()
                                .any(|d| matches!(d.as_str(), "virtual" | "override"))),
                    "duplicate/incompatible method directive"
                );
                directives.push(directive.clone());
            }
            if matches!(
                directive.as_str(),
                "platform" | "deprecated" | "library" | "experimental"
            ) && self.current()?.kind == Kind::String
            {
                self.take()?;
            }
            if directive == "message" {
                let operand = self.current()?.start;
                self.expression(0)?;
                message = Some(self.text[operand..self.last().end].to_owned());
            } else if directive == "external" && !self.peek(";")? {
                self.expression(0)?;
                while self.current()?.kind == Kind::Identifier
                    && matches!(self.value()?.as_str(), "name" | "index")
                {
                    self.take()?;
                    self.expression(0)?;
                }
            }
            if directive == "external" {
                external = Some(self.text[ds..self.last().end].to_owned());
            }
            self.expect(";")?;
        }
        self.hints()?;
        if self.last().value != ";" {
            self.expect(";")?;
        }
        let annotated = self.annotated;
        if implementation {
            self.annotated = self.native_annotations;
        }
        let mut meta = self.meta(
            &start,
            &[
                "addr",
                "unbound",
                "codeend",
                "ida",
                "note",
                "nameonly",
                "slot",
                "dmt",
                "calls",
                "stackpop",
                "countedstack",
                "identity",
            ],
            true,
        )?;
        self.annotated = annotated;
        if !implementation
            && !meta.contains_key("unbound")
            && let Some(library) = self.library
        {
            let unit = Path::new(self.source)
                .file_stem()
                .unwrap()
                .to_string_lossy();
            if let Some(address) = library.address(&unit, &name, owner.as_deref()) {
                ensure!(
                    !meta.contains_key("addr") || meta["addr"] == address,
                    "native address conflicts with the matched library inventory"
                );
                meta.insert("addr".into(), json!(address));
            }
        }
        let abstract_method = directives.iter().any(|s| s == "abstract");
        let dynamic_method = directives.iter().any(|s| s == "dynamic");
        let virtual_method = directives
            .iter()
            .any(|s| matches!(s.as_str(), "virtual" | "override"));
        let inline_helper = owner.is_none()
            && external.is_none()
            && matches!(kind.as_str(), "function" | "procedure")
            && directives.iter().any(|s| s == "inline");
        if inline_helper && !meta.contains_key("addr") {
            ensure!(
                meta.keys().all(|k| k == "note"),
                "inline helpers without @addr have no native routine metadata"
            );
        }
        if self.annotated && !implementation && abstract_method {
            ensure!(
                matches!(kind.as_str(), "function" | "procedure")
                    && (virtual_method && meta.contains_key("slot")
                        || dynamic_method && meta.contains_key("dmt")),
                "abstract methods require a virtual/override function or procedure with @slot, or a dynamic function or procedure with @dmt"
            );
            ensure!(
                meta.keys()
                    .all(|k| ["slot", "dmt", "ida", "note", "calls"].contains(&k.as_str())),
                "abstract methods have no native routine address"
            );
        }
        if let Some(end) = meta.get("codeend").and_then(Value::as_i64) {
            ensure!(
                meta.get("addr")
                    .and_then(Value::as_i64)
                    .is_some_and(|a| a < end)
                    && !meta.contains_key("nameonly")
                    && end <= u32::MAX as i64,
                "@codeend requires a typed routine and an exclusive end after @addr"
            );
        }
        if let Some(pop) = meta.get("stackpop").and_then(Value::as_i64) {
            ensure!(
                meta.contains_key("calls")
                    && !meta.contains_key("countedstack")
                    && !meta.contains_key("nameonly"),
                "@stackpop requires @calls, without @nameonly or @countedstack"
            );
            ensure!(
                (0..=65535).contains(&pop) && pop % 4 == 0,
                "@stackpop must be a nonnegative four-byte-aligned RET byte count"
            );
        }
        if let Some(slot) = meta.get("slot").and_then(Value::as_i64) {
            ensure!(
                owner.is_some() && virtual_method,
                "@slot requires a virtual or override method"
            );
            if slot < 0 {
                let role = crate::inspect::vmt::runtime_method(slot);
                let fixed_kind = match role {
                    Some("Destroy") => Some(("destructor", false)),
                    Some("NewInstance") => Some(("function", true)),
                    Some("SafeCallException") => Some(("function", false)),
                    Some(_) => Some(("procedure", false)),
                    None => None,
                };
                ensure!(
                    role.is_some_and(|role| name.eq_ignore_ascii_case(role))
                        && fixed_kind == Some((kind.as_str(), class_method))
                        && directives.iter().any(|d| d == "override")
                        && meta.contains_key("addr")
                        && !meta.contains_key("nameonly"),
                    "negative @slot requires an addressed override of the corresponding fixed TObject method"
                );
            } else {
                ensure!(
                    slot % 4 == 0,
                    "@slot must be a four-byte-aligned VMT offset"
                );
            }
        }
        if let Some(selector) = meta.get("dmt").and_then(Value::as_i64) {
            let dynamic_abstract = dynamic_method && abstract_method && !virtual_method;
            let concrete_override =
                !dynamic_method && !abstract_method && directives.iter().any(|d| d == "override");
            ensure!(
                owner.is_some()
                    && !interface_method
                    && !implementation
                    && !meta.contains_key("slot")
                    && (dynamic_abstract
                        || (concrete_override || message.is_some()) && meta.contains_key("addr")),
                "@dmt requires an addressed class override or message handler, or an abstract dynamic method, without @slot"
            );
            if message.is_some() {
                ensure!(
                    u16::try_from(selector).is_ok(),
                    "message @dmt must be an unsigned 16-bit selector"
                );
            } else {
                ensure!(
                    (i64::from(i16::MIN)..0).contains(&selector),
                    "dynamic @dmt must be a negative signed 16-bit selector"
                );
            }
        }
        ensure!(
            !interface_method
                || !class_method
                    && matches!(kind.as_str(), "function" | "procedure")
                    && !virtual_method
                    && !abstract_method
                    && !meta.contains_key("addr"),
            "interface methods have implicit dispatch slots and no implementation address"
        );
        ensure!(
            !self.annotated
                || implementation
                || interface_method
                || meta.contains_key("addr")
                || meta.contains_key("unbound")
                || inline_helper
                || abstract_method,
            "routine {name} needs @addr"
        );
        let pascal_name = if let Some(identity) = meta.get("identity").and_then(Value::as_str) {
            let mut chars = identity.chars();
            ensure!(
                chars
                    .next()
                    .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                    && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
                    && !identity.eq_ignore_ascii_case(&name),
                "@identity needs a distinct Pascal identifier"
            );
            ensure!(
                !interface_method
                    && matches!(kind.as_str(), "function" | "procedure" | "constructor")
                    && (implementation
                        || (meta.contains_key("addr") || meta.contains_key("unbound"))
                            && directives.iter().any(|d| d == "overload")
                            && (meta
                                .get("slot")
                                .and_then(Value::as_i64)
                                .is_some_and(|slot| slot >= 0)
                                || !virtual_method
                                    && (!class_method || !dynamic_method && !abstract_method))),
                "@identity requires an addressed or unbound overload, with @slot for virtual methods"
            );
            Some(std::mem::replace(&mut name, identity.to_owned()))
        } else {
            None
        };
        let qualified = owner
            .as_ref()
            .map_or_else(|| name.clone(), |o| format!("{o}_{name}"));
        if implementation
            && params.is_empty()
            && result.is_untyped()
            && alias.is_none()
            && let Some(candidates) = self
                .declared
                .get(&qualified.to_lowercase())
                .filter(|v| v.len() == 1)
        {
            params = candidates[0].data.params.clone();
            result = candidates[0].data.result.clone();
        }
        let data = DeclData {
            method_name: owner.as_ref().map(|_| name),
            routine_kind: Some(kind),
            owner,
            class_method,
            interface_method,
            result,
            abi,
            params,
            directives,
            external,
            message,
            pascal_name,
            ..Default::default()
        };
        let d = self.decl(&start, qualified.clone(), DeclKind::Routine, meta, data)?;
        if !implementation
            || d.data.directives.iter().any(|x| x == "forward")
                && (d.meta.addr.is_some() || d.meta.unbound)
        {
            self.declared
                .entry(qualified.to_lowercase())
                .or_default()
                .push(d.clone());
        }
        Ok(d)
    }
    pub(super) fn record_fields(&mut self, owner: &str) -> Result<Vec<Field>> {
        let start = self.current()?;
        let mut names = Vec::new();
        loop {
            let token = self.current()?;
            let name = self.ident()?;
            let offset = if !names.is_empty() || self.peek(",")? {
                self.meta(&token, &["offset"], false)?
                    .get("offset")
                    .and_then(Value::as_i64)
            } else {
                None
            };
            names.push((name, offset));
            if !self.accept(",")? {
                break;
            }
        }
        self.expect(":")?;
        let typ = self.type_expr(false)?;
        self.hints()?;
        ensure!(
            self.accept(";")? || self.peek("end")? || self.peek(")")?,
            "expected ';' after field"
        );
        let shared_offset = self
            .meta(&start, &["offset"], false)?
            .get("offset")
            .and_then(Value::as_i64);
        names
            .into_iter()
            .map(|(name, offset)| {
                ensure!(
                    offset.is_none() || shared_offset.is_none(),
                    "duplicate annotation @offset"
                );
                let offset = offset.or(shared_offset);
                ensure!(
                    !self.annotated || offset.is_some(),
                    "{owner}.{name} needs @offset"
                );
                Ok(Field {
                    name,
                    typ: typ.clone(),
                    offset,
                    ..Default::default()
                })
            })
            .collect()
    }
    fn variant_fields(&mut self) -> Result<Vec<Field>> {
        let start = self.expect("case")?;
        let tag = if self.ahead(1)?.value == ":" {
            let name = self.ident()?;
            self.expect(":")?;
            Some(name)
        } else {
            None
        };
        let selector_type = self.type_expr(false)?;
        self.expect("of")?;
        let mut fields = Vec::new();
        if let Some(name) = tag {
            let field = self.meta(&start, &["offset"], false)?;
            ensure!(
                !self.annotated || field.contains_key("offset"),
                "variant.{name} needs @offset"
            );
            fields.push(Field {
                name,
                typ: selector_type,
                offset: field.get("offset").and_then(Value::as_i64),
                ..Default::default()
            });
        }
        let first_arm_field = fields.len();
        while !self.peek("end")? && !self.peek(")")? {
            self.expression(0)?;
            while self.accept(",")? {
                self.expression(0)?;
            }
            self.expect(":")?;
            self.expect("(")?;
            let arm_start = fields.len();
            while !self.peek(")")? {
                fields.extend(if self.peek("case")? {
                    self.variant_fields()?
                } else {
                    self.record_fields("variant")?
                });
            }
            if arm_start > first_arm_field
                && let Some(first) = fields.get_mut(arm_start)
            {
                // The next alternative follows the selector or fixed fields in
                // memory, skipping all the fields of the earlier alternatives.
                first.variant_skip = Some(arm_start - first_arm_field);
            }
            self.expect(")")?;
            if !self.accept(";")? {
                break;
            }
        }
        for field in &mut fields[first_arm_field..] {
            field.variant = true;
        }
        Ok(fields)
    }
    fn aggregate(&mut self, start: Token, name: String, terminator: bool) -> Result<Decl> {
        let head_start = self.current()?.start;
        let kind = self.take()?.value.to_lowercase();
        let mut parent = None;
        let mut interfaces = Vec::new();
        if self.accept("helper")? {
            if self.accept("(")? {
                self.qualified()?;
                self.expect(")")?;
            }
            self.expect("for")?;
            parent = Some(self.qualified()?);
        }
        if matches!(kind.as_str(), "class" | "interface" | "object") && self.accept("(")? {
            parent = Some(self.qualified()?);
            while self.accept(",")? {
                let name = self.qualified()?;
                if kind == "class" {
                    interfaces.push(name);
                }
            }
            self.expect(")")?;
        }
        let (mut guid, mut guid_value) = (None, None);
        if self.peek("[")? {
            let gs = self.take()?.start;
            let values = self.expression_list("]")?;
            guid = Some(self.text[gs..self.last().end].to_owned());
            if kind == "interface" {
                ensure!(values.len() == 1, "expected one GUID");
                let value =
                    super::parser::constant(&values[0], &self.constants, &Default::default())?;
                guid_value =
                    Some(
                        uuid::Uuid::parse_str(value.as_str().ok_or_else(|| {
                            anyhow::anyhow!("interface GUID must be a UUID string")
                        })?)?
                        .to_string(),
                    );
            }
        }
        let head_end = self.last().end;
        let annotations: &[&str] = if kind == "class" {
            &["size", "partial", "methodorder"]
        } else {
            &["size", "partial"]
        };
        let mut meta = self.meta(&start, annotations, false)?;
        let (mut fields, mut methods, mut properties) = (Vec::new(), Vec::new(), Vec::new());
        let mut visibility = String::new();
        let opaque = self.peek(";")?;
        let mut closing = None;
        if !opaque {
            while !self.peek("end")? {
                if matches!(
                    self.value()?.as_str(),
                    "public" | "private" | "protected" | "published"
                ) && ![":", ","].contains(&self.ahead(1)?.value.as_str())
                {
                    visibility = self.take()?.value.to_lowercase();
                    continue;
                }
                if self.peek("class")? && self.ahead(1)?.value.eq_ignore_ascii_case("var") {
                    self.take()?;
                    self.take()?;
                    continue;
                }
                if self.accept("strict")? {
                    continue;
                }
                if self.accept("type")? {
                    while self.current()?.kind == Kind::Identifier && self.ahead(1)?.value == "=" {
                        self.type_decl()?;
                    }
                    continue;
                }
                if self.peek("case")? {
                    fields.extend(self.variant_fields()?);
                    continue;
                }
                let member_start = self.current()?.start;
                if self.accept("property")? {
                    let property_name = self.ident()?;
                    let indices = self.parameters(false, "[", "]")?;
                    let typ = if self.accept(":")? {
                        self.type_expr(false)?
                    } else {
                        TypeExpr::Untyped
                    };
                    let mut property = Property {
                        name: property_name,
                        params: indices,
                        typ,
                        source_position: member_start,
                        visibility: visibility.clone(),
                        ..Default::default()
                    };
                    while matches!(
                        self.value()?.as_str(),
                        "read"
                            | "write"
                            | "stored"
                            | "default"
                            | "nodefault"
                            | "index"
                            | "implements"
                            | "dispid"
                    ) {
                        let access = self.take()?.value.to_lowercase();
                        if access == "nodefault" {
                            property.nodefault = true;
                            continue;
                        }
                        let value = self.expression(0)?;
                        if matches!(
                            access.as_str(),
                            "index" | "read" | "write" | "stored" | "default"
                        ) {
                            property.accessors.insert(
                                access,
                                self.text[value.first.start..value.last.end].into(),
                            );
                        }
                    }
                    self.expect(";")?;
                    if self.accept("default")? {
                        self.expect(";")?;
                        property.default_indexed = true;
                    }
                    properties.push(property);
                    continue;
                }
                if matches!(
                    self.value()?.as_str(),
                    "class" | "procedure" | "function" | "constructor" | "destructor"
                ) {
                    ensure!(
                        matches!(kind.as_str(), "class" | "object" | "interface")
                            || kind == "record" && self.targeting_fpc(),
                        "instance methods are supported only in classes"
                    );
                    let mut method =
                        self.routine(Some(name.clone()), false, kind == "interface")?;
                    method.data.visibility = Some(visibility.clone());
                    methods.push(method);
                    continue;
                }
                ensure!(
                    kind != "interface",
                    "interfaces cannot contain instance fields"
                );
                let mut members = self.record_fields(&name)?;
                if kind == "class" {
                    for field in &mut members {
                        field.source_position = Some(member_start);
                        field.visibility = Some(visibility.clone());
                    }
                }
                fields.extend(members);
            }
            closing = Some(self.current()?.start);
            self.expect("end")?;
        }
        if terminator {
            self.hints()?;
            self.expect(";")?;
        }
        for (key, value) in self.meta(&start, annotations, false)? {
            ensure!(!meta.contains_key(&key), "duplicate aggregate annotation");
            meta.insert(key, value);
        }
        let data = DeclData {
            fields,
            methods,
            properties,
            parent,
            opaque,
            interfaces,
            guid: guid.filter(|_| kind == "interface"),
            guid_value,
            ..Default::default()
        };
        let mut d = self.decl(
            &start,
            name,
            match kind.as_str() {
                "class" => DeclKind::Class,
                "record" => DeclKind::Record,
                "interface" => DeclKind::Interface,
                "object" => DeclKind::Object,
                _ => anyhow::bail!("unsupported aggregate {kind}"),
            },
            meta,
            data,
        )?;
        d.closing = closing;
        d.type_span = Some((head_start, head_end));
        Ok(d)
    }
    pub(super) fn type_decl(&mut self) -> Result<Decl> {
        let rhs = self.ahead(2)?.start;
        let start = self.current()?;
        let name = self.ident()?;
        self.expect("=")?;
        let packed = self.accept("packed")?;
        ensure!(
            !packed || !self.annotated || self.peek("record")? || self.peek("object")?,
            "packed is supported only for records and value objects"
        );
        let mut d = if self.peek("interface")?
            || self.peek("record")?
            || self.peek("object")?
            || self.peek("class")? && !self.ahead(1)?.value.eq_ignore_ascii_case("of")
        {
            let mut d = self.aggregate(start, name, true)?;
            if d.kind == DeclKind::Object {
                ensure!(
                    d.data.parent.is_none() && d.data.properties.is_empty() && !d.data.opaque,
                    "value objects cannot inherit, expose properties or be opaque"
                );
                for method in &d.data.methods {
                    ensure!(
                        matches!(
                            method.data.routine_kind.as_deref(),
                            Some("procedure" | "function")
                        ) && !method.data.class_method
                            && method.data.directives.is_empty()
                            && method.meta.slot.is_none()
                            && method.meta.dmt.is_none(),
                        "value objects support direct instance procedures and functions"
                    );
                }
                // Nonvirtual objects use record storage and pass an address as Self.
                // Their source spelling also affects DCC32's stack layout.
                d.kind = DeclKind::Record;
                d.data.value_object = true;
            }
            if d.kind == DeclKind::Record {
                d.data.packed = packed;
            }
            d
        } else if self.accept("(")? {
            let members = self.enum_members()?;
            self.expect(";")?;
            let meta = self.meta(&start, &["size"], false)?;
            self.decl(
                &start,
                name,
                DeclKind::Enum,
                meta,
                DeclData {
                    members,
                    ..Default::default()
                },
            )?
        } else {
            let typ = self.type_expr(false)?;
            self.hints()?;
            self.expect(";")?;
            let meta = self.meta(&start, &["size"], false)?;
            self.decl(
                &start,
                name,
                DeclKind::Alias,
                meta,
                DeclData {
                    typ,
                    ..Default::default()
                },
            )?
        };
        d.type_span = Some((rhs, d.type_span.map_or(self.last().start, |(_, end)| end)));
        Ok(d)
    }
}
fn is_convention(s: &str) -> bool {
    matches!(s, "register" | "cdecl" | "stdcall" | "safecall" | "pascal")
}
fn is_routine_directive(s: &str) -> bool {
    is_convention(s)
        || matches!(
            s,
            "overload"
                | "inline"
                | "forward"
                | "external"
                | "assembler"
                | "export"
                | "far"
                | "near"
                | "local"
                | "platform"
                | "deprecated"
                | "library"
                | "experimental"
        )
}
fn is_method_directive(s: &str) -> bool {
    matches!(
        s,
        "virtual" | "override" | "reintroduce" | "abstract" | "dynamic" | "message"
    )
}
