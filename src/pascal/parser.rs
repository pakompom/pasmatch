//! Delphi declarations and constant expressions over lossless source tokens.
use super::{
    annotations,
    lexer::{self, Kind, Token},
    model::{Decl, Node},
};
use crate::pascal::model::{DeclData, DeclKind};
use crate::project::library::Library;
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};

pub struct Parser<'a> {
    pub(super) text: &'a str,
    pub(super) source: &'a str,
    pub(super) annotated: bool,
    pub(super) native_annotations: bool,
    pub(super) program_scope: bool,
    pub(super) library: Option<&'a Library>,
    pub(super) tokens: Vec<Token>,
    pub(super) i: usize,
    raw: Vec<Token>,
    raw_i: usize,
    pub(super) comments: Vec<Token>,
    pub(super) used_comments: BTreeSet<usize>,
    pub(super) constants: BTreeMap<String, Value>,
    pub(super) declared: BTreeMap<String, Vec<Decl>>,
    active: bool,
    stack: Vec<(bool, bool)>,
    defines: BTreeSet<String>,
    preprocess: bool,
    includes: BTreeSet<String>,
    active_directives: Vec<Token>,
}

impl<'a> Parser<'a> {
    pub(super) fn targeting_fpc(&self) -> bool {
        self.defines.contains("FPC")
    }
    /// Read implementation headings in the i386 Linux FPC branch of a source file.
    pub fn fpc_document(
        text: &'a str,
        source: &'a str,
        defines: &[String],
    ) -> Result<(String, Node, BTreeMap<usize, Option<u32>>)> {
        let mut parser = Self::new(text, source, false, None)?;
        parser.defines = [
            "FPC",
            "LINUX",
            "UNIX",
            "CPUI386",
            "CPU386",
            "CPU32",
            "ENDIAN_LITTLE",
            "FPC_LITTLE_ENDIAN",
        ]
        .into_iter()
        .map(str::to_owned)
        .chain(defines.iter().map(|s| s.to_ascii_uppercase()))
        .collect();
        let name = parser.ahead(1)?.value;
        let tree = parser.document(false)?;
        ensure!(
            matches!(tree.kind.as_str(), "unit" | "program" | "library"),
            "Expected a Pascal unit or program"
        );
        let mut nested = BTreeMap::<(usize, String), Vec<usize>>::new();
        tree.visit(&mut |node| {
            if node.kind != "routine" || !node.declaration.as_ref().is_some_and(|d| !d.data.nested)
            {
                return;
            }
            for child in node.children.iter().filter(|n| n.kind == "routine") {
                child.visit(&mut |inner| {
                    if inner.kind == "routine"
                        && let Some(d) = &inner.declaration
                    {
                        nested
                            .entry((
                                node.first.start,
                                d.pascal_routine_name().to_ascii_uppercase(),
                            ))
                            .or_default()
                            .push(inner.first.start);
                    }
                });
            }
        });
        let mut markers = BTreeMap::new();
        let mut outer = None;
        for comment in &parser.comments {
            let mut words = comment.value.split_whitespace();
            let marker = words.next();
            if matches!(marker, Some("@end" | "@endscaffold")) {
                outer = None;
                continue;
            }
            let address = match marker {
                Some("@routine" | "@nested") => Some(u32::try_from(annotations::integer(
                    words.next().context("Missing routine address")?,
                )?)?),
                Some("@unrecovered") => {
                    words.next();
                    None
                }
                Some("@scaffold" | "@nested-scaffold") => None,
                _ => continue,
            };
            let i = parser.tokens.partition_point(|t| t.start < comment.end);
            let Some(next) = parser.tokens.get(i) else {
                continue;
            };
            if matches!(marker, Some("@nested" | "@nested-scaffold"))
                || marker == Some("@unrecovered") && outer.is_some()
            {
                // A unit may list helpers immediately after its outer @routine marker,
                // before even the outer procedure heading. Resolve in lexical scope.
                if let (Some(start), Some(label)) = (outer, words.next())
                    && let Some(candidates) = nested.get(&(start, label.to_ascii_uppercase()))
                    && let Some(at) = candidates
                        .iter()
                        .find(|&&at| at == next.start)
                        .or_else(|| (candidates.len() == 1).then(|| &candidates[0]))
                {
                    markers.insert(*at, address);
                }
            } else {
                outer = Some(next.start);
                markers.insert(next.start, address);
            }
        }
        Ok((name, tree, markers))
    }

    /// Transfer the original tokens to source-fact extraction after parsing.
    pub fn into_tokens(self) -> (Vec<Token>, Vec<Token>) {
        (self.raw, self.tokens)
    }

    pub(crate) fn has_include(&self, name: &str) -> bool {
        self.includes.contains(&name.to_lowercase())
    }

    pub(crate) fn extended_syntax_before(&self, offset: usize) -> Option<bool> {
        self.active_directives
            .iter()
            .rev()
            .filter(|token| token.start < offset)
            .find_map(
                |token| match token.value.trim().to_ascii_uppercase().as_str() {
                    "$X+" | "$EXTENDEDSYNTAX ON" => Some(true),
                    "$X-" | "$EXTENDEDSYNTAX OFF" => Some(false),
                    _ => None,
                },
            )
    }

    pub fn new(
        text: &'a str,
        source: &'a str,
        annotated: bool,
        library: Option<&'a Library>,
    ) -> Result<Self> {
        let mut parser = Self {
            text,
            source,
            annotated,
            native_annotations: annotated,
            program_scope: false,
            library,
            tokens: Vec::new(),
            i: 0,
            raw: lexer::scan(text, source)?,
            raw_i: 0,
            comments: Vec::new(),
            used_comments: BTreeSet::new(),
            constants: BTreeMap::new(),
            declared: BTreeMap::new(),
            active: true,
            stack: Vec::new(),
            defines: [
                "MSWINDOWS",
                "WIN32",
                "CPU386",
                "VER180",
                "VER185",
                "CONDITIONALEXPRESSIONS",
            ]
            .map(String::from)
            .into(),
            preprocess: true,
            includes: BTreeSet::new(),
            active_directives: Vec::new(),
        };
        // Native-only declarations describe unfinished or unlinked symbols.
        // DCC sees ordinary Pascal without the metadata branch.
        if annotated {
            parser.defines.insert("DECOMP_METADATA".into());
        }
        Ok(parser)
    }
    fn fill(&mut self, index: usize) -> Result<()> {
        while self.tokens.len() <= index {
            let token = self
                .raw
                .get(self.raw_i)
                .ok_or_else(|| anyhow::anyhow!("{}: unexpected end of file", self.source))?
                .clone();
            self.raw_i += 1;
            if token.kind == Kind::Directive {
                if self.active {
                    self.active_directives.push(token.clone());
                }
                if self.active
                    && let Some((command, path)) =
                        token.value.trim().split_once(char::is_whitespace)
                    && matches!(command.to_ascii_uppercase().as_str(), "$I" | "$INCLUDE")
                {
                    self.includes
                        .insert(path.trim().trim_matches(['\"', '\'']).to_lowercase());
                }
                if self.preprocess {
                    self.directive(&token)?;
                }
                continue;
            }
            if token.kind == Kind::Eof && !self.stack.is_empty() {
                bail!(
                    "{}: unclosed conditional compilation directive",
                    self.source
                )
            }
            if !self.active && token.kind != Kind::Eof {
                continue;
            }
            if token.kind == Kind::Comment {
                self.comments.push(token)
            } else {
                self.tokens.push(token)
            }
        }
        Ok(())
    }
    pub(super) fn current(&mut self) -> Result<Token> {
        self.fill(self.i)?;
        Ok(self.tokens[self.i].clone())
    }
    pub(super) fn ahead(&mut self, n: usize) -> Result<Token> {
        self.fill(self.i + n)?;
        Ok(self.tokens[self.i + n].clone())
    }
    pub(super) fn last(&self) -> Token {
        self.tokens[self.i - 1].clone()
    }
    pub(super) fn value(&mut self) -> Result<String> {
        Ok(self.current()?.value.to_lowercase())
    }
    pub(super) fn peek(&mut self, value: &str) -> Result<bool> {
        let t = self.current()?;
        Ok(
            matches!(t.kind, Kind::Identifier | Kind::Keyword | Kind::Symbol)
                && t.value.eq_ignore_ascii_case(value),
        )
    }
    pub(super) fn accept(&mut self, value: &str) -> Result<bool> {
        if self.peek(value)? {
            self.i += 1;
            Ok(true)
        } else {
            Ok(false)
        }
    }
    pub(super) fn take(&mut self) -> Result<Token> {
        let t = self.current()?;
        ensure!(
            t.kind != Kind::Eof,
            "{}:{}:{}: unexpected end of file",
            self.source,
            t.line,
            t.column
        );
        self.i += 1;
        Ok(t)
    }
    pub(super) fn expect(&mut self, value: &str) -> Result<Token> {
        let t = self.current()?;
        ensure!(
            self.peek(value)?,
            "{}:{}:{}: expected {value:?}, got {:?}",
            self.source,
            t.line,
            t.column,
            t.value
        );
        self.take()
    }
    pub(super) fn ident(&mut self) -> Result<String> {
        let t = self.current()?;
        ensure!(
            t.kind == Kind::Identifier
                || matches!(
                    t.value.to_lowercase().as_str(),
                    "public" | "private" | "protected" | "published"
                ),
            "{}:{}:{}: expected identifier, got {:?}",
            self.source,
            t.line,
            t.column,
            t.value
        );
        Ok(self.take()?.value)
    }
    pub(super) fn qualified(&mut self) -> Result<String> {
        let mut name = self.ident()?;
        while self.accept(".")? {
            name.push('.');
            name.push_str(&self.ident()?)
        }
        Ok(name)
    }
    pub(super) fn integer(&mut self) -> Result<i64> {
        let sign = if self.accept("-")? {
            -1
        } else {
            self.accept("+")?;
            1
        };
        let t = self.take()?;
        ensure!(t.kind == Kind::Number, "expected integer literal");
        Ok(sign * annotations::integer(&t.value)?)
    }
    pub(super) fn node(
        &self,
        kind: &str,
        first: Token,
        children: Vec<Node>,
        declaration: Option<Decl>,
        value: Option<String>,
    ) -> Node {
        Node {
            kind: kind.into(),
            first,
            last: self.last(),
            children,
            declaration,
            value,
        }
    }
    pub(super) fn decl(
        &self,
        start: &Token,
        name: String,
        kind: DeclKind,
        meta: Map<String, Value>,
        data: DeclData,
    ) -> Result<Decl> {
        Ok(Decl {
            name,
            kind,
            source: format!("{}:{}", self.source, start.line),
            meta: serde_json::from_value(Value::Object(meta)).with_context(|| {
                format!("{}:{}: invalid native annotation", self.source, start.line)
            })?,
            data: Box::new(data),
            start: start.start,
            end: self.last().end,
            closing: None,
            type_span: None,
        })
    }
    pub(super) fn meta(
        &mut self,
        start: &Token,
        allowed: &[&str],
        routine: bool,
    ) -> Result<Map<String, Value>> {
        if !self.annotated && !self.native_annotations {
            return Ok(Map::new());
        }
        let end = self.last();
        let following = self.current()?.start;
        let mut result = Map::new();
        for comment in &self.comments {
            if comment.start < start.start
                || comment.start >= following
                || self.used_comments.contains(&comment.start)
            {
                continue;
            }
            if comment.start >= end.end && comment.line != end.line {
                continue;
            }
            let meta = annotations::parse(comment, self.source, routine)?;
            annotations::validate(&meta, allowed)?;
            for (key, value) in meta {
                ensure!(!result.contains_key(&key), "duplicate annotation @{key}");
                result.insert(key, value);
            }
            self.used_comments.insert(comment.start);
        }
        Ok(result)
    }
    pub(super) fn hints(&mut self) -> Result<()> {
        while matches!(
            self.value()?.as_str(),
            "deprecated" | "platform" | "library" | "experimental"
        ) {
            self.take()?;
            if self.current()?.kind == Kind::String {
                self.take()?;
            }
        }
        Ok(())
    }
    fn directive(&mut self, token: &Token) -> Result<()> {
        let parts = token.value[1..].split_once(char::is_whitespace);
        let (command, value) = parts.unwrap_or((&token.value[1..], ""));
        let command = command.to_uppercase();
        let value = value.trim();
        match command.as_str() {
            "IFDEF" | "IFNDEF" | "IF" | "IFOPT" => {
                let condition = if !self.active {
                    false
                } else {
                    match command.as_str() {
                        "IF" => self.condition(value)?,
                        "IFOPT" => matches!(
                            value.to_uppercase().as_str(),
                            "H+" | "J+" | "A+" | "O-" | "R-" | "Q-" | "B-"
                        ),
                        _ => self.defines.contains(&value.to_uppercase()) == (command == "IFDEF"),
                    }
                };
                self.stack.push((self.active, condition));
                self.active = self.active && condition;
            }
            "ELSE" | "ELSEIF" | "ENDIF" | "IFEND" => {
                let &(parent, taken) = self.stack.last().ok_or_else(|| {
                    anyhow::anyhow!("{}:{}: unmatched ${command}", self.source, token.line)
                })?;
                if matches!(command.as_str(), "ENDIF" | "IFEND") {
                    self.active = parent;
                    self.stack.pop();
                } else {
                    let condition =
                        parent && !taken && (command == "ELSE" || self.condition(value)?);
                    self.active = parent && condition;
                    *self.stack.last_mut().unwrap() = (parent, taken || condition);
                }
            }
            "DEFINE" if self.active => {
                self.defines.insert(value.to_uppercase());
            }
            "UNDEF" if self.active => {
                self.defines.remove(&value.to_uppercase());
            }
            _ => (),
        }
        Ok(())
    }
    fn condition(&self, text: &str) -> Result<bool> {
        let mut parser = Parser::new(text, self.source, false, None)?;
        parser.preprocess = false;
        let expression = parser.expression(0)?;
        ensure!(
            parser.current()?.kind == Kind::Eof,
            "unexpected conditional expression token"
        );
        Ok(truth(&constant(
            &expression,
            &self.constants,
            &self.defines,
        )?))
    }
    pub(super) fn expression_list(&mut self, closing: &str) -> Result<Vec<Node>> {
        let mut result = Vec::new();
        if !self.peek(closing)? {
            result.push(self.expression(0)?);
            while self.accept(",")? || self.accept(":")? {
                result.push(self.expression(0)?);
            }
        }
        self.expect(closing)?;
        Ok(result)
    }
    pub fn expression(&mut self, precedence: u8) -> Result<Node> {
        let start = self.current()?;
        let mut left = if matches!(start.kind, Kind::Symbol | Kind::Keyword)
            && matches!(
                start.value.to_lowercase().as_str(),
                "+" | "-" | "@" | "not" | "inherited"
            ) {
            let operator = self.take()?.value.to_lowercase();
            let children = if operator == "inherited"
                && matches!(self.value()?.as_str(), ";" | "end" | "else" | "until")
            {
                vec![]
            } else {
                vec![self.expression(5)?]
            };
            self.node("unary", start.clone(), children, None, Some(operator))
        } else if self.accept("(")? {
            let mut children = Vec::new();
            if !self.peek(")")? {
                children.push(self.expression(0)?);
                while matches!(self.value()?.as_str(), "," | ";" | ":") {
                    let separator = self.take()?.value;
                    if self.peek(")")? && separator == ";" {
                        break;
                    }
                    children.push(self.expression(0)?);
                }
            }
            self.expect(")")?;
            self.node("parenthesized", start.clone(), children, None, None)
        } else if self.accept("[")? {
            let children = self.expression_list("]")?;
            self.node("set", start.clone(), children, None, None)
        } else if self.accept("#")? {
            let child = self.expression(6)?;
            self.node("character", start.clone(), vec![child], None, None)
        } else if matches!(start.kind, Kind::Identifier | Kind::Number | Kind::String)
            || self.peek("nil")?
        {
            let value = self.take()?.value;
            self.node(
                if start.kind == Kind::Identifier {
                    "name"
                } else {
                    "literal"
                },
                start.clone(),
                vec![],
                None,
                Some(value),
            )
        } else {
            bail!(
                "{}:{}:{}: expected expression, got {:?}",
                self.source,
                start.line,
                start.column,
                start.value
            )
        };
        loop {
            let token = self.current()?;
            let operator = if matches!(token.kind, Kind::Keyword | Kind::Symbol) {
                token.value.to_lowercase()
            } else {
                String::new()
            };
            let level = match operator.as_str() {
                ".." => 1,
                "=" | "<>" | "<" | ">" | "<=" | ">=" | "in" | "is" => 2,
                "+" | "-" | "or" | "xor" => 3,
                "*" | "/" | "div" | "mod" | "and" | "shl" | "shr" | "as" => 4,
                _ => 0,
            };
            if matches!(operator.as_str(), "." | "^" | "[" | "(") && precedence <= 6 {
                self.take()?;
                let mut children = vec![left];
                if operator == "." {
                    let token = self.current()?;
                    let name = self.ident()?;
                    children.push(self.node("name", token, vec![], None, Some(name)));
                } else if operator == "[" || operator == "(" {
                    children.extend(self.expression_list(if operator == "[" {
                        "]"
                    } else {
                        ")"
                    })?);
                }
                left = self.node(
                    match operator.as_str() {
                        "." => "member",
                        "^" => "dereference",
                        "[" => "index",
                        _ => "call",
                    },
                    start.clone(),
                    children,
                    None,
                    None,
                );
            } else if level > precedence {
                self.take()?;
                let right = self.expression(level)?;
                left = self.node(
                    "binary",
                    start.clone(),
                    vec![left, right],
                    None,
                    Some(operator),
                );
            } else if precedence < 6 && (token.kind == Kind::String || self.peek("#")?) {
                let right = self.expression(6)?;
                left = self.node("string", start.clone(), vec![left, right], None, None);
            } else {
                return Ok(left);
            }
        }
    }
}

fn truth(v: &Value) -> bool {
    match v {
        Value::Bool(b) => *b,
        Value::Number(n) => n.as_f64().unwrap_or(0.) != 0.,
        Value::String(s) => !s.is_empty(),
        Value::Null => false,
        _ => true,
    }
}

fn int(v: &Value) -> Result<i64> {
    if let Some(v) = v.as_i64() {
        Ok(v)
    } else if let Some(v) = v.as_bool() {
        Ok(i64::from(v))
    } else {
        bail!("integer constant expected")
    }
}
fn num(v: &Value) -> Result<f64> {
    v.as_f64()
        .ok_or_else(|| anyhow::anyhow!("numeric constant expected"))
}
pub(super) fn constant(
    node: &Node,
    constants: &BTreeMap<String, Value>,
    defines: &BTreeSet<String>,
) -> Result<Value> {
    let value = node.value.as_deref().unwrap_or("");
    match node.kind.as_str() {
        "parenthesized" if node.children.len() == 1 => {
            constant(&node.children[0], constants, defines)
        }
        "unary" => {
            let v = constant(&node.children[0], constants, defines)?;
            Ok(match value {
                "not" if v.is_boolean() => json!(!truth(&v)),
                "not" => json!(!int(&v)?),
                "+" => v,
                "-" if v.is_i64() => json!(-int(&v)?),
                "-" => json!(-num(&v)?),
                _ => bail!("unsupported unary constant"),
            })
        }
        "binary" => {
            let a = constant(&node.children[0], constants, defines)?;
            let b = constant(&node.children[1], constants, defines)?;
            Ok(match value {
                "=" => json!(a == b || a.is_number() && b.is_number() && num(&a)? == num(&b)?),
                "<>" => json!(!(a == b || a.is_number() && b.is_number() && num(&a)? == num(&b)?)),
                ">" => json!(num(&a)? > num(&b)?),
                "<" => json!(num(&a)? < num(&b)?),
                ">=" => json!(num(&a)? >= num(&b)?),
                "<=" => json!(num(&a)? <= num(&b)?),
                "and" if a.is_boolean() && b.is_boolean() => json!(truth(&a) && truth(&b)),
                "or" if a.is_boolean() && b.is_boolean() => json!(truth(&a) || truth(&b)),
                "xor" if a.is_boolean() && b.is_boolean() => json!(truth(&a) ^ truth(&b)),
                "and" => json!(int(&a)? & int(&b)?),
                "or" => json!(int(&a)? | int(&b)?),
                "xor" => json!(int(&a)? ^ int(&b)?),
                "shl" => json!(
                    int(&a)?
                        .checked_shl(int(&b)? as u32)
                        .ok_or_else(|| anyhow::anyhow!("constant shift overflow"))?
                ),
                "shr" => json!(
                    int(&a)?
                        .checked_shr(int(&b)? as u32)
                        .ok_or_else(|| anyhow::anyhow!("constant shift overflow"))?
                ),
                "div" => json!(
                    int(&a)?
                        .checked_div(int(&b)?)
                        .ok_or_else(|| anyhow::anyhow!("invalid constant division"))?
                ),
                "mod" => json!(
                    int(&a)?
                        .checked_rem(int(&b)?)
                        .ok_or_else(|| anyhow::anyhow!("invalid constant division"))?
                ),
                "+" if a.is_string() && b.is_string() => {
                    json!(format!("{}{}", a.as_str().unwrap(), b.as_str().unwrap()))
                }
                "+" if a.is_i64() && b.is_i64() => json!(
                    int(&a)?
                        .checked_add(int(&b)?)
                        .ok_or_else(|| anyhow::anyhow!("constant overflow"))?
                ),
                "-" if a.is_i64() && b.is_i64() => json!(
                    int(&a)?
                        .checked_sub(int(&b)?)
                        .ok_or_else(|| anyhow::anyhow!("constant overflow"))?
                ),
                "*" if a.is_i64() && b.is_i64() => json!(
                    int(&a)?
                        .checked_mul(int(&b)?)
                        .ok_or_else(|| anyhow::anyhow!("constant overflow"))?
                ),
                "+" => json!(num(&a)? + num(&b)?),
                "-" => json!(num(&a)? - num(&b)?),
                "*" => json!(num(&a)? * num(&b)?),
                "/" => {
                    ensure!(num(&b)? != 0., "division by zero");
                    json!(num(&a)? / num(&b)?)
                }
                _ => bail!("unsupported binary constant"),
            })
        }
        "call"
            if node.children.len() == 2
                && node.children[0]
                    .value
                    .as_deref()
                    .is_some_and(|v| v.eq_ignore_ascii_case("defined")) =>
        {
            Ok(json!(
                defines.contains(
                    &node.children[1]
                        .value
                        .as_deref()
                        .unwrap_or("")
                        .to_uppercase()
                )
            ))
        }
        "name" => Ok(match value.to_lowercase().as_str() {
            "true" => json!(true),
            "false" => json!(false),
            "compilerversion" => json!(18.5),
            "rtlversion" => json!(18),
            name => constants
                .get(name)
                .cloned()
                .ok_or_else(|| anyhow::anyhow!("unknown constant {name}"))?,
        }),
        "character" if node.children.len() == 1 => {
            let ordinal = int(&constant(&node.children[0], constants, defines)?)?;
            let ordinal =
                u16::try_from(ordinal).context("character constant outside UTF-16 range")?;
            let character = char::from_u32(u32::from(ordinal))
                .context("unpaired surrogate character constant")?;
            Ok(json!(character.to_string()))
        }
        "string" if node.children.len() == 2 => {
            let left = constant(&node.children[0], constants, defines)?;
            let right = constant(&node.children[1], constants, defines)?;
            Ok(json!(format!(
                "{}{}",
                left.as_str().context("string constant expected")?,
                right.as_str().context("string constant expected")?
            )))
        }
        "literal" => {
            if node.first.kind == Kind::String {
                Ok(json!(value))
            } else {
                Ok(if let Ok(i) = annotations::integer(value) {
                    json!(i)
                } else {
                    json!(value.parse::<f64>()?)
                })
            }
        }
        _ => bail!("constant expression cannot be evaluated: {value}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn grouped_fields_use_the_offset_beside_each_name() -> Result<()> {
        let text = "Sines { @offset $CC }, Cosines { @offset $D0 }: array of Single;";
        let mut parser = Parser::new(text, "Flare.pas", true, None)?;
        let fields = parser.record_fields("TFlare")?;
        assert_eq!(fields[0].offset, Some(0xcc));
        assert_eq!(fields[1].offset, Some(0xd0));
        assert_eq!(fields[0].typ, fields[1].typ);
        Ok(())
    }

    #[test]
    fn named_variant_selectors_are_fields_and_anonymous_selectors_are_not() -> Result<()> {
        let source = r#"TSelection = record // @size $20
  case Mode: TXSelectionType of // @offset $18
    stCell: (case Geometry.TAxis of
      axX: (X: Integer { @offset $1C }));
    stLine: (case Axis: Geometry.TAxis of // @offset $1C
      axY: (Y: Word { @offset $1E }));
end;"#;
        let record = Parser::new(source, "Terrain.pas", true, None)?.type_decl()?;
        assert_eq!(
            serde_json::json!(record.data.fields),
            json!([
                {"name":"Mode","type":"TXSelectionType","offset":0x18},
                {"name":"X","type":"Integer","offset":0x1c,"variant":true},
                {"name":"Axis","type":"Geometry.TAxis","offset":0x1c,"variant":true,"variant_skip":1},
                {"name":"Y","type":"Word","offset":0x1e,"variant":true}
            ])
        );
        Ok(())
    }

    #[test]
    fn source_arrays_keep_named_ordinal_indices() -> Result<()> {
        for annotated in [false, true] {
            let mut p = Parser::new(
                "array[Modes.TLogicOp, Byte] of Cardinal",
                "X.pas",
                annotated,
                None,
            )?;
            assert_eq!(
                json!(p.type_expr(false)?),
                json!({"index":"Modes.TLogicOp","array":{"index":"Byte","array":"Cardinal"}})
            );
            let mut p = Parser::new(
                "array[stFirst..stLast] of Cardinal",
                "X.pas",
                annotated,
                None,
            )?;
            assert_eq!(
                json!(p.type_expr(false)?),
                json!({"index":{"enum_range":{"lower":"stFirst","upper":"stLast"}},"array":"Cardinal"})
            );
        }
        Ok(())
    }

    #[test]
    fn adjacent_numeric_characters_preserve_complete_constant_strings() -> Result<()> {
        let source = "unit X; interface implementation const Header = 'Content-Type: test'#13#10; Alias = Header + 'tail'; Wide = #$20AC; Invalid = #65536; end.";
        let tree = Parser::new(source, "X.pas", false, None)?.document(false)?;
        let mut values = BTreeMap::new();
        tree.visit(&mut |node| {
            if let Some(d) = &node.declaration {
                values.insert(d.name.clone(), d.data.constant_value.clone());
            }
        });
        assert_eq!(values["Header"], json!("Content-Type: test\r\n"));
        assert_eq!(values["Alias"], json!("Content-Type: test\r\ntail"));
        assert_eq!(values["Wide"], json!("€"));
        assert!(values["Invalid"].is_null());
        Ok(())
    }
    #[test]
    fn typed_file_locals_preserve_delphi_file_operations() -> Result<()> {
        let source = "unit X; interface procedure ReadMap; // @unbound\nimplementation procedure ReadMap; var Input: file of Byte; Size: Integer; begin AssignFile(Input, 'map'); Reset(Input); Size := FileSize(Input); CloseFile(Input); end; end.";
        for annotated in [false, true] {
            let tree = Parser::new(source, "X.pas", annotated, None)?.document(false)?;
            let mut file_type = None;
            tree.visit(&mut |node| {
                if let Some(decl) = &node.declaration
                    && decl.name == "Input"
                {
                    file_type = Some(decl.data.typ.clone());
                }
            });
            assert_eq!(
                super::super::render::spelling(&file_type.unwrap())?,
                "file of Byte"
            );
        }
        Ok(())
    }
    #[test]
    fn private_global_annotations_do_not_annotate_stack_locals() -> Result<()> {
        let text = "unit X; interface implementation\nvar Hidden: Integer = 0; // @addr $2000\nUnmapped: Integer;\nprocedure Work; var Local: Integer; // @addr $3000\nbegin Local := Hidden; end; end.";
        let tree = Parser::new(text, "X.pas", true, None)?.document(false)?;
        let implementation = tree
            .children
            .iter()
            .find(|n| n.kind == "implementation")
            .unwrap();
        let hidden = implementation.children[0].declaration.as_ref().unwrap();
        assert_eq!(hidden.meta.addr, Some(0x2000));
        assert!(hidden.data.implementation);
        let unmapped = implementation.children[1].declaration.as_ref().unwrap();
        assert!(unmapped.meta == Default::default());
        let routine = &implementation.children[2];
        let local = routine
            .children
            .iter()
            .find(|n| n.kind == "global")
            .unwrap();
        assert!(local.declaration.as_ref().unwrap().meta == Default::default());
        Ok(())
    }

    #[test]
    fn conditionals_use_preceding_constants() -> Result<()> {
        let mut parser = Parser::new(
            "unit Example; interface const Width = 4; {$IF Width = 4} type TValue = Integer; {$ELSE} unused_identifier {$IFEND} implementation end.",
            "Example.pas",
            true,
            None,
        )?;
        assert!(parser.document(false).is_ok());
        Ok(())
    }
    #[test]
    fn nonvirtual_constructor_overloads_accept_distinct_address_identities() -> Result<()> {
        let source = "unit X; interface type T = class // @size 4\n\
                      constructor Create; overload; // @addr $1000\n\
                      constructor Create(N: Integer); overload; // @addr $2000 @identity CreateSized\n\
                      end; implementation\n\
                      constructor T.Create; begin end;\n\
                      constructor T.Create(N: Integer); // @identity CreateSized\n\
                      begin end; end.";
        Parser::new(source, "X.pas", true, None)?.document(false)?;
        Ok(())
    }

    #[test]
    fn nonvirtual_class_function_overloads_accept_distinct_address_identities() -> Result<()> {
        let source = "unit X; interface type T = class // @size 4\n\
                      class function GetValue(N: Integer): Integer; overload; // @addr $1000\n\
                      class function GetValue(N: Double): Double; overload; // @addr $2000 @identity GetDouble\n\
                      end; implementation\n\
                      class function T.GetValue(N: Integer): Integer; begin Result := N end;\n\
                      class function T.GetValue(N: Double): Double; // @identity GetDouble\n\
                      begin Result := N end; end.";
        let tree = Parser::new(source, "X.pas", true, None)?.document(false)?;
        let mut methods = Vec::new();
        tree.visit(&mut |node| {
            if let Some(decl) = &node.declaration
                && decl.name == "T"
            {
                methods = decl.data.methods.clone();
            }
        });
        let decl = &methods[1];
        assert_eq!(decl.pascal_routine_name(), "GetValue");
        assert!(decl.is_direct_overload());
        Ok(())
    }

    #[test]
    fn annotation_errors_and_method_contracts() {
        for source in [
            "unit X; interface var Value: Integer; implementation end.",
            "unit X; interface function Work: Integer; implementation end.",
            "unit X; interface function Work: Integer; inline; // @calls \"0x1000\"\n implementation end.",
            "unit X; interface type T = class // @size 4\n function Work: Integer; inline; end; implementation end.",
            "unit X; interface type T = record Value: Integer; // @offset 0 @offset 4\n end; // @size 4\n implementation end.",
            "unit X; interface procedure Work; // @addr $1000 @slot 4\n implementation end.",
            "unit X; interface procedure Work; // @addr $1000 @mystery 1\n implementation end.",
            "unit X; interface type T = class // @size 4\n function Seek: Integer; // @addr $1000 @identity Seek32\n end; implementation end.",
            "unit X; interface type T = class // @size 4\n constructor Create(N: Integer); overload; virtual; // @addr $1000 @identity CreateSized\n end; implementation end.",
        ] {
            let result =
                Parser::new(source, "X.pas", true, None).and_then(|mut p| p.document(false));
            assert!(result.is_err(), "{source}");
        }
    }
}
