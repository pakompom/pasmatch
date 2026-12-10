//! Win32 Delphi storage, inheritance and ABI validation.
use crate::pascal::model::Decl;
use crate::pascal::model::DeclKind;
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
mod expression;
pub use expression::{
    ArrayIndex, Bounds, Callable, FixedArray, Parameter, Range, SetDomain, TypeExpr,
};
mod abi;
pub use abi::{AbiLocation, AbiParameter, AbiSignature};
mod build;
mod layout;
pub use layout::Layout;
mod scoped_arrays;
pub use scoped_arrays::UnitImports;

pub fn builtin(name: &str) -> Option<(&'static str, i64)> {
    Some(match name.to_lowercase().as_str() {
        "byte" => ("unsigned __int8", 1),
        "shortint" => ("__int8", 1),
        "word" => ("unsigned __int16", 2),
        "smallint" => ("__int16", 2),
        "integer" | "longint" => ("__int32", 4),
        "cardinal" | "longword" | "dword" => ("unsigned __int32", 4),
        "int64" => ("__int64", 8),
        "uint64" => ("unsigned __int64", 8),
        "single" => ("float", 4),
        "double" => ("double", 8),
        "extended" => ("_TBYTE", 10),
        "boolean" => ("bool", 1),
        "bytebool" => ("unsigned __int8", 1),
        "wordbool" => ("unsigned __int16", 2),
        "longbool" => ("__int32", 4),
        "char" => ("char", 1),
        "widechar" => ("unsigned __int16", 2),
        "pointer" => ("void *", 4),
        "ansistring" => ("char *", 4),
        "widestring" => ("unsigned __int16 *", 4),
        "currency" => ("__int64", 8),
        "variant" | "olevariant" => ("VARIANT", 16),
        _ => return None,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AbiType {
    Ordinary,
    Record,
    Variant,
    ShortString,
    Managed,
    Float,
    Wide,
    Method,
    FixedArray,
}
impl AbiType {
    fn record(self) -> bool {
        matches!(self, Self::Record | Self::Variant | Self::ShortString)
    }
    fn managed(self) -> bool {
        matches!(self, Self::Managed | Self::Variant)
    }
}
pub struct Compiler {
    pub source_member_order: bool,
    pub decls: Vec<Decl>,
    pub types: BTreeMap<String, std::sync::Arc<Decl>>,
    scoped_arrays: scoped_arrays::Candidates,
    qualified_types: BTreeMap<String, std::sync::Arc<Decl>>,
    pub type_order: Vec<String>,
    pub names: BTreeSet<String>,
    pub duplicate_storage_names: BTreeSet<String>,
    layouts: BTreeMap<String, std::sync::Arc<Layout>>,
    active: BTreeSet<String>,
    slots: BTreeMap<String, BTreeMap<i64, Decl>>,
    slots_active: BTreeSet<String>,
    prototypes: BTreeMap<String, Option<AbiSignature>>,
}
use crate::util::{integer, string};
fn subrange_storage(lower: i64, upper: i64) -> Result<(&'static str, i64)> {
    ensure!(lower <= upper, "empty/reversed subrange");
    let name = if lower >= 0 {
        if upper <= u8::MAX as i64 {
            "Byte"
        } else if upper <= u16::MAX as i64 {
            "Word"
        } else if upper <= u32::MAX as i64 {
            "Cardinal"
        } else {
            "Int64"
        }
    } else if lower >= i8::MIN as i64 && upper <= i8::MAX as i64 {
        "ShortInt"
    } else if lower >= i16::MIN as i64 && upper <= i16::MAX as i64 {
        "SmallInt"
    } else if lower >= i32::MIN as i64 && upper <= i32::MAX as i64 {
        "Integer"
    } else {
        "Int64"
    };
    Ok(builtin(name).unwrap())
}
fn directive(d: &Decl, name: &str) -> bool {
    d.data.directives.as_slice().iter().any(|v| v == name)
}

impl Compiler {
    pub fn new(declarations: Vec<Decl>) -> Result<Self> {
        Self::with_imports(declarations, &BTreeMap::new())
    }
    pub fn with_imports(
        mut declarations: Vec<Decl>,
        imports: &BTreeMap<String, UnitImports>,
    ) -> Result<Self> {
        let scoped_arrays = scoped_arrays::qualify(&mut declarations, imports)?;
        let mut decls = Vec::new();
        for d in declarations {
            let children = d.data.methods.clone();
            decls.push(d);
            decls.extend(children);
        }
        // Delphi gives each unit its own routine namespace. Keep the original spelling
        // in generated Pascal and use the owning unit for globally unique analysis names.
        let mut groups = BTreeMap::<String, Vec<usize>>::new();
        for (index, decl) in decls.iter().enumerate() {
            groups
                .entry(decl.name.to_lowercase())
                .or_default()
                .push(index);
        }
        for (name, indices) in groups {
            if indices.len() < 2 || builtin(&name).is_some() {
                continue;
            }
            let first_unit = decls[indices[0]].source_unit();
            if indices
                .iter()
                .all(|&i| decls[i].source_unit() == first_unit)
                || !indices.iter().all(|&i| {
                    let d = &decls[i];
                    d.kind == DeclKind::Routine && d.data.owner.is_none() && !d.data.nested
                })
            {
                continue;
            }
            for i in indices {
                let d = &mut decls[i];
                d.data.local_name = Some(d.name.clone());
                d.name = format!("{}_{}", d.source_unit(), d.name);
            }
        }
        let (mut types, mut order, mut names, mut addresses, mut calls) = (
            BTreeMap::<String, std::sync::Arc<Decl>>::new(),
            Vec::new(),
            BTreeSet::new(),
            BTreeSet::new(),
            BTreeSet::new(),
        );
        let mut qualified_types = BTreeMap::new();
        let mut declared_storage = BTreeMap::<String, BTreeSet<&str>>::new();
        for d in &decls {
            ensure!(
                !d.meta.unbound
                    || (d.meta.addr.is_none()
                        && d.meta.indirect.is_none()
                        && d.meta.codeend.is_none()
                        && d.meta.calls.is_empty()
                        && d.meta.indexrefs.is_empty()
                        && d.meta.stackpop.is_none()
                        && d.meta.countedstack.is_none()),
                "@unbound cannot carry native address or call-site metadata"
            );
            let key = d.name.to_lowercase();
            let completes = types.get(&key).is_some_and(|old| {
                old.kind == d.kind
                    && matches!(d.kind, DeclKind::Class | DeclKind::Interface)
                    && old.data.opaque
                    && !d.data.opaque
                    && old.source.rsplit_once(':').map(|p| p.0)
                        == d.source.rsplit_once(':').map(|p| p.0)
            });
            // Unit-local definitions can share an ABI layout. Their native
            // storage and class identities still belong to distinct units.
            let repeated_layout = types.get(&key).is_some_and(|old| {
                old.kind == d.kind
                    && d.can_share_type_layout()
                    && (d.kind == DeclKind::Alias && old.data.typ == d.data.typ
                        || old.data == d.data && old.meta == d.meta)
                    && old.source.rsplit_once(':').map(|p| p.0)
                        != d.source.rsplit_once(':').map(|p| p.0)
            });
            let repeated_storage = if d.is_storage() {
                let owners = declared_storage.entry(key.clone()).or_default();
                let owner = d.source.rsplit_once(':').map_or(d.source.as_str(), |p| p.0);
                let new_owner = owners.insert(owner);
                new_owner && owners.len() > 1
            } else {
                false
            };
            ensure!(
                (!names.contains(&key) || completes || repeated_layout || repeated_storage)
                    && builtin(&key).is_none(),
                "{}: duplicate/reserved name {}",
                d.source,
                d.name
            );
            names.insert(key.clone());
            if matches!(
                d.kind,
                DeclKind::Routine | DeclKind::Global | DeclKind::Constant
            ) {
                ensure!(
                    d.kind != DeclKind::Constant
                        || d.meta.addr.is_none()
                        || !d.data.typ.is_untyped(),
                    "{}: an addressed constant needs an explicit storage type",
                    d.source
                );
                if !d.data.interface_method
                    && !directive(d, "abstract")
                    && !d.is_inline_helper()
                    && !d.meta.unbound
                    && (d.kind != DeclKind::Constant || d.meta.addr.is_some())
                {
                    let addr = d.meta.addr.map(i64::from).context("missing @addr")?;
                    ensure!(
                        (1..=u32::MAX as i64).contains(&addr),
                        "{}: @addr must be a nonzero Win32 address",
                        d.source
                    );
                    ensure!(
                        addresses.insert(addr),
                        "{}: duplicate address {addr:#x}",
                        d.source
                    );
                }
                for site in &d.meta.calls {
                    ensure!(
                        calls.insert(*site),
                        "{}: duplicate call-site address",
                        d.source
                    );
                }
                let params = d.data.params.as_slice();
                let unique: BTreeSet<_> = params.iter().map(|p| p.name.to_lowercase()).collect();
                ensure!(
                    params.len() == unique.len(),
                    "{}: duplicate parameter name",
                    d.source
                );
            } else {
                if !types.contains_key(&key) {
                    order.push(key.clone());
                }
                let declaration = std::sync::Arc::new(d.clone());
                let qualified =
                    format!("{}.{}", d.source_unit(), d.pascal_type_name()).to_lowercase();
                qualified_types.insert(qualified, declaration.clone());
                types.insert(key, declaration);
            }
        }
        let duplicate_storage_names = declared_storage
            .into_iter()
            .filter_map(|(key, owners)| (owners.len() > 1).then_some(key))
            .collect();
        Ok(Self {
            decls,
            source_member_order: false,
            types,
            qualified_types,
            scoped_arrays,
            type_order: order,
            names,
            duplicate_storage_names,
            layouts: BTreeMap::new(),
            active: BTreeSet::new(),
            slots: BTreeMap::new(),
            slots_active: BTreeSet::new(),
            prototypes: BTreeMap::new(),
        })
    }
    pub(crate) fn resolve_array_header(
        &self,
        decl: &mut Decl,
        imports: Option<&UnitImports>,
    ) -> Result<()> {
        scoped_arrays::resolve_header(decl, imports, &self.scoped_arrays)
    }
    fn declared_type(&self, name: &str) -> Option<&std::sync::Arc<Decl>> {
        let key = name.to_lowercase();
        self.types
            .get(&key)
            .or_else(|| self.qualified_types.get(&key))
    }

    pub fn lookup(&self, name: &str) -> Result<std::sync::Arc<Decl>> {
        ensure!(
            !self.scoped_arrays.contains_key(&name.to_lowercase()),
            "ambiguous array type {name}: qualify its declaring unit"
        );
        self.declared_type(name)
            .cloned()
            .with_context(|| format!("unknown type {name}"))
    }
    pub fn member_names(&self, name: &str) -> Result<BTreeSet<String>> {
        let (mut name, mut names, mut seen) = (name.to_owned(), BTreeSet::new(), BTreeSet::new());
        while !name.is_empty() {
            let Some(d) = self.declared_type(&name) else {
                break;
            };
            ensure!(
                seen.insert(d.name.clone()),
                "recursive class inheritance: {}",
                d.name
            );
            names.extend(d.data.fields.iter().map(|f| f.name.to_lowercase()));
            names.extend(d.data.properties.iter().map(|p| p.name.to_lowercase()));
            names.extend(d.data.methods.iter().map(|m| {
                m.data
                    .method_name
                    .as_deref()
                    .unwrap_or_default()
                    .to_lowercase()
            }));
            name = d.data.parent.as_deref().unwrap_or_default().into();
            if name.is_empty()
                && d.kind == DeclKind::Class
                && !d.name.eq_ignore_ascii_case("tobject")
            {
                name = "TObject".into();
            }
        }
        Ok(names)
    }
    fn resolve_ordinal_range(&self, lo: &str, hi: &str) -> Result<(Option<String>, i64, i64)> {
        let resolve_alias = |name: &str| -> Result<String> {
            let mut name = name.to_owned();
            let mut seen = BTreeSet::new();
            while let Some(d) = self.decls.iter().find(|d| {
                d.kind == DeclKind::Constant
                    && d.data.typ.is_untyped()
                    && d.name.eq_ignore_ascii_case(&name)
            }) {
                ensure!(
                    seen.insert(name.to_lowercase()),
                    "cyclic ordinal constant alias: {name}"
                );
                name = d
                    .data
                    .initializer
                    .as_deref()
                    .unwrap_or_default()
                    .trim()
                    .to_owned();
            }
            Ok(name)
        };
        let lower = resolve_alias(lo)?;
        let upper = resolve_alias(hi)?;
        // Named ranges can resolve to ordinary integer constants, not only
        // enum members. Keep their source spelling and storage bounds without
        // introducing an enum dependency into the generated declarations.
        let integer_constant = |text: &str| -> Option<i64> {
            let mut parser =
                crate::pascal::parser::Parser::new(text, "ordinal bound", false, None).ok()?;
            let expression = parser.expression(0).ok()?;
            if parser.current().ok()?.kind != crate::pascal::lexer::Kind::Eof {
                return None;
            }
            crate::pascal::parser::constant(&expression, &BTreeMap::new(), &BTreeSet::new())
                .ok()?
                .as_i64()
        };
        if let (Some(lo), Some(hi)) = (integer_constant(&lower), integer_constant(&upper)) {
            ensure!(lo <= hi, "empty/reversed array range: {lower}..{upper}");
            return Ok((None, lo, hi));
        }
        let mut found = None;
        for d in self.types.values().filter(|d| d.kind == DeclKind::Enum) {
            let members = d.data.members.as_slice();
            let ordinal = |name: &str| {
                members
                    .iter()
                    .find(|m| m.0.eq_ignore_ascii_case(name))
                    .map(|m| m.1)
            };
            if let Some(lo) = ordinal(&lower) {
                let hi = ordinal(&upper).with_context(|| {
                    format!("array bounds {lower} and {upper} must belong to the same enum")
                })?;
                ensure!(lo <= hi, "empty/reversed array range: {lower}..{upper}");
                ensure!(found.is_none(), "ambiguous enum array bound: {lower}");
                found = Some((Some(d.name.clone()), lo, hi));
            }
        }
        found.with_context(|| format!("unknown enum array bound: {lower}"))
    }
    fn ordinal_bounds(&self, typ: &TypeExpr, seen: &mut BTreeSet<String>) -> Result<(i64, i64)> {
        match typ {
            TypeExpr::Range(range) => range.bounds(self),
            TypeExpr::Named(name) => self.named_ordinal_bounds(name, seen),
            _ => bail!("array index must be an ordinal type"),
        }
    }

    /// Storage bit and Pascal enumerator for each member of a declared set.
    /// A numeric subrange uses ordinal literals in Pascal and generated names in C.
    pub fn set_members(&self, domain: &SetDomain, size: i64) -> Result<Vec<(i64, Option<String>)>> {
        let storage = |hi: i64| match hi / 8 + 1 {
            3 => 4,
            n => n,
        };
        let enum_bits = |members: &[(String, i64)],
                         bounds: std::ops::RangeInclusive<i64>|
         -> Result<Vec<_>> {
            let members: Vec<_> = members.iter().filter(|m| bounds.contains(&m.1)).collect();
            let hi = members.iter().map(|m| m.1).max().unwrap_or(0);
            ensure!(
                hi <= 255 && ([1, 2, 4, 8].contains(&size) || size == storage(hi)),
                "enum sets require ordinals at most 255 and a scalar @size or the DCC32 storage of their enum"
            );
            ensure!(
                members.iter().all(|m| m.1 >= 0 && m.1 < size * 8),
                "enum ordinal exceeds set storage"
            );
            Ok(members
                .into_iter()
                .map(|(name, bit)| (*bit, Some(name.clone())))
                .collect())
        };
        let (lo, hi) = match domain {
            SetDomain::Members { members, .. } => return enum_bits(members, i64::MIN..=i64::MAX),
            SetDomain::Ordinals(b) => (b.lower, b.upper),
            SetDomain::Named(name) => {
                let mut name = name.as_str();
                let mut seen = BTreeSet::new();
                loop {
                    let Some(d) = self.declared_type(name) else {
                        break self.named_ordinal_bounds(name, &mut seen)?;
                    };
                    ensure!(
                        seen.insert(d.name.to_lowercase()),
                        "cyclic set element alias: {name}"
                    );
                    if d.kind == DeclKind::Enum {
                        return enum_bits(&d.data.members, i64::MIN..=i64::MAX);
                    }
                    ensure!(
                        d.kind == DeclKind::Alias,
                        "set element must be ordinal: {name}"
                    );
                    match &d.data.typ {
                        TypeExpr::Named(target) => name = target,
                        TypeExpr::Range(Range::Names(b)) => {
                            let (owner, lo, hi) = self.resolve_ordinal_range(&b.lower, &b.upper)?;
                            if let Some(owner) = owner {
                                return enum_bits(&self.lookup(&owner)?.data.members, lo..=hi);
                            }
                            break (lo, hi);
                        }
                        typ => break self.ordinal_bounds(typ, &mut seen)?,
                    }
                }
            }
        };
        ensure!(
            lo == 0 && (lo..=255).contains(&hi) && size == storage(hi),
            "ordinal sets require a zero-based range fitting @size (at most 32 bytes)"
        );
        Ok((lo..=hi).map(|bit| (bit, None)).collect())
    }

    fn named_ordinal_bounds(&self, name: &str, seen: &mut BTreeSet<String>) -> Result<(i64, i64)> {
        let key = name.to_lowercase();
        let bounds = match key.as_str() {
            "boolean" => Some((0, 1)),
            "byte" | "char" => Some((0, 255)),
            "shortint" => Some((-128, 127)),
            "word" | "widechar" => Some((0, 65535)),
            "smallint" => Some((-32768, 32767)),
            "integer" | "longint" => Some((i32::MIN as i64, i32::MAX as i64)),
            "cardinal" | "longword" | "dword" => Some((0, u32::MAX as i64)),
            _ => None,
        };
        if let Some(bounds) = bounds {
            return Ok(bounds);
        }
        ensure!(seen.insert(key), "cyclic array index type: {name}");
        let d = self.lookup(name)?;
        if d.kind == DeclKind::Alias {
            return self.ordinal_bounds(&d.data.typ, seen);
        }
        ensure!(
            d.kind == DeclKind::Enum,
            "array index must be an ordinal type: {name}"
        );
        let mut values = d.data.members.iter().map(|m| m.1);
        let first = values.next().context("empty array index enum")?;
        Ok(values.fold((first, first), |(lo, hi), v| (lo.min(v), hi.max(v))))
    }
    pub fn array_bounds(&self, typ: &TypeExpr) -> Result<(i64, i64)> {
        let TypeExpr::Array(FixedArray { bounds: index, .. }) = typ else {
            bail!("expected a fixed array: {typ}")
        };
        index.bounds(self)
    }
    pub fn size(&mut self, typ: &TypeExpr) -> Result<i64> {
        match typ {
            // System.TFileRec occupies 332 bytes for typed and untyped Delphi files.
            TypeExpr::File(_) => Ok(332),
            TypeExpr::ShortString {
                shortstring: capacity,
                ..
            } => Ok(i64::from(*capacity) + 1),
            TypeExpr::Range(range) => {
                let (lo, hi) = range.bounds(self)?;
                Ok(subrange_storage(lo, hi)?.1)
            }
            TypeExpr::Callable(sig) => Ok(if sig.of_object { 8 } else { 4 }),
            TypeExpr::Pointer(_)
            | TypeExpr::ClassRef(_)
            | TypeExpr::Vmt(_)
            | TypeExpr::DynamicArray(_) => {
                self.ctype(typ, "")?;
                Ok(4)
            }
            TypeExpr::Array(FixedArray {
                array: element,
                bounds: index,
            }) => self
                .size(element)?
                .checked_mul(index.count(self)?)
                .context("array size overflow"),
            TypeExpr::Named(name) => {
                if let Some((_, size)) = builtin(name) {
                    return Ok(size);
                }
                let d = self.lookup(name)?;
                if matches!(d.kind, DeclKind::Class | DeclKind::Interface) {
                    return Ok(4);
                }
                if matches!(d.kind, DeclKind::Enum | DeclKind::Alias)
                    && let Some(size) = d.meta.size
                {
                    return Ok(size);
                }
                ensure!(
                    d.kind == DeclKind::Alias || !d.data.opaque && !d.meta.partial,
                    "{}: incomplete records cannot be embedded or used as array elements",
                    d.name
                );
                self.layout(&d)?.size.with_context(|| {
                    format!(
                        "{}: incomplete records cannot be embedded or used as array elements",
                        d.name
                    )
                })
            }
            _ => bail!("unsized or unsupported field type: {typ}"),
        }
    }
    pub fn ctype(&mut self, typ: &TypeExpr, name: &str) -> Result<String> {
        let c = match typ {
            TypeExpr::File(_) => return Ok(format!("unsigned __int8 {name}[332]")),
            TypeExpr::ShortString {
                shortstring: capacity,
                ..
            } => {
                return Ok(format!(
                    "unsigned __int8 {name}[{}]",
                    i64::from(*capacity) + 1
                ));
            }
            TypeExpr::Range(range) => {
                let (lo, hi) = range.bounds(self)?;
                subrange_storage(lo, hi)?.0
            }
            TypeExpr::Untyped => "void",
            TypeExpr::Named(typ) => {
                if let Some((c, _)) = builtin(typ) {
                    c
                } else {
                    let d = self.lookup(typ)?;
                    let pointer = if matches!(d.kind, DeclKind::Class | DeclKind::Interface) {
                        "*"
                    } else {
                        ""
                    };
                    return Ok(format!("{} {pointer}{name}", d.c_type_name()).trim().into());
                }
            }
            TypeExpr::Vmt(vmt) => return Ok(format!("{vmt} *{name}")),
            TypeExpr::ClassRef(class) => {
                ensure!(
                    self.lookup(class)?.kind == DeclKind::Class,
                    "class of {class}: target must be a class"
                );
                return Ok(format!("void *{name}"));
            }
            TypeExpr::Pointer(inner) | TypeExpr::DynamicArray(inner) => {
                let pointer = if matches!(inner.as_ref(), TypeExpr::Array(_)) {
                    format!("(*{name})")
                } else {
                    format!("*{name}")
                };
                return self.ctype(inner, &pointer);
            }
            TypeExpr::Array(FixedArray {
                array: element,
                bounds: index,
            }) => {
                return self.ctype(element, &format!("{name}[{}]", index.count(self)?));
            }
            TypeExpr::Callable(sig) => return self.callable_ctype(sig, name),
            _ => {
                bail!("open arrays are only allowed as routine parameters; sets need a named alias")
            }
        };
        Ok(format!("{c} {name}").trim().into())
    }

    fn callable_ctype(&mut self, sig: &Callable, name: &str) -> Result<String> {
        if sig.of_object {
            ensure!(
                matches!(sig.abi.as_deref(), None | Some("" | "register")),
                "non-register method-pointer ABI requires explicit support"
            );
        }
        let routine = sig.procedure("Callback", "procedural type", sig.of_object);
        let field = if sig.of_object { "Code" } else { name };
        let declaration = self
            .prototype_raw(&routine, Some(field))?
            .context("untyped callback")?
            .declaration;
        let code = declaration.trim_end_matches(';');
        Ok(if sig.of_object {
            format!("struct {{ {code}; void *Data; }} {name}")
                .trim()
                .into()
        } else {
            code.to_owned()
        })
    }
    pub fn managed_storage(&mut self, typ: &TypeExpr) -> Result<Vec<(i64, String)>> {
        let name = match typ {
            TypeExpr::DynamicArray(_) => return Ok(vec![(0, "dynamic_array".into())]),
            TypeExpr::Array(FixedArray {
                array: element,
                bounds: index,
            }) => {
                let stride = self.size(element)?;
                let slots = self.managed_storage(element)?;
                return Ok((0..index.count(self)?)
                    .flat_map(|i| {
                        slots
                            .iter()
                            .map(move |(off, kind)| (i * stride + off, kind.clone()))
                    })
                    .collect());
            }
            TypeExpr::Named(name) => name,
            TypeExpr::Untyped => bail!("managed storage needs a type"),
            _ => return Ok(vec![]),
        };
        let lower = name.to_lowercase();
        if matches!(
            lower.as_str(),
            "ansistring" | "widestring" | "variant" | "olevariant"
        ) {
            return Ok(vec![(0, lower)]);
        }
        if builtin(name).is_some() {
            return Ok(vec![]);
        }
        let d = self.lookup(name)?;
        if d.kind == DeclKind::Alias {
            return self.managed_storage(&d.data.typ);
        }
        if d.kind == DeclKind::Interface {
            return Ok(vec![(0, "interface".into())]);
        }
        let mut slots = Vec::new();
        if d.kind == DeclKind::Record {
            for field in self.layout(&d)?.fields() {
                let offset = field.offset.context("missing field offset")?;
                slots.extend(
                    self.managed_storage(&field.typ)?
                        .into_iter()
                        .map(|(off, kind)| (offset + off, kind)),
                );
            }
        }
        Ok(slots)
    }
    pub fn scalar(&mut self, typ: &TypeExpr) -> Result<bool> {
        let name = match typ {
            TypeExpr::Range(_) => return Ok(self.size(typ)? <= 4),
            TypeExpr::Callable(sig) => return Ok(!sig.of_object),
            TypeExpr::Pointer(_) | TypeExpr::ClassRef(_) | TypeExpr::DynamicArray(_) => {
                return Ok(true);
            }
            TypeExpr::Named(name) => name,
            TypeExpr::Untyped => bail!("scalar needs a type"),
            _ => return Ok(false),
        };
        if builtin(name).is_some() {
            return Ok(!matches!(
                name.to_lowercase().as_str(),
                "double"
                    | "single"
                    | "extended"
                    | "currency"
                    | "int64"
                    | "uint64"
                    | "variant"
                    | "olevariant"
            ));
        }
        let d = self.lookup(name)?;
        if d.kind == DeclKind::Alias && matches!(&d.data.typ, TypeExpr::Set(_)) {
            return Ok([1, 2, 4].contains(&self.size(typ)?));
        }
        Ok(matches!(
            d.kind,
            DeclKind::Enum | DeclKind::Class | DeclKind::Interface
        ) || d.kind == DeclKind::Alias && self.scalar(&d.data.typ)?)
    }
    fn abi_type(&self, typ: &TypeExpr) -> Result<AbiType> {
        use AbiType::*;
        Ok(match typ {
            TypeExpr::Range(range) => {
                let (lo, hi) = range.bounds(self)?;
                if subrange_storage(lo, hi)?.1 == 8 {
                    Wide
                } else {
                    Ordinary
                }
            }
            TypeExpr::DynamicArray(_) => Managed,
            TypeExpr::Array(_) => FixedArray,
            TypeExpr::ShortString { .. } => ShortString,
            TypeExpr::Callable(sig) if sig.of_object => Method,
            TypeExpr::Named(name) => match name.to_ascii_lowercase().as_str() {
                "variant" | "olevariant" => Variant,
                "widestring" | "ansistring" => Managed,
                "int64" | "uint64" => Wide,
                "single" | "double" | "extended" | "currency" => Float,
                _ if builtin(name).is_some() => Ordinary,
                _ => {
                    let d = self.lookup(name)?;
                    match d.kind {
                        DeclKind::Record => Record,
                        DeclKind::Interface => Managed,
                        DeclKind::Alias => return self.abi_type(&d.data.typ),
                        _ => Ordinary,
                    }
                }
            },
            _ => Ordinary,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pascal::parser::Parser;
    fn compiler(text: &str) -> Result<Compiler> {
        let tree = Parser::new(text, "X.pas", true, None)?.document(false)?;
        Compiler::new(
            tree.children
                .into_iter()
                .filter_map(|n| n.declaration)
                .collect(),
        )
    }
    #[test]
    fn repeated_layout_diagnosis_preserves_the_underlying_error() -> Result<()> {
        let mut compiler = compiler(
            "unit X; interface type Broken = set of 0..60; // @size 2\n implementation end.",
        )?;
        let decl = compiler.lookup("Broken")?;
        let first = compiler.layout(&decl).unwrap_err().to_string();
        assert!(first.contains("zero-based range"));
        assert_eq!(compiler.layout(&decl).unwrap_err().to_string(), first);
        Ok(())
    }
    #[test]
    fn structured_abi_preserves_register_spills_and_reference_types() -> Result<()> {
        let mut compiler = compiler("unit X; interface
            procedure Pass(A: Byte; B: Word; C: Integer; var Value: Int64; Text: Double); // @addr $1000
            implementation end.")?;
        let decl = compiler
            .decls
            .iter()
            .find(|d| d.name == "Pass")
            .unwrap()
            .clone();
        let signature = compiler.native_prototype(&decl)?.unwrap();
        for (name, register) in [("a", "al"), ("b", "dx"), ("c", "ecx")] {
            assert_eq!(
                signature.parameters[name].location,
                AbiLocation::Register(register.into())
            );
        }
        assert_eq!(
            signature.parameters["value"].location,
            AbiLocation::Stack(8)
        );
        assert_eq!(signature.parameters["value"].pointee, Some("Int64".into()));
        assert_eq!(signature.parameters["text"].location, AbiLocation::Stack(0));
        assert!(!signature.register_only);
        assert!(signature.declaration.contains("Value@<^8>"));
        Ok(())
    }

    #[test]
    fn stdcall_untyped_buffers_and_pointer_outputs_have_complete_physical_abi() -> Result<()> {
        let mut compiler = compiler("unit X; interface
            function CreateDIBSection(DC: Cardinal; const BitmapInfo; Usage: Cardinal;
                var Bits: Pointer; Section: Cardinal; Offset: Cardinal): Cardinal; stdcall; // @addr $1000
            implementation end.")?;
        let decl = compiler
            .decls
            .iter()
            .find(|d| d.name == "CreateDIBSection")
            .unwrap()
            .clone();
        let signature = compiler.native_prototype(&decl)?.unwrap();
        for (index, name) in ["dc", "bitmapinfo", "usage", "bits", "section", "offset"]
            .into_iter()
            .enumerate()
        {
            assert_eq!(
                signature.parameters[name].location,
                AbiLocation::Stack(index as i64 * 4)
            );
        }
        assert_eq!(
            signature.parameters["bitmapinfo"].pointee,
            Some(TypeExpr::Untyped)
        );
        assert_eq!(signature.parameters["bits"].pointee, Some("Pointer".into()));
        assert_eq!(
            signature.declaration,
            "unsigned __int32 __stdcall CreateDIBSection(unsigned __int32 DC, void *BitmapInfo, unsigned __int32 Usage, void * *Bits, unsigned __int32 Section, unsigned __int32 Offset);"
        );
        Ok(())
    }

    #[test]
    fn annotated_abi_is_parsed_only_at_the_external_boundary() -> Result<()> {
        let mut compiler = compiler(
            "unit X; interface
            type TBits = set of 0..63;
            procedure Pass(Bits: TBits; Name: Pointer); // @addr $1000
            implementation end.",
        )?;
        let mut decl = compiler
            .decls
            .iter()
            .find(|d| d.name == "Pass")
            .unwrap()
            .clone();
        decl.meta.ida = Some("void __usercall $name(TBits *Bits@<eax>, void *Name@<^4>)".into());
        let signature = compiler.native_prototype(&decl)?.unwrap();
        assert_eq!(
            signature.parameters["bits"].location,
            AbiLocation::Register("eax".into())
        );
        assert_eq!(signature.parameters["bits"].pointee, Some("tbits".into()));
        assert_eq!(
            signature.stack_arguments(),
            BTreeMap::from([("name".into(), 4)])
        );
        assert!(!signature.register_only);
        Ok(())
    }

    #[test]
    fn qualified_pointer_alias_uses_its_declaring_unit() -> Result<()> {
        let mut declarations = Vec::new();
        for unit in ["System", "Other"] {
            let src = format!("unit {unit}; interface type PByte = ^Byte; implementation end.");
            declarations.extend(
                Parser::new(&src, &format!("{unit}.pas"), true, None)?
                    .document(false)?
                    .children
                    .into_iter()
                    .filter_map(|n| n.declaration),
            );
        }
        let mut c = Compiler::new(declarations)?;
        assert_eq!(c.lookup("SYSTEM.Pbyte")?.source_unit(), "System");
        assert_eq!(c.lookup("Other.PByte")?.source_unit(), "Other");
        assert!(c.lookup("Missing.PByte").is_err());
        assert_eq!(c.size(&"System.PByte".into())?, 4);
        Ok(())
    }

    #[test]
    fn source_member_order_keeps_override_slots_without_ordering_overrides() -> Result<()> {
        let text = "unit X; interface type\n\
            TBase = class // @size 4\n\
              procedure First; virtual; // @slot $00 @addr $1000\n\
              procedure Second; virtual; // @slot $04 @addr $1010\n\
            end;\n\
            TChild = class(TBase) // @size 4\n\
              procedure Added; virtual; // @slot $08 @addr $2000\n\
              procedure First; override; // @slot $00 @addr $2010\n\
              procedure Last; virtual; // @slot $0C @addr $2020\n\
              procedure Second; override; // @slot $04 @addr $2030\n\
            end; implementation end.";
        let mut c = compiler(text)?;
        c.source_member_order = true;
        let child = c.lookup("TChild")?;
        assert_eq!(c.layout(&child)?.size, Some(4));
        let slots = c.virtual_slots(&child)?;
        for (slot, name) in [
            (0, "TChild_First"),
            (4, "TChild_Second"),
            (8, "TChild_Added"),
            (12, "TChild_Last"),
        ] {
            assert_eq!(slots[&slot].name, name);
        }

        let mut bad_slot = compiler(&text.replace(
            "procedure First; override; // @slot $00",
            "procedure First; override; // @slot $04",
        ))?;
        bad_slot.source_member_order = true;
        let child = bad_slot.lookup("TChild")?;
        assert!(bad_slot.layout(&child).is_err());

        let mut bad_order = compiler(
            &text
                .replace(
                    "Added; virtual; // @slot $08",
                    "Added; virtual; // @slot $0C",
                )
                .replace("Last; virtual; // @slot $0C", "Last; virtual; // @slot $08"),
        )?;
        bad_order.source_member_order = true;
        let child = bad_order.lookup("TChild")?;
        assert!(bad_order.layout(&child).is_err());
        Ok(())
    }
    #[test]
    fn typed_files_have_descriptor_storage_and_keep_element_types() -> Result<()> {
        let mut c = compiler(
            "unit X; interface type TByteFile = file of Byte; TRawFile = file;\nprocedure ReadMap(var Input: TByteFile); // @addr $1000\nimplementation end.",
        )?;
        for (name, spelling) in [("TByteFile", "file of Byte"), ("TRawFile", "file")] {
            let d = c.lookup(name)?;
            let layout = c.layout(&d)?;
            assert_eq!(layout.size, Some(332));
            assert_eq!(layout.decl, format!("typedef unsigned __int8 {name}[332];"));
            assert_eq!(crate::pascal::render::spelling(&d.data.typ)?, spelling);
        }
        let routine = c
            .decls
            .iter()
            .find(|d| d.name == "ReadMap")
            .unwrap()
            .clone();
        assert_eq!(
            c.prototype(&routine)?.as_deref(),
            Some("void __usercall ReadMap(TByteFile *Input@<eax>);")
        );
        Ok(())
    }
    #[test]
    fn numeric_subranges_keep_bounds_storage_and_register_abi() -> Result<()> {
        let mut c = compiler(
            "unit X; interface type TPercent = 0..100; TByte = 0..255; TWord = 0..256; TSigned = -128..127; TSmall = -129..127; TCardinal = 0..$FFFFFFFF; TWide = -1..$FFFFFFFF;\nfunction Percent(A: TPercent; B: TSigned; C: TWord): TPercent; // @addr $1000\nimplementation end.",
        )?;
        for (name, size, ctype) in [
            ("TPercent", 1, "unsigned __int8"),
            ("TByte", 1, "unsigned __int8"),
            ("TWord", 2, "unsigned __int16"),
            ("TSigned", 1, "__int8"),
            ("TSmall", 2, "__int16"),
            ("TCardinal", 4, "unsigned __int32"),
            ("TWide", 8, "__int64"),
        ] {
            let d = c.lookup(name)?;
            let layout = c.layout(&d)?;
            assert_eq!(layout.size, Some(size));
            assert_eq!(layout.decl, format!("typedef {ctype} {name};"));
        }
        let percent = c.lookup("TPercent")?;
        assert_eq!(
            crate::pascal::render::spelling(&percent.data.typ)?,
            "0..100"
        );
        let routine = c
            .decls
            .iter()
            .find(|d| d.name == "Percent")
            .unwrap()
            .clone();
        assert_eq!(
            c.prototype(&routine)?.as_deref(),
            Some(
                "TPercent __usercall Percent@<al>(TPercent A@<al>, TSigned B@<dl>, TWord C@<cx>);"
            )
        );
        assert!(c.abi_type(&"TWide".into())? == AbiType::Wide);
        assert!(compiler("unit X; interface type Bad = 2..1; implementation end.").is_err());
        Ok(())
    }
    #[test]
    fn named_subrange_sets_preserve_storage_and_validate_aliases() -> Result<()> {
        let mut c = compiler(
            "unit X; interface type TKind = 0..39; TAlias = TKind;\n\
             TKinds = set of TAlias; // @size 5\nimplementation end.",
        )?;
        let kinds = c.lookup("TKinds")?;
        let layout = c.layout(&kinds)?;
        assert_eq!(layout.size, Some(5));
        assert_eq!(layout.decl, "typedef unsigned __int8 TKinds[5];");
        for declaration in [
            "TKind = 0..39; TKinds = set of TKind; // @size 4",
            "TKind = -1..7; TKinds = set of TKind; // @size 1",
            "TKind = 0..256; TKinds = set of TKind; // @size 33",
            "TKind = TAlias; TAlias = TKind; TKinds = set of TKind; // @size 5",
        ] {
            let mut bad = compiler(&format!(
                "unit X; interface type {declaration}\nimplementation end."
            ))?;
            let kinds = bad.lookup("TKinds")?;
            assert!(bad.layout(&kinds).is_err());
        }
        Ok(())
    }
    #[test]
    fn signed_enum_members_use_the_declared_storage_and_register_width() -> Result<()> {
        let make = |low: i64, high: i64, size: i64| {
            compiler(&format!(
                "unit X; interface type TCode = (first = {low}, next, last = {high}); // @size {size}\n\
                 function Echo(A: TCode): TCode; // @addr $1000\nimplementation end."
            ))
        };
        for (low, high, size, base, reg) in [
            (-1, 3, 1, "__int8", "al"),
            (-128, 127, 1, "__int8", "al"),
            (-32768, 32767, 2, "__int16", "ax"),
            (-1, 3, 4, "__int32", "eax"),
            (0, 255, 1, "unsigned __int8", "al"),
        ] {
            let mut c = make(low, high, size)?;
            let code = c.lookup("TCode")?;
            let layout = c.layout(&code)?;
            assert_eq!(layout.size, Some(size));
            assert_eq!(
                layout.decl,
                format!(
                    "enum TCode : {base} {{ first = {low}, next = {}, last = {high} }};",
                    low + 1
                )
            );
            let echo = c.decls.iter().find(|d| d.name == "Echo").unwrap().clone();
            assert_eq!(
                c.prototype(&echo)?,
                Some(format!("TCode __usercall Echo@<{reg}>(TCode A@<{reg}>);"))
            );
        }
        for (low, high, size) in [(-129, 3, 1), (-1, 128, 1), (0, 256, 1), (-1, 32768, 2)] {
            assert!(make(low, high, size)?.build().is_err());
        }
        Ok(())
    }
    #[test]
    fn anonymous_enum_set_preserves_delphi_members_and_ordinals() -> Result<()> {
        let mut c = compiler(
            "unit X; interface type TKeys = set of (shift, ctrl = 3, alt); // @size 1\nimplementation end.",
        )?;
        let keys = c.lookup("TKeys")?;
        assert_eq!(
            crate::pascal::render::spelling(&keys.data.typ)?,
            "set of (shift, ctrl = 3, alt)"
        );
        assert_eq!(
            c.layout(&keys)?.decl,
            "enum __bitmask TKeys : unsigned __int8 { TKeys_shift = 1, TKeys_ctrl = 8, TKeys_alt = 16 };"
        );
        Ok(())
    }

    #[test]
    fn enum_sets_use_bitmasks_or_their_dcc32_storage() -> Result<()> {
        let mut c = compiler(
            "unit X; interface type TKind = (kFirst = 0, kLast = 49); // @size 1\n\
             TKinds = set of TKind; // @size 7\n\
             TSmall = (sFirst = 0, sLast = 9); // @size 1\n\
             TSmalls = set of TSmall; // @size 2\n\
             implementation end.",
        )?;
        let kinds = c.lookup("TKinds")?;
        let layout = c.layout(&kinds)?;
        assert_eq!(layout.size, Some(7));
        assert_eq!(layout.decl, "typedef unsigned __int8 TKinds[7];");
        let smalls = c.lookup("TSmalls")?;
        assert!(
            c.layout(&smalls)?
                .decl
                .starts_with("enum __bitmask TSmalls : unsigned __int16")
        );
        let mut bad = compiler(
            "unit X; interface type TKind = (kFirst = 0, kLast = 49); // @size 1\n\
             TKinds = set of TKind; // @size 6\nimplementation end.",
        )?;
        let kinds = bad.lookup("TKinds")?;
        assert!(bad.layout(&kinds).is_err());
        let mut wide = compiler(
            "unit X; interface type TWide = (wFirst = 0, wLast = 300); // @size 2\n\
             TWides = set of TWide; // @size 38\nimplementation end.",
        )?;
        let wides = wide.lookup("TWides")?;
        assert!(wide.layout(&wides).is_err());
        Ok(())
    }
    #[test]
    fn ordinal_array_indices_preserve_bounds_layout_and_managed_slots() -> Result<()> {
        let mut c = compiler(
            "unit X; interface type TKind = (kFirst=2, kLast=4); // @size 1\n\
             TAlias = TKind; TRange = -1..1;\n\
             TNames = array[TAlias] of WideString;\n\
             TGrid = array[TRange, TKind] of Word;\n\
             TFlags = array[Boolean] of Byte; implementation end.",
        )?;
        let names = c.lookup("TNames")?;
        assert_eq!(c.array_bounds(&names.data.typ)?, (2, 4));
        assert_eq!(
            crate::pascal::render::spelling(&names.data.typ)?,
            "array[TAlias] of WideString"
        );
        assert_eq!(c.size(&"TNames".into())?, 12);
        assert_eq!(
            c.ctype(&names.data.typ, "Names")?,
            "unsigned __int16 * Names[3]"
        );
        assert_eq!(
            c.managed_storage(&"TNames".into())?,
            vec![
                (0, "widestring".into()),
                (4, "widestring".into()),
                (8, "widestring".into())
            ]
        );
        assert_eq!(c.size(&"TGrid".into())?, 18);
        assert_eq!(c.size(&"TFlags".into())?, 2);
        c.build()?;
        for text in [
            "unit X; interface type TBad = array[Single] of Byte; implementation end.",
            "unit X; interface type TA = TB; TB = TA; TBad = array[TA] of Byte; implementation end.",
            "unit X; interface type TBad = array[Missing] of Byte; implementation end.",
        ] {
            let mut invalid = compiler(text)?;
            assert!(invalid.size(&"TBad".into()).is_err());
        }
        Ok(())
    }
    #[test]
    fn enum_subrange_indices_keep_nonzero_bounds_and_reject_mixed_domains() -> Result<()> {
        let mut c = compiler(
            "unit X; interface type TKind = (kFirst=2, kMiddle=4, kLast=7); // @size 1\n\
             TOther = (oFirst, oLast); // @size 1\n\
             TBand = array[kFirst..kMiddle] of WideString; implementation end.",
        )?;
        let band = c.lookup("TBand")?;
        assert_eq!(c.array_bounds(&band.data.typ)?, (2, 4));
        assert_eq!(c.size(&"TBand".into())?, 12);
        assert_eq!(
            crate::pascal::render::spelling(&band.data.typ)?,
            "array[kFirst..kMiddle] of WideString"
        );
        assert_eq!(c.managed_storage(&"TBand".into())?.last().unwrap().0, 8);
        for (lower, upper) in [
            ("kLast", "kFirst"),
            ("kFirst", "oLast"),
            ("Missing", "kLast"),
        ] {
            assert!(c.resolve_ordinal_range(lower, upper).is_err());
        }
        c.build()?;
        Ok(())
    }
    #[test]
    fn named_enum_subranges_keep_storage_bounds_and_register_abi() -> Result<()> {
        // DCC32 18.5 with Z1 sizes subranges from their bounds, even when
        // the parent enum has four-byte storage.
        let mut c = compiler(
            "unit X; interface type TKind = (kFirst=0, kSecond=1, kStation=6, kLast=300); // @size 4\n\
             TSmall = kFirst..kSecond; TStations = kStation..kLast;\n\
             TAlias = TStations; TNames = array[TAlias] of WideString;\n\
             function Station(A: TSmall; B: TStations): TStations; // @addr $1000\n\
             implementation end.",
        )?;
        assert_eq!(c.size(&"TSmall".into())?, 1);
        assert_eq!(c.size(&"TStations".into())?, 2);
        let stations = c.lookup("TStations")?;
        assert_eq!(
            crate::pascal::render::spelling(&stations.data.typ)?,
            "kStation..kLast"
        );
        assert_eq!(
            c.layout(&stations)?.decl,
            "typedef unsigned __int16 TStations;"
        );
        let names = c.lookup("TNames")?;
        assert_eq!(c.array_bounds(&names.data.typ)?, (6, 300));
        assert_eq!(c.size(&"TNames".into())?, 295 * 4);
        assert_eq!(c.managed_storage(&"TNames".into())?.len(), 295);
        let routine = c
            .decls
            .iter()
            .find(|d| d.name == "Station")
            .unwrap()
            .clone();
        assert_eq!(
            c.prototype(&routine)?.as_deref(),
            Some("TStations __usercall Station@<ax>(TSmall A@<al>, TStations B@<dx>);")
        );
        c.build()?;
        for bounds in ["kSecond..kFirst", "kFirst..other", "missing..kSecond"] {
            let mut invalid = compiler(&format!(
                "unit X; interface type TKind = (kFirst, kSecond); // @size 1\n\
                 TOther = (other); // @size 1\n\
                 TBad = {bounds}; implementation end."
            ))?;
            assert!(invalid.size(&"TBad".into()).is_err());
        }
        Ok(())
    }
    #[test]
    fn enum_constant_aliases_preserve_array_bounds_and_domains() -> Result<()> {
        let mut c = compiler(
            "unit X; interface type TKind = (kFirst=2, kLast=4); // @size 1\n\
             TOther = (oFirst, oLast); // @size 1\n\
             const First = kFirst; Last = kLast; Chained = FIRST; Other = oLast;\n\
             CycleA = CycleB; CycleB = CycleA; Stored: TKind = kFirst;\n\
             type TBand = array[Chained..Last] of WideString; implementation end.",
        )?;
        let band = c.lookup("TBand")?;
        assert_eq!(c.array_bounds(&band.data.typ)?, (2, 4));
        assert_eq!(c.size(&"TBand".into())?, 12);
        assert_eq!(c.managed_storage(&"TBand".into())?.last().unwrap().0, 8);
        assert_eq!(
            crate::pascal::render::spelling(&band.data.typ)?,
            "array[Chained..Last] of WideString"
        );
        for (lower, upper) in [
            ("Last", "First"),
            ("First", "Other"),
            ("CycleA", "Last"),
            ("Stored", "Last"),
        ] {
            assert!(c.resolve_ordinal_range(lower, upper).is_err());
        }
        Ok(())
    }
    #[test]
    fn integer_constant_bounds_preserve_spelling_storage_and_managed_arrays() -> Result<()> {
        let mut c = compiler(
            "unit X; interface const First = 1; Last = $18; AliasFirst = FIRST;\n\
             Negative = -2; Positive = +2; Fraction = 1.5; Stored: Integer = 1;\n\
             type TKind = (kFirst, kLast); // @size 1\n\
             THealth = AliasFirst..Last; TNames = array[AliasFirst..Last] of WideString;\n\
             TSigned = Negative..Positive; implementation end.",
        )?;
        let names = c.lookup("TNames")?;
        assert_eq!(c.array_bounds(&names.data.typ)?, (1, 24));
        assert_eq!(c.size(&"TNames".into())?, 24 * 4);
        assert_eq!(
            c.managed_storage(&"TNames".into())?.last().unwrap().0,
            23 * 4
        );
        assert_eq!(
            crate::pascal::render::spelling(&names.data.typ)?,
            "array[AliasFirst..Last] of WideString"
        );
        assert_eq!(c.size(&"THealth".into())?, 1);
        let signed = c.lookup("TSigned")?;
        assert_eq!(c.layout(&signed)?.decl, "typedef __int8 TSigned;");
        assert_eq!(
            c.resolve_ordinal_range("AliasFirst", "Last")?,
            (None, 1, 24)
        );
        for (lower, upper) in [
            ("Last", "First"),
            ("First", "kLast"),
            ("kFirst", "Last"),
            ("First", "Fraction"),
            ("Stored", "Last"),
        ] {
            assert!(c.resolve_ordinal_range(lower, upper).is_err());
        }
        c.build()?;
        Ok(())
    }
    #[test]
    fn stack_conventions_pass_small_fixed_arrays_inline_and_large_ones_by_address() -> Result<()> {
        for abi in ["cdecl", "stdcall"] {
            let mut c = compiler(&format!(
                "unit X; interface type TS = array[1..3] of Byte; TL = array[1..5] of Byte; TA = TL;\n\
                 procedure Work(S: TS; Large: TA; Tail: Integer); {abi}; // @addr $1000\nimplementation end."
            ))?;
            let routine = c.decls.iter().find(|d| d.name == "Work").unwrap().clone();
            let prototype = c.native_prototype(&routine)?.unwrap();
            assert_eq!(
                prototype.declaration,
                format!("void __{abi} Work(unsigned __int32 S, TA *Large, __int32 Tail);")
            );
            assert_eq!(prototype.stack_arguments()["tail"], 8);
        }
        Ok(())
    }
    #[test]
    fn conventional_stack_arguments_use_lowered_delphi_types() -> Result<()> {
        for abi in ["cdecl", "stdcall"] {
            let mut c = compiler(&format!(
                "unit X; interface type PChar = ^Char;\nprocedure Open(Flags: Byte; Size: Double; var ID: Int64; Name: PChar); {abi}; // @addr $1000\nimplementation end."
            ))?;
            let decl = c.decls.iter().find(|d| d.name == "Open").unwrap().clone();
            let signature = c.native_prototype(&decl)?.unwrap();
            assert_eq!(
                signature.stack_arguments(),
                [("flags", 0), ("size", 4), ("id", 12), ("name", 16)]
                    .map(|(name, offset)| (name.to_owned(), offset))
                    .into()
            );
        }
        Ok(())
    }
    #[test]
    fn cdecl_record_results_follow_delphi_register_and_hidden_storage_rules() -> Result<()> {
        // Verified with compile-only Delphi 7 probes for these record sizes.
        for size in [1, 2, 3, 4, 5, 7, 8, 12] {
            let mut c = compiler(&format!(
                "unit X; interface type TRecord = packed record // @size {size}\n\
                 Data: array[0..{}] of Byte; // @offset 0\n\
                 end; TAlias = TRecord;\n\
                 function Fetch(Index: Integer; Tag: Int64): TAlias; cdecl; // @addr $1000\n\
                 var OnFetch: function(Index: Integer; Tag: Int64): TAlias; cdecl; // @addr $2000\n\
                 implementation end.",
                size - 1
            ))?;
            let routine = c.decls.iter().find(|d| d.name == "Fetch").unwrap().clone();
            let signature = c.native_prototype(&routine)?.unwrap();
            let (result, arguments, offsets) = if [1, 2, 4].contains(&size) {
                (
                    "TAlias",
                    "__int32 Index, __int64 Tag",
                    vec![("index", 0), ("tag", 4)],
                )
            } else {
                (
                    "void",
                    "TAlias *Result, __int32 Index, __int64 Tag",
                    vec![("result", 0), ("index", 4), ("tag", 8)],
                )
            };
            assert_eq!(
                signature.declaration,
                format!("{result} __cdecl Fetch({arguments});")
            );
            assert_eq!(
                signature.stack_arguments(),
                offsets
                    .into_iter()
                    .map(|(name, offset)| (name.to_owned(), offset))
                    .collect()
            );
            let callback = c
                .decls
                .iter()
                .find(|d| d.name == "OnFetch")
                .unwrap()
                .clone();
            assert_eq!(
                c.callable_stack_arguments(&callback, callback.data.typ.callable().unwrap())?,
                signature.stack_arguments()
            );
            assert_eq!(
                c.build()?["globals"][0]["decl"],
                format!("{result} (__cdecl *OnFetch)({arguments});")
            );
        }
        Ok(())
    }
    #[test]
    fn managed_record_results_use_hidden_storage_even_at_register_size() -> Result<()> {
        // Delphi 7 probes confirm a single managed pointer still needs a result
        // destination: EDX after Index in EAX, or the first cdecl stack slot.
        for abi in ["register", "cdecl"] {
            for (field_type, result_type, size) in [
                ("AnsiString", "TRecord", 4),
                ("AnsiString", "TAlias", 4),
                ("WideString", "TAlias", 4),
                ("AnsiString", "TAlias", 8),
            ] {
                let tail = if size == 8 {
                    "Tail: Integer; // @offset 4\n"
                } else {
                    ""
                };
                let mut c = compiler(&format!(
                    "unit X; interface type TRecord = record // @size {size}\n\
                     Text: {field_type}; // @offset 0\n\
                     {tail}end; TAlias = TRecord;\n\
                     function Fetch(Index: Integer): {result_type}; {abi}; // @addr $1000\n\
                     var OnFetch: function(Index: Integer): {result_type}; {abi}; // @addr $2000\n\
                     implementation end."
                ))?;
                let (convention, arguments) = if abi == "register" {
                    (
                        "__usercall",
                        format!("__int32 Index@<eax>, {result_type} *Result@<edx>"),
                    )
                } else {
                    ("__cdecl", format!("{result_type} *Result, __int32 Index"))
                };
                let routine = c.decls.iter().find(|d| d.name == "Fetch").unwrap().clone();
                let signature = c.native_prototype(&routine)?.unwrap();
                assert_eq!(
                    signature.declaration,
                    format!("void {convention} Fetch({arguments});")
                );
                let expected_offsets = if abi == "cdecl" {
                    [("result".into(), 0), ("index".into(), 4)].into()
                } else {
                    BTreeMap::new()
                };
                assert_eq!(signature.stack_arguments(), expected_offsets);
                let callback = c
                    .decls
                    .iter()
                    .find(|d| d.name == "OnFetch")
                    .unwrap()
                    .clone();
                assert_eq!(
                    c.callable_stack_arguments(&callback, callback.data.typ.callable().unwrap())?,
                    expected_offsets
                );
                assert_eq!(
                    c.build()?["globals"][0]["decl"],
                    format!("void ({convention} *OnFetch)({arguments});")
                );
            }
        }
        Ok(())
    }
    #[test]
    fn unsupported_callback_results_keep_the_enclosing_declaration() -> Result<()> {
        for (abi, result) in [
            ("cdecl", "TText"),
            ("cdecl", "Variant"),
            ("cdecl", "AnsiString"),
            ("stdcall", "TRecord"),
        ] {
            let mut c = compiler(&format!(
                "unit X; interface type TRecord = packed record // @size 8\n\
                 Data: array[0..7] of Byte; // @offset 0\n\
                 end; TText = string[31];\n\
                 var OnFetch: function: {result}; {abi}; // @addr $1000\n\
                 implementation end."
            ))?;
            let error = format!("{:#}", c.build().unwrap_err());
            assert!(error.contains("X.pas:"), "{error}");
            assert!(error.contains("(OnFetch)"), "{error}");
            assert!(
                error.contains("hidden/complex return ABI; use @ida"),
                "{error}"
            );
        }
        Ok(())
    }
    #[test]
    fn register_and_stack_abi() -> Result<()> {
        let mut c = compiler(
            "unit X; interface function Work(A: Byte; B: Word; C: Integer; D: Integer): Integer; // @addr $1000\n implementation end.",
        )?;
        let d = c.decls[0].clone();
        assert_eq!(
            c.prototype(&d)?.as_deref(),
            Some(
                "__int32 __userpurge Work@<eax>(unsigned __int8 A@<al>, unsigned __int16 B@<dx>, __int32 C@<ecx>, __int32 D@<^0>);"
            )
        );
        Ok(())
    }
    #[test]
    fn implicit_arguments_and_aggregate_abi() -> Result<()> {
        // Locations checked against compile-only DCC32 18.5 probes, including
        // small records, which do not all use the large-record pointer ABI.
        let mut c = compiler(
            r#"unit X; interface
type
  TPair = record // @size 8
    A: Integer; // @offset 0
    B: Integer; // @offset 4
  end;
  TSmall = packed record // @size 3
    A: array[0..2] of Byte; // @offset 0
  end;
  TWordRecord = record // @size 2
    A: Word; // @offset 0
  end;
  TBytes = array of Byte;
  TBytesAlias = TBytes;
  IFoo = interface;
  TProbe = class // @size 4
    constructor Create(A: Integer; B: Double; C: Integer); // @addr $1000
    destructor Destroy; // @addr $1010
    function Pair(A: Integer): TPair; // @addr $1020
  end;
function Text(A, B, C, D: Integer): WideString; // @addr $1030
function Bytes(A: Integer): TBytesAlias; // @addr $1040
function Intf(A: IFoo): IFoo; // @addr $1050
function Small(A: TSmall; B: Integer): TSmall; // @addr $1060
function WordRecord(A: TWordRecord): TWordRecord; // @addr $1070
procedure Records(A: TPair; B: Integer; C: TPair; D: Integer); // @addr $1080
procedure Reals(A: Integer; B: Single; C: Integer; D: Double; E: Integer; F: Extended; G: Integer); // @addr $1090
procedure ConstReals(const A: Double; const B: Int64; C: Integer); // @addr $10A0
function RealResult: Extended; // @addr $10B0
implementation end."#,
        )?;
        for (name, expected) in [
            (
                "TProbe_Create",
                "TProbe * __userpurge TProbe_Create@<eax>(void * SelfOrClass@<eax>, unsigned __int8 Allocate@<dl>, __int32 A@<ecx>, double B@<^4>, __int32 C@<^0>);",
            ),
            (
                "TProbe_Destroy",
                "void __usercall TProbe_Destroy(TProbe *Self@<eax>, __int8 DestroyFlags@<dl>);",
            ),
            (
                "TProbe_Pair",
                "void __usercall TProbe_Pair(TProbe *Self@<eax>, __int32 A@<edx>, TPair *Result@<ecx>);",
            ),
            (
                "Text",
                "void __userpurge Text(__int32 A@<eax>, __int32 B@<edx>, __int32 C@<ecx>, __int32 D@<^4>, unsigned __int16 * *Result@<^0>);",
            ),
            (
                "Bytes",
                "void __usercall Bytes(__int32 A@<eax>, TBytesAlias *Result@<edx>);",
            ),
            (
                "Intf",
                "void __usercall Intf(IFoo *A@<eax>, IFoo **Result@<edx>);",
            ),
            (
                "Small",
                "void __userpurge Small(TSmall A@<^0>, __int32 B@<eax>, TSmall *Result@<edx>);",
            ),
            (
                "WordRecord",
                "TWordRecord __usercall WordRecord@<ax>(TWordRecord A@<ax>);",
            ),
            (
                "Records",
                "void __userpurge Records(TPair *A@<eax>, __int32 B@<edx>, TPair *C@<ecx>, __int32 D@<^0>);",
            ),
            (
                "Reals",
                "void __userpurge Reals(__int32 A@<eax>, float B@<^24>, __int32 C@<edx>, double D@<^16>, __int32 E@<ecx>, _TBYTE F@<^4>, __int32 G@<^0>);",
            ),
            (
                "ConstReals",
                "void __userpurge ConstReals(double A@<^8>, __int64 B@<^0>, __int32 C@<eax>);",
            ),
            ("RealResult", "double __usercall RealResult@<st0>(void);"),
        ] {
            let d = c.decls.iter().find(|d| d.name == name).unwrap().clone();
            assert_eq!(c.prototype(&d)?.as_deref(), Some(expected), "{name}");
        }
        let mut nested = c.decls.iter().find(|d| d.name == "Text").unwrap().clone();
        nested.name = "NestedText".into();
        nested.data.nested = true;
        let p = c.native_prototype(&nested)?.unwrap();
        assert_eq!(p.stack_pop, Some(8));
        assert_eq!(
            p.declaration,
            "void __userpurge NestedText(__int32 A@<eax>, __int32 B@<edx>, __int32 C@<ecx>, __int32 D@<^4>, unsigned __int16 * *Result@<^0>, void *ParentFrame@<^8>);"
        );
        Ok(())
    }
    #[test]
    fn overlapping_fields_and_globals_are_rejected() {
        for text in [
            "unit X; interface type R = record A: Integer; // @offset 0\n B: Integer; // @offset 2\n end; // @size 8\n implementation end.",
            "unit X; interface var A: Integer; // @addr $1000\n B: Integer; // @addr $1002\n implementation end.",
            "unit X; interface function F: Integer; // @addr $1000 @ida \"int __usercall $name(void);\"\n implementation end.",
        ] {
            assert!(
                compiler(text).and_then(|mut c| c.build()).is_err(),
                "{text}"
            );
        }
    }
}
