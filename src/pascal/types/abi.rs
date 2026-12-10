use crate::pascal::model::DeclKind;
static USERCALL_HEAD: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
    regex::Regex::new(r"(?s)^\s*(.+?)\s*__(?:usercall|userpurge)\s+(\w+)\s*(@<[^>]+>)?\s*\(")
        .unwrap()
});
static SCALAR_RESULT: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
    regex::Regex::new(r"^(?:(?:signed|unsigned|long|short)\s+)*(?:bool|char|int|long|short|float|double|__int(?:8|16|32|64))$").unwrap()
});
static COUNTED_STACK: std::sync::LazyLock<regex::Regex> =
    std::sync::LazyLock::new(|| regex::Regex::new(r"^(\w+)\s*:\s*(\w+)(?::(caller))?$").unwrap());
static VARIADIC_TAIL: std::sync::LazyLock<regex::Regex> =
    std::sync::LazyLock::new(|| regex::Regex::new(r",\s*\.\.\.\s*\);$").unwrap());
static VMT_HEAD: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
    regex::Regex::new(r"\b(__(?:usercall|userpurge|cdecl|stdcall|fastcall|thiscall))\s+(\w+)\b")
        .unwrap()
});
use super::*;

/// A parameter's location before the return address is pushed by CALL.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AbiLocation {
    Register(String),
    Stack(i64),
}

impl std::fmt::Display for AbiLocation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Register(name) => f.write_str(name),
            Self::Stack(offset) => write!(f, "^{offset}"),
        }
    }
}

#[derive(Clone, Debug)]
pub struct AbiParameter {
    pub location: AbiLocation,
    /// The source type passed by address after Delphi ABI lowering.
    pub pointee: Option<TypeExpr>,
}

#[derive(Clone)]
pub struct AbiSignature {
    pub declaration: String,
    pub parameters: BTreeMap<String, AbiParameter>,
    pub register_only: bool,
    // Nested register routines leave the parent frame for the caller to pop.
    pub stack_pop: Option<i64>,
}

impl AbiSignature {
    pub fn stack_arguments(&self) -> BTreeMap<String, i64> {
        self.parameters
            .iter()
            .filter_map(|(name, parameter)| match parameter.location {
                AbiLocation::Stack(offset) => Some((name.clone(), offset)),
                AbiLocation::Register(_) => None,
            })
            .collect()
    }

    /// Explicit IDA annotations are the text boundary; generated signatures
    /// already carry their locations and never pass through this parser.
    fn annotated(declaration: String) -> Self {
        static ARGUMENT: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
            regex::Regex::new(r"(?i)\b(\w+)@<(eax|edx|ecx|\^\d+)>").unwrap()
        });
        static POINTER: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
            regex::Regex::new(r"(?i)\b(\w+)\s*\*\s*(\w+)@<(eax|edx|ecx|\^\d+)>").unwrap()
        });
        let mut parameters: BTreeMap<_, _> = ARGUMENT
            .captures_iter(&declaration)
            .filter_map(|m| {
                let location = if let Some(offset) = m[2].strip_prefix('^') {
                    AbiLocation::Stack(offset.parse().ok()?)
                } else {
                    AbiLocation::Register(m[2].to_lowercase())
                };
                Some((
                    m[1].to_lowercase(),
                    AbiParameter {
                        location,
                        pointee: None,
                    },
                ))
            })
            .collect();
        for m in POINTER.captures_iter(&declaration) {
            if let Some(parameter) = parameters.get_mut(&m[2].to_lowercase()) {
                parameter.pointee = Some(TypeExpr::Named(m[1].to_lowercase()));
            }
        }
        Self {
            register_only: declaration.contains("__usercall")
                && !declaration.contains("@<^")
                && !declaration.contains("..."),
            declaration,
            parameters,
            stack_pop: None,
        }
    }
}

impl Compiler {
    pub fn prototype(&mut self, d: &Decl) -> Result<Option<String>> {
        Ok(self.native_prototype(d)?.map(|p| p.declaration))
    }
    pub fn native_prototype(&mut self, d: &Decl) -> Result<Option<AbiSignature>> {
        if let Some(value) = self.prototypes.get(&d.name) {
            return Ok(value.clone());
        }
        let value = self.prototype_raw(d, None)?;
        self.prototypes.insert(d.name.clone(), value.clone());
        Ok(value)
    }
    pub(crate) fn callable_stack_arguments(
        &mut self,
        variable: &Decl,
        signature: &Callable,
    ) -> Result<BTreeMap<String, i64>> {
        let routine = signature.procedure(&variable.name, &variable.source, false);
        Ok(self
            .prototype_raw(&routine, None)?
            .map(|p| p.stack_arguments())
            .unwrap_or_default())
    }

    pub(super) fn prototype_raw(
        &mut self,
        d: &Decl,
        pointer_name: Option<&str>,
    ) -> Result<Option<AbiSignature>> {
        let declarator = |convention: &str| match pointer_name {
            Some(name) => format!("({convention} *{name})"),
            None => format!("{convention} {}", d.name),
        };
        let mut source_params = d.data.params.as_slice().to_vec();
        let owner = d.data.owner.as_deref().unwrap_or_default();
        if !owner.is_empty() {
            ensure!(
                !source_params
                    .iter()
                    .any(|p| p.name.eq_ignore_ascii_case("self")),
                "{}: Self is implicit in methods",
                d.source
            );
            let typ = if d.data.class_method {
                TypeExpr::ClassRef(owner.into())
            } else {
                owner.into()
            };
            let mode = if self.lookup(owner).is_ok_and(|d| d.data.value_object) {
                "var"
            } else {
                "value"
            };
            source_params.insert(0, Parameter::implicit("Self", typ, mode));
        }
        if d.meta.nameonly {
            ensure!(d.meta.calls.is_empty(), "@calls requires a typed routine");
            ensure!(
                d.data.abi.is_none() && d.meta.ida.is_none(),
                "@nameonly cannot be combined with a calling convention or @ida"
            );
            return Ok(None);
        }
        if let Some(ida) = d.meta.ida.as_deref() {
            let text = ida.replace("$name", &d.name);
            ensure!(
                text.contains(&d.name),
                "{}: @ida prototype must contain $name or its qualified name",
                d.name
            );
            let regex = &*USERCALL_HEAD;
            if let Some(head) = regex.captures(&text)
                && head[2] == d.name
                && head.get(3).is_none()
            {
                let result = head[1].trim();
                let scalar = SCALAR_RESULT.is_match(result);
                ensure!(
                    !scalar && !result.contains('*'),
                    "{}: non-void @ida usercall/userpurge return needs an explicit location after the routine name",
                    d.name
                );
            }
            return Ok(Some(AbiSignature::annotated(format!(
                "{};",
                text.trim_end_matches(';')
            ))));
        }
        let abi = match d.data.abi.as_deref().unwrap_or_default() {
            "" => "register",
            s => s,
        };
        ensure!(
            owner.is_empty() || matches!(abi, "register" | "stdcall") || d.data.interface_method,
            "{}: non-register method ABI needs @ida",
            d.name
        );
        let nested = d.data.nested;
        ensure!(
            !nested || abi == "register",
            "{}: non-register nested ABI needs @ida",
            d.name
        );
        let constructor = d.data.routine_kind.as_deref().unwrap_or_default() == "constructor";
        let destructor = d.data.routine_kind.as_deref().unwrap_or_default() == "destructor";
        if constructor || destructor {
            ensure!(
                !owner.is_empty() && abi == "register",
                "{}: constructor/destructor ABI needs a register method",
                d.name
            );
            if constructor {
                source_params[0] = Parameter::implicit("SelfOrClass", "Pointer".into(), "value");
            }
            source_params.insert(
                1,
                if constructor {
                    Parameter::implicit("Allocate", "Byte".into(), "value")
                } else {
                    Parameter::implicit("DestroyFlags", "ShortInt".into(), "value")
                },
            );
        }
        let mut params = Vec::<(String, TypeExpr)>::new();
        for p in source_params {
            let mut typ = p.typ;
            let mode = p.mode.as_str();
            let name = p.name.as_str();
            if let TypeExpr::OpenArray(element) = typ {
                ensure!(
                    matches!(mode, "value" | "const") && abi == "register",
                    "{}: unsupported open array ABI; use @ida",
                    d.name
                );
                let element = if element.named() == Some("const") {
                    "TVarRec".into()
                } else {
                    *element
                };
                params.push((name.into(), TypeExpr::Pointer(Box::new(element))));
                params.push((format!("{name}_high"), "Integer".into()));
            } else {
                let mut class = self.abi_type(&typ)?;
                if matches!(abi, "cdecl" | "stdcall")
                    && mode == "value"
                    && class == AbiType::FixedArray
                {
                    // DCC packs up to four bytes into one stack slot. Larger
                    // arrays arrive by address and are copied by the callee.
                    class = AbiType::Ordinary;
                    typ = match self.size(&typ)? {
                        1 => "Byte".into(),
                        2 => "Word".into(),
                        3 | 4 => "LongWord".into(),
                        _ => TypeExpr::Pointer(Box::new(typ)),
                    };
                } else if matches!(mode, "var" | "out")
                    || mode == "const"
                        && (typ.is_untyped()
                            || matches!(class, AbiType::Record | AbiType::FixedArray)
                                && ![1, 2, 4].contains(&self.size(&typ)?))
                    || abi == "register"
                        && mode == "value"
                        && class.record()
                        && self.size(&typ)? > 4
                {
                    class = AbiType::Ordinary;
                    typ = TypeExpr::Pointer(Box::new(typ));
                }
                let stack_value = matches!(abi, "cdecl" | "stdcall" | "pascal")
                    && matches!(mode, "value" | "const")
                    && matches!(class, AbiType::Float | AbiType::Wide)
                    || matches!(abi, "cdecl" | "stdcall") && mode == "value" && class.record()
                    || abi == "register"
                        && matches!(mode, "value" | "const")
                        && (matches!(class, AbiType::Method | AbiType::Float | AbiType::Wide)
                            || class.record());
                ensure!(
                    self.scalar(&typ)? || stack_value,
                    "{}: complex native parameter; use @ida",
                    d.name
                );
                params.push((name.into(), typ));
            }
        }
        let mut ret = if constructor {
            owner.into()
        } else {
            d.data.result.clone()
        };
        let return_class = self.abi_type(&ret)?;
        let record_return = return_class.record();
        let cdecl_record_return = abi == "cdecl" && return_class == AbiType::Record;
        let hidden_record_return = (abi == "register" || cdecl_record_return)
            && record_return
            && (![1, 2, 4].contains(&self.size(&ret)?) || !self.managed_storage(&ret)?.is_empty());
        if abi == "register" && (return_class.managed() || hidden_record_return) {
            params.push(("Result".into(), TypeExpr::Pointer(Box::new(ret))));
            ret = TypeExpr::Untyped;
        } else if cdecl_record_return && hidden_record_return {
            // Delphi 7 returns unmanaged 1/2/4-byte cdecl records in AL/AX/EAX.
            // Other records use a leading destination pointer, removed by the
            // caller with explicit arguments (also seen in native TSteamID calls).
            params.insert(0, ("Result".into(), TypeExpr::Pointer(Box::new(ret))));
            ret = TypeExpr::Untyped;
        }
        let float_return = return_class == AbiType::Float;
        let wide_return = return_class == AbiType::Wide;
        ensure!(
            ret.is_untyped()
                || ((self.scalar(&ret)?
                    || float_return
                    || wide_return
                    || abi == "register" && record_return
                    || cdecl_record_return)
                    && !return_class.managed()),
            "{}: hidden/complex return ABI; use @ida",
            d.name
        );
        // Hex-Rays represents x87 registers as doubles, including Extended results.
        let result = if float_return && self.size(&ret)? == 10 {
            "double".into()
        } else {
            self.ctype(&ret, "")?
        };
        let mut names: BTreeSet<_> = params.iter().map(|(n, _)| n.to_lowercase()).collect();
        ensure!(
            names.len() == params.len() && (!nested || names.insert("parentframe".into())),
            "duplicate parameter after implicit-argument expansion"
        );
        if abi == "register" {
            let registers = [
                ["al", "ax", "eax"],
                ["dl", "dx", "edx"],
                ["cl", "cx", "ecx"],
            ];
            let mut locations = BTreeMap::new();
            let mut stack = Vec::new();
            let mut next = 0;
            for (index, (_, typ)) in params.iter().enumerate() {
                let size = self.size(typ)?;
                let class = self.abi_type(typ)?;
                ensure!(
                    [1, 2, 4].contains(&size)
                        || matches!(class, AbiType::Wide | AbiType::Method | AbiType::Float)
                        || class.record(),
                    "{}: complex native parameter; use @ida",
                    d.name
                );
                if [1, 2, 4].contains(&size) && class != AbiType::Float && next < 3 {
                    locations.insert(
                        index,
                        AbiLocation::Register(
                            registers[next][match size {
                                1 => 0,
                                2 => 1,
                                _ => 2,
                            }]
                            .to_owned(),
                        ),
                    );
                    next += 1;
                } else {
                    stack.push((index, (size + 3) & !3));
                }
            }
            let mut offset = 0;
            for &(index, size) in stack.iter().rev() {
                locations.insert(index, AbiLocation::Stack(offset));
                offset += size;
            }
            let mut args = Vec::new();
            for (index, (name, typ)) in params.iter().enumerate() {
                args.push(self.ctype(typ, &format!("{name}@<{}>", locations[&index]))?);
            }
            if nested {
                args.push(format!("void *ParentFrame@<^{offset}>"));
            }
            let mut location = String::new();
            if !ret.is_untyped() {
                let loc = if float_return {
                    "st0"
                } else if wide_return {
                    "edx:eax"
                } else {
                    match self.size(&ret)? {
                        1 => "al",
                        2 => "ax",
                        4 => "eax",
                        _ => bail!("{}: hidden/complex return ABI; use @ida", d.name),
                    }
                };
                location = format!("@<{loc}>");
            }
            let convention = if stack.is_empty() {
                "__usercall"
            } else {
                "__userpurge"
            };
            let mut parameters: BTreeMap<_, _> = params
                .iter()
                .enumerate()
                .map(|(index, (name, typ))| {
                    (
                        name.to_lowercase(),
                        AbiParameter {
                            location: locations[&index].clone(),
                            pointee: typ.pointee().cloned(),
                        },
                    )
                })
                .collect();
            if nested {
                parameters.insert(
                    "parentframe".into(),
                    AbiParameter {
                        location: AbiLocation::Stack(offset),
                        pointee: Some(TypeExpr::Untyped),
                    },
                );
            }
            return Ok(Some(AbiSignature {
                declaration: format!(
                    "{result} {}{location}({});",
                    declarator(convention),
                    if args.is_empty() {
                        "void".into()
                    } else {
                        args.join(", ")
                    }
                ),
                stack_pop: nested.then_some(offset),
                register_only: stack.is_empty() && !nested,
                parameters,
            }));
        }
        // IDA's standard convention spelling omits the stack offsets. Use the
        // ABI-lowered types here, including implicit Self and reference parameters.
        let mut parameters = BTreeMap::new();
        if matches!(abi, "cdecl" | "stdcall" | "pascal") {
            let ordered: Vec<_> = if abi == "pascal" {
                params.iter().rev().collect()
            } else {
                params.iter().collect()
            };
            let mut offset = 0;
            for (name, typ) in ordered {
                parameters.insert(
                    name.to_lowercase(),
                    AbiParameter {
                        location: AbiLocation::Stack(offset),
                        pointee: typ.pointee().cloned(),
                    },
                );
                offset += (self.size(typ)? + 3) & !3;
            }
        }
        let args = params
            .iter()
            .map(|(name, typ)| self.ctype(typ, name))
            .collect::<Result<Vec<_>>>()?;
        Ok(Some(AbiSignature {
            declaration: format!(
                "{result} {}({});",
                declarator(&format!("__{abi}")),
                if args.is_empty() {
                    "void".into()
                } else {
                    args.join(", ")
                }
            ),
            stack_pop: None,
            parameters,
            register_only: false,
        }))
    }
    pub fn counted_stack(&mut self, d: &Decl, prototype: Option<&str>) -> Result<Value> {
        let spec = &*COUNTED_STACK;
        let captures = spec
            .captures(d.meta.countedstack.as_deref().unwrap_or(""))
            .context("@countedstack needs CountParameter:ElementType[:caller]")?;
        let prototype = prototype.context("@countedstack requires a typed routine")?;
        ensure!(d.meta.calls.is_empty(), "@countedstack cannot have @calls");
        let count = d
            .data
            .params
            .as_slice()
            .iter()
            .find(|p| p.name == captures[1])
            .context("count parameter not found")?;
        let pattern = format!(r"\b{}@<(eax|edx|ecx)>", regex::escape(&captures[1]));
        let regex = regex::Regex::new(&pattern)?;
        let register = regex
            .captures(prototype)
            .context("count must be in EAX/EDX/ECX")?;
        ensure!(
            matches!(count.mode.as_str(), "value" | "const")
                && matches!(
                    count.typ.named().unwrap_or("").to_lowercase().as_str(),
                    "integer" | "cardinal" | "longint" | "longword" | "dword"
                )
                && prototype.contains("__usercall")
                && VARIADIC_TAIL.is_match(prototype)
                && !prototype.contains("@<^"),
            "@countedstack needs a variadic usercall with no fixed stack arguments"
        );
        let element = TypeExpr::from(&captures[2]);
        ensure!(
            self.scalar(&element)? && self.size(&element)? == 4,
            "@countedstack elements must be four-byte scalars or pointers"
        );
        let mut result = json!({"register":&register[1],"element":self.ctype(&element,"")?});
        if captures.get(3).is_some() {
            result["cleanup"] = json!("caller");
            result["order"] = json!("forward");
        }
        Ok(result)
    }
    pub fn virtual_slots(&mut self, d: &Decl) -> Result<BTreeMap<i64, Decl>> {
        if let Some(slots) = self.slots.get(&d.name) {
            return Ok(slots.clone());
        }
        ensure!(
            self.slots_active.insert(d.name.clone()),
            "recursive class inheritance: {}",
            d.name
        );
        let slots = self.compute_virtual_slots(d);
        self.slots_active.remove(&d.name);
        let slots = slots?;
        self.slots.insert(d.name.clone(), slots.clone());
        Ok(slots)
    }

    fn compute_virtual_slots(&mut self, d: &Decl) -> Result<BTreeMap<i64, Decl>> {
        let mut slots = BTreeMap::new();
        let mut parent = d.data.parent.as_deref().unwrap_or_default().to_owned();
        if d.kind == DeclKind::Interface
            && !d.data.opaque
            && parent.is_empty()
            && !d.name.eq_ignore_ascii_case("iinterface")
            && !d.name.eq_ignore_ascii_case("iunknown")
        {
            parent = if self.types.contains_key("iinterface") {
                "IInterface"
            } else {
                "IUnknown"
            }
            .into();
        }
        if !parent.is_empty() {
            let parent = self.lookup(&parent)?;
            ensure!(
                parent.kind == d.kind && (d.kind != DeclKind::Interface || !parent.data.opaque),
                "{}: inheritance needs a defined {:?}",
                d.name,
                d.kind
            );
            slots = self.virtual_slots(&parent)?;
        }
        let inherited: BTreeMap<_, _> = slots
            .iter()
            .map(|(off, m)| {
                (
                    m.data
                        .method_name
                        .as_deref()
                        .unwrap_or_default()
                        .to_lowercase(),
                    *off,
                )
            })
            .collect();
        for method in &d.data.methods {
            let name = method
                .data
                .method_name
                .as_deref()
                .unwrap_or_default()
                .to_lowercase();
            let mut offset = method.meta.slot;
            if method.meta.dmt.is_some() || offset.is_some_and(|slot| slot < 0) {
                ensure!(
                    !inherited.contains_key(&name),
                    "{}: fixed or dynamic dispatch contradicts an inherited application VMT slot",
                    method.name
                );
                continue;
            }
            if d.kind == DeclKind::Interface {
                offset = Some(slots.keys().next_back().copied().unwrap_or(-4) + 4);
            }
            if directive(method, "override")
                && let Some(inherited) = inherited.get(&name)
            {
                ensure!(
                    offset.is_none_or(|off| off == *inherited),
                    "@slot disagrees with inherited slot"
                );
                offset = Some(*inherited);
            }
            let Some(offset) = offset else { continue };
            if let Some(previous) = slots.get(&offset) {
                ensure!(
                    previous.data.class_method == method.data.class_method,
                    "VMT override changes class/instance method kind"
                );
                ensure!(
                    previous
                        .data
                        .method_name
                        .as_deref()
                        .unwrap_or_default()
                        .to_lowercase()
                        == name
                        && directive(method, "override"),
                    "{}: conflicting VMT slot {offset:#x}: {} and {}",
                    d.name,
                    previous.name,
                    method.name
                );
            }
            ensure!(
                !slots.iter().any(|(old, m)| m
                    .data
                    .method_name
                    .as_deref()
                    .unwrap_or_default()
                    .to_lowercase()
                    == name
                    && *old != offset),
                "duplicate VMT member name {name}"
            );
            slots.insert(offset, method.clone());
        }
        Ok(slots)
    }
    pub fn vmt_layout(&mut self, d: &Decl, slots: &BTreeMap<i64, Decl>) -> Result<Value> {
        let name = format!("{}_VMT", d.name);
        ensure!(
            !self.names.contains(&name.to_lowercase()),
            "generated VMT name conflicts with {name}"
        );
        let (mut lines, mut fields, mut end) = (Vec::new(), Vec::new(), 0);
        let regex = &*VMT_HEAD;
        for (&offset, method) in slots {
            let proto = self
                .prototype(method)?
                .context("a known VMT slot requires a typed method")?;
            let head = regex
                .captures(&proto)
                .context("unsupported @ida head for a VMT slot")?;
            ensure!(
                head[2] == method.name,
                "unsupported @ida head for a VMT slot"
            );
            let member = method.data.method_name.as_deref().unwrap_or_default();
            ensure!(
                !member.starts_with("_gap_"),
                "VMT member names starting _gap_ are reserved"
            );
            let span = head.get(0).unwrap();
            let pointer = format!(
                "{}({} *{member}){}",
                &proto[..span.start()],
                &head[1],
                &proto[span.end()..]
            );
            if offset > end {
                lines.push(format!("unsigned __int8 _gap_{end:X}[{}];", offset - end));
            }
            lines.push(pointer);
            fields.push(json!({"name":member,"type":"Pointer","offset":offset}));
            end = offset + 4;
        }
        Ok(
            json!({"name":name,"kind":"record","source":d.source,"size":end,"fields":fields,"decl":format!("#pragma pack(push, 1)\nstruct {name} {{\n  {}\n}};\n#pragma pack(pop)",lines.join("\n  "))}),
        )
    }
}
