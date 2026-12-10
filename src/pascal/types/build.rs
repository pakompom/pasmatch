use super::*;
use crate::pascal::model::DeclKind;
impl Compiler {
    fn validate_arrays(&mut self, typ: &TypeExpr) -> Result<()> {
        let child = match typ {
            TypeExpr::Array(FixedArray {
                array: element,
                bounds: index,
            }) => {
                index.count(self)?;
                element
            }
            TypeExpr::DynamicArray(element) => {
                self.size(element)?;
                element
            }
            TypeExpr::OpenArray(element) | TypeExpr::Pointer(element) => element,
            _ => return Ok(()),
        };
        self.validate_arrays(child)
    }
    fn dependencies(&self, typ: &TypeExpr) -> Result<Vec<Decl>> {
        let named = |n: &str, pointer: bool| -> Result<Vec<Decl>> {
            if builtin(n).is_some() {
                return Ok(vec![]);
            }
            let d = self.lookup(n)?;
            let definition = if pointer {
                matches!(d.kind, DeclKind::Alias | DeclKind::Enum)
            } else {
                !matches!(d.kind, DeclKind::Class | DeclKind::Interface)
            };
            Ok(if definition {
                vec![(*d).clone()]
            } else {
                vec![]
            })
        };
        match typ {
            TypeExpr::Callable(signature) => {
                let mut dependencies = Vec::new();
                for parameter in &signature.params {
                    dependencies.extend(self.dependencies(&parameter.typ)?);
                }
                dependencies.extend(self.dependencies(&signature.result)?);
                Ok(dependencies)
            }
            TypeExpr::Array(FixedArray { array: element, .. }) => self.dependencies(element),
            TypeExpr::DynamicArray(target) | TypeExpr::Pointer(target) => {
                if let Some(n) = target.named() {
                    named(n, true)
                } else {
                    self.dependencies(target)
                }
            }
            TypeExpr::Named(name) => named(name, false),
            _ => Ok(vec![]),
        }
    }
    fn visit_type(
        &self,
        d: &Decl,
        active: &mut BTreeSet<String>,
        done: &mut BTreeSet<String>,
        ordered: &mut Vec<Value>,
    ) -> Result<()> {
        if done.contains(&d.name) {
            return Ok(());
        }
        ensure!(
            active.insert(d.name.clone()),
            "cyclic typedef dependency: {}",
            d.name
        );
        let layout = &self.layouts[&d.name];
        let mut types = layout.fields().iter().map(|f| &f.typ).collect::<Vec<_>>();
        if d.kind == DeclKind::Alias {
            types.push(&d.data.typ);
        }
        for typ in types {
            for dep in self.dependencies(typ)? {
                self.visit_type(&dep, active, done, ordered)?;
            }
        }
        active.remove(&d.name);
        done.insert(d.name.clone());
        let mut item = serde_json::to_value(&**layout)?;
        item["name"] = json!(d.c_type_name());
        item["kind"] = json!(d.kind);
        item["source"] = json!(d.source);
        ordered.push(item);
        Ok(())
    }
    pub fn build(&mut self) -> Result<Value> {
        let types: Vec<_> = self
            .type_order
            .iter()
            .map(|n| self.types[n].clone())
            .collect();
        let mut errors = BTreeSet::new();
        for d in &types {
            if let Err(error) = self.layout(d) {
                errors.insert(format!("{} ({}): {error}", d.source, d.name));
                self.active.clear();
                self.slots_active.clear();
            }
        }
        ensure!(
            errors.is_empty(),
            "{}",
            errors.into_iter().collect::<Vec<_>>().join("\n")
        );
        for d in self.decls.clone() {
            if !d.data.typ.is_untyped() {
                let typ = &d.data.typ;
                self.validate_arrays(typ)?;
            }
            for typ in d
                .data
                .fields
                .iter()
                .map(|f| &f.typ)
                .chain(d.data.params.iter().map(|p| &p.typ))
            {
                self.validate_arrays(typ)?;
            }
            self.validate_arrays(&d.data.result)?;
        }
        let (mut ordered, mut active, mut done) = (Vec::new(), BTreeSet::new(), BTreeSet::new());
        for d in &types {
            self.visit_type(d, &mut active, &mut done, &mut ordered)?;
        }
        let mut vmts = Vec::new();
        for d in &types {
            if matches!(d.kind, DeclKind::Class | DeclKind::Interface) {
                let slots = self.virtual_slots(d)?;
                if !slots.is_empty() {
                    vmts.push(self.vmt_layout(d, &slots)?);
                }
            }
        }
        ordered.extend(vmts.clone());
        let (mut functions, mut globals, mut virtual_calls) = (Vec::new(), Vec::new(), Vec::new());
        for d in self.decls.clone() {
            let mut common = serde_json::to_value(&d.meta)?;
            if d.meta.unbound {
                if !d.data.typ.is_untyped() {
                    let typ = &d.data.typ;
                    self.size(typ)?;
                }
                continue;
            }
            common["name"] = json!(d.name);
            common["source"] = json!(d.source);
            if d.kind == DeclKind::Routine {
                if d.is_inline_helper() {
                    continue;
                }
                if d.data.interface_method || directive(&d, "abstract") {
                    if !d.meta.calls.is_empty() {
                        common["decl"] = json!(self.prototype(&d)?);
                        virtual_calls.push(common);
                    }
                    continue;
                }
                let native = self
                    .native_prototype(&d)
                    .with_context(|| format!("{} ({})", d.source, d.name))?;
                if let Some(pop) = native.as_ref().and_then(|p| p.stack_pop) {
                    common
                        .as_object_mut()
                        .unwrap()
                        .entry("stackpop")
                        .or_insert(json!(pop));
                }
                let prototype = native.map(|p| p.declaration);
                if d.meta.countedstack.is_some() {
                    common["countedstack"] = self.counted_stack(&d, prototype.as_deref())?;
                }
                common["decl"] = json!(prototype);
                functions.push(common);
            } else if d.kind == DeclKind::Global
                || d.kind == DeclKind::Constant && d.meta.addr.is_some()
            {
                let declaration = self
                    .ctype(&d.data.typ, &d.name)
                    .with_context(|| format!("{} ({})", d.source, d.name))?;
                common["decl"] = json!(format!("{declaration};"));
                common["size"] = json!(self.size(&d.data.typ)?);
                globals.push(common);
            }
        }
        let mut sorted = globals.iter().collect::<Vec<_>>();
        sorted.sort_by_key(|g| g["addr"].as_u64().unwrap_or(0));
        let mut previous: Option<&Value> = None;
        for item in sorted {
            let addr = integer(item, "addr")?;
            let size = integer(item, "size")?;
            ensure!(
                size > 0 && addr.checked_add(size).is_some_and(|end| end <= 0x100000000),
                "global exceeds the Win32 address space"
            );
            if let Some(previous) = previous {
                ensure!(
                    addr >= integer(previous, "addr")? + integer(previous, "size")?,
                    "global {} overlaps {}",
                    string(item, "name"),
                    string(previous, "name")
                );
            }
            previous = Some(item);
        }
        let mut forwards = types
            .iter()
            .filter(|d| {
                matches!(
                    d.kind,
                    DeclKind::Class | DeclKind::Record | DeclKind::Interface
                )
            })
            .map(|d| format!("struct {};", d.name))
            .collect::<Vec<_>>()
            .join("\n");
        for vmt in vmts {
            forwards.push_str(&format!("\nstruct {};", string(&vmt, "name")));
        }
        Ok(
            json!({"version":1,"image_base":0x400000,"types":ordered,"forwards":forwards,"functions":functions,"globals":globals,"virtual_calls":virtual_calls}),
        )
    }
}
