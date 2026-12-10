use super::*;
use crate::pascal::model::DeclKind;
use crate::pascal::model::Field;
use serde::Serialize;

#[derive(Debug, Serialize)]
pub struct Layout {
    pub size: Option<i64>,
    pub decl: String,
    #[serde(flatten)]
    aggregate: Option<AggregateLayout>,
}

#[derive(Debug, Serialize)]
struct AggregateLayout {
    fields: Vec<Field>,
    #[serde(skip_serializing_if = "Option::is_none")]
    overlays: Option<bool>,
}

impl Layout {
    pub fn fields(&self) -> &[Field] {
        self.aggregate.as_ref().map_or(&[], |a| a.fields.as_slice())
    }
}

impl Compiler {
    pub fn layout(&mut self, d: &Decl) -> Result<std::sync::Arc<Layout>> {
        if let Some(layout) = self.layouts.get(&d.name) {
            return Ok(layout.clone());
        }
        ensure!(
            self.active.insert(d.name.clone()),
            "recursive inline type {}",
            d.name
        );
        let layout = self.compute_layout(d);
        self.active.remove(&d.name);
        let layout = std::sync::Arc::new(layout?);
        self.layouts.insert(d.name.clone(), layout.clone());
        Ok(layout)
    }

    fn compute_layout(&mut self, d: &Decl) -> Result<Layout> {
        let result = if d.kind == DeclKind::Enum {
            let size = d.meta.size.context("enum needs @size")?;
            ensure!(
                [1, 2, 4, 8].contains(&size),
                "enum needs @size 1, 2, 4, or 8"
            );
            let members = d.data.members.as_slice();
            let names: BTreeSet<_> = members.iter().map(|m| m.0.to_lowercase()).collect();
            ensure!(
                names.len() == members.len(),
                "duplicate enum member in {}",
                d.name
            );
            let (mut lower, mut upper) = (0, 0);
            for member in members {
                let value = member.1;
                lower = lower.min(value);
                upper = upper.max(value);
            }
            let (_, minimum_size) = subrange_storage(lower, upper)?;
            ensure!(
                size >= minimum_size,
                "enum values {lower}..{upper} do not fit {size}-byte storage in {}",
                d.name
            );
            let qualifier = if lower < 0 { "" } else { "unsigned " };
            let body = members
                .iter()
                .map(|m| format!("{} = {}", m.0, m.1))
                .collect::<Vec<_>>()
                .join(", ");
            Layout {
                size: Some(size),
                decl: format!(
                    "enum {} : {qualifier}__int{} {{ {body} }};",
                    d.name,
                    size * 8
                ),
                aggregate: None,
            }
        } else if d.kind == DeclKind::Alias {
            let typ = &d.data.typ;
            let (size, text) = if let TypeExpr::Set(set) = typ {
                let size = d.meta.size.context("sets need explicit @size")?;
                let members = self.set_members(set, size)?;
                let text = if [1, 2, 4, 8].contains(&size) {
                    let body = members
                        .into_iter()
                        .map(|(bit, name)| {
                            let name = name.unwrap_or_else(|| format!("Bit{bit}"));
                            format!("{}_{name} = {}", d.name, 1u128 << bit)
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!(
                        "enum __bitmask {} : unsigned __int{} {{ {body} }};",
                        d.name,
                        size * 8
                    )
                } else {
                    format!("typedef unsigned __int8 {}[{size}];", d.name)
                };
                (Some(size), text)
            } else {
                let target = typ.named().and_then(|n| self.declared_type(n)).cloned();
                let incomplete = if let Some(target) =
                    target.filter(|d| matches!(d.kind, DeclKind::Record | DeclKind::Alias))
                {
                    self.layout(&target)?.size.is_none()
                } else {
                    false
                };
                let size = if incomplete {
                    None
                } else {
                    Some(self.size(typ)?)
                };
                if let Some(stated) = d.meta.size {
                    ensure!(
                        size == Some(stated),
                        "{}: alias @size disagrees with underlying type",
                        d.name
                    );
                }
                (
                    size,
                    format!("typedef {};", self.ctype(typ, d.c_type_name())?),
                )
            };
            Layout {
                size,
                decl: text,
                aggregate: None,
            }
        } else if d.kind == DeclKind::Interface && !d.data.opaque {
            let slots = self.virtual_slots(d)?;
            let fields = if slots.is_empty() {
                vec![]
            } else {
                vec![Field {
                    name: "Vmt".into(),
                    typ: TypeExpr::Vmt(format!("{}_VMT", d.name)),
                    offset: Some(0),
                    ..Default::default()
                }]
            };
            Layout {
                size: Some(4),
                decl: if slots.is_empty() {
                    format!("struct {};", d.name)
                } else {
                    format!("struct {} {{ {}_VMT *Vmt; }};", d.name, d.name)
                },
                aggregate: Some(AggregateLayout {
                    fields,
                    overlays: None,
                }),
            }
        } else if d.data.opaque {
            Layout {
                size: None,
                decl: format!("struct {};", d.name),
                aggregate: Some(AggregateLayout {
                    fields: vec![],
                    overlays: None,
                }),
            }
        } else {
            let (mut fields, mut minimum) = (Vec::new(), 0);
            let parent = d.data.parent.as_deref().unwrap_or_default();
            if !parent.is_empty() {
                let pd = self.lookup(parent)?;
                ensure!(
                    d.kind == DeclKind::Class && pd.kind == DeclKind::Class && !pd.data.opaque,
                    "{}: inheritance needs a defined class prefix",
                    d.name
                );
                let parent = self.layout(&pd)?;
                fields = parent.fields().to_vec();
                minimum = parent.size.context("missing parent size")?;
            } else if d.kind == DeclKind::Class {
                fields.push(Field {
                    name: "Vmt".into(),
                    typ: "Pointer".into(),
                    offset: Some(0),
                    ..Default::default()
                });
                minimum = 4;
            }
            if d.kind == DeclKind::Class && !self.virtual_slots(d)?.is_empty() {
                for field in &mut fields {
                    if field.name == "Vmt" && field.offset == Some(0) {
                        field.typ = TypeExpr::Vmt(format!("{}_VMT", d.name));
                    }
                }
            }
            let source_order = match d.meta.methodorder.as_deref() {
                Some("virtual") => false,
                Some("source") => true,
                _ => self.source_member_order,
            };
            for field in d.data.fields.as_slice() {
                let offset = field.offset.context("missing field offset")?;
                ensure!(
                    offset >= minimum,
                    "{}: field overlaps inherited prefix or VMT",
                    d.name
                );
                ensure!(
                    !source_order
                        || fields
                            .iter()
                            .rev()
                            .nth(field.variant_skip.unwrap_or(0))
                            .is_none_or(|f| f.offset <= Some(offset)),
                    "{}.{}: declare fields in offset order",
                    d.name,
                    field.name.as_str()
                );
                for inherited in &mut fields {
                    if inherited.name == field.name && inherited.offset != field.offset {
                        inherited.name = format!("{parent}_{}", inherited.name);
                    }
                }
                fields.push(field.clone());
            }
            if !source_order {
                fields.sort_by_key(|f| f.offset.unwrap_or(-1));
            }
            let mut previous_slot = -1;
            for method in &d.data.methods {
                // Overrides retain inherited slots wherever they are declared.
                // Only newly introduced virtuals allocate slots in source order.
                // virtual_slots() still checks each explicit override annotation.
                if directive(method, "override") {
                    continue;
                }
                if let Some(slot) = method.meta.slot {
                    ensure!(
                        !source_order || slot > previous_slot,
                        "{}: declare virtual methods in slot order",
                        method.name
                    );
                    previous_slot = slot;
                }
            }
            let names: BTreeSet<_> = fields.iter().map(|f| f.name.to_lowercase()).collect();
            ensure!(
                names.len() == fields.len(),
                "duplicate/inherited field name in {}",
                d.name
            );
            for method in &d.data.methods {
                ensure!(
                    !names.contains(
                        &method
                            .data
                            .method_name
                            .as_deref()
                            .unwrap_or_default()
                            .to_lowercase()
                    ),
                    "method conflicts with field in {}",
                    d.name
                );
            }
            let (mut lines, mut end) = (Vec::new(), 0);
            let mut overlays = false;
            for field in &fields {
                let off = field.offset.context("missing field offset")?;
                let name = field.name.as_str();
                ensure!(
                    !name.starts_with("_gap_"),
                    "field names starting _gap_ are reserved"
                );
                ensure!(
                    off >= end || d.kind == DeclKind::Record && field.variant,
                    "{}.{name}: overlapping offset {off:#x}",
                    d.name
                );
                overlays |= off < end;
                if off > end {
                    lines.push(format!("unsigned __int8 _gap_{end:X}[{}];", off - end));
                }
                lines.push(format!("{};", self.ctype(&field.typ, name)?));
                end = end.max(off + self.size(&field.typ)?);
            }
            let size = if let Some(size) = d.meta.size {
                size
            } else {
                ensure!(d.meta.partial, "{}: specify @size or @partial", d.name);
                end.max(minimum)
            };
            ensure!(
                size >= end
                    && size >= minimum
                    && (size > 0 || d.kind == DeclKind::Record && fields.is_empty()),
                "{}: @size does not contain fields/base",
                d.name
            );
            if size > end {
                lines.push(format!("unsigned __int8 _gap_{end:X}[{}];", size - end));
            }
            if overlays {
                lines = vec!["union {".into()];
                lines.push(format!("unsigned __int8 _storage[{size}];"));
                for (index, field) in fields.iter().enumerate() {
                    let offset = field.offset.context("missing field offset")?;
                    let gap = if offset == 0 {
                        String::new()
                    } else {
                        format!("unsigned __int8 _pad{index}[{offset}]; ")
                    };
                    lines.push(format!(
                        "struct {{ {gap}{}; }};",
                        self.ctype(&field.typ, field.name.as_str())?
                    ));
                }
                lines.push("};".into());
            }
            Layout {
                size: Some(size),
                aggregate: Some(AggregateLayout {
                    fields,
                    overlays: Some(overlays),
                }),
                decl: format!(
                    "#pragma pack(push, 1)\nstruct {} {{\n  {}\n}};\n#pragma pack(pop)",
                    d.name,
                    lines.join("\n  ")
                ),
            }
        };
        Ok(result)
    }
}
