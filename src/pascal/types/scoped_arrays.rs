//! Resolve colliding Pascal fixed-array names before layout and ABI analysis.
use super::*;
use crate::pascal::model::DeclKind;

#[derive(Default)]
pub struct UnitImports {
    pub interface: Vec<String>,
    pub implementation: Vec<String>,
    pub implementation_start: Option<usize>,
}

pub(super) struct ArrayOwner {
    qualified: String,
    public: bool,
}
pub(super) type Candidates = BTreeMap<String, BTreeMap<String, ArrayOwner>>;

pub(super) fn resolve_header(
    decl: &mut Decl,
    imports: Option<&UnitImports>,
    candidates: &Candidates,
) -> Result<()> {
    if candidates.is_empty() {
        return Ok(());
    }
    let unit = decl.source_unit().to_lowercase();
    let implementation = decl.data.implementation
        || imports
            .and_then(|i| i.implementation_start)
            .is_some_and(|start| decl.start >= start);
    let mut scope = vec![(unit.as_str(), implementation)];
    if let Some(imports) = imports {
        if implementation {
            scope.extend(
                imports
                    .implementation
                    .iter()
                    .rev()
                    .map(|name| (name.as_str(), false)),
            );
        }
        scope.extend(
            imports
                .interface
                .iter()
                .rev()
                .map(|name| (name.as_str(), false)),
        );
    }
    scope.push(("system", false));
    fn resolve(d: &mut Decl, scope: &[(&str, bool)], candidates: &Candidates) -> Result<()> {
        resolve_type(&mut d.data.typ, scope, candidates)?;
        resolve_type(&mut d.data.result, scope, candidates)?;
        for field in &mut d.data.fields {
            resolve_type(&mut field.typ, scope, candidates)?;
        }
        for property in &mut d.data.properties {
            resolve_type(&mut property.typ, scope, candidates)?;
            for p in &mut property.params {
                resolve_type(&mut p.typ, scope, candidates)?;
            }
        }
        for p in &mut d.data.params {
            resolve_type(&mut p.typ, scope, candidates)?;
        }
        for child in &mut d.data.methods {
            resolve(child, scope, candidates)?;
        }
        Ok(())
    }
    resolve(decl, &scope, candidates).with_context(|| decl.source.clone())
}

fn resolve_type(typ: &mut TypeExpr, scope: &[(&str, bool)], candidates: &Candidates) -> Result<()> {
    typ.resolve_names(&mut |name| {
        let key = name.to_lowercase();
        if let Some((unit, local)) = key.split_once('.') {
            if let Some(owner) = candidates.get(local).and_then(|owners| owners.get(unit)) {
                ensure!(
                    owner.public || scope.first() == Some(&(unit, true)),
                    "private array type {name}"
                );
            }
        } else if let Some(owners) = candidates.get(&key) {
            let owner = scope
                .iter()
                .find_map(|(unit, private)| {
                    owners.get(*unit).filter(|owner| *private || owner.public)
                })
                .with_context(|| {
                    format!("ambiguous array type {name}: qualify its declaring unit")
                })?;
            name.clone_from(&owner.qualified);
        }
        Ok(())
    })
}

pub(super) fn qualify(
    decls: &mut [Decl],
    imports: &BTreeMap<String, UnitImports>,
) -> Result<Candidates> {
    let mut groups = BTreeMap::<String, Vec<&Decl>>::new();
    for d in decls.iter() {
        groups.entry(d.name.to_lowercase()).or_default().push(d);
    }
    groups.retain(|_, group| {
        group.len() > 1
            && group
                .iter()
                .all(|d| d.kind == DeclKind::Alias && d.data.typ.element().is_some())
    });
    let mut candidates = Candidates::new();
    // Identically spelled outer arrays can contain differently scoped inner arrays.
    loop {
        let prior = candidates.len();
        for (name, group) in &groups {
            if candidates.contains_key(name) {
                continue;
            }
            let typ = &group[0].data.typ;
            if group.iter().all(|d| d.data.typ == *typ)
                && !typ.contains_name(&|s| candidates.contains_key(&s.to_lowercase()))
            {
                continue;
            }
            let mut owners = BTreeMap::new();
            for d in group {
                let unit = d.source_unit();
                let owner = ArrayOwner {
                    qualified: format!("{unit}.{}", d.name),
                    public: !d.data.implementation,
                };
                ensure!(
                    owners.insert(unit.to_lowercase(), owner).is_none(),
                    "{}: duplicate fixed array {} in unit {unit}",
                    d.source,
                    d.name
                );
            }
            candidates.insert(name.clone(), owners);
        }
        if candidates.len() == prior {
            break;
        }
    }
    if !candidates.is_empty() {
        let mut c_names = decls
            .iter()
            .map(|d| d.name.to_lowercase())
            .collect::<BTreeSet<_>>();
        for d in decls {
            let unit = d.source_unit().to_lowercase();
            resolve_header(d, imports.get(&unit), &candidates)?;
            if d.kind == DeclKind::Alias
                && let Some(owner) = candidates
                    .get(&d.name.to_lowercase())
                    .and_then(|owners| owners.get(&unit))
            {
                let mut c_name = owner.qualified.replace('.', "_");
                while !c_names.insert(c_name.to_lowercase()) {
                    c_name.insert(0, '_');
                }
                d.data.c_type_name = Some(c_name);
                d.name = owner.qualified.clone();
            }
        }
    }
    Ok(candidates)
}
