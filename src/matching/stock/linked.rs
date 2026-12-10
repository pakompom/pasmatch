//! A stock comparison can identify a routine in the exact executable it verified.
use super::{StockBody, Symbols};
use crate::native::dccmap::MapFile;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Deserialize, Serialize)]
pub(in crate::matching) struct Binding {
    native: u32,
    linked: u32,
    name: String,
    bytes: usize,
}

impl From<&StockBody> for Binding {
    fn from(body: &StockBody) -> Self {
        Self::new(body.address, body.reference_address, &body.name, body.bytes)
    }
}

impl Binding {
    pub(super) fn new(native: u32, linked: u32, name: &str, bytes: usize) -> Self {
        Self {
            native,
            linked,
            name: name.into(),
            bytes,
        }
    }
}

#[derive(Default, Deserialize, Serialize)]
pub(in crate::matching) struct Proofs {
    #[serde(default)]
    version: u32,
    native_sha256: String,
    linked_sha256: String,
    #[serde(default)]
    evidence_key: String,
    bindings: Vec<Binding>,
}

const VERSION: u32 = 5;

/// Binary identity alone cannot preserve a proof after its annotations or
/// reviewed instruction ownership have changed.
pub(in crate::matching) fn evidence_key(
    project: &crate::project::Project,
    index: &crate::native::index::NativeIndex,
) -> anyhow::Result<String> {
    let mut digest = Sha256::new();
    digest.update(serde_json::to_vec(&(
        &project.settings,
        &project.library,
        &index.ranges,
    ))?);
    for document in project.documents.iter().chain(project.program.iter()) {
        digest.update((document.text.len() as u64).to_le_bytes());
        digest.update(document.text.as_bytes());
    }
    for name in ["native_code_evidence.json", "unit_ownership.json"] {
        match std::fs::read(project.root.join("reference").join(name)) {
            Ok(bytes) => digest.update(Sha256::digest(bytes)),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => digest.update([0; 32]),
            Err(error) => return Err(error.into()),
        }
    }
    Ok(format!("{:x}", digest.finalize()))
}

pub(in crate::matching) type UniqueSymbols = BTreeMap<u32, (String, usize)>;

/// A stock-only name can be promoted only if the entire native catalog assigns
/// that qualified name to one address, including any not-yet-exact overloads.
pub(in crate::matching) fn unique_stock_symbols(
    catalog: &crate::project::library::Library,
) -> UniqueSymbols {
    let mut identities = BTreeMap::<String, BTreeSet<u32>>::new();
    let mut candidates = BTreeMap::new();
    let mut occupied = BTreeSet::new();
    let mut repeated = BTreeSet::new();
    for (row, stock) in catalog
        .routines(false)
        .map(|r| (r, false))
        .chain(catalog.stock_matches.iter().map(|r| (r, true)))
    {
        let address = row.address;
        if !occupied.insert(address) {
            repeated.insert(address);
        }
        let name = row.symbol.as_str();
        identities
            .entry(name.to_ascii_lowercase())
            .or_default()
            .insert(address);
        if stock
            && let Some(size) = row.end.checked_sub(address).filter(|&size| size != 0)
            && name
                .split_once('.')
                .is_some_and(|(owner, _)| row.unit.eq_ignore_ascii_case(owner))
        {
            candidates.insert(address, (name.to_owned(), size as usize));
        }
    }
    candidates.retain(|address, (name, _)| {
        !repeated.contains(address) && identities[&name.to_ascii_lowercase()].len() == 1
    });
    candidates
}

impl Proofs {
    pub fn new(
        native_sha256: String,
        linked: &[u8],
        bindings: Vec<Binding>,
        evidence_key: String,
    ) -> Self {
        Self {
            version: VERSION,
            native_sha256,
            linked_sha256: format!("{:x}", Sha256::digest(linked)),
            evidence_key,
            bindings,
        }
    }

    pub fn is_current(&self, native_sha256: &str, linked: &[u8], evidence_key: &str) -> bool {
        self.version == VERSION
            && self.evidence_key == evidence_key
            && self.native_sha256 == native_sha256
            && self.linked_sha256 == format!("{:x}", Sha256::digest(linked))
    }

    pub fn install(
        &self,
        symbols: &mut Symbols<'_>,
        map: &MapFile,
        unique: &UniqueSymbols,
        evidence_key: &str,
    ) {
        let [native, linked] = symbols.images;
        if self.version != VERSION
            || self.evidence_key != evidence_key
            || self.bindings.is_empty()
            || self.native_sha256 != native.file_sha256()
            || self.linked_sha256 != linked.file_sha256()
        {
            return;
        }
        let mut code = BTreeMap::<String, BTreeSet<u32>>::new();
        for symbol in map.symbols.iter().filter(|symbol| symbol.section == 1) {
            code.entry(symbol.name.to_ascii_lowercase())
                .or_default()
                .insert(symbol.address);
        }
        let mut choices = BTreeMap::<u32, BTreeSet<u32>>::new();
        let mut reverse = BTreeMap::<u32, BTreeSet<u32>>::new();
        let mut new_names = BTreeMap::new();
        let mut existing = BTreeMap::new();
        for (&reference, &address) in &symbols.linked {
            existing
                .entry(address)
                .and_modify(|previous| *previous = None)
                .or_insert(Some(reference));
        }
        for binding in &self.bindings {
            let Some((owner, _)) = binding.name.split_once('.') else {
                continue;
            };
            let Some(group) = code.get(&binding.name.to_ascii_lowercase()) else {
                continue;
            };
            if !group.contains(&binding.linked)
                || !map
                    .unit_at(binding.linked)
                    .is_some_and(|unit| unit.eq_ignore_ascii_case(owner))
            {
                continue;
            }
            let named = symbols.evidence.names.get(&binding.native);
            if group.len() == 1 {
                let key = crate::matching::symbols::key(&binding.name);
                if !(unique.get(&binding.native).is_some_and(|(name, bytes)| {
                    name.eq_ignore_ascii_case(&binding.name) && *bytes == binding.bytes
                }) && named.is_none_or(|name| name.eq_ignore_ascii_case(&binding.name))
                    && symbols.evidence.aliases.get(&key).is_none_or(|targets| {
                        targets.iter().all(|&address| address == binding.native)
                    })
                    && symbols
                        .linked
                        .get(&binding.linked)
                        .is_none_or(|&native| native == binding.native)
                    && existing
                        .get(&binding.native)
                        .is_none_or(|address| *address == Some(binding.linked)))
                {
                    continue;
                }
                new_names.insert(binding.native, &binding.name);
            } else if !named.is_some_and(|name| name.eq_ignore_ascii_case(&binding.name)) {
                continue;
            }
            choices
                .entry(binding.linked)
                .or_default()
                .insert(binding.native);
            reverse
                .entry(binding.native)
                .or_default()
                .insert(binding.linked);
        }
        let mut names = BTreeSet::new();
        let mut verified = BTreeMap::new();
        for (reference, addresses) in choices {
            let address = *addresses.first().unwrap();
            if addresses.len() == 1 && reverse[&address].len() == 1 {
                verified.insert(address, reference);
                symbols.evidence.current_stock_routines.insert(address);
                if let Some(name) = new_names.get(&address) {
                    symbols
                        .evidence
                        .names
                        .entry(address)
                        .or_insert_with(|| (*name).clone());
                } else {
                    names.insert(symbols.evidence.names[&address].to_ascii_lowercase());
                }
            }
        }
        // A name-based guess for a distinct physical copy cannot share the
        // exact address-qualified identity of the proved overload.
        symbols.linked.retain(|reference, address| {
            verified
                .get(address)
                .is_none_or(|proved| proved == reference)
        });
        symbols.linked.extend(
            verified
                .into_iter()
                .map(|(address, reference)| (reference, address)),
        );
        // Distinguish every known sibling, even if only one was proved in this
        // build. An overload's common spelling alone cannot prove a call target.
        for (&address, name) in &symbols.evidence.names {
            if names.contains(&name.to_ascii_lowercase()) {
                symbols
                    .evidence
                    .verified_stock_overloads
                    .insert(address, name.clone());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        matching::{self, symbols::Evidence},
        native::{dccmap::Symbol, image::Image, x86::Decoder},
    };

    const NAME: &str = "Library.TShape.Draw";

    fn image_bytes(base: u32, target: u32) -> Vec<u8> {
        let mut bytes = vec![0xC3; 32];
        bytes[0] = 0xE8;
        bytes[1..5].copy_from_slice(&target.wrapping_sub(base + 5).to_le_bytes());
        bytes
    }

    fn symbols<'a>(native: &'a Image, rebuilt: &'a Image) -> Symbols<'a> {
        let mut evidence = Evidence::default();
        evidence.names.insert(0x1010, NAME.into());
        evidence.names.insert(0x1018, NAME.into());
        Symbols {
            evidence,
            linked: BTreeMap::from([(0x2018, 0x1018)]),
            ..Symbols::fixture(native, rebuilt)
        }
    }

    fn map(unit: &str) -> MapFile {
        MapFile {
            symbols: [0x2010, 0x2018]
                .into_iter()
                .map(|address| Symbol {
                    address,
                    name: NAME.into(),
                    section: 1,
                })
                .collect(),
            contributions: vec![(0x2000, 0x2020, unit.into())],
            storage: Vec::new(),
        }
    }

    #[test]
    fn linked_stock_witness_identifies_only_the_exact_overload() -> anyhow::Result<()> {
        let native = Image::fixture(0x1000, image_bytes(0x1000, 0x1010), vec![]);
        let decoder = Decoder::new()?;
        for (reference, expected) in [(0x2010, true), (0x2018, false)] {
            let bytes = image_bytes(0x2000, reference);
            let rebuilt = Image::fixture(0x2000, bytes.clone(), vec![]);
            let proof = Proofs::new(
                native.file_sha256(),
                &bytes,
                vec![Binding {
                    native: 0x1010,
                    linked: 0x2010,
                    name: NAME.into(),
                    bytes: 1,
                }],
                "reviewed inputs".into(),
            );
            let mut symbols = symbols(&native, &rebuilt);
            let previous =
                matching::function(0, 0x1000, &[(0x1000, 0x1006)], &symbols, &decoder, false)?;
            let previous_rebuilt =
                matching::function(1, 0x2000, &[(0x2000, 0x2006)], &symbols, &decoder, false)?;
            assert_ne!(
                matching::compare("caller", &previous, &previous_rebuilt).exact,
                expected
            );

            proof.install(
                &mut symbols,
                &map("Library"),
                &UniqueSymbols::new(),
                "reviewed inputs",
            );
            assert_eq!(symbols.evidence.current_stock_routines, [0x1010].into());
            let original =
                matching::function(0, 0x1000, &[(0x1000, 0x1006)], &symbols, &decoder, false)?;
            let linked =
                matching::function(1, 0x2000, &[(0x2000, 0x2006)], &symbols, &decoder, false)?;
            assert_eq!(
                matching::compare("caller", &original, &linked).exact,
                expected
            );
            let exact = matching::ExactBody::from_function(&original).unwrap();
            assert_eq!(
                exact
                    .compare("caller", 0x1000, 0x2000, 0x2006, &symbols)
                    .is_some(),
                expected
            );
        }
        Ok(())
    }

    #[test]
    fn linked_stock_witness_requires_matching_images_qualified_map_and_unambiguous_pair() {
        let native = Image::fixture(0x1000, image_bytes(0x1000, 0x1010), vec![]);
        let current = image_bytes(0x2000, 0x2010);
        let rebuilt = Image::fixture(0x2000, current.clone(), vec![]);
        let witness = || Binding {
            native: 0x1010,
            linked: 0x2010,
            name: NAME.into(),
            bytes: 1,
        };
        let proof = Proofs::new(
            native.file_sha256(),
            &current,
            vec![witness()],
            "reviewed inputs".into(),
        );
        assert!(proof.is_current(&native.file_sha256(), &current, "reviewed inputs"));
        assert!(!proof.is_current(&native.file_sha256(), &current, "withdrawn code evidence"));
        assert!(!proof.is_current("different input", &current, "reviewed inputs"));
        let stale_bytes = image_bytes(0x2000, 0x2018);
        assert!(!proof.is_current(&native.file_sha256(), &stale_bytes, "reviewed inputs"));
        let stale = Image::fixture(0x2000, stale_bytes, vec![]);
        let mut stale_symbols = symbols(&native, &stale);
        let unique = UniqueSymbols::new();
        proof.install(
            &mut stale_symbols,
            &map("Library"),
            &unique,
            "reviewed inputs",
        );
        assert!(!stale_symbols.linked.contains_key(&0x2010));
        assert!(stale_symbols.evidence.current_stock_routines.is_empty());

        let mut symbols = symbols(&native, &rebuilt);
        proof.install(
            &mut symbols,
            &map("Library"),
            &unique,
            "withdrawn code evidence",
        );
        assert!(!symbols.linked.contains_key(&0x2010));
        assert!(symbols.evidence.current_stock_routines.is_empty());
        proof.install(
            &mut symbols,
            &map("WrongLibrary"),
            &unique,
            "reviewed inputs",
        );
        assert!(!symbols.linked.contains_key(&0x2010));
        assert!(symbols.evidence.current_stock_routines.is_empty());
        let conflicting = Binding {
            native: 0x1018,
            ..witness()
        };
        Proofs::new(
            native.file_sha256(),
            &current,
            vec![witness(), conflicting],
            "reviewed inputs".into(),
        )
        .install(&mut symbols, &map("Library"), &unique, "reviewed inputs");
        assert!(!symbols.linked.contains_key(&0x2010));
        symbols.linked.insert(0x2018, 0x1010);
        proof.install(&mut symbols, &map("Library"), &unique, "reviewed inputs");
        assert_eq!(symbols.linked.get(&0x2010), Some(&0x1010));
        assert!(!symbols.linked.contains_key(&0x2018));
    }

    #[test]
    fn stock_only_binding_requires_unique_current_addresses_and_reviewed_extent()
    -> anyhow::Result<()> {
        use serde_json::json;
        let native = Image::fixture(0x1000, image_bytes(0x1000, 0x1010), vec![]);
        let bytes = image_bytes(0x2000, 0x2010);
        let rebuilt = Image::fixture(0x2000, bytes.clone(), vec![]);
        let proof = Proofs::new(
            native.file_sha256(),
            &bytes,
            vec![Binding {
                native: 0x1010,
                linked: 0x2010,
                name: NAME.into(),
                bytes: 1,
            }],
            "reviewed inputs".into(),
        );
        let row = |address, end| json!({"unit":"Library", "symbol": NAME, "address": address, "end": end});
        let catalog = json!({"stock_matches": [row("0x1010", "0x1011")]});
        let unique = unique_stock_symbols(&serde_json::from_value(catalog.clone()).unwrap());
        assert_eq!(unique.len(), 1);
        let decoder = Decoder::new()?;
        for outcome in [
            "unique",
            "native overload",
            "linked overload",
            "wrong extent",
            "duplicate address",
            "conflict",
        ] {
            let mut context = symbols(&native, &rebuilt);
            context.evidence.names.remove(&0x1010);
            context.evidence.names.remove(&0x1018);
            context.linked.clear();
            let mut current_map = map("Library");
            if outcome != "linked overload" {
                current_map.symbols.pop();
            }
            let alternative = match outcome {
                "native overload" => {
                    json!({"matches": [row("0x1018", "0x1019")], "stock_matches": [row("0x1010", "0x1011")]})
                }
                "wrong extent" => json!({"stock_matches": [row("0x1010", "0x1012")]}),
                "duplicate address" => {
                    json!({"stock_matches": [row("0x1010", "0x1011"), row("0x1010", "0x1011")]})
                }
                _ => catalog.clone(),
            };
            if outcome == "conflict" {
                context.linked.insert(0x2010, 0x1018);
            }
            proof.install(
                &mut context,
                &current_map,
                &unique_stock_symbols(&serde_json::from_value(alternative).unwrap()),
                "reviewed inputs",
            );
            let original =
                matching::function(0, 0x1000, &[(0x1000, 0x1006)], &context, &decoder, false)?;
            let linked =
                matching::function(1, 0x2000, &[(0x2000, 0x2006)], &context, &decoder, false)?;
            assert_eq!(
                matching::compare("caller", &original, &linked).exact,
                outcome == "unique",
                "{outcome}"
            );
        }
        Ok(())
    }
}
