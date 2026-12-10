//! Reviewed native identities. Catalog addresses are hexadecimal strings on disk.
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    sync::OnceLock,
};

pub(crate) mod hex {
    use serde::{Deserialize, Deserializer, Serializer, de::Error};
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<u32, D::Error> {
        let s = String::deserialize(d)?;
        u32::from_str_radix(
            s.strip_prefix("0x")
                .or_else(|| s.strip_prefix("0X"))
                .unwrap_or(&s),
            16,
        )
        .map_err(Error::custom)
    }
    pub fn serialize<S: Serializer>(n: &u32, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(&format_args!("0x{n:08X}"))
    }
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Routine {
    #[serde(with = "hex")]
    pub address: u32,
    #[serde(with = "hex")]
    pub end: u32,
    pub unit: String,
    pub symbol: String,
    #[serde(default)]
    pub declaration: Option<String>,
    #[serde(default)]
    pub register_only: bool,
}
#[derive(Deserialize, Serialize)]
pub struct Global {
    #[serde(with = "hex")]
    pub address: u32,
    pub symbol: String,
    pub size: usize,
}
#[derive(Deserialize, Serialize)]
pub struct ResourceString {
    #[serde(with = "hex")]
    pub address: u32,
    pub symbol: String,
    #[serde(default)]
    pub reference_cells: Vec<ReferenceCell>,
}
#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(transparent)]
pub struct ReferenceCell(#[serde(with = "hex")] pub u32);

#[derive(Default, Deserialize, Serialize)]
#[serde(default)]
pub struct Library {
    pub input_sha256: Option<String>,
    pub(super) matches: Vec<Routine>,
    pub globals: Vec<Global>,
    pub resourcestrings: Vec<ResourceString>,
    pub constants: BTreeMap<String, usize>,
    pub types: Vec<String>,
    pub type_aliases: BTreeMap<String, String>,
    pub stock_matches: Vec<Routine>,
    pub(crate) stock_import_sites: Vec<ImportSite>,
    pub(crate) stock_literals: Vec<Atom>,
    pub(crate) stock_scoped_constants: Vec<Table>,
    pub(crate) stock_managed_string_arrays: Vec<ManagedStringArray>,
    pub(crate) stock_interfaces: Vec<Interface>,
    pub(crate) stock_vmt_methods: Vec<VirtualMethod>,
    pub(crate) stock_case_tables: Vec<CaseTable>,
    pub(crate) stock_indexed_references: Vec<Indexed>,
    pub(crate) stock_dispatch_tables: Vec<DispatchSpec>,
    pub(crate) stock_inline_data: Vec<InlineData>,
    pub(crate) stock_blocks: Vec<Object>,
    #[serde(skip)]
    declarations: OnceLock<BTreeMap<String, BTreeSet<u32>>>,
}
impl Library {
    pub fn open(path: &Path) -> Result<Self> {
        let bytes = match fs::read(path) {
            Ok(b) => b,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Self::default()),
            Err(e) => return Err(e.into()),
        };
        serde_json::from_slice(&bytes)
            .with_context(|| format!("Reading library catalog {}", path.display()))
    }
    pub(super) fn clear_index(&mut self) {
        self.declarations.take();
    }
    fn declarations(&self) -> &BTreeMap<String, BTreeSet<u32>> {
        self.declarations.get_or_init(|| {
            let mut names = BTreeMap::<String, BTreeSet<u32>>::new();
            for row in &self.matches {
                names
                    .entry(
                        row.declaration
                            .as_ref()
                            .unwrap_or(&row.symbol)
                            .to_lowercase(),
                    )
                    .or_default()
                    .insert(row.address);
            }
            names
        })
    }
    pub fn routines(&self, stock: bool) -> impl Iterator<Item = &Routine> {
        self.matches
            .iter()
            .chain(stock.then_some(&self.stock_matches).into_iter().flatten())
    }
    pub fn address(&self, unit: &str, name: &str, owner: Option<&str>) -> Option<u32> {
        let qualified = format!(
            "{unit}.{}{name}",
            owner.map_or(String::new(), |o| format!("{o}."))
        )
        .to_lowercase();
        self.declarations()
            .get(&qualified)
            .filter(|v| v.len() == 1)?
            .first()
            .copied()
    }
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct ImportSite {
    #[serde(with = "hex")]
    pub address: u32,
    #[serde(with = "hex")]
    pub caller: u32,
    pub symbol: String,
    pub caller_symbol: String,
    pub offset: u32,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct Atom {
    #[serde(with = "hex")]
    pub address: u32,
    pub bytes: String,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct Table {
    #[serde(with = "hex")]
    pub address: u32,
    pub size: usize,
    pub stock_symbol: String,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct ManagedStringArray {
    #[serde(with = "hex")]
    pub routine: u32,
    #[serde(with = "hex")]
    pub site: u32,
    #[serde(with = "hex")]
    pub address: u32,
    pub count: u32,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct Interface {
    pub unit: String,
    pub class: String,
    #[serde(with = "hex")]
    pub vmt: u32,
    pub interface: String,
    pub guid: String,
    pub methods: Vec<String>,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct VirtualMethod {
    #[serde(with = "hex")]
    pub routine: u32,
    #[serde(with = "hex")]
    pub vmt: u32,
    pub slot: u32,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct CaseTable {
    #[serde(with = "hex")]
    pub routine: u32,
    #[serde(with = "hex")]
    pub dispatch: u32,
    pub slots: usize,
    #[serde(default)]
    pub index_bytes: usize,
    #[serde(default)]
    pub table_offset: Option<i32>,
    #[serde(default)]
    pub table_bias: i32,
    #[serde(default)]
    pub dormant_return: bool,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct Indexed {
    #[serde(with = "hex")]
    pub address: u32,
    pub size: usize,
    pub stride: i64,
    pub sites: Vec<IndexedSite>,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct IndexedSite {
    #[serde(with = "hex")]
    pub address: u32,
    pub bias: i32,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct DispatchSpec {
    pub prefix: String,
    pub resolver: String,
    pub table: String,
    pub slot_prefix: String,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct InlineData {
    pub symbol: String,
    pub offsets: Vec<(u32, u32)>,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct Object {
    pub unit: String,
    pub code: Code,
    #[serde(default)]
    pub data: Vec<Data>,
    #[serde(default)]
    pub bss: Vec<Bss>,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct Span {
    #[serde(with = "hex")]
    pub address: u32,
    #[serde(with = "hex")]
    pub end: u32,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct Code {
    #[serde(flatten)]
    pub span: Span,
    pub start_symbol: String,
    pub end_symbol: String,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct Data {
    #[serde(flatten)]
    pub span: Span,
    pub symbol: String,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct Bss {
    #[serde(flatten)]
    pub span: Span,
    pub section: String,
    pub anchors: Vec<Anchor>,
}

#[derive(Clone, Deserialize, Serialize)]
pub(crate) struct Anchor {
    #[serde(with = "hex")]
    pub address: u32,
    pub symbol: String,
    pub offset: u32,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declaration_lookup_rejects_ambiguous_overloads_and_malformed_addresses() -> Result<()> {
        let mut row = serde_json::json!({
            "unit": "System", "symbol": "System.Foo",
            "address": "0xA0", "end": "0xA8"
        });
        let parse = |rows| serde_json::from_value::<Library>(serde_json::json!({"matches": rows}));
        let library = parse(vec![row.clone()])?;
        assert_eq!(library.address("system", "foo", None), Some(160));
        let first = row.clone();
        row["address"] = "0xB0".into();
        row["end"] = "0xB8".into();
        assert_eq!(
            parse(vec![first, row.clone()])?.address("System", "Foo", None),
            None
        );
        row["address"] = "bad address".into();
        assert!(parse(vec![row]).is_err());
        Ok(())
    }
}
