//! Verify reviewed Pascal array index domains at individual stock operands.

use super::Symbols;
use crate::native::{image::Image, x86::Decoder};
use anyhow::{Result, ensure};
use capstone::arch::x86::{X86Insn::X86_INS_LEA, X86OperandType};
use std::collections::BTreeSet;

pub(super) struct Table {
    base: u32,
    size: usize,
    stride: i64,
    sites: Vec<(u32, i64)>,
}

impl Table {
    pub(super) fn catalog(
        catalog: &crate::project::library::Library,
        native: &Image,
        decoder: &Decoder,
    ) -> Result<Vec<Self>> {
        let mut seen = BTreeSet::new();
        catalog
            .stock_indexed_references
            .iter()
            .map(|row| {
                let base = row.address;
                let stride = row.stride;
                let size = row.size;
                ensure!(
                    matches!(stride, 1 | 2 | 4 | 8)
                        && size >= stride as usize
                        && size.is_multiple_of(stride as usize),
                    "Invalid stock array layout at {base:#x}"
                );
                let entries = &row.sites;
                ensure!(!entries.is_empty(), "Empty stock array sites at {base:#x}");
                let sites = entries
                    .iter()
                    .map(|entry| {
                        let site = entry.address;
                        let bias = entry.bias;
                        ensure!(
                            i64::from(bias) % stride == 0
                                && seen.insert(site)
                                && reference_site(native, decoder, site, base, bias, stride)?,
                            "Unproved stock array index at {site:#x}"
                        );
                        Ok((site, i64::from(bias)))
                    })
                    .collect::<Result<Vec<_>>>()?;
                Ok(Self {
                    base,
                    size,
                    stride,
                    sites,
                })
            })
            .collect()
    }

    pub(super) fn bind(&self, symbols: &mut Symbols) {
        let evidence = &mut symbols.evidence;
        if evidence.sizes.get(&self.base) != Some(&self.size)
            || !evidence.names.contains_key(&self.base)
        {
            return;
        }
        for &(site, bias) in &self.sites {
            if let std::collections::btree_map::Entry::Vacant(entry) =
                evidence.indexed_references.entry(site)
            {
                entry.insert(self.base);
                evidence
                    .stock_index_shapes
                    .insert(site, (bias, self.stride));
            }
        }
    }
}

fn reference_site(
    image: &Image,
    decoder: &Decoder,
    site: u32,
    base: u32,
    bias: i32,
    stride: i64,
) -> Result<bool> {
    let instructions = decoder.decode_prefix(site, image.read(site, 15))?;
    let Some(ins) = instructions.first() else {
        return Ok(false);
    };
    let encoded = base.wrapping_sub(bias as u32);
    let Some(operand) = site.checked_add(u32::from(ins.disp_offset)) else {
        return Ok(false);
    };
    Ok(ins.disp_size == 4
        && image.relocated(operand)
        && ins
            .operands
            .iter()
            .filter(|op| {
                let X86OperandType::Mem(mem) = op.op_type else {
                    return false;
                };
                if mem.segment().0 != 0
                    || mem.disp() as u32 != encoded
                    || !ins.is(X86_INS_LEA) && i64::from(op.size) > stride
                {
                    return false;
                }
                let scale = match (mem.base().0 != 0, mem.index().0 != 0) {
                    (false, true) => i64::from(mem.scale()),
                    (true, false)
                        if !["esp", "ebp"].contains(&decoder.reg_name(mem.base()).as_str()) =>
                    {
                        1
                    }
                    _ => return false,
                };
                scale == stride
            })
            .count()
            == 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reviewed_array_site_requires_the_encoded_bias_stride_and_highlow() -> Result<()> {
        let base = 0x2000u32;
        // MOVZX EDX, BYTE PTR [EDX + arr - 1].
        let mut bytes = vec![0x0f, 0xb6, 0x92];
        bytes.extend_from_slice(&(base - 1).to_le_bytes());
        let mut image = Image::fixture(0x1000, bytes, vec![0x1003]);
        let decoder = Decoder::new()?;
        assert!(reference_site(&image, &decoder, 0x1000, base, 1, 1)?);
        assert!(!reference_site(&image, &decoder, 0x1000, base, 2, 1)?);
        assert!(!reference_site(&image, &decoder, 0x1000, base, 1, 4)?);
        image.relocations.clear();
        assert!(!reference_site(&image, &decoder, 0x1000, base, 1, 1)?);
        Ok(())
    }
}
