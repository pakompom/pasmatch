//! An indexed operand can name any field of a biased array element. Store the
//! start of each source-backed candidate, independent of the element's size.
use crate::project::{Project, source::ArrayUses};
use anyhow::{Context, Result};
use std::collections::{BTreeMap, BTreeSet};

/// Collect only references to the same unit's declared storage. A class member
/// of the same name shadows the declaration inside its methods and nested bodies.
pub(super) fn source_uses(project: &Project) -> Result<BTreeMap<u32, ArrayUses>> {
    let mut uses = BTreeMap::<u32, ArrayUses>::new();
    let mut members = BTreeMap::new();
    for doc in &project.documents {
        let refs = &doc.facts().arrays;
        if refs.is_empty() {
            continue;
        }
        let addresses: BTreeMap<_, _> = doc
            .tree
            .children
            .iter()
            .filter_map(|n| n.declaration.as_ref())
            .filter(|d| d.is_storage())
            .filter_map(|d| Some((d.name.to_lowercase(), d.meta.addr?)))
            .collect();
        for ((owners, name), witnesses) in refs {
            let Some(&address) = addresses.get(name) else {
                continue;
            };
            for owner in owners {
                if let std::collections::btree_map::Entry::Vacant(entry) = members.entry(owner) {
                    entry.insert(project.compiler.member_names(owner)?);
                }
            }
            if owners.iter().any(|owner| members[owner].contains(name)) {
                continue;
            }
            let entry = uses.entry(address).or_default();
            entry.offsets.extend(&witnesses.offsets);
            entry.prefixes.extend(witnesses.prefixes.iter().cloned());
        }
    }
    Ok(uses)
}

/// One compiler index shape, plus the extra displacements actually witnessed in Pascal.
#[derive(Clone)]
pub(in crate::matching) struct ArrayLayout {
    pub(super) outer: (i64, i64),
    offsets: BTreeSet<(i64, i64)>,
}

impl ArrayLayout {
    pub(in crate::matching) fn new(bias: i64, stride: i64) -> Self {
        Self {
            outer: (bias, stride),
            offsets: BTreeSet::new(),
        }
    }

    pub(in crate::matching) fn from_dimensions(
        dimensions: &[(i64, i64, i64)],
        uses: Option<&ArrayUses>,
    ) -> Result<Self> {
        let &(lower, _, stride) = dimensions.first().context("array has no dimensions")?;
        let bias = lower
            .checked_mul(stride)
            .context("array index bias overflow")?;
        let mut layout = Self::new(bias, stride);
        if let Some(uses) = uses {
            for &offset in &uses.offsets {
                let delta = i128::from(offset) * i128::from(stride) - i128::from(bias);
                layout.offsets.insert((
                    stride,
                    i64::try_from(delta).context("array displacement overflow")?,
                ));
            }
            for prefix in &uses.prefixes {
                let Some(&(lower, _, stride)) = dimensions.get(prefix.len()) else {
                    continue;
                };
                let row = prefix.iter().zip(dimensions).try_fold(
                    0_i128,
                    |sum, (&index, &(lo, hi, stride))| {
                        (lo..=hi).contains(&index).then(|| {
                            sum + (i128::from(index) - i128::from(lo)) * i128::from(stride)
                        })
                    },
                );
                if let Some(row) = row {
                    let delta = row - i128::from(lower) * i128::from(stride);
                    layout.offsets.insert((
                        stride,
                        i64::try_from(delta).context("array row displacement overflow")?,
                    ));
                }
            }
        }
        Ok(layout)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Start {
    address: u32,
    base: u32,
    target: u32,
    offset: i64,
}

#[derive(Default)]
pub(in crate::matching) struct ArrayIndex(BTreeMap<i64, Vec<Start>>);

impl ArrayIndex {
    pub(super) fn new<'a>(bases: impl Iterator<Item = (u32, u32, &'a ArrayLayout)>) -> Self {
        let mut index = Self::default();
        for (base, target, layout) in bases {
            let mut insert = |stride: i64, offset: i128| {
                // A single element must fit in the i386 address space and its
                // signed field offsets must fit the matcher's identity.
                if offset == 0 || !(1..=1_i64 << 32).contains(&stride) {
                    return;
                }
                let Ok(offset) = i64::try_from(offset) else {
                    return;
                };
                if offset.checked_add(stride - 1).is_none() {
                    return;
                }
                index.0.entry(stride).or_default().push(Start {
                    address: base.wrapping_add(offset as u32),
                    base,
                    target,
                    offset,
                });
            };
            let (bias, stride) = layout.outer;
            insert(stride, -i128::from(bias));
            for &(stride, offset) in &layout.offsets {
                insert(stride, i128::from(offset));
            }
        }
        for starts in index.0.values_mut() {
            starts.sort_unstable();
            starts.dedup();
        }
        index
    }

    fn ranges(starts: &[Start], address: u32, distance: u32) -> [&[Start]; 2] {
        // Starts in [address - distance, address] qualify, inclusive. On i386
        // this interval may cross address zero and occupy both ends of the list.
        let low = address.wrapping_sub(distance);
        let begin = starts.partition_point(|s| s.address < low);
        let end = starts.partition_point(|s| s.address <= address);
        if low > address {
            [&starts[..end], &starts[begin..]]
        } else {
            [&starts[begin..end], &[]]
        }
    }

    pub(in crate::matching) fn contains(&self, address: u32) -> bool {
        self.0.iter().any(|(&stride, starts)| {
            Self::ranges(starts, address, (stride - 1) as u32)
                .iter()
                .any(|range| !range.is_empty())
        })
    }

    pub(super) fn candidates(
        &self,
        address: u32,
        width: usize,
        stride: i64,
    ) -> impl Iterator<Item = (u32, u32, i64)> {
        self.0.get(&stride).into_iter().flat_map(move |starts| {
            let ranges = match i64::try_from(width.max(1)) {
                Ok(width) if width <= stride => {
                    Self::ranges(starts, address, (stride - width) as u32)
                }
                _ => [&[][..], &[][..]],
            };
            ranges.into_iter().flatten().map(move |s| {
                (
                    s.base,
                    s.target,
                    s.offset + i64::from(address.wrapping_sub(s.address)),
                )
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intervals_keep_distinct_overlaps_and_wrapping_offsets_without_expanding_strides() {
        let stride = 1 << 30;
        let mut first = ArrayLayout::new(8, stride);
        first.offsets.insert((stride, -8));
        let second = ArrayLayout::new(4, stride);
        let third = ArrayLayout::new(-4, 2);
        let index = ArrayIndex::new([(4, 4, &first), (0, 0, &second), (8, 8, &third)].into_iter());
        assert_eq!(index.0[&stride].len(), 2);
        assert!(index.contains(u32::MAX));
        assert_eq!(
            index.candidates(1, 1, stride).collect::<Vec<_>>(),
            [(0, 0, 1), (4, 4, -3)]
        );
        assert_eq!(index.candidates(13, 1, 2).next(), Some((8, 8, 5)));
        assert_eq!(index.candidates(13, 2, 2).next(), None);
        assert_eq!(index.candidates(u32::MAX, 1 << 30, stride).next(), None);
        assert!(!index.contains(stride as u32));
    }
}
