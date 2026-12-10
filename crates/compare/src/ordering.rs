//! Infer small address-order neighborhoods from established correspondences.
//!
//! The target needs no unit labels. Order bounds candidate search, but is not
//! sufficient evidence of identity: functions can be inserted, removed or moved
//! even between two unchanged neighbors.
use super::model::{Assignment, Function, Kind};

#[derive(Debug, PartialEq, Eq)]
pub struct Gap {
    pub left: Vec<usize>,
    pub right: Vec<usize>,
}

const MAX_GAP: usize = 24;

fn same_unit(functions: &[Function], members: &[usize]) -> bool {
    let mut unit = None;
    members.iter().all(|&i| {
        let current = functions[i].unit.as_str();
        if current.is_empty() {
            return true;
        }
        match unit {
            None => {
                unit = Some(current);
                true
            }
            Some(unit) => unit == current,
        }
    })
}

/// Return unoccupied rectangles between consecutive reliable local anchors.
///
/// The arrays may be unsorted; output members follow each binary's addresses.
/// Moved blocks are considered independently rather than imposing one global
/// unit order. Known unit boundaries, crossing correspondences and occupied
/// interiors cut neighborhoods. Unequal lengths are intentional: never zip the
/// two lists and infer identity from ordinal position alone.
pub fn gaps(left: &[Function], right: &[Function], assigned: &[Option<Assignment>]) -> Vec<Gap> {
    assert_eq!(left.len(), assigned.len());
    let mut aa: Vec<_> = (0..left.len()).collect();
    let mut bb: Vec<_> = (0..right.len()).collect();
    aa.sort_unstable_by_key(|&i| (left[i].ea, i));
    bb.sort_unstable_by_key(|&j| (right[j].ea, j));
    let mut positions = vec![0; right.len()];
    for (p, &j) in bb.iter().enumerate() {
        positions[j] = p;
    }
    let mut occupied = vec![false; right.len()];
    for a in assigned.iter().flatten() {
        if a.target < right.len() {
            occupied[a.target] = true;
        }
    }
    let anchors: Vec<_> = aa
        .iter()
        .enumerate()
        .filter_map(|(p, &i)| {
            let a = assigned[i]?;
            (a.target < right.len()
                && matches!(a.kind, Kind::Exact | Kind::Near)
                && left[i].coarse.len() >= 8
                && right[a.target].coarse.len() >= 8)
                .then(|| (p, positions[a.target]))
        })
        .collect();
    let mut result = Vec::new();
    for pair in anchors.windows(2) {
        let [(p, q), (pp, qq)] = [pair[0], pair[1]];
        if pp <= p + 1 || qq <= q + 1 || pp - p > MAX_GAP + 1 || qq - q > MAX_GAP + 1 {
            continue;
        }
        let a = &aa[p + 1..pp];
        let b = &bb[q + 1..qq];
        if a.iter().any(|&i| assigned[i].is_some())
            || b.iter().any(|&j| occupied[j])
            || !same_unit(left, &aa[p..=pp])
            || !same_unit(right, &bb[q..=qq])
        {
            continue;
        }
        result.push(Gap {
            left: a.to_vec(),
            right: b.to_vec(),
        });
    }
    result
}

fn align(
    scores: &[Vec<Option<f32>>],
    forbidden: Option<(usize, usize)>,
) -> (f32, Vec<(usize, usize)>) {
    let n = scores.len();
    let m = scores.first().map_or(0, Vec::len);
    let width = m + 1;
    let mut dp = vec![0f32; (n + 1) * width];
    let mut trace = vec![0u8; dp.len()];
    for x in 1..=n {
        for y in 1..=m {
            let at = x * width + y;
            // Prefer a skip on equal objectives. The forbid-edge check below
            // removes every remaining correspondence with an equally good path.
            dp[at] = dp[(x - 1) * width + y];
            trace[at] = 1;
            if dp[x * width + y - 1] > dp[at] {
                dp[at] = dp[x * width + y - 1];
                trace[at] = 2;
            }
            if forbidden != Some((x - 1, y - 1))
                && let Some(score) = scores[x - 1][y - 1]
                && score.is_finite()
                && score > 0.
            {
                let candidate = dp[(x - 1) * width + y - 1] + score;
                if candidate > dp[at] {
                    dp[at] = candidate;
                    trace[at] = 3;
                }
            }
        }
    }
    let value = dp[n * width + m];
    let (mut x, mut y) = (n, m);
    let mut pairs = Vec::new();
    while x > 0 && y > 0 {
        match trace[x * width + y] {
            1 => x -= 1,
            2 => y -= 1,
            3 => {
                pairs.push((x - 1, y - 1));
                x -= 1;
                y -= 1;
            }
            _ => break,
        }
    }
    pairs.reverse();
    (value, pairs)
}

/// Align eligible candidates with free insertions/deletions, retaining only
/// correspondences whose removal costs more than `minimum_loss` in total score.
/// Scores must encode body/reference evidence; `None` prohibits a pair.
///
/// The returned loss measures uniqueness *assuming local order is preserved*.
/// It cannot distinguish swapped identical siblings: callers must still reject
/// indistinguishable bodies without independent identity evidence. Ineligible
/// or ambiguous functions can be skipped without shifting the following match.
pub fn ordered_pairs(
    gap: &Gap,
    scores: &[Vec<Option<f32>>],
    minimum_loss: f32,
) -> Vec<(usize, usize, f32)> {
    assert_eq!(scores.len(), gap.left.len());
    assert!(scores.iter().all(|row| row.len() == gap.right.len()));
    assert!(minimum_loss.is_finite() && minimum_loss >= 0.);
    let (best, pairs) = align(scores, None);
    pairs
        .into_iter()
        .filter_map(|(x, y)| {
            let (alternative, _) = align(scores, Some((x, y)));
            let loss = best - alternative;
            (loss > minimum_loss.max(1e-5)).then_some((gap.left[x], gap.right[y], loss))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn functions(n: usize) -> Vec<Function> {
        (0..n)
            .map(|i| Function {
                ea: 0x1000 + i as u32 * 0x20,
                coarse: vec![1; 12],
                ..Function::default()
            })
            .collect()
    }

    fn assignment(target: usize) -> Option<Assignment> {
        Some(Assignment {
            target,
            kind: Kind::Exact,
            margin: 1.,
        })
    }

    #[test]
    fn unlabeled_target_and_insertions_need_no_manual_unit_order() {
        let mut left = functions(5);
        for f in &mut left {
            f.unit = "Engine".into();
        }
        let right = functions(8);
        let assigned = vec![assignment(2), None, None, None, assignment(7)];
        assert_eq!(
            gaps(&left, &right, &assigned),
            vec![Gap {
                left: vec![1, 2, 3],
                right: vec![3, 4, 5, 6],
            }]
        );
    }

    #[test]
    fn reordered_blocks_are_local_and_never_bridge_a_reversal() {
        let left = functions(7);
        let right = functions(7);
        let assigned = vec![
            assignment(4),
            None,
            assignment(6),
            None,
            assignment(0),
            None,
            assignment(2),
        ];
        assert_eq!(
            gaps(&left, &right, &assigned),
            vec![
                Gap {
                    left: vec![1],
                    right: vec![5]
                },
                Gap {
                    left: vec![5],
                    right: vec![1]
                },
            ]
        );
    }

    #[test]
    fn known_unit_boundaries_and_crossing_assignments_cut_gaps() {
        let mut left = functions(5);
        let right = functions(5);
        left[0].unit = "A".into();
        left[4].unit = "B".into();
        let mut assigned = vec![assignment(0), None, None, None, assignment(4)];
        assert!(gaps(&left, &right, &assigned).is_empty());
        left[4].unit = "A".into();
        assigned[2] = Some(Assignment {
            target: 3,
            kind: Kind::Role,
            margin: 1.,
        });
        assert!(gaps(&left, &right, &assigned).is_empty());
    }

    #[test]
    fn weak_assignments_cannot_seed_order() {
        let fs = functions(3);
        for kind in [
            Kind::Role,
            Kind::Order,
            Kind::Expanded,
            Kind::Likely,
            Kind::Lineage,
        ] {
            let assigned = vec![
                Some(Assignment {
                    target: 0,
                    kind,
                    margin: 1.,
                }),
                None,
                assignment(2),
            ];
            assert!(gaps(&fs, &fs, &assigned).is_empty());
        }
    }

    #[test]
    fn inventories_need_not_be_in_address_order() {
        let mut left = functions(3);
        left.swap(0, 2);
        let right = functions(3);
        assert_eq!(
            gaps(&left, &right, &[assignment(2), None, assignment(0)]),
            vec![Gap {
                left: vec![1],
                right: vec![1],
            }]
        );
    }

    #[test]
    fn unique_alignment_skips_insertions_without_shifting_following_pairs() {
        let gap = Gap {
            left: vec![10, 11],
            right: vec![20, 21, 22],
        };
        let scores = vec![vec![Some(0.9), None, None], vec![None, None, Some(0.8)]];
        let pairs = ordered_pairs(&gap, &scores, 0.025);
        assert_eq!(
            pairs.iter().map(|&(i, j, _)| (i, j)).collect::<Vec<_>>(),
            vec![(10, 20), (11, 22)]
        );
    }

    #[test]
    fn tied_alignment_does_not_choose_an_arbitrary_duplicate() {
        let gap = Gap {
            left: vec![10],
            right: vec![20, 21],
        };
        assert!(ordered_pairs(&gap, &[vec![Some(0.9), Some(0.9)]], 0.025).is_empty());
        assert!(ordered_pairs(&gap, &[vec![Some(0.9), Some(0.89)]], 0.025).is_empty());
    }

    #[test]
    fn unsupported_negative_or_nonfinite_edges_are_skipped() {
        let gap = Gap {
            left: vec![10],
            right: vec![20, 21, 22],
        };
        assert!(ordered_pairs(&gap, &[vec![Some(-1.), Some(f32::NAN), None]], 0.025).is_empty());
    }
}
