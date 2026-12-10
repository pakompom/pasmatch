//! Sparse TF-IDF retrieval. Only the best candidates receive sequence alignment.
use super::{
    model::Function,
    sequence::{ngram, token},
};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};

fn terms(f: &Function) -> BTreeMap<u64, u32> {
    let mut terms = BTreeMap::new();
    for (seq, widths, channel) in [(&f.coarse, &[1, 2, 3][..], 1), (&f.ops, &[3, 4][..], 100)] {
        for &width in widths {
            for window in seq.windows(width) {
                *terms
                    .entry(ngram(window, channel + width as u64))
                    .or_default() += 1;
            }
        }
    }
    for (prefix, refs) in [("S:", &f.strings), ("I:", &f.imports), ("C:", &f.classes)] {
        for s in refs {
            terms.insert(token(format!("{prefix}{s}").as_bytes()), 1);
        }
    }
    terms
}

pub fn retrieve(
    left: &[Function],
    right: &[Function],
    limit: usize,
    active: &[bool],
) -> Vec<Vec<usize>> {
    let docs: Vec<_> = left.par_iter().chain(right.par_iter()).map(terms).collect();
    let mut df: HashMap<u64, usize> = HashMap::new();
    for doc in &docs {
        for &key in doc.keys() {
            *df.entry(key).or_default() += 1;
        }
    }
    let total = docs.len() as f32;
    let vectors: Vec<Vec<(u64, f32)>> = docs
        .par_iter()
        .map(|doc| {
            let mut v: Vec<_> = doc
                .iter()
                .filter_map(|(&key, &n)| {
                    let frequency = df[&key] as f32;
                    if frequency < 2. || frequency > total * 0.7 {
                        None
                    } else {
                        Some((
                            key,
                            (1. + (n as f32).ln()) * (1. + ((total + 1.) / (frequency + 1.)).ln()),
                        ))
                    }
                })
                .collect();
            let norm = v
                .iter()
                .map(|(_, w)| w * w)
                .sum::<f32>()
                .sqrt()
                .max(f32::EPSILON);
            for (_, w) in &mut v {
                *w /= norm;
            }
            v
        })
        .collect();
    let mut postings: HashMap<u64, Vec<(usize, f32)>> = HashMap::new();
    for (j, v) in vectors[left.len()..].iter().enumerate() {
        for &(key, w) in v {
            postings.entry(key).or_default().push((j, w));
        }
    }
    vectors[..left.len()]
        .par_iter()
        .enumerate()
        .map(|(i, v)| {
            if !active[i] {
                return Vec::new();
            }
            let mut scores = vec![0f32; right.len()];
            for (key, w) in v {
                if let Some(posting) = postings.get(key) {
                    for &(j, other) in posting {
                        scores[j] += w * other;
                    }
                }
            }
            let n = left[i].coarse.len().max(1) as f32;
            let mut ranked: Vec<_> = scores
                .into_iter()
                .enumerate()
                .filter_map(|(j, score)| {
                    let m = right[j].coarse.len().max(1) as f32;
                    let ratio = n.min(m) / n.max(m);
                    (ratio >= 0.12 && score > 0.04).then_some((score * (0.8 + 0.2 * ratio), j))
                })
                .collect();
            let order =
                |a: &(f32, usize), b: &(f32, usize)| b.0.total_cmp(&a.0).then(a.1.cmp(&b.1));
            if ranked.len() > limit {
                ranked.select_nth_unstable_by(limit, order);
                ranked.truncate(limit);
            }
            ranked.sort_unstable_by(order);
            ranked.into_iter().map(|(_, j)| j).collect()
        })
        .collect()
}
