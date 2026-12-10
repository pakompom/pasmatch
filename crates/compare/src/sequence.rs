//! Bit-parallel LCS: O(left * ceil(right / 64)), with masks reused by all queries.
use std::collections::HashMap;

pub struct Masks {
    words: usize,
    tokens: HashMap<u64, Vec<u64>>,
}

impl Masks {
    pub fn new(sequence: &[u64]) -> Self {
        let words = sequence.len().div_ceil(64);
        let mut tokens = HashMap::new();
        for (i, &token) in sequence.iter().enumerate() {
            tokens.entry(token).or_insert_with(|| vec![0; words])[i / 64] |= 1 << (i % 64);
        }
        Self { words, tokens }
    }

    pub fn lcs(&self, left: &[u64]) -> usize {
        let mut state = vec![0u64; self.words];
        for token in left {
            let mask = self.tokens.get(token);
            let mut carry = 1;
            let mut borrow = false;
            for (k, s) in state.iter_mut().enumerate() {
                let x = *s | mask.map_or(0, |m| m[k]);
                let y = (*s << 1) | carry;
                carry = *s >> 63;
                let (v, b1) = x.overflowing_sub(y);
                let (v, b2) = v.overflowing_sub(u64::from(borrow));
                borrow = b1 || b2;
                *s = x & !v;
            }
        }
        state.iter().map(|v| v.count_ones() as usize).sum()
    }
}

// FNV is a stable feature identifier, never an exact-match or cache fingerprint.
pub fn token(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf29ce484222325, |h, b| {
        (h ^ *b as u64).wrapping_mul(0x100000001b3)
    })
}

pub fn ngram(sequence: &[u64], channel: u64) -> u64 {
    sequence
        .iter()
        .fold(channel, |h, t| (h ^ t).wrapping_mul(0x100000001b3))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn reference(a: &[u64], b: &[u64]) -> usize {
        let mut row = vec![0; b.len() + 1];
        for x in a {
            let mut previous = 0;
            for (j, y) in b.iter().enumerate() {
                let old = row[j + 1];
                row[j + 1] = if x == y {
                    previous + 1
                } else {
                    row[j].max(old)
                };
                previous = old;
            }
        }
        row[b.len()]
    }

    #[test]
    fn matches_dynamic_program_across_word_boundaries() {
        let mut state = 71237u64;
        for n in [0, 1, 7, 63, 64, 65, 127, 128, 257] {
            for m in [0, 1, 13, 63, 64, 65, 129, 270] {
                let mut next = || {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    state % 17
                };
                let a: Vec<_> = (0..n).map(|_| next()).collect();
                let b: Vec<_> = (0..m).map(|_| next()).collect();
                assert_eq!(Masks::new(&b).lcs(&a), reference(&a, &b), "{n} / {m}");
            }
        }
    }
}
