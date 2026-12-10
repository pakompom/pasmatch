//! Cross-version correspondence: seed, retrieve, propagate, align, then expand.
//! Scores rank alternatives. Coverage is actual LCS length / instruction count.
use super::{
    identity,
    model::*,
    ordering, retrieval,
    sequence::{Masks, token},
};
use rayon::prelude::*;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::{Arc, OnceLock},
    time::Instant,
};

#[derive(Clone, Copy, Debug)]
pub struct Options {
    pub candidates: usize,
    pub rounds: usize,
    pub holdout: usize,
    pub verbose: bool,
}
impl Default for Options {
    fn default() -> Self {
        Self {
            candidates: 64,
            rounds: 10,
            holdout: 0,
            verbose: false,
        }
    }
}

struct Graph {
    calls: Vec<Vec<usize>>,
    callers: Vec<Vec<usize>>,
}
impl Graph {
    fn new(fs: &[Function], by_ea: &HashMap<u32, usize>) -> Self {
        let calls: Vec<Vec<_>> = fs
            .iter()
            .map(|f| {
                sorted(
                    f.calls
                        .iter()
                        .filter_map(|t| by_ea.get(t).copied())
                        .collect(),
                )
            })
            .collect();
        let mut callers = vec![Vec::new(); fs.len()];
        for (i, ts) in calls.iter().enumerate() {
            for &j in ts {
                callers[j].push(i);
            }
        }
        Self { calls, callers }
    }

    fn mapped_calls(&self, mapped: impl Fn(usize) -> Option<usize>) -> Vec<Vec<usize>> {
        self.calls
            .iter()
            .map(|edges| sorted(edges.iter().copied().filter_map(&mapped).collect()))
            .collect()
    }

    fn mapped_callers(&self, mapped: impl Fn(usize) -> Option<usize>) -> Vec<Vec<usize>> {
        self.callers
            .iter()
            .map(|edges| {
                sorted(
                    edges
                        .iter()
                        .copied()
                        .filter(|&i| self.calls[i].len() <= 60)
                        .filter_map(&mapped)
                        .collect(),
                )
            })
            .collect()
    }
}

#[derive(Clone, Copy, Default)]
struct Static {
    evidence: Evidence,
    has_refs: bool,
}
#[derive(Default)]
struct Context {
    calls: [Vec<Vec<usize>>; 2],
    callers: [Vec<Vec<usize>>; 2],
}

fn sorted<T: Ord>(mut v: Vec<T>) -> Vec<T> {
    v.sort_unstable();
    v.dedup();
    v
}

/// Keep a correspondence only when both ends have a single distinct candidate.
fn unique_pairs(pairs: impl IntoIterator<Item = (usize, usize)>) -> BTreeMap<usize, usize> {
    fn record(entries: &mut BTreeMap<usize, Option<usize>>, key: usize, value: usize) {
        let found = entries.entry(key).or_insert(Some(value));
        if *found != Some(value) {
            *found = None;
        }
    }
    let (mut targets, mut owners) = (BTreeMap::new(), BTreeMap::new());
    for (i, j) in pairs {
        record(&mut targets, i, j);
        record(&mut owners, j, i);
    }
    targets
        .into_iter()
        .filter_map(|(i, target)| {
            let j = target?;
            (owners[&j] == Some(i)).then_some((i, j))
        })
        .collect()
}

fn overlap<T: Ord + Copy>(a: &[T], b: &[T], weight: impl Fn(T) -> f32) -> (f32, u32) {
    let (mut x, mut y, mut common, mut count) = (0, 0, 0., 0);
    while x < a.len() && y < b.len() {
        match a[x].cmp(&b[y]) {
            std::cmp::Ordering::Less => x += 1,
            std::cmp::Ordering::Greater => y += 1,
            std::cmp::Ordering::Equal => {
                common += weight(a[x]);
                count += 1;
                x += 1;
                y += 1;
            }
        }
    }
    let total: f32 = a.iter().chain(b).map(|v| weight(*v)).sum();
    (
        if total > 0. {
            (2. * common / total).min(1.)
        } else {
            0.
        },
        count,
    )
}

fn refs(f: &Function) -> Vec<u64> {
    sorted(
        [("S:", &f.strings), ("I:", &f.imports), ("C:", &f.classes)]
            .into_iter()
            .flat_map(|(p, ss)| ss.iter().map(move |s| token(format!("{p}{s}").as_bytes())))
            .collect(),
    )
}

fn static_score(
    a: &Function,
    b: &Function,
    masks: &[OnceLock<Masks>; 3],
    ar: &[u64],
    br: &[u64],
    weights: &HashMap<u64, f32>,
) -> Static {
    let mut scores = [0.; 3];
    let mut lengths = [0; 3];
    for (k, (aa, bb)) in [(&a.coarse, &b.coarse), (&a.fine, &b.fine), (&a.ops, &b.ops)]
        .into_iter()
        .enumerate()
    {
        let n = if aa == bb {
            aa.len()
        } else {
            masks[k].get_or_init(|| Masks::new(bb)).lcs(aa)
        };
        scores[k] = 2. * n as f32 / (aa.len() + bb.len()).max(1) as f32;
        lengths[k] = n;
    }
    let cfg = a
        .cfg
        .iter()
        .zip(b.cfg)
        .map(|(&x, y)| (x.min(y) + 1) as f32 / (x.max(y) + 1) as f32)
        .sum::<f32>()
        / 4.;
    let (references, shared_references) = overlap(ar, br, |t| weights[&t]);
    Static {
        evidence: Evidence {
            coarse: scores[0],
            fine: scores[1],
            opcodes: scores[2],
            cfg,
            references,
            shared_references,
            left_coverage: lengths[0] as f32 / a.coarse.len().max(1) as f32,
            right_coverage: lengths[0] as f32 / b.coarse.len().max(1) as f32,
            ..Evidence::default()
        },
        has_refs: !ar.is_empty() || !br.is_empty(),
    }
}

#[derive(Clone, Copy)]
struct Ranked {
    j: usize,
    evidence: Evidence,
}

/// Maximum-weight partial assignment, including an unmatched alternative for
/// every row. A shortest augmenting-path solver avoids exponential subset state.
/// Callers exclude an edge to measure the objective lost without that identity.
fn joint_solution(
    scores: &[Vec<Option<f32>>],
    forbidden: Option<(usize, usize)>,
) -> Option<(f32, Vec<Option<usize>>)> {
    let n = scores.len();
    let m = scores.first()?.len();
    if scores
        .iter()
        .any(|row| row.len() != m || row.iter().flatten().any(|s| !s.is_finite()))
    {
        return None;
    }
    // Dummy columns have zero cost, so weak or missing siblings stay unmatched.
    let width = m + n;
    let mut row_price = vec![0.0; n + 1];
    let mut col_price = vec![0.0; width + 1];
    let mut owner = vec![0; width + 1];
    let mut previous = vec![0; width + 1];
    for row in 1..=n {
        owner[0] = row;
        let mut column = 0;
        let mut distance = vec![f64::INFINITY; width + 1];
        let mut visited = vec![false; width + 1];
        loop {
            visited[column] = true;
            let active = owner[column];
            let mut delta = f64::INFINITY;
            let mut next = 0;
            for j in 1..=width {
                if visited[j] {
                    continue;
                }
                let cost = if j > m {
                    0.0
                } else if forbidden == Some((active - 1, j - 1)) {
                    f64::INFINITY
                } else {
                    scores[active - 1][j - 1].map_or(f64::INFINITY, |s| 0.875 - f64::from(s))
                };
                let reduced = cost - row_price[active] - col_price[j];
                if reduced < distance[j] {
                    distance[j] = reduced;
                    previous[j] = column;
                }
                if distance[j] < delta {
                    delta = distance[j];
                    next = j;
                }
            }
            for j in 0..=width {
                if visited[j] {
                    row_price[owner[j]] += delta;
                    col_price[j] -= delta;
                } else {
                    distance[j] -= delta;
                }
            }
            column = next;
            if owner[column] == 0 {
                break;
            }
        }
        while column != 0 {
            let prior = previous[column];
            owner[column] = owner[prior];
            column = prior;
        }
    }
    let mut pairs = vec![None; n];
    for (j, &row) in owner.iter().enumerate().take(m + 1).skip(1) {
        if row != 0 {
            pairs[row - 1] = Some(j - 1);
        }
    }
    let objective = pairs
        .iter()
        .enumerate()
        .filter_map(|(i, j)| j.map(|j| scores[i][j].unwrap() - 0.875))
        .sum();
    Some((objective, pairs))
}

pub struct Matcher<'a> {
    data: [&'a Index; 2],
    by_ea: [HashMap<u32, usize>; 2],
    graph: [Graph; 2],
    registrations: [Vec<BTreeMap<&'a str, Vec<identity::NamedSite<'a>>>>; 2],
    class_owners: [Vec<BTreeSet<usize>>; 2],
    callback_owners: [Vec<BTreeSet<usize>>; 2],
    surviving_classes: BTreeSet<usize>,
    references: [Vec<Vec<u64>>; 2],
    ref_weights: HashMap<u64, f32>,
    diagnostics: [Vec<Vec<&'a str>>; 2],
    call_weights: Vec<f32>,
    masks: Vec<[OnceLock<Masks>; 3]>,
    cache: Vec<HashMap<usize, Static>>,
    pools: Vec<BTreeSet<usize>>,
    ranked: Option<Arc<[Vec<Ranked>]>>,
    exact: Vec<Vec<usize>>,
    pub assigned: Vec<Option<Assignment>>,
    reverse: Vec<Option<usize>>,
    roles: BTreeMap<(usize, usize), Vec<String>>,
    virtuals: BTreeMap<(usize, usize), Vec<String>>,
    holdout: BTreeMap<usize, usize>,
    context: Context,
    positions: Vec<Option<(f32, usize, usize)>>,
    // A shared string used by exactly one function on each side is an identity
    // witness, not just another small contribution to a shape score.
    witnesses: BTreeMap<usize, usize>,
    witness_owners: BTreeMap<usize, usize>,
    sites: BTreeMap<(usize, usize), u32>,
    bindings: BTreeMap<usize, usize>,
    binding_owners: BTreeMap<usize, usize>,
    binding_parents: BTreeMap<(usize, usize), BTreeSet<usize>>,
    options: Options,
    start: Instant,
}

impl<'a> Matcher<'a> {
    pub fn new(left: &'a Index, right: &'a Index, options: Options) -> Self {
        let data = [left, right];
        let by_ea = data.map(|d| {
            d.functions
                .iter()
                .enumerate()
                .map(|(i, f)| (f.ea, i))
                .collect::<HashMap<_, _>>()
        });
        let graph = [
            Graph::new(&left.functions, &by_ea[0]),
            Graph::new(&right.functions, &by_ea[1]),
        ];
        let references = data.map(|d| d.functions.iter().map(refs).collect::<Vec<_>>());
        // A nonvirtual callback inherits ownership from the native virtual
        // method that registers its address. Do not propagate through ordinary
        // calls: those commonly reach shared helpers. Keep absent classes too,
        // so a new form cannot steal a surviving form's identical callback.
        let names: BTreeSet<_> = left.vmts.keys().chain(right.vmts.keys()).collect();
        let mut surviving_classes = BTreeSet::new();
        let mut all_owners = data.map(|d| vec![BTreeSet::new(); d.functions.len()]);
        for (owner, name) in names.into_iter().enumerate() {
            if left.vmts.contains_key(name) && right.vmts.contains_key(name) {
                surviving_classes.insert(owner);
            }
            for side in 0..2 {
                if let Some(table) = data[side].vmts.get(name) {
                    for ea in table.values() {
                        if let Some(&i) = by_ea[side].get(ea) {
                            all_owners[side][i].insert(owner);
                        }
                    }
                }
            }
        }
        let mut callback_owners = data.map(|d| vec![BTreeSet::new(); d.functions.len()]);
        for side in 0..2 {
            for (i, f) in data[side].functions.iter().enumerate() {
                for site in &f.code_sites {
                    if let Some(&j) = by_ea[side].get(&site.target) {
                        callback_owners[side][j].extend(&all_owners[side][i]);
                    }
                }
            }
        }
        // Ordinary virtual methods may inherit several owners. Only a class
        // present in both versions constrains their identity.
        let mut class_owners = all_owners;
        for owners in class_owners.iter_mut().flatten() {
            owners.retain(|owner| surviving_classes.contains(owner));
        }
        let mut frequencies = HashMap::new();
        for side in &references {
            for refs in side {
                for &r in refs {
                    *frequencies.entry(r).or_insert(0) += 1;
                }
            }
        }
        let total = (left.functions.len() + right.functions.len() + 1) as f32;
        let ref_weights: HashMap<_, _> = frequencies
            .into_iter()
            .map(|(r, n)| (r, (total / (n + 1) as f32).ln().max(0.01)))
            .collect();
        let call_weights = graph[1]
            .callers
            .iter()
            .map(|c| {
                ((right.functions.len() + 1) as f32 / (c.len() + 1) as f32)
                    .ln()
                    .max(0.01)
            })
            .collect();
        let mut buckets: [BTreeMap<&str, Vec<usize>>; 2] = Default::default();
        for s in 0..2 {
            for (i, f) in data[s].functions.iter().enumerate() {
                if !f.exact.is_empty() {
                    buckets[s].entry(&f.exact).or_default().push(i);
                }
            }
        }
        let mut exact = vec![Vec::new(); left.functions.len()];
        let mut seeds = Vec::new();
        for (key, aa) in &buckets[0] {
            if let Some(bb) = buckets[1].get(key) {
                for &i in aa {
                    exact[i] = bb.clone();
                }
                if aa.len() == 1 && bb.len() == 1 {
                    let f = &left.functions[aa[0]];
                    if f.coarse.len() >= 5 && f.bytes > 16 || f.category == "imports" {
                        seeds.push((aa[0], bb[0]));
                    }
                }
            }
        }
        // Hold out a deterministic address-independent sample, then also hide its
        // exact-bucket and VMT hints. Evaluation therefore exercises retrieval.
        let mut eligible: Vec<_> = seeds
            .iter()
            .copied()
            .filter(|(i, _)| left.functions[*i].coarse.len() >= 10)
            .collect();
        eligible.sort_by_key(|(i, _)| token(left.functions[*i].exact.as_bytes()));
        let holdout: BTreeMap<_, _> = eligible.into_iter().take(options.holdout).collect();
        let mut strings: [BTreeMap<&str, Vec<usize>>; 2] = Default::default();
        for side in 0..2 {
            for (i, f) in data[side].functions.iter().enumerate() {
                for s in &f.strings {
                    if s.len() >= 8 && s.chars().filter(|c| c.is_alphanumeric()).count() >= 6 {
                        strings[side].entry(s).or_default().push(i);
                    }
                }
            }
        }
        let witnesses = unique_pairs(strings[0].iter().filter_map(|(text, from)| {
            let [i] = from.as_slice() else { return None };
            let [j] = strings[1].get(text)?.as_slice() else {
                return None;
            };
            Some((*i, *j))
        }));
        let cutoff = (total / 9.).ln().max(0.01);
        let diagnostics = data.map(|index| {
            index
                .functions
                .iter()
                .map(|f| {
                    f.strings
                        .iter()
                        .filter(|s| {
                            s.len() >= 8
                                && s.chars().filter(|c| c.is_alphanumeric()).take(6).count() == 6
                                && ref_weights
                                    .get(&token(format!("S:{s}").as_bytes()))
                                    .is_some_and(|&weight| weight >= cutoff)
                        })
                        .map(|s| s.trim())
                        .collect()
                })
                .collect()
        });
        let witness_owners = witnesses.iter().map(|(&i, &j)| (j, i)).collect();
        let mut out = Self {
            data,
            by_ea,
            graph,
            registrations: data
                .map(|index| index.functions.iter().map(identity::named_sites).collect()),
            class_owners,
            callback_owners,
            surviving_classes,
            references,
            ref_weights,
            diagnostics,
            call_weights,
            masks: (0..right.functions.len())
                .map(|_| std::array::from_fn(|_| OnceLock::new()))
                .collect(),
            cache: vec![HashMap::new(); left.functions.len()],
            ranked: None,
            pools: vec![BTreeSet::new(); left.functions.len()],
            exact,
            assigned: vec![None; left.functions.len()],
            reverse: vec![None; right.functions.len()],
            roles: BTreeMap::new(),
            virtuals: BTreeMap::new(),
            holdout,
            context: Context::default(),
            positions: vec![None; left.functions.len()],
            witnesses,
            witness_owners,
            sites: BTreeMap::new(),
            bindings: BTreeMap::new(),
            binding_owners: BTreeMap::new(),
            binding_parents: BTreeMap::new(),
            options,
            start: Instant::now(),
        };
        let candidates: Vec<_> = out.witnesses.iter().map(|(&i, &j)| (i, j)).collect();
        for (i, j) in candidates {
            if !out.diagnostic_compatible(i, j) {
                out.witnesses.remove(&i);
                out.witness_owners.remove(&j);
            }
        }
        out.class_roles();
        for (i, j) in seeds {
            if !out.holdout.contains_key(&i) && !out.witness_conflict(i, j) {
                out.assign(i, j, Kind::Exact, 1.);
            }
        }
        out
    }

    fn assign(&mut self, i: usize, j: usize, kind: Kind, margin: f32) -> bool {
        if self.assigned[i].is_some() || self.reverse[j].is_some() || self.witness_conflict(i, j) {
            return false;
        }
        self.assigned[i] = Some(Assignment {
            target: j,
            kind,
            margin,
        });
        self.reverse[j] = Some(i);
        self.ranked = None;
        true
    }

    // When one compiler outlines a leaf, its body can look like the new
    // helper. Independent callers still identify which entry point they use.
    fn outlined_helper(&self, side: usize, entry: usize, helper: usize) -> bool {
        let other = 1 - side;
        let src = &self.graph[side];
        let dst = &self.graph[other];
        if !src.calls[entry].is_empty()
            || !dst.calls[helper].is_empty()
            || src.callers[entry].len() < 2
        {
            return false;
        }
        let mut parents = src.callers[entry].iter().filter_map(|&i| {
            let (assignment, mapped) = if side == 0 {
                let a = self.assigned[i]?;
                (a, a.target)
            } else {
                let mapped = self.reverse[i]?;
                (self.assigned[mapped]?, mapped)
            };
            matches!(assignment.kind, Kind::Exact | Kind::Near).then_some(mapped)
        });
        let Some(first) = parents.next() else {
            return false;
        };
        if parents.clone().next().is_none() || dst.calls[first].contains(&helper) {
            return false;
        }
        dst.calls[first].iter().any(|&wrapper| {
            let f = &self.data[other].functions[wrapper];
            dst.calls[wrapper].as_slice() == [helper]
                && f.call_sites.len() == 1
                && f.coarse.len() < self.data[other].functions[helper].coarse.len()
                && parents.clone().all(|parent| {
                    dst.calls[parent].contains(&wrapper) && !dst.calls[parent].contains(&helper)
                })
        })
    }

    fn body_conflict(&self, i: usize, j: usize) -> bool {
        self.witnesses.get(&i) != Some(&j)
            && !self.sites.contains_key(&(i, j))
            && (self.outlined_helper(0, i, j) || self.outlined_helper(1, j, i))
    }

    fn witness_conflict(&self, i: usize, j: usize) -> bool {
        self.owner_conflict(i, j)
            || self.witnesses.get(&i).is_some_and(|&t| t != j)
            || self.witness_owners.get(&j).is_some_and(|&s| s != i)
            || self.bindings.get(&i).is_some_and(|&t| t != j)
            || self.binding_owners.get(&j).is_some_and(|&s| s != i)
    }

    fn owner_conflict(&self, i: usize, j: usize) -> bool {
        let a = &self.class_owners[0][i];
        let b = &self.class_owners[1][j];
        if !a.is_empty() && !b.is_empty() && a.is_disjoint(b) {
            return true;
        }
        let a = &self.callback_owners[0][i];
        let b = &self.callback_owners[1][j];
        !a.is_empty()
            && !b.is_empty()
            && a.is_disjoint(b)
            && (!a.is_disjoint(&self.surviving_classes) || !b.is_disjoint(&self.surviving_classes))
    }

    fn distinctive_conflict(&self, i: usize, j: usize) -> bool {
        let a = &self.diagnostics[0][i];
        let b = &self.diagnostics[1][j];
        !a.is_empty()
            && !b.is_empty()
            && !a
                .iter()
                .any(|x| b.iter().any(|y| identity::same_diagnostic(x, y)))
    }

    fn locked(&self, i: usize) -> bool {
        self.assigned[i].is_some_and(|a| {
            a.kind == Kind::Exact
                || self.bindings.get(&i) == Some(&a.target)
                || self.witnesses.get(&i) == Some(&a.target)
                || self.sites.contains_key(&(i, a.target))
                    && self.sites.range((i, 0)..=(i, usize::MAX)).count() == 1
                    && self
                        .sites
                        .keys()
                        .filter(|&&(_, target)| target == a.target)
                        .take(2)
                        .count()
                        == 1
                || self
                    .roles
                    .get(&(i, a.target))
                    .is_some_and(|rs| rs.iter().any(|r| r.ends_with(".Destroy")))
        })
    }

    fn unassign(&mut self, i: usize) {
        if let Some(a) = self.assigned[i].take() {
            self.reverse[a.target] = None;
            self.ranked = None;
            self.roles.remove(&(i, a.target));
        }
    }

    fn diagnostic_matches(&mut self) -> usize {
        let witnesses: Vec<_> = self.witnesses.iter().map(|(&i, &j)| (i, j)).collect();
        let mut changed = 0;
        for (i, j) in witnesses {
            if self.assigned[i].is_some_and(|a| a.target == j) {
                continue;
            }
            if self.locked(i)
                && !self.assigned[i].is_some_and(|a| self.witness_conflict(i, a.target))
            {
                continue;
            }
            if let Some(owner) = self.reverse[j] {
                if self.locked(owner) && !self.witness_conflict(owner, j) {
                    continue;
                }
                self.unassign(owner);
            }
            self.unassign(i);
            let kind = if !self.holdout.contains_key(&i) && self.exact[i].contains(&j) {
                Kind::Exact
            } else {
                Kind::Near
            };
            if self.assign(i, j, kind, 1.) {
                changed += 1;
            }
        }
        changed
    }

    fn diagnostic_compatible(&mut self, i: usize, j: usize) -> bool {
        if self.owner_conflict(i, j) {
            return false;
        }
        let e = self.base(i, j).evidence;
        let n = self.data[0].functions[i].coarse.len();
        let m = self.data[1].functions[j].coarse.len();
        // Unique strings can move into helpers. Only a compatible body can
        // reserve an identity; an unvalidated witness must not block others.
        n.min(m) >= 8
            && (n.min(m) as f32 / n.max(m).max(1) as f32) >= 0.25
            && (e.coarse >= 0.6 || e.fine >= 0.6 || e.shared_references >= 2 && e.coarse >= 0.4)
    }

    fn class_roles(&mut self) {
        let mut labels = BTreeMap::<(usize, usize), Vec<String>>::new();
        for (name, aa) in &self.data[0].vmts {
            if let Some(bb) = self.data[1].vmts.get(name) {
                for (slot, a) in aa {
                    if let Some(b) = bb.get(slot)
                        && let (Some(&i), Some(&j)) = (self.by_ea[0].get(a), self.by_ea[1].get(b))
                    {
                        self.virtuals
                            .entry((i, j))
                            .or_default()
                            .push(format!("{name}[{slot}]"));
                        if *slot == -4 {
                            labels
                                .entry((i, j))
                                .or_default()
                                .push(format!("{name}.Destroy"));
                        }
                    }
                }
            }
        }
        for (i, j) in unique_pairs(labels.keys().copied()) {
            if !self.holdout.contains_key(&i)
                && labels[&(i, j)].len() == 1
                && self.assign(i, j, Kind::Role, 1.)
            {
                self.roles.insert((i, j), labels.remove(&(i, j)).unwrap());
            }
        }
    }

    fn update_context(&mut self) {
        self.context = Context {
            calls: [
                self.graph[0].mapped_calls(|i| self.assigned[i].map(|a| a.target)),
                self.graph[1].mapped_calls(|j| self.reverse[j].map(|_| j)),
            ],
            callers: [
                self.graph[0].mapped_callers(|i| self.assigned[i].map(|a| a.target)),
                self.graph[1].mapped_callers(|j| self.reverse[j].map(|_| j)),
            ],
        };
    }

    fn update_sites(&mut self) {
        self.sites.clear();
        let mut parents = self.binding_parents.clone();
        let callers: Vec<_> = self
            .assigned
            .iter()
            .enumerate()
            .filter_map(|(i, a)| {
                let a = a.as_ref()?;
                (!matches!(a.kind, Kind::Likely | Kind::Expanded | Kind::Lineage))
                    .then_some((i, a.target))
            })
            .collect();
        for (i, j) in callers {
            let a = &self.data[0].functions[i];
            let b = &self.data[1].functions[j];
            if a.call_sites.is_empty()
                || a.call_sites.len() != b.call_sites.len()
                || a.call_sites.len() > 60
            {
                continue;
            }
            let sites: Vec<_> = a
                .call_sites
                .iter()
                .zip(&b.call_sites)
                .filter_map(|(x, y)| {
                    Some((
                        *self.by_ea[0].get(&x.target)?,
                        *self.by_ea[1].get(&y.target)?,
                        x.instruction as usize,
                        y.instruction as usize,
                    ))
                })
                .collect();
            // Calls to imports or newly introduced helpers must not silently
            // disappear and shift the remaining ordinal correspondence.
            if sites.len() != a.call_sites.len()
                || sites.iter().any(|&(x, y, _, _)| {
                    self.assigned[x].is_some_and(|a| a.target != y)
                        || self.reverse[y].is_some_and(|owner| owner != x)
                })
            {
                continue;
            }
            let e = self.base(i, j).evidence;
            if e.coarse < 0.9 || e.fine < 0.8 {
                continue;
            }
            let a = &self.data[0].functions[i];
            let b = &self.data[1].functions[j];
            let mut supported = BTreeSet::new();
            for (x, y, p, q) in sites {
                if self.witness_conflict(x, y) || p >= a.coarse.len() || q >= b.coarse.len() {
                    continue;
                }
                let before = p.min(q).min(4);
                let after = (a.coarse.len() - p - 1).min(b.coarse.len() - q - 1).min(4);
                // Require instructions around the call as well as its ordinal;
                // repeated calls in one function supply only one witness.
                if before + after >= 4
                    && a.coarse[p - before..=p + after] == b.coarse[q - before..=q + after]
                {
                    supported.insert((x, y));
                }
            }
            for pair in supported {
                parents.entry(pair).or_default().insert(i);
            }
        }
        self.update_code_sites(&mut parents);
        self.sites = parents
            .into_iter()
            .map(|(pair, parents)| (pair, parents.len() as u32))
            .collect();
    }

    fn named_bindings(&mut self) -> usize {
        let mut supporting = BTreeMap::<(usize, usize), BTreeSet<usize>>::new();
        let parents: Vec<_> = self
            .assigned
            .iter()
            .enumerate()
            .filter_map(|(i, a)| {
                let a = a.as_ref()?;
                (!matches!(a.kind, Kind::Likely | Kind::Lineage)).then_some((i, a.target))
            })
            .collect();
        for (i, j) in parents {
            if self.data[0].functions[i].code_sites.is_empty()
                || self.data[1].functions[j].code_sites.is_empty()
            {
                continue;
            }
            let e = self.base(i, j).evidence;
            let n = self.data[0].functions[i].coarse.len();
            let m = self.data[1].functions[j].coarse.len();
            let fine_coverage = e.fine * (n + m) as f32 / (2 * n.min(m).max(1)) as f32;
            // Registration routines can grow while retaining the old bindings.
            if !(e.coarse >= 0.45 && e.opcodes >= 0.65
                || n.min(m) >= 50
                    && e.left_coverage.max(e.right_coverage) >= 0.85
                    && fine_coverage >= 0.8)
            {
                continue;
            }
            for (&label, a) in &self.registrations[0][i] {
                let Some(b) = self.registrations[1][j].get(label) else {
                    continue;
                };
                let x = a[0].target;
                let y = b[0].target;
                if a.iter().any(|s| s.target != x) || b.iter().any(|s| s.target != y) {
                    continue;
                }
                let (Some(&x), Some(&y)) = (self.by_ea[0].get(&x), self.by_ea[1].get(&y)) else {
                    continue;
                };
                let operator_matches = |a, b| {
                    self.by_ea[0]
                        .get(&a)
                        .and_then(|&i| self.assigned[i])
                        .is_some_and(|v| {
                            matches!(v.kind, Kind::Exact | Kind::Near)
                                && self.data[1].functions[v.target].ea == b
                        })
                };
                if self.owner_conflict(x, y)
                    || !a.iter().any(|a| {
                        b.iter().any(|b| {
                            a.shape == b.shape
                                && operator_matches(a.before_call, b.before_call)
                                && operator_matches(a.after_call, b.after_call)
                        })
                    })
                {
                    continue;
                }
                supporting.entry((x, y)).or_default().insert(i);
            }
        }
        self.bindings = unique_pairs(supporting.keys().copied());
        self.binding_owners = self.bindings.iter().map(|(&i, &j)| (j, i)).collect();
        supporting.retain(|&(i, j), _| self.bindings.get(&i) == Some(&j));
        if self.binding_parents != supporting {
            self.binding_parents = supporting;
            self.ranked = None;
        }
        // Native bindings can contradict an earlier exact shape, such as two
        // getters of different globals. Revoke it even if the true body changed
        // too much to accept automatically.
        let invalid: Vec<_> = self
            .assigned
            .iter()
            .enumerate()
            .filter_map(|(i, a)| a.filter(|a| self.witness_conflict(i, a.target)).map(|_| i))
            .collect();
        let mut changed = invalid.len();
        for i in invalid {
            self.unassign(i);
        }
        let pairs: Vec<_> = self.bindings.iter().map(|(&i, &j)| (i, j)).collect();
        for (i, j) in pairs {
            if self.assigned[i].is_some()
                || self.reverse[j].is_some()
                || self.witness_conflict(i, j)
            {
                continue;
            }
            // This is a native declaration of identity, not a body-similarity
            // inference. Preserve it even when the implementation was rewritten.
            if self.assign(i, j, Kind::Binding, 1.) {
                changed += 1;
            }
        }
        changed
    }

    fn update_code_sites(&mut self, supported: &mut BTreeMap<(usize, usize), BTreeSet<usize>>) {
        let parents: Vec<_> = self
            .assigned
            .iter()
            .enumerate()
            .filter_map(|(i, a)| {
                let a = a.as_ref()?;
                matches!(a.kind, Kind::Exact | Kind::Near).then_some((i, a.target))
            })
            .collect();
        for (i, j) in parents {
            if self.data[0].functions[i].code_sites.is_empty()
                || self.data[1].functions[j].code_sites.is_empty()
            {
                continue;
            }
            let e = self.base(i, j).evidence;
            if e.coarse < 0.45 || e.opcodes < 0.65 {
                continue;
            }
            let groups = |side: usize, f: &Function| {
                let mut out = BTreeMap::<(String, String), BTreeSet<usize>>::new();
                for site in &f.code_sites {
                    let Some(&target) = self.by_ea[side].get(&site.target) else {
                        continue;
                    };
                    let before = f
                        .string_sites
                        .iter()
                        .rev()
                        .find(|s| s.instruction < site.instruction);
                    let after = f
                        .string_sites
                        .iter()
                        .find(|s| s.instruction > site.instruction);
                    let (Some(before), Some(after)) = (before, after) else {
                        continue;
                    };
                    if site.instruction - before.instruction > 48
                        || after.instruction - site.instruction > 48
                        || before.text.len() < 3
                        || after.text.len() < 3
                        || before.text == after.text
                    {
                        continue;
                    }
                    out.entry((before.text.clone(), after.text.clone()))
                        .or_default()
                        .insert(target);
                }
                out
            };
            let aa = groups(0, &self.data[0].functions[i]);
            let bb = groups(1, &self.data[1].functions[j]);
            let mut candidates = Vec::new();
            let a = &self.data[0].functions[i];
            let b = &self.data[1].functions[j];
            if !a.exact.is_empty() && a.exact == b.exact {
                let at_instruction = |side: usize, f: &Function| {
                    let mut out = BTreeMap::<u32, BTreeSet<usize>>::new();
                    for site in &f.code_sites {
                        if let Some(&target) = self.by_ea[side].get(&site.target) {
                            out.entry(site.instruction).or_default().insert(target);
                        }
                    }
                    out
                };
                let a = at_instruction(0, a);
                let b = at_instruction(1, b);
                for (instruction, xs) in a {
                    let Some(ys) = b.get(&instruction) else {
                        continue;
                    };
                    if xs.len() != 1 || ys.len() != 1 {
                        continue;
                    }
                    let x = *xs.first().unwrap();
                    let y = *ys.first().unwrap();
                    candidates.push((x, y));
                }
            }
            for (key, a) in aa {
                let Some(b) = bb.get(&key) else { continue };
                // Repeated labels and multiple callbacks in one literal-bounded
                // registration region are ambiguous, even when ordinals match.
                if a.len() != 1 || b.len() != 1 {
                    continue;
                }
                let x = *a.first().unwrap();
                let y = *b.first().unwrap();
                candidates.push((x, y));
            }
            for (x, y) in unique_pairs(candidates) {
                if self.witness_conflict(x, y)
                    || self.assigned[x].is_some_and(|a| a.target != y && self.locked(x))
                    || self.reverse[y].is_some_and(|owner| owner != x && self.locked(owner))
                {
                    continue;
                }
                let e = self.base(x, y).evidence;
                if e.coarse >= 0.5 && e.opcodes >= 0.65 || self.expanded_binding(x, y) {
                    supported.entry((x, y)).or_default().insert(i);
                }
            }
        }
    }

    fn expanded_binding(&mut self, i: usize, j: usize) -> bool {
        let e = self.base(i, j).evidence;
        let a = &self.data[0].functions[i];
        let b = &self.data[1].functions[j];
        let n = a.coarse.len();
        let m = b.coarse.len();
        let ratio = n.min(m) as f32 / n.max(m).max(1) as f32;
        let fine_coverage = e.fine * (n + m) as f32 / (2 * n.min(m).max(1)) as f32;
        if n.min(m) < 20
            || !(0.2..=0.8).contains(&ratio)
            || e.left_coverage.max(e.right_coverage) < 0.85
            || fine_coverage < 0.85
        {
            return false;
        }
        let cutoff = ((self.data[0].functions.len() + self.data[1].functions.len() + 1) as f32
            / 9.)
            .ln()
            .max(0.01);
        // Registration identity plus preservation of the smaller implementation
        // and a distinctive diagnostic can establish an expanded callback. Its
        // overall opcode ratio alone necessarily falls when new work is added.
        a.strings.iter().any(|s| {
            s.len() >= 8
                && self
                    .ref_weights
                    .get(&token(format!("S:{s}").as_bytes()))
                    .is_some_and(|&weight| weight >= cutoff)
                && b.strings.iter().any(|t| s.trim() == t.trim())
        })
    }

    fn site_matches(&mut self) -> usize {
        let mut added = 0;
        for (i, j) in unique_pairs(self.sites.keys().copied()) {
            if self.assigned[i].is_some_and(|a| a.target == j)
                || self.locked(i)
                || self.reverse[j].is_some_and(|owner| self.locked(owner))
            {
                continue;
            }
            let e = self.base(i, j).evidence;
            let kind = if e.coarse >= 0.55 && e.opcodes >= 0.7 {
                Kind::Near
            } else if self.expanded_binding(i, j) {
                Kind::Expanded
            } else {
                continue;
            };
            if self.witness_conflict(i, j) {
                continue;
            }
            if let Some(owner) = self.reverse[j] {
                self.unassign(owner);
            }
            self.unassign(i);
            if self.assign(i, j, kind, 1.) {
                added += 1;
            }
        }
        added
    }

    fn exact_call_context(&self, i: usize, j: usize) -> (usize, bool) {
        let a = &self.data[0].functions[i];
        let b = &self.data[1].functions[j];
        let mut supported = 0;
        for (aa, bb) in [
            (&a.call_sites, &b.call_sites),
            (&a.code_sites, &b.code_sites),
        ] {
            for site in aa {
                let Some(&callee) = self.by_ea[0].get(&site.target) else {
                    continue;
                };
                let Some(mapped) = self.assigned[callee] else {
                    continue;
                };
                if !matches!(mapped.kind, Kind::Exact | Kind::Near) {
                    continue;
                }
                let at: Vec<_> = bb
                    .iter()
                    .filter(|s| s.instruction == site.instruction)
                    .collect();
                // A missing/ambiguous inventory reference is unknown evidence,
                // not a contradiction. Never guess a callee from its ordinal.
                if at.len() != 1 {
                    continue;
                }
                let Some(&target) = self.by_ea[1].get(&at[0].target) else {
                    continue;
                };
                if target != mapped.target {
                    return (supported, true);
                }
                supported += 1;
            }
        }
        (supported, false)
    }

    fn refine_exact(&mut self) -> usize {
        let mut proposals = Vec::new();
        let mut owners = BTreeMap::<usize, usize>::new();
        for i in 0..self.exact.len() {
            if self.assigned[i].is_some() || self.holdout.contains_key(&i) {
                continue;
            }
            let mut compatible = Vec::new();
            let mut contradicted = false;
            for &j in &self.exact[i] {
                if self.witness_conflict(i, j) {
                    continue;
                }
                let (support, conflict) = self.exact_call_context(i, j);
                if conflict {
                    contradicted = true;
                } else {
                    compatible.push((j, support));
                }
            }
            if compatible.len() == 1 && compatible[0].1 > 0 && contradicted {
                let j = compatible[0].0;
                proposals.push((i, j));
                *owners.entry(j).or_default() += 1;
            }
        }
        proposals
            .into_iter()
            .filter(|&(i, j)| owners[&j] == 1 && self.assign(i, j, Kind::Exact, 1.))
            .count()
    }

    fn models(&mut self) {
        let mut units: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (i, f) in self.data[0].functions.iter().enumerate() {
            if !f.unit.is_empty() {
                units.entry(&f.unit).or_default().push(i);
            }
        }
        self.positions.fill(None);
        for members in units.values() {
            let good: Vec<_> = members
                .iter()
                .enumerate()
                .filter_map(|(p, &i)| {
                    self.assigned[i]
                        .filter(|a| {
                            !matches!(a.kind, Kind::Likely | Kind::Expanded | Kind::Lineage)
                                && self.data[0].functions[i].coarse.len() >= 8
                        })
                        .map(|a| (p, a.target))
                })
                .collect();
            if good.len() < 3 {
                continue;
            }
            let mut by_target = good.clone();
            by_target.sort_unstable_by_key(|p| p.1);
            let mut clusters: Vec<Vec<(usize, usize)>> = vec![Vec::new()];
            for p in by_target {
                if clusters
                    .last()
                    .unwrap()
                    .last()
                    .is_some_and(|q| p.1 > q.1 + 60)
                {
                    clusters.push(Vec::new());
                }
                clusters.last_mut().unwrap().push(p);
            }
            let mut points = clusters.into_iter().max_by_key(Vec::len).unwrap();
            if points.len() < 3 || points.len() as f32 / (good.len() as f32) < 0.65 {
                continue;
            }
            let lo = points.first().unwrap().1.saturating_sub(8);
            let hi = (points.last().unwrap().1 + 8).min(self.data[1].functions.len() - 1);
            points.sort_unstable();
            let n = points.len() as f64;
            let mx = points.iter().map(|p| p.0 as f64).sum::<f64>() / n;
            let my = points.iter().map(|p| p.1 as f64).sum::<f64>() / n;
            let covariance = points
                .iter()
                .map(|p| (p.0 as f64 - mx) * (p.1 as f64 - my))
                .sum::<f64>();
            let variance = (points
                .iter()
                .map(|p| (p.0 as f64 - mx).powi(2))
                .sum::<f64>()
                * points
                    .iter()
                    .map(|p| (p.1 as f64 - my).powi(2))
                    .sum::<f64>())
            .sqrt();
            if covariance / variance.max(1.) < 0.75 {
                continue;
            }
            for (p, &i) in members.iter().enumerate() {
                let k = points.partition_point(|q| q.0 < p);
                let pred = if k == 0 {
                    points[0].1 as f32 + p as f32 - points[0].0 as f32
                } else if k == points.len() {
                    points[k - 1].1 as f32 + p as f32 - points[k - 1].0 as f32
                } else {
                    let (x, y) = points[k - 1];
                    let (xx, yy) = points[k];
                    y as f32 + (yy as f32 - y as f32) * (p - x) as f32 / (xx - x) as f32
                };
                self.positions[i] = Some((pred, lo, hi));
            }
        }
    }

    fn expand(&mut self) {
        for i in 0..self.pools.len() {
            if self.assigned[i].is_some() {
                continue;
            }
            if !self.holdout.contains_key(&i) {
                self.pools[i].extend(&self.exact[i]);
            }
            if let Some(&j) = self.witnesses.get(&i) {
                self.pools[i].insert(j);
            }
            let mut votes = HashMap::<usize, u32>::new();
            for &t in &self.graph[0].calls[i] {
                if let Some(a) = self.assigned[t]
                    && self.graph[1].callers[a.target].len() <= 180
                {
                    for &j in &self.graph[1].callers[a.target] {
                        *votes.entry(j).or_default() += 1;
                    }
                }
            }
            for &t in &self.graph[0].callers[i] {
                if let Some(a) = self.assigned[t]
                    && self.graph[1].calls[a.target].len() <= 60
                {
                    for &j in &self.graph[1].calls[a.target] {
                        *votes.entry(j).or_default() += 1;
                    }
                }
            }
            let mut votes: Vec<_> = votes.into_iter().collect();
            votes.sort_unstable_by_key(|&(j, n)| (std::cmp::Reverse(n), j));
            self.pools[i].extend(votes.into_iter().take(48).map(|(j, _)| j));
            if let Some((p, _, _)) = self.positions[i] {
                let p = p.max(0.) as usize;
                self.pools[i].extend(p.saturating_sub(20)..(p + 21).min(self.reverse.len()));
            }
        }
        for &(i, j) in self.virtuals.keys() {
            if !self.holdout.contains_key(&i) {
                self.pools[i].insert(j);
            }
        }
        for &(i, j) in self.sites.keys() {
            self.pools[i].insert(j);
        }
    }

    fn fill_cache(&mut self) {
        let fs = self.data.map(|d| &d.functions);
        self.cache
            .par_iter_mut()
            .enumerate()
            .for_each(|(i, cache)| {
                if self.assigned[i].is_some() {
                    return;
                }
                for &j in &self.pools[i] {
                    cache.entry(j).or_insert_with(|| {
                        static_score(
                            &fs[0][i],
                            &fs[1][j],
                            &self.masks[j],
                            &self.references[0][i],
                            &self.references[1][j],
                            &self.ref_weights,
                        )
                    });
                }
            });
    }

    fn base(&mut self, i: usize, j: usize) -> Static {
        *self.cache[i].entry(j).or_insert_with(|| {
            static_score(
                &self.data[0].functions[i],
                &self.data[1].functions[j],
                &self.masks[j],
                &self.references[0][i],
                &self.references[1][j],
                &self.ref_weights,
            )
        })
    }

    fn score(&self, i: usize, j: usize) -> Evidence {
        let st = self.cache[i][&j];
        let mut e = st.evidence;
        let mut sum = 0.;
        let mut weight = 0.;
        for (aa, bb, w) in [
            (&self.context.calls[0][i], &self.context.calls[1][j], 0.65),
            (
                &self.context.callers[0][i],
                &self.context.callers[1][j],
                0.35,
            ),
        ] {
            if !aa.is_empty() || !bb.is_empty() {
                let (value, count) = overlap(aa, bb, |t| self.call_weights[t]);
                sum += value * w;
                weight += w;
                e.shared_edges += count;
            }
        }
        e.context = if weight > 0. { sum / weight } else { 0. };
        e.call_sites = self.sites.get(&(i, j)).copied().unwrap_or(0);
        let sequence = 0.57 * e.coarse + 0.28 * e.fine + 0.15 * e.opcodes;
        let mut numerator = 0.76 * sequence + 0.07 * e.cfg;
        let mut denominator = 0.83;
        if st.has_refs {
            numerator += 0.08 * e.references;
            denominator += 0.08;
        }
        if weight > 0. {
            numerator += 0.09 * e.context;
            denominator += 0.09;
        }
        e.score = numerator / denominator;
        if e.call_sites > 0 {
            e.score += (1. - e.score) * 0.2;
        }
        if self.virtuals.contains_key(&(i, j)) && !self.holdout.contains_key(&i) {
            e.score += (1. - e.score) * 0.12;
        }
        if let Some((p, lo, hi)) = self.positions[i] {
            let local = (lo..=hi).contains(&j);
            e.locality = if local {
                (-(j as f32 - p).abs() / 10.).exp()
            } else {
                0.
            };
            e.score = 0.94 * e.score + 0.04 * f32::from(local) + 0.02 * e.locality;
        }
        let n = self.data[0].functions[i].coarse.len();
        let m = self.data[1].functions[j].coarse.len();
        let fine_coverage = e.fine * (n + m) as f32 / (2 * n.min(m).max(1)) as f32;
        e.containment = 0.5 * e.left_coverage.max(e.right_coverage)
            + 0.2 * fine_coverage.min(1.)
            + 0.3 * e.context;
        e
    }

    // Keep occupied targets in the snapshot: reconsideration and unresolved
    // diagnostics need them, while assignment stages filter them as they read.
    fn rankings(&mut self) -> Arc<[Vec<Ranked>]> {
        if let Some(ranked) = &self.ranked {
            return Arc::clone(ranked);
        }
        self.update_context();
        self.update_sites();
        self.models();
        self.expand();
        self.fill_cache();
        let ranked: Vec<_> = (0..self.pools.len())
            .into_par_iter()
            .map(|i| {
                if self.assigned[i].is_some() {
                    return Vec::new();
                }
                let mut ranked: Vec<_> = self.pools[i]
                    .iter()
                    .copied()
                    .filter(|&j| !self.witness_conflict(i, j) && !self.body_conflict(i, j))
                    .map(|j| Ranked {
                        j,
                        evidence: self.score(i, j),
                    })
                    .collect();
                ranked.sort_unstable_by(|a, b| {
                    b.evidence
                        .score
                        .total_cmp(&a.evidence.score)
                        .then(a.j.cmp(&b.j))
                });
                ranked
            })
            .collect();
        Arc::clone(self.ranked.insert(ranked.into()))
    }

    fn aligned_roles(&mut self) -> usize {
        let mut labels = BTreeMap::<(usize, usize), Vec<String>>::new();
        let tables: Vec<_> = self.data[0]
            .vmts
            .iter()
            .filter_map(|(name, a)| {
                self.data[1]
                    .vmts
                    .get(name)
                    .map(|b| (name.clone(), a.clone(), b.clone()))
            })
            .collect();
        for (name, aa, bb) in tables {
            let aa: Vec<_> = aa
                .iter()
                .filter(|(s, _)| **s >= 0)
                .filter_map(|(_, a)| self.by_ea[0].get(a).copied())
                .collect();
            let bb: Vec<_> = bb
                .iter()
                .filter(|(s, _)| **s >= 0)
                .filter_map(|(_, a)| self.by_ea[1].get(a).copied())
                .collect();
            if aa.len().min(bb.len()) < 3 {
                continue;
            }
            let anchors: Vec<_> = aa
                .iter()
                .enumerate()
                .filter_map(|(x, &i)| {
                    let a = self.assigned[i]?;
                    if !matches!(a.kind, Kind::Exact | Kind::Near) {
                        return None;
                    }
                    let positions: Vec<_> = bb
                        .iter()
                        .enumerate()
                        .filter(|(_, j)| **j == a.target)
                        .map(|(y, _)| y)
                        .collect();
                    (positions.len() == 1).then(|| (x, positions[0]))
                })
                .collect();
            if anchors.len() < 2 || anchors.windows(2).any(|w| w[0].1 >= w[1].1) {
                continue;
            }
            let unshifted =
                anchors.len() >= 3 && aa.len() == bb.len() && anchors.iter().all(|(x, y)| x == y);
            let mut spans: Vec<_> = anchors
                .windows(2)
                .map(|window| {
                    let (ax, ay) = window[0];
                    let (bx, by) = window[1];
                    ordering::Gap {
                        left: aa[ax + 1..bx].to_vec(),
                        right: bb[ay + 1..by].to_vec(),
                    }
                })
                .collect();
            if unshifted {
                let (x, y) = anchors[0];
                spans.push(ordering::Gap {
                    left: aa[..x].to_vec(),
                    right: bb[..y].to_vec(),
                });
                let (x, y) = *anchors.last().unwrap();
                spans.push(ordering::Gap {
                    left: aa[x + 1..].to_vec(),
                    right: bb[y + 1..].to_vec(),
                });
            }
            for gap in spans {
                if gap.left.is_empty() || gap.right.is_empty() {
                    continue;
                }
                let mut scores: Vec<Vec<_>> = gap
                    .left
                    .iter()
                    .map(|&i| {
                        gap.right
                            .iter()
                            .map(|&j| {
                                if self.assigned[i].is_some() || !self.role_compatible(i, j) {
                                    return None;
                                }
                                let e = self.score(i, j);
                                Some(
                                    0.57 * e.coarse
                                        + 0.28 * e.fine
                                        + 0.15 * e.opcodes
                                        + 0.2 * e.references
                                        + 0.2 * e.context,
                                )
                            })
                            .collect()
                    })
                    .collect();
                self.remove_indistinguishable(&gap, &mut scores);
                for (i, j, _) in ordering::ordered_pairs(&gap, &scores, 0.08) {
                    labels.entry((i, j)).or_default().push(name.clone());
                }
            }
        }
        let mut added = 0;
        for (i, j) in unique_pairs(labels.keys().copied()) {
            if !self.holdout.contains_key(&i) && self.assign(i, j, Kind::Role, 1.) {
                self.roles
                    .insert((i, j), labels.remove(&(i, j)).unwrap_or_default());
                added += 1;
            }
        }
        added
    }

    fn role_compatible(&mut self, i: usize, j: usize) -> bool {
        if self.witness_conflict(i, j) || self.reverse[j].is_some_and(|owner| owner != i) {
            return false;
        }
        self.base(i, j);
        let e = self.score(i, j);
        if self.distinctive_conflict(i, j) && e.call_sites == 0 {
            return false;
        }
        e.coarse >= 0.9 && e.fine >= 0.8
            || e.coarse >= 0.5 && e.shared_references >= 1 && e.references >= 0.5
            || e.coarse >= 0.65 && e.context >= 0.75 && e.shared_edges >= 1
            || e.coarse >= 0.5 && e.context >= 0.7 && e.shared_edges >= 3
            // Across optimization modes, argument spills can dominate these
            // wrappers. Class/VMT alignment plus a fully agreeing mapped call
            // neighborhood is independent evidence of their identity.
            || e.coarse >= 0.45 && e.opcodes >= 0.7 && e.context >= 0.95 && e.shared_edges >= 1
    }

    fn remove_indistinguishable(&self, gap: &ordering::Gap, scores: &mut [Vec<Option<f32>>]) {
        let mut ambiguous = Vec::new();
        for (x, &i) in gap.left.iter().enumerate() {
            for (y, &j) in gap.right.iter().enumerate() {
                if scores[x][y].is_none() {
                    continue;
                }
                let e = self.score(i, j);
                if self.distinctive_conflict(i, j) && e.call_sites == 0 {
                    ambiguous.push((x, y));
                    continue;
                }
                let indistinguishable = gap.right.iter().enumerate().any(|(yy, &jj)| {
                    if yy == y || scores[x][yy].is_none() {
                        return false;
                    }
                    let a = &self.data[1].functions[j];
                    let b = &self.data[1].functions[jj];
                    let other = self.score(i, jj);
                    a.coarse == b.coarse
                        && a.fine == b.fine
                        && a.ops == b.ops
                        && e.call_sites <= other.call_sites
                        && e.references < other.references + 0.1
                        && e.context < other.context + 0.1
                }) || gap.left.iter().enumerate().any(|(xx, &ii)| {
                    if xx == x || scores[xx][y].is_none() {
                        return false;
                    }
                    let a = &self.data[0].functions[i];
                    let b = &self.data[0].functions[ii];
                    let other = self.score(ii, j);
                    a.coarse == b.coarse
                        && a.fine == b.fine
                        && a.ops == b.ops
                        && e.call_sites <= other.call_sites
                        && e.references < other.references + 0.1
                        && e.context < other.context + 0.1
                });
                if indistinguishable {
                    ambiguous.push((x, y));
                }
            }
        }
        for (x, y) in ambiguous {
            scores[x][y] = None;
        }
    }

    fn ordered_gaps(&mut self) -> usize {
        self.update_context();
        let gaps = ordering::gaps(
            &self.data[0].functions,
            &self.data[1].functions,
            &self.assigned,
        );
        let mut proposals = Vec::new();
        for gap in gaps {
            let mut scores: Vec<Vec<_>> = gap
                .left
                .iter()
                .map(|&i| {
                    gap.right
                        .iter()
                        .map(|&j| {
                            if self.holdout.contains_key(&i)
                                || self.witness_conflict(i, j)
                                || self.body_conflict(i, j)
                            {
                                return None;
                            }
                            self.base(i, j);
                            let e = self.score(i, j);
                            let n = self.data[0].functions[i].coarse.len();
                            let supported = n >= 5
                                && (e.coarse >= 0.9 && e.opcodes >= 0.9
                                    || e.coarse >= 0.65
                                        && e.shared_references >= 1
                                        && e.references >= 0.45
                                    || e.coarse >= 0.55
                                        && (e.call_sites > 0
                                            || e.shared_edges >= 2 && e.context >= 0.65));
                            // Fine register allocation is deliberately not the order
                            // model: neighboring optimizer lookalikes can cross there.
                            supported.then_some(
                                0.65 * e.coarse
                                    + 0.2 * e.opcodes
                                    + 0.1 * e.references
                                    + 0.05 * e.context,
                            )
                        })
                        .collect()
                })
                .collect();
            self.remove_indistinguishable(&gap, &mut scores);
            proposals.extend(ordering::ordered_pairs(&gap, &scores, 0.08));
        }
        proposals
            .into_iter()
            .filter(|&(i, j, margin)| self.assign(i, j, Kind::Order, margin))
            .count()
    }

    fn joint_siblings(&mut self) -> usize {
        let rankings = self.rankings();
        let mut edges = vec![Vec::<Ranked>::new(); rankings.len()];
        let mut owners = vec![Vec::new(); self.reverse.len()];
        let mut overcrowded = BTreeSet::new();
        for (i, rs) in rankings.iter().enumerate() {
            let n = self.data[0].functions[i].coarse.len();
            let mut available = rs.iter().filter(|r| self.reverse[r.j].is_none()).peekable();
            let Some(&best) = available.peek() else {
                continue;
            };
            for &r in available {
                let e = r.evidence;
                if best.evidence.score - e.score > 0.04 {
                    break;
                }
                let supported = e.shared_edges >= 2
                    || e.call_sites > 0
                    || e.shared_references >= 1 && e.references >= 0.45
                    || e.coarse >= 0.94 && e.fine >= 0.94;
                if n >= 10
                    && e.score >= 0.875
                    && e.coarse >= 0.81
                    && supported
                    && (!self.distinctive_conflict(i, r.j) || e.call_sites > 0)
                {
                    edges[i].push(r);
                    owners[r.j].push(i);
                }
            }
            if edges[i].len() > 4 {
                overcrowded.extend(edges[i].iter().map(|r| r.j));
            }
        }
        let mut seen = vec![false; edges.len()];
        let mut proposals = Vec::new();
        for start in 0..edges.len() {
            if seen[start] || edges[start].is_empty() {
                continue;
            }
            let mut left = vec![start];
            seen[start] = true;
            let mut right = BTreeSet::new();
            let mut cursor = 0;
            while cursor < left.len() {
                for r in &edges[left[cursor]] {
                    if right.insert(r.j) {
                        for &i in &owners[r.j] {
                            if !seen[i] {
                                seen[i] = true;
                                left.push(i);
                            }
                        }
                    }
                }
                cursor += 1;
            }
            if left.len() < 2 || right.iter().any(|j| overcrowded.contains(j)) {
                continue;
            }
            left.sort_unstable();
            let right: Vec<_> = right.into_iter().collect();
            let mut scores: Vec<Vec<_>> = left
                .iter()
                .map(|&i| {
                    right
                        .iter()
                        .map(|&j| edges[i].iter().find(|r| r.j == j).map(|r| r.evidence.score))
                        .collect()
                })
                .collect();
            // Locality can rank candidates, but must not manufacture identity
            // for otherwise indistinguishable normalized bodies.
            self.remove_indistinguishable(
                &ordering::Gap {
                    left: left.clone(),
                    right: right.clone(),
                },
                &mut scores,
            );
            let Some((best, solution)) = joint_solution(&scores, None) else {
                continue;
            };
            for (x, &y) in solution.iter().enumerate() {
                let Some(y) = y else { continue };
                let alternative = joint_solution(&scores, Some((x, y))).map(|r| r.0);
                let margin = alternative.map_or(1., |a| best - a);
                if margin >= 0.025 {
                    proposals.push((left[x], right[y], margin));
                }
            }
        }
        proposals
            .into_iter()
            .filter(|&(i, j, margin)| {
                let kind = if !self.holdout.contains_key(&i) && self.exact[i].contains(&j) {
                    Kind::Exact
                } else {
                    Kind::Near
                };
                self.assign(i, j, kind, margin)
            })
            .count()
    }

    fn choose(&mut self, round: usize, expanded: bool) -> usize {
        let rankings = self.rankings();
        let mut candidates = Vec::new();
        let mut reverse = vec![None::<(f32, usize)>; self.reverse.len()];
        for (i, rs) in rankings.iter().enumerate() {
            let f = &self.data[0].functions[i];
            let n = f.coarse.len();
            let mut available = rs.iter().filter(|r| self.reverse[r.j].is_none()).peekable();
            // A slightly smaller lookalike must not win merely because the
            // better equal-size alternative is outside the containment range.
            if expanded
                && available.peek().is_some_and(|r| {
                    let m = self.data[1].functions[r.j].coarse.len();
                    r.evidence.score >= 0.78 && n.min(m) as f32 / n.max(m).max(1) as f32 > 0.9
                })
            {
                continue;
            }
            let mut ranked = Vec::new();
            for row in available {
                let e = row.evidence;
                if self.distinctive_conflict(i, row.j) && e.call_sites == 0 {
                    continue;
                }
                let m = self.data[1].functions[row.j].coarse.len();
                let mut score = e.score;
                if expanded {
                    if self.distinctive_conflict(i, row.j) {
                        continue;
                    }
                    let ratio = n.min(m) as f32 / n.max(m).max(1) as f32;
                    if n.min(m) < 50 || !(0.16..=0.9).contains(&ratio) {
                        continue;
                    }
                    let coverage = e.left_coverage.max(e.right_coverage);
                    let fine_coverage = e.fine * (n + m) as f32 / (2 * n.min(m).max(1)) as f32;
                    let corroborated = e.shared_edges >= 4 && e.context >= 0.5
                        || e.shared_references >= 2 && e.shared_edges >= 2;
                    if coverage < 0.78 || fine_coverage < 0.62 || !corroborated {
                        continue;
                    }
                    score = e.containment;
                    if score < 0.78 {
                        continue;
                    }
                }
                ranked.push((score, *row));
                if reverse[row.j].is_none_or(|(s, ii)| score > s || score == s && i < ii) {
                    reverse[row.j] = Some((score, i));
                }
            }
            if expanded {
                ranked.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then(a.1.j.cmp(&b.1.j)));
            }
            if let Some(&(score, row)) = ranked.first() {
                let margin = score - ranked.get(1).map_or(0., |r| r.0);
                let e = row.evidence;
                let evidence = e.shared_edges >= 2
                    || e.call_sites > 0
                    || e.shared_references >= 1 && e.references >= 0.45
                    || self.roles.contains_key(&(i, row.j));
                let close = e.coarse >= 0.96 && e.fine >= 0.89 && n >= 10;
                let exact_context = !self.holdout.contains_key(&i)
                    && self.exact[i].contains(&row.j)
                    && e.shared_edges >= 1
                    && e.context >= 0.85
                    && margin >= 0.02;
                // A long, very similar helper with one well-mapped neighbor
                // should not fall off a cliff at exactly 96% coarse similarity.
                // Require separation from siblings and independent context.
                let sparse_helper = n >= 24
                    && score >= 0.90
                    && e.coarse >= 0.90
                    && e.fine >= 0.90
                    && margin >= 0.05
                    && (e.call_sites > 0 || e.shared_edges >= 1 && e.context >= 0.65);
                let site_identity = e.call_sites > 0
                    && n >= 5
                    && e.coarse >= 0.55
                    && e.opcodes >= 0.7
                    && margin >= 0.05
                    && score >= 0.65;
                // Later rounds have a denser call graph, allowing weaker body
                // similarity when several mapped neighbors agree.
                let body_likely = round >= 2
                    && score >= 0.78
                    && e.coarse >= 0.66
                    && margin >= 0.025
                    && n >= 8
                    && evidence;
                let graph_likely = round >= 4
                    && score >= 0.70
                    && e.coarse >= 0.55
                    && margin >= 0.035
                    && n >= 12
                    && e.context >= 0.65
                    && e.shared_edges >= 3;
                let deep_likely = round >= 6
                    && score >= 0.66
                    && e.coarse >= 0.5
                    && margin >= 0.04
                    && n >= 10
                    && e.context >= 0.80
                    && e.shared_edges >= 5;
                let kind = if !expanded && exact_context {
                    Some(Kind::Exact)
                } else if expanded && margin >= 0.025 {
                    Some(Kind::Expanded)
                } else if !expanded
                    && (site_identity
                        || sparse_helper
                        || score >= 0.875
                            && e.coarse >= 0.81
                            && margin >= 0.025
                            && n >= 5
                            && (evidence || close))
                {
                    Some(Kind::Near)
                } else if !expanded && (body_likely || graph_likely || deep_likely) {
                    Some(Kind::Likely)
                } else {
                    None
                };
                if let Some(kind) = kind {
                    candidates.push((score, i, row.j, kind, margin));
                }
            }
        }
        candidates.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then(a.1.cmp(&b.1)));
        let mut added = 0;
        for (_, i, j, kind, margin) in candidates {
            if reverse[j].is_some_and(|(_, ii)| ii == i) && self.assign(i, j, kind, margin) {
                added += 1;
            }
        }
        added
    }

    fn reconsider(&mut self) -> usize {
        let rankings = self.rankings();
        let mut proposals = Vec::new();
        for (i, rs) in rankings.iter().enumerate() {
            let Some(row) = rs.first() else { continue };
            let Some(owner) = self.reverse[row.j] else {
                continue;
            };
            if self.locked(owner) {
                continue;
            }
            let e = row.evidence;
            let margin = e.score - rs.get(1).map_or(0., |r| r.evidence.score);
            let supported = e.call_sites > 0
                || e.shared_references >= 1 && e.references >= 0.45
                || e.shared_edges >= 2 && e.context >= 0.7;
            if e.score < 0.9 || e.coarse < 0.85 || e.fine < 0.85 || margin < 0.04 || !supported {
                continue;
            }
            self.base(owner, row.j);
            let incumbent = self.score(owner, row.j);
            if e.score >= incumbent.score + 0.06
                || e.fine >= incumbent.fine + 0.12 && e.context >= 0.65
            {
                proposals.push((e.score - incumbent.score, i, row.j, owner, margin));
            }
        }
        proposals.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then(a.1.cmp(&b.1)));
        let mut changed = 0;
        for (_, i, j, owner, margin) in proposals {
            if self.assigned[i].is_none() && self.reverse[j] == Some(owner) {
                self.unassign(owner);
                if self.assign(i, j, Kind::Near, margin) {
                    changed += 1;
                }
            }
        }
        changed
    }

    pub fn fit(&mut self) {
        self.ranked = None;
        if self.options.verbose {
            eprintln!(
                "Retrieving {} candidates per function",
                self.options.candidates
            );
        }
        self.pools = retrieval::retrieve(
            &self.data[0].functions,
            &self.data[1].functions,
            self.options.candidates,
            &self
                .assigned
                .iter()
                .map(Option::is_none)
                .collect::<Vec<_>>(),
        )
        .into_iter()
        .map(|p| p.into_iter().collect())
        .collect();
        for round in 0..self.options.rounds {
            let diagnostic = self.diagnostic_matches();
            self.update_context();
            let bindings = self.named_bindings();
            self.update_sites();
            let sites = self.site_matches() + bindings;
            let refined = self.refine_exact();
            if sites + refined > 0 {
                self.update_context();
            }
            let roles = self.aligned_roles();
            let ordered = self.ordered_gaps();
            let revised = self.reconsider();
            let joint = self.joint_siblings();
            let added = self.choose(round, false);
            let expanded = if round >= 3 {
                self.choose(round, true)
            } else {
                0
            };
            if self.options.verbose {
                eprintln!(
                    "Round {}: +{} body, +{} diagnostic, +{} sites, +{} refined exact, +{} joint, {} revised, +{} role, +{} order, +{} expanded; {} matched ({:.1}s)",
                    round + 1,
                    added,
                    diagnostic,
                    sites,
                    refined,
                    joint,
                    revised,
                    roles,
                    ordered,
                    expanded,
                    self.assigned.iter().flatten().count(),
                    self.start.elapsed().as_secs_f64()
                );
            }
            if round >= 6
                && added
                    + roles
                    + ordered
                    + expanded
                    + diagnostic
                    + sites
                    + refined
                    + joint
                    + revised
                    == 0
            {
                break;
            }
        }
    }

    pub fn add_lineage(&mut self, proposals: &[(usize, usize)]) -> usize {
        self.update_context();
        let mut count = 0;
        let mut seen = BTreeMap::<usize, usize>::new();
        for &(_, j) in proposals {
            *seen.entry(j).or_default() += 1;
        }
        for &(i, j) in proposals {
            if self.assigned[i].is_some()
                || self.reverse[j].is_some()
                || seen[&j] != 1
                || self.holdout.contains_key(&i)
                || self.witness_conflict(i, j)
                || self.body_conflict(i, j)
            {
                continue;
            }
            self.base(i, j);
            let e = self.score(i, j);
            if e.coarse >= 0.6
                && e.fine >= 0.5
                && (!self.distinctive_conflict(i, j) || e.call_sites > 0)
                && (e.shared_edges >= 2 && e.context >= 0.5
                    || e.shared_references >= 1 && e.references >= 0.45
                    || e.call_sites > 0
                    || e.coarse >= 0.9 && e.fine >= 0.85)
                && self.assign(i, j, Kind::Lineage, 0.)
            {
                count += 1;
            }
        }
        count
    }

    pub fn report(&mut self) -> Report {
        let rankings = self.rankings();
        let mut rows = Vec::new();
        let mut by_kind = BTreeMap::new();
        for (i, ranked) in rankings.iter().enumerate() {
            let assigned = self.assigned[i];
            let target = assigned
                .map(|a| a.target)
                .or_else(|| ranked.first().map(|r| r.j));
            let mut evidence = if let Some(j) = target {
                self.base(i, j);
                self.score(i, j)
            } else {
                Evidence::default()
            };
            if assigned.is_some_and(|a| a.kind == Kind::Expanded) {
                evidence.score = evidence.containment;
            }
            let f = &self.data[0].functions[i];
            let kind = assigned.map(|a| {
                if self.exact[i].contains(&a.target) {
                    Kind::Exact
                } else {
                    a.kind
                }
            });
            if let Some(k) = kind {
                *by_kind.entry(k).or_insert(0) += 1;
            }
            rows.push(Row {
                source: f.ea,
                name: f.name.clone(),
                unit: f.unit.clone(),
                category: f.category.clone(),
                maintained: f.maintained,
                original: f.original.map(address),
                instructions: f.coarse.len(),
                target: target.map(|j| address(self.data[1].functions[j].ea)),
                target_name: target.map(|j| self.data[1].functions[j].name.clone()),
                target_instructions: target.map_or(0, |j| self.data[1].functions[j].coarse.len()),
                kind,
                margin: assigned.map_or_else(
                    || {
                        ranked.first().map_or(0., |r| {
                            r.evidence.score - ranked.get(1).map_or(0., |r| r.evidence.score)
                        })
                    },
                    |a| a.margin,
                ),
                evidence,
                shared_strings: target.map_or_else(Vec::new, |j| {
                    f.strings
                        .iter()
                        .filter(|s| self.data[1].functions[j].strings.contains(s))
                        .cloned()
                        .collect()
                }),
                roles: target
                    .and_then(|j| self.roles.get(&(i, j)).cloned())
                    .unwrap_or_default(),
                alternatives: if assigned.is_some() {
                    Vec::new()
                } else {
                    ranked
                        .iter()
                        .take(3)
                        .map(|r| Alternative {
                            target: self.data[1].functions[r.j].ea,
                            score: r.evidence.score,
                            assigned_to: self.reverse[r.j]
                                .map(|t| address(self.data[0].functions[t].ea)),
                        })
                        .collect()
                },
            });
        }
        let mut validation = Validation {
            total: self.holdout.len(),
            ..Validation::default()
        };
        for (&i, &j) in &self.holdout {
            if let Some(a) = self.assigned[i] {
                validation.matched += 1;
                if a.target == j {
                    validation.correct += 1;
                } else {
                    validation.wrong.push([
                        address(self.data[0].functions[i].ea),
                        address(self.data[1].functions[j].ea),
                        address(self.data[1].functions[a.target].ea),
                    ]);
                }
            }
        }
        Report {
            version: RESULT_VERSION,
            settings: BTreeMap::from([
                ("candidates".into(), self.options.candidates),
                ("rounds".into(), self.options.rounds),
                ("holdout".into(), self.options.holdout),
                ("jobs".into(), rayon::current_num_threads()),
            ]),
            via: None,
            binaries: self.data.map(|d| d.binary.clone()),
            labels: self.data.map(|d| d.display_name()),
            via_label: None,
            sha256: self.data.map(|d| d.sha256.clone()),
            functions: self.data.map(|d| d.functions.len()),
            matched: self.assigned.iter().flatten().count(),
            by_kind,
            seconds: self.start.elapsed().as_secs_f64(),
            scored_pairs: self.cache.iter().map(HashMap::len).sum(),
            holdout: validation,
            rows,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn function(ea: u32, start: u64, n: usize) -> Function {
        let seq: Vec<_> = (start..start + n as u64).collect();
        Function {
            ea,
            name: format!("misleading_{ea}"),
            bytes: (n * 3) as u32,
            coarse: seq.clone(),
            fine: seq.clone(),
            ops: seq,
            cfg: [1, 0, 0, 1],
            ..Function::default()
        }
    }
    fn index(functions: Vec<Function>) -> Index {
        Index {
            version: INDEX_VERSION,
            sha256: "fixture".into(),
            recipe: String::new(),
            binary: String::new(),
            label: String::new(),
            unavailable_directories: Vec::new(),
            unavailable_functions: Vec::new(),
            undecoded: Vec::new(),
            functions,
            vmts: BTreeMap::new(),
        }
    }

    #[test]
    fn outlined_leaf_keeps_its_callers_at_the_wrapper() {
        let mut left = index(vec![
            function(0x1000, 0, 20),
            function(0x1100, 100, 20),
            function(0x1200, 200, 25),
        ]);
        let mut right = index(vec![
            function(0x2000, 0, 20),
            function(0x2100, 100, 20),
            function(0x2200, 200, 25),
            function(0x2300, 300, 7),
        ]);
        for i in 0..2 {
            left.functions[i].calls = vec![0x1200, 0x1200];
            right.functions[i].calls = vec![0x2300];
        }
        right.functions[3].calls = vec![0x2200];
        right.functions[3].call_sites = vec![CallSite {
            target: 0x2200,
            instruction: 3,
        }];
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.assign(0, 0, Kind::Near, 1.0);
        assert!(!matcher.body_conflict(2, 2));
        matcher.assign(1, 1, Kind::Near, 1.0);
        assert!(matcher.body_conflict(2, 2));
        assert!(!matcher.body_conflict(2, 3));
        matcher.graph[1].calls[1].push(2);
        assert!(!matcher.body_conflict(2, 2));
    }

    #[test]
    fn heldout_reordered_bodies_match_without_names_or_addresses() {
        let mut left = index(
            (0..12)
                .map(|i| function(0x1000 + i * 0x100, i as u64 * 100, 20))
                .collect(),
        );
        let mut right = index(
            (0..12)
                .map(|i| function(0x8000 + i * 0x100, (11 - i) as u64 * 100, 20))
                .collect(),
        );
        for (i, f) in left.functions.iter_mut().enumerate() {
            f.exact = format!("body_{i}");
        }
        for (i, f) in right.functions.iter_mut().enumerate() {
            f.exact = format!("body_{}", 11 - i);
        }
        let options = Options {
            holdout: 12,
            ..Options::default()
        };
        let mut matcher = Matcher::new(&left, &right, options);
        assert!(matcher.assigned.iter().all(Option::is_none));
        matcher.fit();
        let report = matcher.report();
        assert_eq!(report.holdout.correct, 12);
        assert!(report.holdout.wrong.is_empty());
        assert_eq!(
            matcher
                .assigned
                .iter()
                .flatten()
                .map(|a| a.target)
                .collect::<BTreeSet<_>>()
                .len(),
            12
        );
    }

    #[test]
    fn class_identity_overrides_crossed_identical_shapes() {
        let mut left = index(vec![function(0x1000, 0, 20), function(0x2000, 100, 20)]);
        let mut right = index(vec![function(0x8000, 100, 20), function(0x9000, 0, 20)]);
        left.functions[0].exact = "A".into();
        left.functions[1].exact = "B".into();
        right.functions[0].exact = "B".into();
        right.functions[1].exact = "A".into();
        for (name, a, b) in [("TPlanet", 0x1000, 0x8000), ("TShip", 0x2000, 0x9000)] {
            left.vmts.insert(name.into(), BTreeMap::from([(-4, a)]));
            right.vmts.insert(name.into(), BTreeMap::from([(-4, b)]));
        }
        let matcher = Matcher::new(&left, &right, Options::default());
        assert_eq!(matcher.assigned[0].unwrap().target, 0);
        assert_eq!(matcher.assigned[1].unwrap().target, 1);
        assert_eq!(matcher.assigned[0].unwrap().kind, Kind::Role);
    }

    #[test]
    fn expanded_body_recovers_a_small_core_with_call_context() {
        let mut aa: Vec<_> = (0..5)
            .map(|i| function(0x1000 + i * 0x100, i as u64 * 100, 20))
            .collect();
        let mut bb: Vec<_> = (0..5)
            .map(|i| function(0x8000 + i * 0x100, i as u64 * 100, 20))
            .collect();
        for i in 0..5 {
            aa[i].exact = format!("anchor_{i}");
            bb[i].exact = format!("anchor_{i}");
        }
        let mut a = function(0x2000, 1000, 240);
        let mut b = function(0x9000, 1080, 80);
        a.calls = aa.iter().map(|f| f.ea).collect();
        b.calls = bb.iter().map(|f| f.ea).collect();
        aa.push(a);
        bb.push(b);
        let left = index(aa);
        let right = index(bb);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert_eq!(matcher.assigned[5].unwrap().target, 5);
        assert_eq!(matcher.assigned[5].unwrap().kind, Kind::Expanded);
        let report = matcher.report();
        assert_eq!(report.rows[5].evidence.right_coverage, 1.);
        assert!((report.rows[5].evidence.left_coverage - 1. / 3.).abs() < 0.0001);
        assert_eq!(report.rows[5].evidence.shared_edges, 5);
    }

    #[test]
    fn tiny_ambiguous_bodies_and_unrelated_code_are_not_forced() {
        let left = index(vec![
            function(0x1000, 0, 2),
            function(0x2000, 0, 2),
            function(0x3000, 1000, 30),
        ]);
        let right = index(vec![
            function(0x8000, 0, 2),
            function(0x9000, 0, 2),
            function(0xa000, 2000, 30),
        ]);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert!(matcher.assigned.iter().all(Option::is_none));
    }

    #[test]
    fn ordered_neighbors_resolve_crossed_optimizer_lookalikes() {
        let mut aa: Vec<_> = (0..5)
            .map(|i| function(0x1000 + i * 0x100, i as u64 * 100, 20))
            .collect();
        let mut bb: Vec<_> = (0..5)
            .map(|i| function(0x8000 + i * 0x100, i as u64 * 100, 20))
            .collect();
        for i in [0, 3, 4] {
            aa[i].exact = format!("anchor_{i}");
            bb[i].exact = format!("anchor_{i}");
        }
        // Two neighboring wrappers have identical coarse code; register/stack
        // changes make each fine sequence resemble the other wrapper more.
        for i in [1, 2] {
            aa[i].coarse = vec![7; 20];
            bb[i].coarse = vec![7; 20];
            aa[i].ops = vec![8; 20];
            bb[i].ops = vec![8; 20];
        }
        bb[1].fine = aa[2].fine.clone();
        bb[2].fine = aa[1].fine.clone();
        for f in aa.iter_mut().chain(&mut bb) {
            f.unit = "Wrappers".into();
        }
        let left = index(aa);
        let right = index(bb);
        let run = |jobs| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(jobs)
                .build()
                .unwrap()
                .install(|| {
                    let mut matcher = Matcher::new(&left, &right, Options::default());
                    matcher.fit();
                    assert_eq!(matcher.assigned[1].unwrap().kind, Kind::Order);
                    matcher
                        .assigned
                        .iter()
                        .map(|a| a.map(|a| a.target))
                        .collect::<Vec<_>>()
                })
        };
        assert_eq!(run(1), vec![Some(0), Some(1), Some(2), Some(3), Some(4)]);
        assert_eq!(run(1), run(4));
    }

    #[test]
    fn enormous_serializer_is_not_a_containment_match_for_a_tiny_one() {
        let mut aa: Vec<_> = (0..5)
            .map(|i| function(0x1000 + i * 0x100, i as u64 * 100, 20))
            .collect();
        let mut bb: Vec<_> = (0..5)
            .map(|i| function(0x8000 + i * 0x100, i as u64 * 100, 20))
            .collect();
        for i in 0..5 {
            aa[i].exact = format!("anchor_{i}");
            bb[i].exact = format!("anchor_{i}");
        }
        let mut a = function(0x2000, 1000, 60);
        let mut b = function(0x9000, 1000, 1200);
        a.calls = aa.iter().map(|f| f.ea).collect();
        b.calls = bb.iter().map(|f| f.ea).collect();
        aa.push(a);
        bb.push(b);
        let left = index(aa);
        let right = index(bb);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert!(matcher.assigned[5].is_none());
    }

    #[test]
    fn sibling_assignment_uses_total_loss_instead_of_independent_margins() {
        let mut aa = vec![function(0x1000, 1000, 100), function(0x2000, 1000, 100)];
        let sibling = &mut aa[1];
        for seq in [&mut sibling.coarse, &mut sibling.fine, &mut sibling.ops] {
            seq[98] = 9000;
            seq[99] = 9001;
        }
        let mut bb = aa.clone();
        for (i, f) in bb.iter_mut().enumerate() {
            f.ea = 0x8000 + i as u32 * 0x1000;
            f.coarse[97] = 8000;
            f.fine[97] = 8000;
            f.ops[97] = 8000;
        }
        let left = index(aa);
        let right = index(bb);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert_eq!(matcher.assigned[0].unwrap().target, 0);
        assert_eq!(matcher.assigned[1].unwrap().target, 1);
        let scores = vec![vec![Some(0.99), Some(0.972)], vec![Some(0.972), Some(0.99)]];
        let best = joint_solution(&scores, None).unwrap().0;
        assert!(best - joint_solution(&scores, Some((0, 0))).unwrap().0 > 0.025);
    }

    #[test]
    fn indistinguishable_siblings_are_not_assigned_by_joint_or_local_order() {
        let mut aa = vec![
            function(0x1000, 0, 20),
            function(0x2000, 100, 20),
            function(0x3000, 100, 20),
            function(0x4000, 200, 20),
        ];
        for (i, f) in aa.iter_mut().enumerate() {
            f.unit = "Repeated".into();
            f.exact = if i == 1 || i == 2 {
                "duplicate".into()
            } else {
                format!("anchor_{i}")
            };
        }
        let mut bb = aa.clone();
        for (i, f) in bb.iter_mut().enumerate() {
            f.ea = 0x8000 + i as u32 * 0x100;
            f.unit.clear();
        }
        let left = index(aa);
        let right = index(bb);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert!(matcher.assigned[1].is_none());
        assert!(matcher.assigned[2].is_none());
    }

    #[test]
    fn sparse_long_helper_uses_its_single_corroborating_neighbor() {
        let mut anchor_a = function(0x1000, 0, 20);
        let mut anchor_b = function(0x8000, 0, 20);
        anchor_a.exact = "anchor".into();
        anchor_b.exact = "anchor".into();
        let mut a = function(0x2000, 1000, 100);
        let mut b = function(0x9000, 1000, 90);
        a.calls = vec![anchor_a.ea];
        b.calls = vec![anchor_b.ea];
        let left = index(vec![anchor_a, a]);
        let right = index(vec![anchor_b, b]);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert_eq!(matcher.assigned[1].unwrap().target, 1);
        assert_eq!(matcher.assigned[1].unwrap().kind, Kind::Near);
    }

    #[test]
    fn matched_caller_site_recovers_short_helper_below_coarse_shortcut() {
        let mut a = function(0x1000, 0, 100);
        let mut b = function(0x8000, 0, 100);
        a.exact = "caller".into();
        b.exact = "caller".into();
        a.calls = vec![0x2000];
        b.calls = vec![0x9000];
        a.call_sites = vec![CallSite {
            instruction: 10,
            target: 0x2000,
        }];
        b.call_sites = vec![CallSite {
            instruction: 10,
            target: 0x9000,
        }];
        let left = index(vec![a, function(0x2000, 1000, 20)]);
        let right = index(vec![b, function(0x9000, 1000, 18)]);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert_eq!(matcher.assigned[1].unwrap().target, 1);
        // Call-site provenance remains independently visible in the report.
        assert_eq!(matcher.report().rows[1].evidence.call_sites, 1);
    }

    #[test]
    fn unique_diagnostic_reclaims_target_from_weak_assignment() {
        let mut a = function(0x1000, 1000, 100);
        let mut b = function(0x8000, 1000, 95);
        a.strings = vec!["Error.EquipmentImageName".into()];
        b.strings = a.strings.clone();
        let left = index(vec![a, function(0x2000, 1020, 75)]);
        let right = index(vec![b]);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        // Simulate a stale/early heuristic assignment; normal assign() already
        // prevents this conflict before it can consume the target.
        matcher.assigned[1] = Some(Assignment {
            target: 0,
            kind: Kind::Expanded,
            margin: 0.1,
        });
        matcher.reverse[0] = Some(1);
        assert_eq!(matcher.diagnostic_matches(), 1);
        assert_eq!(matcher.assigned[0].unwrap().target, 0);
        assert!(matcher.assigned[1].is_none());
        assert_eq!(matcher.add_lineage(&[(1, 0)]), 0);
    }

    #[test]
    fn moved_diagnostic_does_not_reserve_dissimilar_helper() {
        let mut a = function(0x1000, 1000, 100);
        a.strings = vec!["Error.MessageMovedToHelper".into()];
        let mut moved = function(0x9000, 9000, 20);
        moved.strings = a.strings.clone();
        let left = index(vec![a]);
        let right = index(vec![function(0x8000, 1000, 100), moved]);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        assert!(matcher.witnesses.is_empty());
        matcher.fit();
        assert_eq!(matcher.assigned[0].unwrap().target, 0);
    }

    #[test]
    fn missing_sibling_is_an_unmatched_alternative_to_completion() {
        let scores = vec![vec![Some(0.99), None], vec![None, Some(0.88)]];
        let best = joint_solution(&scores, None).unwrap().0;
        let without_weak = joint_solution(&scores, Some((1, 1))).unwrap();
        assert_eq!(without_weak.1, vec![Some(0), None]);
        assert!(best - without_weak.0 < 0.025);
    }

    #[test]
    fn unchanged_neighbors_do_not_force_deleted_and_inserted_generic_bodies() {
        let mut aa = vec![
            function(0x1000, 0, 20),
            function(0x2000, 1000, 100),
            function(0x3000, 200, 20),
        ];
        for i in [0, 2] {
            aa[i].exact = format!("anchor_{i}");
        }
        for f in &mut aa {
            f.unit = "Shapes".into();
        }
        let mut bb = aa.clone();
        for (i, f) in bb.iter_mut().enumerate() {
            f.ea = 0x8000 + i as u32 * 0x100;
            f.unit.clear();
        }
        let changed = &mut bb[1];
        for seq in [&mut changed.coarse, &mut changed.fine, &mut changed.ops] {
            for (i, token) in seq.iter_mut().enumerate().skip(75) {
                *token = 9000 + i as u64;
            }
        }
        let mut left = index(aa);
        let mut right = index(bb);
        left.vmts.insert(
            "TShape".into(),
            BTreeMap::from([(0, 0x1000), (4, 0x2000), (8, 0x3000)]),
        );
        right.vmts.insert(
            "TShape".into(),
            BTreeMap::from([(0, 0x8000), (4, 0x8100), (8, 0x8200)]),
        );
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert!(matcher.assigned[1].is_none());
    }

    #[test]
    fn virtual_slot_alignment_does_not_name_identical_siblings() {
        let mut aa = vec![
            function(0x1000, 0, 20),
            function(0x2000, 100, 20),
            function(0x3000, 100, 20),
            function(0x4000, 200, 20),
        ];
        for i in [0, 3] {
            aa[i].exact = format!("anchor_{i}");
        }
        let mut bb = aa.clone();
        for (i, f) in bb.iter_mut().enumerate() {
            f.ea = 0x8000 + i as u32 * 0x100;
        }
        let mut left = index(aa);
        let mut right = index(bb);
        left.vmts.insert(
            "TRepeated".into(),
            BTreeMap::from([(0, 0x1000), (4, 0x2000), (8, 0x3000), (12, 0x4000)]),
        );
        right.vmts.insert(
            "TRepeated".into(),
            BTreeMap::from([(0, 0x8000), (4, 0x8100), (8, 0x8200), (12, 0x8300)]),
        );
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert!(matcher.assigned[1].is_none());
        assert!(matcher.assigned[2].is_none());
    }

    #[test]
    fn translated_diagnostic_does_not_block_corroborated_expansion() {
        let mut aa: Vec<_> = (0..5)
            .map(|i| function(0x1000 + i * 0x100, i as u64 * 100, 20))
            .collect();
        let mut bb = aa.clone();
        for i in 0..5 {
            aa[i].exact = format!("anchor_{i}");
            bb[i].exact = aa[i].exact.clone();
            bb[i].ea += 0x7000;
        }
        let mut a = function(0x2000, 1000, 80);
        let mut b = function(0x9000, 1000, 300);
        a.calls = aa.iter().map(|f| f.ea).collect();
        b.calls = bb.iter().map(|f| f.ea).collect();
        a.strings = vec!["Ошибка в procedure TPlanet.NextDay".into()];
        b.strings = vec!["Error in procedure TPlanet.NextDay".into()];
        aa.push(a);
        bb.push(b);
        let (left, right) = (index(aa), index(bb));
        let mut m = Matcher::new(&left, &right, Options::default());
        m.fit();
        assert_eq!(m.assigned[5].unwrap().target, 5);
        assert_eq!(m.assigned[5].unwrap().kind, Kind::Expanded);
    }

    #[test]
    fn absent_form_cannot_steal_surviving_forms_nonvirtual_callback() {
        let mut aa = vec![
            function(0x1000, 0, 40),
            function(0x2000, 100, 40),
            function(0x3000, 500, 24),
            function(0x4000, 501, 24),
        ];
        aa[0].code_sites = vec![CallSite {
            instruction: 10,
            target: 0x3000,
        }];
        aa[1].code_sites = vec![CallSite {
            instruction: 10,
            target: 0x4000,
        }];
        aa[2].exact = "unique_but_wrong_owner".into();
        aa[1].exact = "surviving_parent".into();
        let mut bb = vec![aa[1].clone(), aa[2].clone()];
        bb[0].ea = 0x8000;
        bb[1].ea = 0x9000;
        bb[0].code_sites[0].target = 0x9000;
        let (mut left, mut right) = (index(aa), index(bb));
        left.vmts
            .insert("TNewForm".into(), BTreeMap::from([(0, 0x1000)]));
        left.vmts
            .insert("TOldForm".into(), BTreeMap::from([(0, 0x2000)]));
        right
            .vmts
            .insert("TOldForm".into(), BTreeMap::from([(0, 0x8000)]));
        let mut m = Matcher::new(&left, &right, Options::default());
        assert!(m.assigned[2].is_none());
        m.fit();
        assert!(m.assigned[2].is_none());
        assert_eq!(m.assigned[3].unwrap().target, 1);
    }

    fn named_binding_fixture() -> (Index, Index) {
        let mut a = function(0x1000, 0, 70);
        let mut b = function(0x8000, 0, 350);
        for (f, callback, add, set) in [
            (&mut a, 0x2000, 0x4000, 0x5000),
            (&mut b, 0x9000, 0xb000, 0xc000),
        ] {
            f.string_sites = vec![
                StringSite {
                    instruction: 7,
                    text: "BoundOperation".into(),
                },
                StringSite {
                    instruction: 20,
                    text: "NextOperation".into(),
                },
            ];
            f.code_sites = vec![CallSite {
                instruction: 10,
                target: callback,
            }];
            f.call_sites = vec![
                CallSite {
                    instruction: 9,
                    target: add,
                },
                CallSite {
                    instruction: 11,
                    target: set,
                },
            ];
        }
        b.string_sites[1].text = "NewInsertedOperation".into();
        let mut aa = vec![
            a,
            function(0x2000, 1000, 20),
            function(0x3000, 2000, 20),
            function(0x4000, 3000, 20),
            function(0x5000, 4000, 20),
        ];
        let mut bb = vec![
            b,
            function(0x9000, 1001, 20),
            function(0xa000, 1000, 20),
            function(0xb000, 3000, 20),
            function(0xc000, 4000, 20),
        ];
        aa[1].exact = "global_getter".into();
        bb[2].exact = "global_getter".into();
        for i in [3, 4] {
            aa[i].exact = format!("operator_{i}");
            bb[i].exact = aa[i].exact.clone();
        }
        (index(aa), index(bb))
    }

    #[test]
    fn expanded_registrar_and_inserted_neighbor_override_false_exact_getter() {
        let (left, mut right) = named_binding_fixture();
        // Local register allocation may differ between compilers even though
        // the literal/pointer operands and both registration operators agree.
        right.functions[0].fine[8] = 999;
        let mut m = Matcher::new(&left, &right, Options::default());
        assert_eq!(m.assigned[1].unwrap().target, 2);
        assert!(m.assign(0, 0, Kind::Expanded, 1.));
        assert!(m.named_bindings() > 0);
        assert_eq!(m.assigned[1].unwrap().target, 1);
        assert_eq!(m.assigned[1].unwrap().kind, Kind::Binding);
        m.update_sites();
        assert_eq!(m.sites[&(1, 1)], 1);
        assert!(m.witness_conflict(1, 2));
    }

    #[test]
    fn native_registration_identifies_a_rewritten_callback() {
        let (left, mut right) = named_binding_fixture();
        right.functions[1] = function(0x9000, 9000, 80);
        let mut m = Matcher::new(&left, &right, Options::default());
        m.assign(0, 0, Kind::Expanded, 1.);
        m.named_bindings();
        assert_eq!(m.assigned[1].unwrap().target, 1);
        assert_eq!(m.assigned[1].unwrap().kind, Kind::Binding);
    }

    #[test]
    fn named_binding_needs_both_operators_and_unambiguous_label() {
        let (left, mut right) = named_binding_fixture();
        right.functions[0].call_sites[1].target = 0xb000;
        let mut m = Matcher::new(&left, &right, Options::default());
        m.assign(0, 0, Kind::Expanded, 1.);
        m.named_bindings();
        assert!(m.bindings.is_empty());
        let (left, mut right) = named_binding_fixture();
        let p = &mut right.functions[0];
        p.string_sites.push(StringSite {
            instruction: 37,
            text: "BoundOperation".into(),
        });
        p.code_sites.push(CallSite {
            instruction: 40,
            target: 0xa000,
        });
        p.call_sites.extend([
            CallSite {
                instruction: 39,
                target: 0xb000,
            },
            CallSite {
                instruction: 41,
                target: 0xc000,
            },
        ]);
        let mut m = Matcher::new(&left, &right, Options::default());
        m.assign(0, 0, Kind::Expanded, 1.);
        m.named_bindings();
        assert!(m.bindings.is_empty());
    }

    fn callback_fixture(ambiguous: bool) -> (Index, Index) {
        let mut parent = function(0x1000, 0, 100);
        parent.exact = "registration".into();
        parent.code_sites = vec![
            CallSite {
                instruction: 10,
                target: 0x2000,
            },
            CallSite {
                instruction: 40,
                target: 0x3000,
            },
        ];
        parent.string_sites = vec![
            StringSite {
                instruction: 5,
                text: "FirstLabel".into(),
            },
            StringSite {
                instruction: 20,
                text: "SecondLabel".into(),
            },
            StringSite {
                instruction: 35,
                text: if ambiguous {
                    "FirstLabel".into()
                } else {
                    "ThirdLabel".into()
                },
            },
            StringSite {
                instruction: 50,
                text: if ambiguous {
                    "SecondLabel".into()
                } else {
                    "FourthLabel".into()
                },
            },
        ];
        let mut aa = vec![
            parent,
            function(0x2000, 1000, 20),
            function(0x3000, 1000, 20),
        ];
        aa[1].exact = "identical".into();
        aa[2].exact = "identical".into();
        let mut bb = aa.clone();
        for (i, f) in bb.iter_mut().enumerate() {
            f.ea = 0x8000 + i as u32 * 0x1000;
        }
        bb[0].code_sites[0].target = 0x9000;
        bb[0].code_sites[1].target = 0xa000;
        // The containing function changed: these tests must exercise literal
        // bindings, not the stronger identical-parent instruction positions.
        bb[0].exact = "changed_registration".into();
        bb[0].coarse[99] = 9999;
        bb[0].fine[99] = 9999;
        bb[0].ops[99] = 9999;
        (index(aa), index(bb))
    }

    #[test]
    fn unique_registration_literals_resolve_identical_callbacks_without_callers() {
        let (left, right) = callback_fixture(false);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert_eq!(matcher.assigned[1].unwrap().target, 1);
        assert_eq!(matcher.assigned[2].unwrap().target, 2);
        assert_eq!(matcher.report().rows[1].evidence.call_sites, 1);
    }

    #[test]
    fn repeated_registration_labels_do_not_identify_different_callbacks() {
        let (left, right) = callback_fixture(true);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert!(matcher.assigned[1].is_none());
        assert!(matcher.assigned[2].is_none());
    }

    #[test]
    fn multiple_callbacks_between_same_literal_landmarks_remain_ambiguous() {
        let (mut left, mut right) = callback_fixture(false);
        for data in [&mut left, &mut right] {
            data.functions[0].code_sites[1].instruction = 15;
        }
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert!(matcher.assigned[1].is_none());
        assert!(matcher.assigned[2].is_none());
    }

    #[test]
    fn late_registration_binding_reconsiders_weak_callback_assignment() {
        let (left, right) = callback_fixture(false);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        assert!(matcher.assign(1, 2, Kind::Likely, 0.1));
        assert!(matcher.assign(0, 0, Kind::Near, 1.));
        matcher.update_context();
        matcher.update_sites();
        assert_eq!(matcher.site_matches(), 2);
        assert_eq!(matcher.assigned[1].unwrap().target, 1);
        assert_eq!(matcher.assigned[2].unwrap().target, 2);
    }

    #[test]
    fn disjoint_diagnostics_do_not_identify_similar_expanded_wrappers() {
        let mut aa: Vec<_> = (0..5)
            .map(|i| function(0x1000 + i * 0x100, i as u64 * 100, 20))
            .collect();
        let mut bb: Vec<_> = (0..5)
            .map(|i| function(0x8000 + i * 0x100, i as u64 * 100, 20))
            .collect();
        for i in 0..5 {
            aa[i].exact = format!("anchor_{i}");
            bb[i].exact = format!("anchor_{i}");
        }
        let mut a = function(0x2000, 1000, 240);
        let mut b = function(0x9000, 1080, 80);
        a.calls = aa.iter().map(|f| f.ea).collect();
        b.calls = bb.iter().map(|f| f.ea).collect();
        a.strings = vec!["Error.Script NewlyIntroducedOperation".into()];
        b.strings = vec!["Error.Script DifferentOldOperation".into()];
        aa.push(a);
        bb.push(b);
        let left = index(aa);
        let right = index(bb);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert!(matcher.assigned[5].is_none());
    }

    #[test]
    fn expanded_callback_requires_binding_preserved_core_and_shared_diagnostic() {
        let (mut left, mut right) = callback_fixture(false);
        left.functions[1] = function(0x2000, 1000, 164);
        right.functions[1] = function(0x9000, 1000, 77);
        let a = &mut left.functions[1];
        for seq in [&mut a.coarse, &mut a.fine, &mut a.ops] {
            for (i, token) in seq.iter_mut().take(8).enumerate() {
                *token = 9000 + i as u64;
            }
        }
        left.functions[1].strings = vec!["Error.OperationReadsData".into()];
        right.functions[1].strings = left.functions[1].strings.clone();
        let mut matcher = Matcher::new(&left, &right, Options::default());
        assert!(!matcher.witnesses.contains_key(&1));
        matcher.fit();
        assert_eq!(matcher.assigned[1].unwrap().target, 1);
        assert_eq!(matcher.assigned[1].unwrap().kind, Kind::Expanded);
        right.functions[1].strings.clear();
        let mut without_diagnostic = Matcher::new(&left, &right, Options::default());
        without_diagnostic.fit();
        assert!(without_diagnostic.assigned[1].is_none());
    }

    #[test]
    fn identical_parent_instruction_positions_identify_callbacks_without_literals() {
        let (mut left, mut right) = callback_fixture(true);
        right.functions[0].exact = left.functions[0].exact.clone();
        right.functions[0].coarse = left.functions[0].coarse.clone();
        right.functions[0].fine = left.functions[0].fine.clone();
        right.functions[0].ops = left.functions[0].ops.clone();
        left.functions[0].string_sites.clear();
        right.functions[0].string_sites.clear();
        let mut matcher = Matcher::new(&left, &right, Options::default());
        matcher.fit();
        assert_eq!(matcher.assigned[1].unwrap().target, 1);
        assert_eq!(matcher.assigned[2].unwrap().target, 2);
    }

    fn exact_call_fixture(trusted: bool) -> (Index, Index) {
        let mut aa: Vec<_> = (0..3)
            .map(|i| function(0x1000 + i * 0x100, i as u64 * 100, 20))
            .collect();
        if trusted {
            for (i, f) in aa.iter_mut().enumerate() {
                f.exact = format!("callee_{i}");
            }
        }
        let mut bb = aa.clone();
        for (i, f) in bb.iter_mut().enumerate() {
            f.ea = 0x8000 + i as u32 * 0x100;
        }
        for i in 0..2 {
            let mut a = function(0x2000 + i * 0x100, 1000, 40);
            let mut b = function(0x9000 + i * 0x100, 1000, 40);
            a.exact = "same_wrapper".into();
            b.exact = a.exact.clone();
            a.call_sites = vec![
                CallSite {
                    instruction: 10,
                    target: 0x1000,
                },
                CallSite {
                    instruction: 25,
                    target: 0x1100 + i * 0x100,
                },
            ];
            b.call_sites = vec![
                CallSite {
                    instruction: 10,
                    target: 0x8000,
                },
                CallSite {
                    instruction: 25,
                    target: 0x8200 - i * 0x100,
                },
            ];
            a.calls = a.call_sites.iter().map(|s| s.target).collect();
            b.calls = b.call_sites.iter().map(|s| s.target).collect();
            aa.push(a);
            bb.push(b);
        }
        (index(aa), index(bb))
    }

    #[test]
    fn trusted_callee_contradictions_refine_identical_body_buckets() {
        let (left, right) = exact_call_fixture(true);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        assert_eq!(matcher.refine_exact(), 2);
        assert_eq!(matcher.assigned[3].unwrap().target, 4);
        assert_eq!(matcher.assigned[4].unwrap().target, 3);
    }

    #[test]
    fn exact_bucket_refinement_does_not_guess_unknown_or_tied_callees() {
        let (left, right) = exact_call_fixture(false);
        let mut matcher = Matcher::new(&left, &right, Options::default());
        assert_eq!(matcher.refine_exact(), 0);
        let (left, mut right) = exact_call_fixture(true);
        right.functions[3].call_sites[1].target = 0x8100;
        let mut matcher = Matcher::new(&left, &right, Options::default());
        assert_eq!(matcher.refine_exact(), 0);
        let (mut left, right) = exact_call_fixture(true);
        left.functions[4].call_sites[1].target = 0x1100;
        let mut matcher = Matcher::new(&left, &right, Options::default());
        assert_eq!(matcher.refine_exact(), 0);
    }

    #[test]
    fn unique_body_cannot_cross_disjoint_known_virtual_class_owners() {
        let mut left = index(vec![function(0x1000, 0, 20), function(0x2000, 100, 20)]);
        let mut right = index(vec![function(0x8000, 100, 20), function(0x9000, 0, 20)]);
        left.functions[0].exact = "shape_a".into();
        left.functions[1].exact = "shape_b".into();
        right.functions[0].exact = "shape_b".into();
        right.functions[1].exact = "shape_a".into();
        // Ordinary virtual members, not the special destructor identity path.
        left.vmts
            .insert("TFirst".into(), BTreeMap::from([(8, 0x1000)]));
        left.vmts
            .insert("TSecond".into(), BTreeMap::from([(36, 0x2000)]));
        right
            .vmts
            .insert("TFirst".into(), BTreeMap::from([(16, 0x8000)]));
        right
            .vmts
            .insert("TSecond".into(), BTreeMap::from([(44, 0x9000)]));
        let mut matcher = Matcher::new(&left, &right, Options::default());
        assert!(matcher.assigned.iter().all(Option::is_none));
        matcher.fit();
        assert!(matcher.assigned.iter().all(Option::is_none));
        assert!(!matcher.assign(0, 1, Kind::Exact, 1.));
    }

    #[test]
    fn shared_inherited_class_owner_allows_implementation_to_move_slots() {
        let mut left = index(vec![function(0x1000, 0, 20), function(0x2000, 100, 20)]);
        let mut right = index(vec![function(0x8000, 0, 20), function(0x9000, 100, 20)]);
        for i in 0..2 {
            left.functions[i].exact = format!("shape_{i}");
            right.functions[i].exact = format!("shape_{i}");
        }
        left.vmts
            .insert("TBase".into(), BTreeMap::from([(8, 0x1000)]));
        left.vmts
            .insert("TChild".into(), BTreeMap::from([(8, 0x1000)]));
        right
            .vmts
            .insert("TBase".into(), BTreeMap::from([(20, 0x8000)]));
        right
            .vmts
            .insert("TChild".into(), BTreeMap::from([(20, 0x9000)]));
        let matcher = Matcher::new(&left, &right, Options::default());
        assert_eq!(matcher.assigned[0].unwrap().target, 0);
        assert_eq!(matcher.assigned[0].unwrap().kind, Kind::Exact);
    }
    #[test]
    fn assignment_handles_large_rectangles_and_forbidden_edges() {
        let mut scores = vec![vec![None; 40]; 48];
        for (i, row) in scores.iter_mut().enumerate().take(40) {
            row[i] = Some(1.0);
        }
        let (score, pairs) = joint_solution(&scores, Some((7, 7))).unwrap();
        assert_eq!(score, 39.0 * 0.125);
        assert_eq!(pairs.iter().flatten().count(), 39);
        assert_eq!(pairs[7], None);
        assert!(pairs[40..].iter().all(Option::is_none));
        assert_eq!(
            joint_solution(&[vec![], vec![]], None),
            Some((0.0, vec![None, None]))
        );
    }

    #[test]
    fn assignment_objective_agrees_with_exhaustive_partial_matchings() {
        fn exhaustive(
            rows: &[Vec<Option<f32>>],
            used: u32,
            forbidden: Option<(usize, usize)>,
            index: usize,
        ) -> f32 {
            let Some(row) = rows.get(index) else {
                return 0.0;
            };
            let mut best = exhaustive(rows, used, forbidden, index + 1);
            for (j, score) in row.iter().enumerate() {
                if used & (1 << j) == 0
                    && forbidden != Some((index, j))
                    && let Some(score) = score
                {
                    best = best.max(
                        score - 0.875 + exhaustive(rows, used | (1 << j), forbidden, index + 1),
                    );
                }
            }
            best
        }
        let mut random = 17u32;
        for n in 1..=5 {
            for m in 0..=5 {
                for _ in 0..16 {
                    let mut rows = vec![vec![None; m]; n];
                    for score in rows.iter_mut().flatten() {
                        random = random.wrapping_mul(1664525).wrapping_add(1013904223);
                        *score = match random % 5 {
                            0 => None,
                            value => Some(0.8 + value as f32 * 0.05),
                        };
                    }
                    for forbidden in [None, Some((n / 2, m / 2))] {
                        let (score, pairs) = joint_solution(&rows, forbidden).unwrap();
                        assert!((score - exhaustive(&rows, 0, forbidden, 0)).abs() < 1e-6);
                        assert_eq!(
                            pairs.iter().flatten().collect::<BTreeSet<_>>().len(),
                            pairs.iter().flatten().count()
                        );
                        assert!(pairs.iter().enumerate().all(|(i, j)| {
                            j.is_none_or(|j| forbidden != Some((i, j)) && rows[i][j].is_some())
                        }));
                    }
                }
            }
        }
    }
}
