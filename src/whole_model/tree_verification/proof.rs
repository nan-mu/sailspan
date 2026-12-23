//! Per-tree comparison requires one chain per legal input. Joint checks
//! retain all explicitly enumerated chains, including overlapping guards.
//! A later exit condition is never used to narrow an earlier observation.
use std::collections::{BTreeMap, BTreeSet};

use isla_lib::smt::{
    Sym,
    smtlib::{Ty, bits64},
};

use super::{
    NativeScope, Observation, ObservationIndex, ObservationKey as Site,
    solver::{Engine, Scope, Values, and, combine, eq, not, or},
};
use crate::whole_model::inference::Expression as E;

pub(super) struct ProofIndex {
    pub trees: Vec<Tree>,
    pub exclusive_packet: bool,
}

pub(super) struct Tree {
    pub site: Site,
    /// Slot n holds mutually exclusive cases with exactly n visits to
    /// this site in their strict prefix. No guard selected means absence.
    pub word: Vec<Vec<CaseProof>>,
}

pub(super) struct CaseProof {
    pub guard: E,
    pub fields: BTreeMap<String, E>,
    prior: BTreeMap<Site, usize>,
    pub(super) id: usize,
    pointer: Result<E, String>,
}

// At every cut, prove both absence of an uncovered continuation and
// exclusivity. This also rejects a child outside its parent's condition.
fn partition(engine: &mut Engine<'_>, parent: &E, children: &[E], cut: &str) -> Result<(), String> {
    let mut seen = E::Bool(false);
    let mut overlap = Vec::new();
    for (i, child) in children.iter().enumerate() {
        if i > 0 {
            overlap.push(and(seen.clone(), child.clone()));
        }
        seen = engine.bind(or(seen, child.clone()));
    }
    engine.exclude(
        not(eq(parent.clone(), seen)),
        &format!("incomplete or inconsistent coverage at {cut}"),
    )?;
    if !overlap.is_empty() {
        engine.exclude(
            combine(overlap, false),
            &format!("non-deterministic alternatives at {cut}"),
        )?;
    }
    Ok(())
}

// These coordinates are compared literally by same_payload, even when a
// context pointer itself is compared by role. The list is fixed per kind.
pub(super) fn coordinates(kind: &str) -> &'static [(&'static str, u32)] {
    match kind {
        "packet_read" | "packet_write" | "context_read" | "context_write" | "rodata_read" => {
            &[("offset", 64), ("width", 8)]
        }
        "map_read" | "map_write" => &[("map_id", 64), ("key", 32), ("offset", 64), ("width", 8)],
        "map_lookup" => &[("map_id", 64), ("key", 32)],
        "helper_call" => &[("helper_id", 64), ("map_id", 64), ("key", 32)],
        _ => &[],
    }
}

fn validate_fields(
    engine: &mut Engine<'_>,
    site: Site,
    guard: &E,
    fields: &mut BTreeMap<String, E>,
) -> Result<(), String> {
    let outputs: &[(&str, u32)] = match site.kind {
        "finish" => &[("action", 64)],
        "helper_call" => &[],
        "map_lookup" => &[("hit", 8)],
        "map_read" | "map_write" | "packet_read" | "packet_write" | "context_read"
        | "context_write" | "rodata_read" => &[("value", 0)],
        _ => return Err(format!("unsupported observation kind {}", site.kind)),
    };
    for &(name, width) in coordinates(site.kind).iter().chain(outputs) {
        let term = fields
            .get(name)
            .ok_or_else(|| format!("missing {name} at {site:?}"))?;
        if width != 0 && engine.width(term)? != width {
            return Err(format!("invalid {name} width at {site:?}"));
        }
    }
    let fields_width = fields.get("width").cloned();
    if let Some(value) = fields.get_mut("value") {
        let bytes = fields_width.ok_or("value without access width")?;
        let bits = engine.width(value)?;
        if !matches!(bits, 8 | 16 | 32 | 64) {
            return Err(format!("unsupported payload sort at {site:?}"));
        }
        // Some native events carry the accessed bytes in a zero-extended
        // register. Require a lossless comparison at the reported width.
        let mut widths = Vec::new();
        for n in [8, 16, 32, 64].into_iter().filter(|&n| n <= bits) {
            let declared = eq(bytes.clone(), bits64(u64::from(n / 8), 8));
            let fits = if n == bits {
                E::Bool(true)
            } else {
                eq(
                    E::Extract(bits - 1, n, value.clone().into()),
                    bits64(0, bits - n),
                )
            };
            widths.push(and(declared, fits));
        }
        engine.exclude(
            and(guard.clone(), not(combine(widths, false))),
            &format!("unproved payload width at {site:?}"),
        )?;
        if bits < 64 {
            *value = engine.bind(E::ZeroExtend(64 - bits, value.clone().into()));
        }
    }
    Ok(())
}

// Context words at byte offsets zero and four name the packet and its end.
// Only compare them by role after establishing the actual address read in
// each layout. Raw fields stay available to witnesses and determinacy checks.
fn pointer_role(
    engine: &mut Engine<'_>,
    layout: Option<(u64, u64)>,
    site: Site,
    guard: &E,
    fields: &BTreeMap<String, E>,
) -> Result<E, String> {
    if site.kind != "context_read" {
        return Ok(E::Bool(false));
    }
    let offset = fields["offset"].clone();
    let pointer = E::Bvult(offset.clone().into(), bits64(8, 64).into());
    let selected = and(guard.clone(), pointer.clone());
    if !engine.sat(&selected)? {
        return Ok(E::Bool(false));
    }
    let (base, ctx) = layout.ok_or("missing XDP entry layout for context pointer")?;
    let end = base
        .checked_add(engine.packet_capacity)
        .ok_or("packet layout overflow")?;
    let limit = ctx.checked_add(16).ok_or("context layout overflow")?;
    if base == 0
        || ctx == 0
        || end > u32::MAX.into()
        || limit > 1u64 << 32
        || (base < limit && ctx < end)
    {
        return Err("invalid or overlapping XDP entry regions".into());
    }
    let data = eq(offset.clone(), bits64(0, 64));
    let data_end = eq(offset, bits64(4, 64));
    let address = E::Ite(
        data.clone().into(),
        bits64(base, 64).into(),
        E::Bvadd(bits64(base, 64).into(), engine.packet_length().into()).into(),
    );
    let valid = and(
        or(data, data_end),
        and(
            eq(fields["width"].clone(), bits64(4, 8)),
            eq(fields["value"].clone(), address),
        ),
    );
    engine.exclude(
        and(selected, not(valid)),
        &format!("unproved context pointer role at {site:?}"),
    )?;
    Ok(pointer)
}

impl CaseProof {
    fn import<'a, I: ObservationIndex>(
        engine: &mut Engine<'_>,
        scope: &mut Scope<'a, I::Scope>,
        id: usize,
        index: &'a I,
        event: &'a I::Event,
    ) -> Result<Self, String> {
        let prefix = scope.import(engine, I::prefix(event))?;
        let mut fields = I::fields(event)
            .iter()
            .map(|(name, value)| Ok((name.clone(), prefix.value(engine, value)?)))
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        if I::site(event).kind == "helper_call" {
            // A request precedes its successful key read. Guard the logical
            // arguments at their own cut and prove they cover the request.
            let mut guards = Vec::new();
            for (cut, map_id, key) in index.helper_keys(event) {
                let read = scope.import(engine, cut)?;
                guards.push(read.guard.clone());
                for (name, value, width) in [("map_id", map_id, 64), ("key", key, 32)] {
                    let term = read.value(engine, value)?;
                    if engine.width(&term)? != width {
                        return Err(format!("invalid helper {name} width"));
                    }
                    let alt = fields.remove(name).unwrap_or_else(|| bits64(0, width));
                    fields.insert(
                        name.into(),
                        engine.bind(E::Ite(read.guard.clone().into(), term.into(), alt.into())),
                    );
                }
            }
            partition(engine, &prefix.guard, &guards, "helper key read")?;
        } else if index.helper_keys(event).next().is_some() {
            return Err("key projections on a non-helper event".into());
        }
        validate_fields(engine, I::site(event), &prefix.guard, &mut fields)?;
        let pointer = pointer_role(
            engine,
            index.xdp_layout(),
            I::site(event),
            &prefix.guard,
            &fields,
        );
        Ok(Self {
            id,
            pointer,
            guard: prefix.guard,
            fields,
            prior: BTreeMap::new(),
        })
    }

    pub fn predecessors(&self) -> impl Iterator<Item = (Site, usize)> + '_ {
        self.prior.iter().map(|(&site, &visits)| (site, visits))
    }

    pub fn before(&self, site: Site) -> usize {
        self.prior.get(&site).copied().unwrap_or(0)
    }

    pub fn same_payload(
        &self,
        engine: &mut Engine<'_>,
        other: &Self,
        by_role: bool,
    ) -> Result<E, String> {
        if !self.fields.keys().eq(other.fields.keys()) {
            return Ok(E::Bool(false));
        }
        let mut tests = Vec::new();
        for (name, value) in &self.fields {
            let rhs = &other.fields[name];
            if engine.width(value)? != engine.width(rhs)? {
                return Ok(E::Bool(false));
            }
            let same = eq(value.clone(), rhs.clone());
            tests.push(if by_role && name == "value" {
                or(same, and(self.pointer.clone()?, other.pointer.clone()?))
            } else {
                same
            });
        }
        Ok(combine(tests, true))
    }
}

/// Both reads must be unconditional initial projections. Require distinct
/// constant roles, so a value-dependent address or an intervening operation
/// cannot qualify. Resolving the roles also proves the native widths, actual
/// addresses, layout bounds and absence of truncation on this input domain.
pub(super) fn initial_context_pair(
    engine: &mut Engine<'_>,
    a: &Tree,
    b: &Tree,
) -> Result<bool, String> {
    fn single(tree: &Tree) -> Option<&CaseProof> {
        let [rank] = tree.word.as_slice() else {
            return None;
        };
        let [read] = rank.as_slice() else { return None };
        (tree.site.kind == "context_read").then_some(read)
    }
    let (Some(x), Some(y)) = (single(a), single(b)) else {
        return Ok(false);
    };
    if !(x.prior.is_empty() && y.prior == BTreeMap::from([(a.site, 1)])
        || y.prior.is_empty() && x.prior == BTreeMap::from([(b.site, 1)]))
    {
        return Ok(false);
    }
    for read in [x, y] {
        if engine.sat(&not(and(read.guard.clone(), read.pointer.clone()?)))? {
            return Ok(false);
        }
    }
    let at = |read: &CaseProof, n| eq(read.fields["offset"].clone(), bits64(n, 64));
    // Quantification is outside the choice of roles. A different binding
    // for each input would not prove two fixed, independent projections.
    for (m, n) in [(0, 4), (4, 0)] {
        if !engine.sat(&not(and(at(x, m), at(y, n))))? {
            return Ok(true);
        }
    }
    Ok(false)
}

type Slots<K> = Vec<((K, Sym), Ty, Sym)>;
enum Choices<K> {
    Independent,
    Probe(Slots<K>),
    Fixed(Slots<K>, Vec<E>),
}

/// One batch per complete private assignment. Case numbers are kept
/// local until the composite index records the native stride.
pub(super) struct Batches {
    pub entries: Vec<(ProofIndex, Vec<Option<usize>>)>,
    pub widths: Vec<u32>,
}

fn finite_width(ty: &Ty) -> Result<u32, String> {
    match ty {
        Ty::Bool => Ok(1),
        Ty::BitVec(n) if (1..=8).contains(n) => Ok(*n),
        _ => Err("private symbols outside finite enumeration budget".into()),
    }
}

impl ProofIndex {
    pub fn prove<I: ObservationIndex>(engine: &mut Engine<'_>, index: &I) -> Result<Self, String> {
        index.validate()?;
        Self::build(
            engine,
            index,
            None,
            &mut Choices::Independent,
            &index.references().collect::<Vec<_>>(),
        )
    }

    // Joint comparison admits explicitly enumerated overlapping alternatives.
    // The ordinary verifier still requires the original deterministic partition.
    pub(super) fn terminal<I: ObservationIndex>(
        engine: &mut Engine<'_>,
        index: &I,
        expand: bool,
    ) -> Result<Batches, String> {
        index.validate()?;
        let mut parents = Vec::new();
        let mut probe = if expand {
            Choices::Probe(vec![])
        } else {
            Choices::Independent
        };
        let refs = index.references().collect::<Vec<_>>();
        let proof = Self::build(engine, index, Some(&mut parents), &mut probe, &refs)?;
        let slots = match probe {
            Choices::Probe(slots) if !slots.is_empty() => slots,
            _ => {
                return Ok(Batches {
                    entries: vec![(proof, parents)],
                    widths: vec![],
                });
            }
        };
        let widths = slots
            .iter()
            .map(|(_, ty, _)| finite_width(ty))
            .collect::<Result<Vec<_>, _>>()?;
        let bits = widths.iter().sum::<u32>();
        if bits > 8 || parents.len().saturating_mul(1usize << bits) > 65_536 {
            return Err("private expansion budget exceeded".into());
        }
        let mut entries = vec![];
        for mask in 0..1u64 << bits {
            let mut packed = mask;
            let mut conditions = vec![];
            let mut values = vec![];
            for ((_, ty, original), &bits) in slots.iter().zip(&widths) {
                let part = packed & ((1u64 << bits) - 1);
                packed >>= bits;
                let value = if matches!(ty, Ty::Bool) {
                    E::Bool(part == 1)
                } else {
                    bits64(part, bits)
                };
                conditions.push(eq(E::Var(*original), value.clone()));
                values.push(value);
            }
            let assignment = engine.bind(combine(conditions, true));
            let mut fixed = Choices::Fixed(slots.clone(), values);
            let mut ids = vec![];
            let copy = Self::build(engine, index, Some(&mut ids), &mut fixed, &refs)?;
            if ids != parents {
                return Err("private expansion changed occurrence links".into());
            }
            proof.check_instance(engine, &copy, assignment)?;
            entries.push((copy, ids));
        }
        Ok(Batches { entries, widths })
    }

    fn check_instance(
        &self,
        engine: &mut Engine<'_>,
        copy: &Self,
        assignment: E,
    ) -> Result<(), String> {
        fn cases(proof: &ProofIndex) -> BTreeMap<usize, (Site, &CaseProof)> {
            proof
                .trees
                .iter()
                .flat_map(|tree| {
                    tree.word
                        .iter()
                        .flatten()
                        .map(|case| (case.id, (tree.site, case)))
                })
                .collect()
        }
        let concrete = cases(copy);
        let mut equal = vec![];
        for (id, (site, symbolic)) in cases(self) {
            let &(other, assigned) = concrete.get(&id).ok_or("lost native case")?;
            if site != other {
                return Err("changed native role".into());
            }
            equal.push(eq(symbolic.guard.clone(), assigned.guard.clone()));
            equal.push(or(
                not(symbolic.guard.clone()),
                symbolic.same_payload(engine, assigned, false)?,
            ));
        }
        engine.exclude(
            and(assignment, not(combine(equal, true))),
            "private instance changes a native observation",
        )
    }

    fn build<I: ObservationIndex>(
        engine: &mut Engine<'_>,
        index: &I,
        mut parents: Option<&mut Vec<Option<usize>>>,
        choices: &mut Choices<<I::Scope as NativeScope>::Id>,
        refs: &[I::Ref],
    ) -> Result<Self, String> {
        let root = index.entry().ok_or("missing entry")?;
        let mut scope = Scope::new(root);
        if let Choices::Fixed(slots, values) = choices {
            for ((key, ty, _), atom) in slots.iter().zip(values) {
                scope.pins.insert(*key, (ty.clone(), atom.clone()));
            }
        }
        let entry = scope.import(engine, root)?;
        engine.exclude(
            not(entry.guard.clone()),
            "entry does not cover the legal input contract",
        )?;
        let mut excluded_stops = false;
        for (prefix, reason) in index.stops() {
            excluded_stops = true;
            let stop = scope.import(engine, prefix)?;
            engine.exclude(stop.guard, &reason)?;
        }
        if !matches!(choices, Choices::Independent) {
            // A structural frontier remains in an index built on a wider
            // contract. Prove its own guard impossible, even if some
            // unrelated stop has already been discharged.
            let mut pending = index
                .unclassified()
                .iter()
                .copied()
                .collect::<BTreeSet<_>>();
            for (_, t) in index.trees() {
                pending.extend(index.pending(t));
            }
            for id in pending {
                let prefix = index
                    .pending_scope(id)
                    .ok_or("unresolved pending reference")?;
                let stop = scope.import(engine, prefix)?;
                engine.exclude(stop.guard, "reachable pending prefix")?;
                excluded_stops = true;
            }
        }

        // Keys stay local to this inference. The only new bindings below
        // are solver terms and proof indices for checking the partitions.
        let mut atoms = BTreeMap::new();
        let mut children = BTreeMap::<_, Vec<I::Ref>>::new();
        for (id, &reference) in refs.iter().enumerate() {
            let event = index
                .occurrence(reference)
                .ok_or("missing canonical occurrence")?;
            let site = I::site(event);
            let atom = CaseProof::import(engine, &mut scope, id, index, event)
                .map_err(|e| format!("case {reference:?} {site:?}: {e}"))?;
            if atoms.insert(reference, atom).is_some() {
                return Err("duplicate canonical reference".into());
            }
            children
                .entry(index.previous(reference)?)
                .or_default()
                .push(reference);
        }

        if children.keys().flatten().any(|r| !atoms.contains_key(r)) {
            return Err("predecessor is not a canonical reference".into());
        }

        // Traverse only canonical edges from entry. Each reference has one
        // predecessor, so any unreachable component contains a cycle.
        // The producer need not enumerate parents before their children.
        if let Some(ids) = parents.as_deref_mut() {
            ids.resize(atoms.len(), None);
            for (parent, next) in &children {
                for r in next {
                    ids[atoms[r].id] = parent.map(|p| atoms[&p].id);
                }
            }
        }
        let mut frontier = vec![None];
        while let Some(parent) = frontier.pop() {
            let next = children.remove(&parent).unwrap_or_default();
            let (guard, prior, cut) = if let Some(r) = parent {
                let site = I::site(index.occurrence(r).ok_or("missing occurrence")?);
                if site.kind == "finish" {
                    if !next.is_empty() {
                        return Err("observation after finish".into());
                    }
                    continue;
                }
                let atom = &atoms[&r];
                let mut prior = atom.prior.clone();
                *prior.entry(site).or_default() += 1;
                (&atom.guard, prior, format!("case {r:?}"))
            } else {
                (&entry.guard, BTreeMap::new(), "entry".into())
            };
            let guards: Vec<_> = next.iter().map(|r| atoms[r].guard.clone()).collect();
            if parents.is_some() {
                engine.exclude(
                    not(eq(guard.clone(), combine(guards, false))),
                    &format!("incomplete joint coverage at {cut}"),
                )?;
            } else {
                partition(engine, guard, &guards, &cut)?;
            }
            for r in next {
                atoms.get_mut(&r).unwrap().prior = prior.clone();
                frontier.push(Some(r));
            }
        }
        if !children.is_empty() {
            return Err("cyclic history of canonical references".into());
        }
        // Private declarations must
        // never choose another case or change its payload. Two independent
        // copies of the native bindings share only the contract inputs.
        if let Choices::Fixed(slots, _) = choices {
            if scope.private.len() != slots.len()
                || scope.private.iter().zip(slots).any(|(a, b)| a.0 != b.0)
            {
                return Err("unstable private declaration directory".into());
            }
        } else if !scope.private.is_empty() {
            let mut other = Scope::new(root);
            for (&reference, a) in &atoms {
                let event = index.occurrence(reference).ok_or("missing occurrence")?;
                let b = CaseProof::import(engine, &mut other, a.id, index, event)?;
                let same = a.same_payload(engine, &b, false)?;
                let differs = or(
                    not(eq(a.guard.clone(), b.guard)),
                    and(a.guard.clone(), not(same)),
                );
                if let Choices::Probe(slots) = choices {
                    if engine.sat(&differs)? {
                        *slots = scope.private;
                        break;
                    }
                } else {
                    engine.exclude(
                        differs,
                        &format!("case {reference:?} depends on private symbols"),
                    )?;
                }
            }
        }

        let mut trees = Vec::new();
        let mut sites = BTreeSet::new();
        for (site, tree) in index.trees() {
            if !sites.insert(site) {
                return Err(format!("duplicate static site {site:?}"));
            }
            let mut word: Vec<Vec<CaseProof>> = Vec::new();
            for leaf in index.leaves(tree) {
                if leaf.is_empty() {
                    return Err(format!("empty leaf at {site:?}"));
                }
                for &r in leaf {
                    let atom = atoms
                        .remove(&r)
                        .ok_or_else(|| format!("invalid or reused case {r:?} at {site:?}"))?;
                    if index.occurrence(r).map(I::site) != Some(site) {
                        return Err(format!("case {r:?} belongs to a different tree"));
                    }
                    let rank = atom.before(site);
                    if word.len() <= rank {
                        word.resize_with(rank + 1, Vec::new);
                    }
                    word[rank].push(atom);
                }
            }
            if word.is_empty() {
                if excluded_stops && !index.pending(tree).is_empty() {
                    // This row was justified only by the producing forest's
                    // wider domain. Its pending guards were all excluded.
                    continue;
                }
                return Err(format!("empty tree at {site:?}"));
            }
            trees.push(Tree { site, word });
        }
        if let Some(id) = atoms.keys().next() {
            return Err(format!("tree index omits case {id:?}"));
        }
        trees.sort_unstable_by_key(|t| t.site);
        Ok(Self {
            trees,
            exclusive_packet: index.exclusive_packet(),
        })
    }

    pub fn observe(
        &self,
        model: &mut Values<'_>,
        indices: &[usize],
    ) -> Result<Vec<Observation>, String> {
        let mut events = Vec::new();
        for &index in indices {
            let tree = &self.trees[index];
            for atom in tree.word.iter().flatten() {
                if model.scalar(&atom.guard)? == 0 {
                    continue;
                }
                let fields = atom
                    .fields
                    .iter()
                    .map(|(k, v)| Ok((k.clone(), model.scalar(v)?)))
                    .collect::<Result<_, String>>()?;
                events.push((
                    atom.prior.values().sum::<usize>(),
                    Observation {
                        site: tree.site,
                        case: atom.id,
                        fields,
                    },
                ));
            }
        }
        events.sort_by_key(|(position, _)| *position);
        Ok(events.into_iter().map(|(_, event)| event).collect())
    }
}
