//! Exercise the public verifier on native Isla terms and a real indexed
//! inference. Only the latter test creates executor tasks.
mod common;

use isla_lib::{
    bitvector::{BV, b129::B129},
    executor::TaskId,
    ir::Val,
    smt::{
        Sym,
        smtlib::{Def, Ty, bits64},
    },
};
use sailspan::whole_model::{
    Limits, MapContract, MapKind,
    inference::{Expression as E, ObservationKey as Site, analyze_xdp},
    inputs,
    tree_verification::{
        Directory, InputContract, NativeScope, ObservationIndex, Verdict::*, verify,
    },
};
use std::collections::BTreeMap;

type Value = Val<B129>;
type Fields = BTreeMap<String, Value>;

fn bits(n: u64, w: u32) -> Value {
    Val::Bits(B129::new(n, w))
}
fn site(pc: u64, kind: &'static str) -> Site {
    Site {
        pc,
        ordinal: 0,
        kind,
    }
}
fn memory(offset: u64, width: u64, value: Value) -> Fields {
    BTreeMap::from([
        ("offset".into(), bits(offset, 64)),
        ("width".into(), bits(width, 8)),
        ("value".into(), value),
    ])
}
fn action(n: u64) -> Fields {
    BTreeMap::from([("action".into(), bits(n, 64))])
}

#[derive(Clone)]
struct Cut {
    inputs: Fields,
    defs: Vec<Def>,
    branch: usize,
}

impl NativeScope for Cut {
    type Id = usize;
    fn inputs(&self) -> &Fields {
        &self.inputs
    }
    fn definitions(&self) -> impl Iterator<Item = &Def> {
        self.defs.iter()
    }
    fn symbol_scope(&self, sym: Sym) -> Option<usize> {
        // Siblings deliberately reuse the same local name.
        Some(if sym == local() { self.branch } else { 0 })
    }
}

fn local() -> Sym {
    Sym::from_u32(1000)
}

impl Cut {
    fn entry() -> Self {
        let mut cut = Self {
            inputs: BTreeMap::new(),
            defs: vec![],
            branch: 0,
        };
        for (i, input) in inputs(&Limits {
            packet_capacity: 8,
            ..Default::default()
        })
        .into_iter()
        .enumerate()
        {
            let v = Sym::from_u32(i as u32);
            cut.inputs.insert(input.name, Value::Symbolic(v));
            cut.defs.push(Def::DeclareConst(v, Ty::BitVec(input.width)));
        }
        cut
    }
    fn bit(&self, n: u32) -> E {
        let Value::Symbolic(byte) = self.inputs["packet_0"] else {
            unreachable!()
        };
        E::Eq(
            E::Extract(n, n, E::Var(byte).into()).into(),
            bits64(1, 1).into(),
        )
    }
    fn arm(&self, condition: E, yes: bool) -> Self {
        let mut cut = self.clone();
        cut.branch = if yes { 1 } else { 2 };
        cut.defs.push(Def::DefineConst(
            local(),
            if yes {
                condition
            } else {
                E::Not(condition.into())
            },
        ));
        cut.defs.push(Def::Assert(E::Var(local())));
        cut
    }
}

struct Event {
    site: Site,
    previous: Option<usize>,
    prefix: Cut,
    fields: Fields,
}

struct Example {
    exclusive: bool,
    layout: Option<(u64, u64)>,
    pending: Option<Cut>,
    entry: Cut,
    events: Vec<Event>,
    trees: BTreeMap<Site, Vec<[usize; 1]>>,
}

impl Example {
    fn new() -> Self {
        Self {
            entry: Cut::entry(),
            exclusive: false,
            layout: None,
            pending: None,
            events: vec![],
            trees: BTreeMap::new(),
        }
    }
    fn push(&mut self, site: Site, previous: Option<usize>, prefix: Cut, fields: Fields) -> usize {
        let id = self.events.len();
        self.events.push(Event {
            site,
            previous,
            prefix,
            fields,
        });
        self.trees.entry(site).or_default().push([id]);
        id
    }
    fn append(&mut self, site: Site, fields: Fields) {
        self.push(
            site,
            self.events.len().checked_sub(1),
            self.entry.clone(),
            fields,
        );
    }
    fn finish(&mut self) {
        self.append(site(900, "finish"), action(1));
    }
}

impl ObservationIndex for Example {
    type Scope = Cut;
    type Tree = Vec<[usize; 1]>;
    type Ref = usize;
    type Event = Event;
    fn validate(&self) -> Result<(), String> {
        Ok(())
    }
    fn entry(&self) -> Option<&Cut> {
        Some(&self.entry)
    }
    fn exclusive_packet(&self) -> bool {
        self.exclusive
    }
    fn xdp_layout(&self) -> Option<(u64, u64)> {
        self.layout
    }
    fn stops(&self) -> impl Iterator<Item = (&Cut, String)> {
        self.pending
            .iter()
            .map(|cut| (cut, "unfinished branch".into()))
    }
    fn trees(&self) -> impl Iterator<Item = (Site, &Self::Tree)> {
        self.trees.iter().rev().map(|(&s, t)| (s, t))
    }
    fn leaves<'a>(&'a self, t: &'a Self::Tree) -> impl Iterator<Item = &'a [usize]> {
        t.iter().map(|l| l.as_slice())
    }
    fn references(&self) -> impl Iterator<Item = usize> {
        0..self.events.len()
    }
    fn occurrence(&self, r: usize) -> Option<&Event> {
        self.events.get(r)
    }
    fn site(e: &Event) -> Site {
        e.site
    }
    fn fields(e: &Event) -> &Fields {
        &e.fields
    }
    fn previous(&self, r: usize) -> Result<Option<usize>, String> {
        Ok(self.events[r].previous)
    }
    fn prefix(e: &Event) -> &Cut {
        &e.prefix
    }
    fn helper_keys<'a>(
        &'a self,
        _: &'a Event,
    ) -> impl Iterator<Item = (&'a Cut, &'a Value, &'a Value)> {
        std::iter::empty()
    }
}

// All inputs see the very same read and return. Only the static site
// responsible for the read changes with the branch predicate.
fn partitioned(bit: u32, base: u64) -> Example {
    let mut program = Example::new();
    for yes in [false, true] {
        let prefix = program.entry.arm(program.entry.bit(bit), yes);
        let value = prefix.inputs["packet_3"].clone();
        let read = program.push(
            site(base + u64::from(yes), "packet_read"),
            None,
            prefix.clone(),
            memory(3, 1, value),
        );
        program.push(site(base + 5, "finish"), Some(read), prefix, action(1));
    }
    program
}

#[test]
fn static_sites_retain_absence_and_sibling_scopes() {
    let input = InputContract::fixed_length(8);
    let a = partitioned(6, 0);
    let b = partitioned(6, 60);
    let c = partitioned(7, 60);
    let report = verify(&a, &b, &input);
    assert_eq!(report.verdict, Equivalent, "{report:?}");
    assert!(report.witnesses.is_empty());
    assert!(
        report
            .left
            .trees
            .iter()
            .all(|t| t.counterpart.unwrap().pc != t.site.pc)
    );
    let report = verify(&a, &c, &input);
    assert_eq!(report.verdict, Different);
    for side in [&report.left, &report.right] {
        assert_eq!(side.counts.total, 3);
        assert_eq!(
            side.trees[side.first_difference.unwrap()].site.kind,
            "packet_read"
        );
        assert_eq!(side.counts.equivalent, 1);
        assert_eq!(side.counts.different, 2);
        for tree in side.trees.iter().filter(|t| t.site.kind == "packet_read") {
            assert_eq!(tree.witnesses.len(), 2);
            for &id in &tree.witnesses {
                let w = &report.witnesses[id];
                assert_ne!(w.left.is_empty(), w.right.is_empty());
                let byte = report.inputs[w.input_index]["packet_0"];
                let [left_site] = w.left_sites[..] else {
                    panic!("missing left tree")
                };
                let [right_site] = w.right_sites[..] else {
                    panic!("missing right tree")
                };
                assert!(tree.site == left_site || tree.site == right_site);
                assert_eq!(w.left.is_empty(), left_site.pc != (byte >> 6) & 1);
                assert_eq!(w.right.is_empty(), right_site.pc != 60 + ((byte >> 7) & 1));
            }
        }
    }
}

#[test]
fn sharing_assignments_keeps_each_candidate_obligation() {
    use sailspan::whole_model::tree_verification::replay;
    let contract = InputContract::fixed_length(8);
    let a = partitioned(6, 0);
    let b = partitioned(7, 60);
    let report = verify(&a, &b, &contract);
    assert_eq!(report.witnesses.len(), 4);
    let mut zero = report.inputs[0].clone();
    zero.insert("packet_0".into(), 0);
    let mut high = zero.clone();
    high.insert("packet_0".into(), 64);

    // A witness must enable exactly one of these two specific sites.
    // For matching branch labels the bits need to differ. For opposite
    // labels they must agree. Both inputs meet the same entry contract.
    let mut assignments: Vec<_> = report
        .witnesses
        .iter()
        .map(|w| {
            if w.left_sites[0].pc + 60 == w.right_sites[0].pc {
                &high
            } else {
                &zero
            }
        })
        .collect();
    let verified = replay(&a, &b, &contract, &assignments).unwrap();
    assert_eq!(verified.verdict, Different);
    assert_eq!(verified.inputs.len(), 2);
    assert_eq!(verified.witnesses.len(), 4);
    for (w, &expected) in verified.witnesses.iter().zip(&assignments) {
        assert_eq!(&verified.inputs[w.input_index], expected);
        assert_ne!(w.left.is_empty(), w.right.is_empty());
    }
    for i in 0..assignments.len() {
        let saved = assignments[i];
        assignments[i] = if saved == &zero { &high } else { &zero };
        assert!(replay(&a, &b, &contract, &assignments).is_err());
        assignments[i] = saved;
    }
}

#[test]
fn unused_bytes_still_distinguish_complete_witness_inputs() {
    use sailspan::whole_model::tree_verification::replay;
    let a = addressed_writes(&[0; 6], 0);
    let b = addressed_writes(&[1; 5], 50);
    let mut contract = InputContract::fixed_length(8);
    contract.fixed_inputs.insert("packet_3".into(), 88);
    let report = verify(&a, &b, &contract);
    assert_eq!(report.verdict, Different);
    assert_eq!(report.witnesses.len(), 30);
    let x = report.inputs[0].clone();
    let mut y = x.clone();
    *y.get_mut("packet_7").unwrap() ^= 1;
    let mut assignments = vec![&x; 30];
    assignments[9] = &y;
    let r = replay(&a, &b, &contract, &assignments).unwrap();
    assert_eq!(r.inputs.len(), 2);
    assert_eq!(r.witnesses.len(), 30);
    for (w, expected) in r.witnesses.iter().zip(assignments) {
        assert_eq!(&r.inputs[w.input_index], expected);
        assert_eq!(expected["packet_3"], 88);
        assert_eq!(w.left[0].fields["offset"], 0);
        assert_eq!(w.right[0].fields["offset"], 1);
    }
}

#[test]
fn conditional_and_always_present_writes_are_not_ambiguous() {
    let mut p = Example::new();
    let bytes = memory(1, 1, bits(93, 8));
    for yes in [true, false] {
        let cut = p.entry.arm(p.entry.bit(2), yes);
        let previous =
            yes.then(|| p.push(site(1, "packet_write"), None, cut.clone(), bytes.clone()));
        let last = p.push(
            site(2, "packet_write"),
            previous,
            cut.clone(),
            bytes.clone(),
        );
        p.push(site(3, "finish"), Some(last), cut, action(1));
    }
    let r = verify(&p, &p, &InputContract::fixed_length(8));
    assert_eq!(r.verdict, Equivalent, "{r:?}");
    assert_eq!(r.left.counts.equivalent, 3);
    assert_eq!(r.left.counts.percentage(Equivalent), Some(100.0));
}

#[test]
fn equal_effects_preserve_split_writes_and_extra_reads() {
    let mut a = Example::new();
    let mut b = Example::new();
    a.append(site(8, "packet_write"), memory(0, 2, bits(0x2345, 16)));
    b.append(site(1, "packet_write"), memory(0, 1, bits(0x45, 8)));
    b.append(site(2, "packet_write"), memory(1, 1, bits(0x23, 8)));
    b.append(site(4, "packet_read"), memory(1, 1, bits(0x23, 8)));
    a.finish();
    b.finish();
    let r = verify(&a, &b, &InputContract::fixed_length(8));
    assert_eq!(r.verdict, Different);
    assert_eq!((r.left.counts.total, r.left.counts.different), (2, 1));
    assert_eq!((r.right.counts.total, r.right.counts.different), (4, 3));
    assert_eq!(r.right.counts.percentage(Different), Some(75.0));
    let read = r
        .right
        .trees
        .iter()
        .find(|t| t.site.kind == "packet_read")
        .unwrap();
    assert!(r.witnesses[read.witnesses[0]].left.is_empty());
}

#[test]
fn dependencies_are_checked_after_unique_matching() {
    let writes = |reverse: bool, offset: u64| {
        let mut p = Example::new();
        let mut order = [(0, 3), (offset, 5)];
        if reverse {
            order.reverse();
        }
        for (at, value) in order {
            p.append(site(value, "packet_write"), memory(at, 1, bits(value, 8)));
        }
        p.finish();
        p
    };
    let domain = InputContract::fixed_length(8);
    let report = verify(&writes(false, 0), &writes(true, 0), &domain);
    assert_eq!(report.verdict, Different);
    let row = report.left.trees.iter().find(|r| r.site.pc == 3).unwrap();
    let w = &report.witnesses[row.witnesses[0]];
    assert_eq!(w.left[0].fields["value"], 3);
    assert_eq!(w.right[0].fields["value"], 5);
    // No arbitrary classification of an unproved permutation.
    assert_eq!(
        verify(&writes(false, 2), &writes(true, 2), &domain).verdict,
        Unknown
    );
}

#[test]
fn unresolved_domains_nondeterminism_and_non_unique_peers_stay_unknown() {
    let domain = InputContract::fixed_length(8);
    let mut a = Example::new();
    let mut b = Example::new();
    for i in 0..2 {
        a.append(
            site(i, "packet_read"),
            memory(0, 1, a.entry.inputs["packet_0"].clone()),
        );
    }
    b.append(
        site(10, "packet_read"),
        memory(0, 1, b.entry.inputs["packet_0"].clone()),
    );
    a.finish();
    b.finish();
    let r = verify(&a, &b, &domain);
    assert_eq!(r.verdict, Unknown);
    assert_eq!(r.left.counts.unknown, 2);
    assert_eq!(r.right.counts.unknown, 1);
    let mut bad = Example::new();
    bad.entry
        .defs
        .push(Def::DeclareConst(local(), Ty::BitVec(64)));
    bad.append(
        site(1, "finish"),
        BTreeMap::from([("action".into(), Value::Symbolic(local()))]),
    );
    let r = verify(&bad, &bad, &domain);
    assert_eq!(r.verdict, Unknown);
    assert!(r.obligations[0].contains("private symbols"));
    let mut cut = partitioned(3, 10);
    cut.events[0].prefix.defs.pop();
    let r = verify(&cut, &cut, &domain);
    assert_eq!(r.verdict, Unknown);
    assert!(r.obligations[0].contains("non-deterministic"));
    let empty = Example::new();
    let r = verify(&empty, &empty, &domain);
    assert_eq!(r.verdict, Unknown);
    assert_eq!(r.left.counts.percentage(Unknown), None);
    assert!(r.obligations[0].contains("coverage"));
}

#[test]
fn a_wide_symbolic_witness_can_be_checked_again_without_execution() {
    let mut a = Example::new();
    let mut b = Example::new();
    let symbol = Sym::from_u32(1200);
    let bytes = (0..8)
        .map(|i| {
            let Value::Symbolic(v) = a.entry.inputs[&format!("packet_{i}")] else {
                unreachable!()
            };
            E::Var(v)
        })
        .reduce(|a, b| E::Concat(a.into(), b.into()))
        .unwrap();
    let target = 0x9138_4451_24ce_29da;
    let special = E::Eq(bytes.into(), bits64(target, 64).into());
    a.entry.defs.push(Def::DefineConst(
        symbol,
        E::Ite(special.into(), bits64(4, 64).into(), bits64(1, 64).into()),
    ));
    a.append(
        site(10, "finish"),
        BTreeMap::from([("action".into(), Value::Symbolic(symbol))]),
    );
    b.finish();
    let mut domain = InputContract::fixed_length(8);
    let r = verify(&a, &b, &domain);
    assert_eq!(r.verdict, Different);
    let w = &r.witnesses[0];
    assert_eq!(
        (w.left[0].fields["action"], w.right[0].fields["action"]),
        (4, 1)
    );
    assert_eq!(
        target,
        u64::from_be_bytes(std::array::from_fn(
            |i| r.inputs[w.input_index][&format!("packet_{i}")] as u8
        ))
    );
    domain.fixed_inputs = r.inputs[w.input_index].clone();
    assert_eq!(verify(&a, &b, &domain).verdict, Different);
    domain.fixed_inputs.insert("packet_0".into(), 0);
    assert_eq!(verify(&a, &b, &domain).verdict, Equivalent);
}

#[test]
fn existing_inference_is_consumed_without_new_isla_tasks() {
    let limits = Limits {
        packet_capacity: 16,
        ..Limits::default()
    };
    let pins = BTreeMap::from([("packet_length".into(), 16), ("packet_0".into(), 0)]);
    let left = analyze_xdp(&common::elf(), &limits, Some(&pins)).unwrap();
    let mut right = analyze_xdp(&common::elf(), &limits, Some(&pins)).unwrap();
    let mut domain = InputContract::fixed_length(16);
    domain.fixed_inputs = pins;
    domain.map = Some(MapContract {
        id: 1,
        kind: MapKind::Hash,
        entries: 1,
        value_bytes: 4,
    });
    // Alternative enumeration and the representative of a leaf carry no
    // semantic weight. Preserve the predecessor links and each guarded case.
    for tree in right.trees.values_mut() {
        tree.leaves.reverse();
        for leaf in &mut tree.leaves {
            leaf.cases.reverse();
        }
        for leaf in &tree.leaves {
            for &case in &leaf.cases {
                assert_eq!(tree.matching_cases(case), Some(leaf.cases.as_slice()));
            }
        }
    }
    let before = TaskId::fresh().as_usize();
    let report = verify(&left, &right, &domain);
    assert_eq!(report.verdict, Equivalent, "{report:?}");
    assert!(report.witnesses.is_empty());
    assert_eq!(report.left.counts.equivalent, left.trees.len());
    assert!(
        report
            .left
            .trees
            .iter()
            .any(|row| row.site.kind == "map_lookup" && row.cases > 1)
    );
    domain.fixed_inputs.remove("packet_0");
    let r = verify(&left, &right, &domain);
    assert_eq!(r.verdict, Unknown);
    assert!(r.obligations[0].contains("entry"));
    domain.fixed_inputs.insert("packet_0".into(), 0);
    let last = right.trees.last_key_value().unwrap().0.to_owned();
    let original = std::mem::take(&mut right.trees.get_mut(&last).unwrap().instances);
    let invalid = verify(&left, &right, &domain);
    assert_eq!(invalid.verdict, Unknown);
    assert!(invalid.obligations[0].contains("prefix index"));
    right.trees.get_mut(&last).unwrap().instances = original;
    right.trees.pop_first();
    let r = verify(&left, &right, &domain);
    assert_eq!(r.verdict, Unknown);
    assert_eq!(r.right.counts.unknown, right.trees.len());
    assert!(r.obligations[0].contains("omits"));
    assert_eq!(TaskId::fresh().as_usize(), before + 1);
}

#[test]
fn complete_context_words_require_proven_roles_and_legal_layouts() {
    let program = |base: u64, width: u32| {
        let mut p = Example::new();
        p.layout = Some((base, 0x8000));
        p.append(site(0, "context_read"), memory(0, 4, bits(base, width)));
        p.append(site(1, "context_read"), memory(4, 4, bits(base + 8, width)));
        p.finish();
        p
    };
    let a = program(0x4000, 32);
    let mut b = program(0x6000, 64);
    let contract = InputContract::fixed_length(8);
    let r = verify(&a, &b, &contract);
    assert_eq!(r.verdict, Equivalent, "{r:?}");
    assert!(r.witnesses.is_empty());
    for layout in [None, Some((0x6000, 0x6004)), Some((0x7000, 0x8000))] {
        b.layout = layout;
        let r = verify(&a, &b, &contract);
        assert_eq!(r.verdict, Unknown);
        assert_eq!(r.left.counts.unknown, 2);
        assert_eq!(r.left.counts.equivalent, 1);
    }
    b.layout = Some((0x6000, 0x8000));
    b.events[0]
        .fields
        .insert("value".into(), bits((1 << 32) + 0x6000, 64));
    let r = verify(&a, &b, &contract);
    assert_eq!(r.verdict, Unknown);
    assert!(r.obligations[0].contains("payload width"));
}

#[test]
fn pending_conditions_have_to_be_excluded_by_the_legal_contract() {
    let mut p = Example::new();
    p.pending = Some(p.entry.arm(p.entry.bit(7), true));
    p.push(
        site(1, "finish"),
        None,
        p.entry.arm(p.entry.bit(7), false),
        action(1),
    );
    let mut input = InputContract::fixed_length(8);
    let unresolved = verify(&p, &p, &input);
    assert_eq!(unresolved.verdict, Unknown);
    assert!(unresolved.obligations[0].contains("unfinished branch"));
    assert!(!unresolved.left.counts.complete);
    assert!(unresolved.left.percentages.is_none());
    assert_eq!(unresolved.right.counts.percentage(Unknown), None);
    input.fixed_inputs.insert("packet_0".into(), 1);
    assert_eq!(verify(&p, &p, &input).verdict, Equivalent);
    input.fixed_inputs.insert("packet_length".into(), 4);
    let empty = verify(&p, &p, &input);
    assert_eq!(empty.verdict, Unknown);
    assert!(empty.obligations[0].contains("empty legal input"));
}

#[test]
fn repeated_static_sites_require_complete_native_evidence() {
    let mut p = Example::new();
    for _ in 0..2 {
        p.append(
            site(11, "packet_read"),
            memory(3, 1, p.entry.inputs["packet_3"].clone()),
        );
    }
    p.finish();
    let input = InputContract::fixed_length(8);
    let repeated = verify(&p, &p, &input);
    assert_eq!(repeated.verdict, Equivalent, "{repeated:?}");
    assert_eq!(repeated.left.counts.equivalent, 2);
    p.trees.get_mut(&site(11, "packet_read")).unwrap().pop();
    let omitted = verify(&p, &p, &input);
    assert_eq!(omitted.verdict, Unknown);
    assert!(omitted.obligations[0].contains("omits"));
    let mut altered = Example::new();
    altered.finish();
    altered.events[0]
        .prefix
        .inputs
        .insert("packet_1".into(), bits(0, 8));
    let r = verify(&altered, &altered, &input);
    assert_eq!(r.verdict, Unknown);
    assert!(r.obligations[0].contains("original input bindings"));
    let mut unbound = Example::new();
    unbound.append(
        site(5, "finish"),
        BTreeMap::from([("action".into(), Value::Symbolic(local()))]),
    );
    let missing = verify(&unbound, &unbound, &input);
    assert_eq!(missing.verdict, Unknown);
    assert!(missing.obligations[0].contains("outside the selected prefix"));
}

// A shared first write, with a second and third on just one arm. Cuts
// describe actual transitions. No event is inserted for a skipped visit.
fn bounded_writes(pc: u64, bit: u32, extra: &[u64]) -> Example {
    let mut p = Example::new();
    let write = site(pc, "packet_write");
    p.append(write, memory(2, 1, bits(1, 8)));
    for yes in [false, true] {
        let cut = p.entry.arm(p.entry.bit(bit), yes);
        let mut prev = 0;
        if yes {
            for &value in extra {
                prev = p.push(write, Some(prev), cut.clone(), memory(2, 1, bits(value, 8)));
            }
        }
        p.push(site(pc + 1, "finish"), Some(prev), cut, action(1));
    }
    p
}

#[test]
fn repeated_writes_are_ordered_words_under_the_same_input() {
    use sailspan::whole_model::tree_verification::Refutation::*;
    let domain = InputContract::fixed_length(8);
    let a = bounded_writes(10, 3, &[2, 3]);
    let mut b = bounded_writes(80, 3, &[2, 3]);
    // Split the first visit into two disjoint cuts. The short arm's
    // predecessor is now enumerated after its finish, with leaves reversed.
    let write = site(80, "packet_write");
    b.events[0].prefix = b.entry.arm(b.entry.bit(3), true);
    let first = b.push(
        write,
        None,
        b.entry.arm(b.entry.bit(3), false),
        memory(2, 1, bits(1, 8)),
    );
    b.events[1].previous = Some(first);
    b.trees.get_mut(&write).unwrap().reverse();
    let report = verify(&a, &b, &domain);
    assert_eq!(report.verdict, Equivalent, "{report:?}");
    assert_eq!(report.left.counts.equivalent, 2);
    assert_eq!(report.right.counts.total, 2);
    let write = report.left.trees.iter().find(|t| t.site.pc == 10).unwrap();
    assert_eq!(write.counterpart, Some(site(80, "packet_write")));
    assert_eq!((write.leaves, write.cases), (3, 3));

    for (bit, extra, failure) in [
        (3, vec![2], OccurrenceCondition),
        (4, vec![2, 3], OccurrenceCondition),
        (3, vec![3, 2], Payload),
        (3, vec![2, 9], Payload),
    ] {
        let b = bounded_writes(80, bit, &extra);
        let r = verify(&a, &b, &domain);
        assert_eq!(r.verdict, Different, "{r:?}");
        for side in [&r.left, &r.right] {
            assert_eq!((side.counts.different, side.counts.equivalent), (1, 1));
            assert_eq!(
                side.trees[side.first_difference.unwrap()].site.kind,
                "packet_write"
            );
        }
        let [w] = r.witnesses.as_slice() else {
            panic!("{r:?}")
        };
        assert_eq!(w.refutation, failure);
        let expected = |b, more: &[u64]| {
            let mut writes = vec![1];
            if r.inputs[w.input_index]["packet_0"] & (1u64 << b) != 0 {
                writes.extend_from_slice(more);
            }
            writes
        };
        let left: Vec<_> = w.left.iter().map(|o| o.fields["value"]).collect();
        let right: Vec<_> = w.right.iter().map(|o| o.fields["value"]).collect();
        assert_eq!(left, expected(3, &[2, 3]));
        assert_eq!(right, expected(bit, &extra));
        assert_ne!(left, right);
        let mut replay = domain.clone();
        replay.fixed_inputs = r.inputs[w.input_index].clone();
        assert_eq!(verify(&a, &b, &replay).verdict, Different);
        replay.fixed_inputs.insert("packet_0".into(), 0);
        assert_eq!(verify(&a, &b, &replay).verdict, Equivalent);
    }
}

#[test]
fn only_a_reversed_pair_can_witness_a_conflict() {
    use sailspan::whole_model::tree_verification::Refutation;
    // A0 and B0 always overlap and never swap. Only B1 and A1 swap.
    // Both words have a visit after the other tree in either ordering.
    let interleaved = |swap: bool, offset: u64| {
        let mut p = Example::new();
        for yes in [false, true] {
            let cut = p.entry.arm(p.entry.bit(5), yes);
            // When the swap is disabled the middle pair always aliases.
            let at = if yes { offset } else { 3 };
            let mut steps = [(1, 0, 1), (2, 0, 2), (1, 3, 3), (2, at, 4), (1, 0, 5)];
            if yes && swap {
                steps.swap(2, 3);
            }
            let mut prev = None;
            for (pc, at, value) in steps {
                prev = Some(p.push(
                    site(pc, "packet_write"),
                    prev,
                    cut.clone(),
                    memory(at, 1, bits(value, 8)),
                ));
            }
            p.push(site(900, "finish"), prev, cut, action(1));
        }
        p
    };
    let input = InputContract::fixed_length(8);
    for (offset, verdict) in [(3, Different), (4, Unknown)] {
        let a = interleaved(false, offset);
        let b = interleaved(true, offset);
        assert_eq!(verify(&a, &a, &input).verdict, Equivalent);
        let r = verify(&a, &b, &input);
        assert_eq!(r.verdict, verdict, "{r:?}");
        assert_eq!(r.left.counts.equivalent, 1);
        if verdict == Different {
            let [w] = r.witnesses.as_slice() else {
                panic!("{r:?}")
            };
            assert_eq!(w.refutation, Refutation::ConflictingOrder);
            assert_ne!(r.inputs[w.input_index]["packet_0"] & 32, 0);
            assert_eq!(
                w.left.iter().map(|o| o.fields["value"]).collect::<Vec<_>>(),
                [1, 2, 3, 4, 5]
            );
            assert_eq!(
                w.right
                    .iter()
                    .map(|o| o.fields["value"])
                    .collect::<Vec<_>>(),
                [1, 2, 4, 3, 5]
            );
        } else {
            assert_eq!(r.left.counts.unknown, 2);
            assert!(r.witnesses.is_empty());
            assert!(r.obligations.iter().all(|s| s.contains("independence")));
        }
    }
}

#[test]
fn repeated_occurrences_do_not_supply_a_static_matching() {
    let reads = |sites: &[u64]| {
        let mut p = Example::new();
        for &pc in sites {
            p.append(
                site(pc, "packet_read"),
                memory(0, 1, p.entry.inputs["packet_0"].clone()),
            );
        }
        p.finish();
        p
    };
    let input = InputContract::fixed_length(8);
    let repeated = reads(&[1, 1]);
    // Same ordered trace, but two singleton sites cannot refine one word.
    let split = verify(&repeated, &reads(&[2, 3]), &input);
    assert_eq!(split.verdict, Different);
    assert_eq!(
        (split.left.counts.different, split.right.counts.different),
        (1, 2)
    );
    assert_eq!(split.witnesses.len(), 2);
    for w in &split.witnesses {
        assert_eq!((w.left.len(), w.right.len()), (2, 1));
        assert_ne!(w.left[0].case, w.left[1].case);
        assert_eq!(w.left[0].fields, w.left[1].fields);
    }
    // Equal repeated words at two sites are still ambiguous, even in a
    // self-comparison. Neither PCs nor the trace order break the tie.
    let twins = reads(&[2, 3, 2, 3]);
    let r = verify(&twins, &twins, &input);
    assert_eq!(r.verdict, Unknown);
    assert_eq!(r.left.counts.unknown, 2);
    assert!(r.witnesses.is_empty());
    assert!(r.obligations.iter().all(|s| s.contains("unique")));
}

#[test]
fn incomplete_or_cyclic_repetitions_stay_unknown() {
    let domain = InputContract::fixed_length(8);
    let mut incomplete = bounded_writes(1, 0, &[2, 3]);
    incomplete.events.pop();
    incomplete.trees.get_mut(&site(2, "finish")).unwrap().pop();
    let r = verify(&incomplete, &incomplete, &domain);
    assert_eq!(r.verdict, Unknown);
    assert!(r.obligations[0].contains("coverage"));
    // A valid exit must not hide a disconnected cycle of references.
    let mut cyclic = Example::new();
    cyclic.finish();
    for next in [2, 1] {
        cyclic.push(
            site(1, "packet_write"),
            Some(next),
            cyclic.entry.clone(),
            memory(0, 1, bits(7, 8)),
        );
    }
    let r = verify(&cyclic, &cyclic, &domain);
    assert_eq!(r.verdict, Unknown);
    assert!(r.obligations[0].contains("cyclic"));
    cyclic.events[1].previous = Some(99);
    let r = verify(&cyclic, &cyclic, &domain);
    assert_eq!(r.verdict, Unknown);
    assert!(r.obligations[0].contains("canonical reference"));
    cyclic.events[1].previous = Some(0);
    let r = verify(&cyclic, &cyclic, &domain);
    assert_eq!(r.verdict, Unknown);
    assert!(r.obligations[0].contains("after finish"));
}

#[test]
fn reversing_initial_total_pointer_reads_requires_both_roles_and_no_barrier() {
    fn pair(reverse: bool, barrier: bool, base: u64) -> Example {
        let mut p = Example::new();
        p.layout = Some((base, 0xc000));
        let a = if reverse { 4 } else { 0 };
        for offset in [a, 4 - a] {
            p.append(
                site(offset + 10, "context_read"),
                memory(offset, 4, bits(base + 2 * offset, 32)),
            );
            if barrier && offset == a {
                p.append(
                    site(30, "packet_read"),
                    memory(0, 1, p.entry.inputs["packet_0"].clone()),
                );
            }
        }
        p.finish();
        p
    }
    let c = InputContract::fixed_length(8);
    let r = verify(&pair(false, false, 0x3000), &pair(true, false, 0x9000), &c);
    assert_eq!(r.verdict, Equivalent, "{r:?}");
    assert_eq!(r.exchanges.len(), 1);
    assert_eq!(r.left.counts.equivalent, 3);
    let r = verify(&pair(true, true, 0x3000), &pair(false, true, 0x9000), &c);
    assert_eq!(r.verdict, Unknown);
    assert!(r.exchanges.is_empty());
    let mut b = pair(true, false, 0x9000);
    b.events[0].fields.insert("value".into(), bits(0x9007, 32));
    let r = verify(&pair(false, false, 0x3000), &b, &c);
    assert_eq!(r.verdict, Unknown);
    assert!(r.exchanges.is_empty());
}

#[test]
fn shared_native_declarations_cannot_change_sort_in_a_descendant() {
    let mut p = Example::new();
    p.entry.defs.push(Def::DeclareConst(local(), Ty::BitVec(8)));
    p.finish();
    *p.events[0].prefix.defs.last_mut().unwrap() = Def::DeclareConst(local(), Ty::BitVec(16));
    let r = verify(&p, &p, &InputContract::fixed_length(8));
    assert_eq!(r.verdict, Unknown);
    assert!(r.obligations[0].contains("declaration sort"), "{r:?}");
}

#[test]
fn exchanges_preserve_all_transfers_and_require_exclusive_valid_intervals() {
    fn operations(reverse: bool, offset: u64, exclusive: bool, middle: bool) -> Example {
        let mut p = Example::new();
        p.exclusive = exclusive;
        let mut writes = [(0, 7), (offset, 9)];
        if reverse {
            writes.reverse();
        }
        for (i, (at, byte)) in writes.into_iter().enumerate() {
            p.append(site(byte, "packet_write"), memory(at, 1, bits(byte, 8)));
            if middle && i == 0 {
                p.append(site(20, "packet_read"), memory(0, 1, bits(7, 8)));
            }
        }
        p.finish();
        p
    }
    let c = InputContract::fixed_length(8);
    for (offset, exclusive, middle, verdict) in [
        (1, true, false, Equivalent),
        (0, true, false, Different),
        (1, false, false, Unknown),
        (8, true, false, Unknown),
        (u64::MAX, true, false, Unknown),
        (1, true, true, Different),
    ] {
        let a = operations(false, offset, true, middle);
        let b = operations(true, offset, exclusive, middle);
        let r = verify(&a, &b, &c);
        assert_eq!(r.verdict, verdict, "{r:?}");
        if verdict == Equivalent {
            assert_eq!(r.left.counts.equivalent, 3);
            assert_eq!(r.exchanges.len(), 1);
        }
    }
}

#[test]
fn different_transfer_widths_refute_a_pair_even_for_an_opaque_pointer_fragment() {
    let mut full = Example::new();
    full.layout = Some((0x3000, 0x8000));
    full.append(site(10, "context_read"), memory(0, 4, bits(0x3000, 32)));
    full.finish();
    let mut part = Example::new();
    part.layout = full.layout;
    for i in 0..4 {
        part.append(
            site(i, "context_read"),
            memory(i, 1, bits(if i == 1 { 0x30 } else { 0 }, 8)),
        );
    }
    part.finish();
    let d = InputContract::fixed_length(8);
    let r = verify(&full, &part, &d);
    assert_eq!(r.verdict, Different, "{r:?}");
    assert_eq!(r.left.counts.different, 1);
    assert_eq!(r.right.counts.different, 4);
    assert_eq!(verify(&part, &part, &d).verdict, Unknown);
}

#[test]
fn order_witness_skips_earlier_independent_inversions() {
    use sailspan::whole_model::tree_verification::{Conflict, replay};
    let program = |swapped: bool| {
        let mut p = Example::new();
        let mut visits = [(1, 0, 1), (2, 1, 2), (1, 3, 3), (2, 3, 4)];
        if swapped {
            visits.swap(0, 1);
            visits.swap(2, 3);
        }
        for (pc, offset, val) in visits {
            p.append(site(pc, "packet_write"), memory(offset, 1, bits(val, 8)));
        }
        p.finish();
        p
    };
    let a = program(false);
    let b = program(true);
    let domain = InputContract::fixed_length(8);
    let report = verify(&a, &b, &domain);
    assert_eq!(report.verdict, Different);
    let [w] = report.witnesses.as_slice() else {
        panic!("{report:?}");
    };
    assert_eq!(w.first_divergence, 2);
    assert_eq!(
        w.conflict,
        Some(Conflict {
            left: [2, 3],
            right: [3, 2]
        })
    );
    let checked = replay(&a, &b, &domain, &[&report.inputs[w.input_index]]).unwrap();
    assert_eq!(checked.witnesses[0].conflict, w.conflict);
}

fn addressed_writes(offsets: &[u64], base: u64) -> Example {
    let mut program = Example::new();
    program.exclusive = true;
    for (rank, &offset) in offsets.iter().enumerate() {
        program.append(
            site(base + rank as u64, "packet_write"),
            memory(offset, 1, bits(7, 8)),
        );
    }
    program.finish();
    program
}

#[test]
fn proven_locations_restrict_candidates_without_authorizing_order() {
    let input = InputContract::fixed_length(8);
    let forward = addressed_writes(&[0, 1, 2, 3, 4, 5, 6, 7], 0);
    let mut reverse = addressed_writes(&[7, 6, 5, 4, 3, 2, 1, 0], 12);
    let r = verify(&forward, &reverse, &input);
    assert_eq!(r.verdict, Equivalent, "{r:?}");
    for d in [&r.left, &r.right] {
        assert_eq!(d.counts.total, 9);
        for row in d.trees.iter().filter(|row| row.site.kind == "packet_write") {
            assert_eq!(row.excluded_by_location, 7);
            assert_eq!(row.candidates.len(), 1);
            assert_eq!(row.first_location.as_ref().unwrap()["width"], 1);
            assert_eq!(row.site.pc + row.counterpart.unwrap().pc, 19);
        }
    }
    reverse.exclusive = false;
    assert_eq!(verify(&forward, &reverse, &input).verdict, Unknown);
}

#[test]
fn discarded_pairs_have_complete_replayable_evidence_on_failure() {
    use sailspan::whole_model::tree_verification::replay;
    let input = InputContract::fixed_length(8);
    let a = addressed_writes(&[0, 1, 2], 0);
    let b = addressed_writes(&[2, 1, 3], 10);
    let report = verify(&a, &b, &input);
    assert_eq!(report.verdict, Different, "{report:?}");
    for d in [&report.left, &report.right] {
        assert_eq!(d.counts.different, 1);
        let row = &d.trees[d.first_difference.unwrap()];
        assert_eq!(row.witnesses.len(), 3);
        for &w in &row.witnesses {
            let example = &report.witnesses[w];
            assert_eq!(example.left_sites.len(), 1);
            assert_eq!(example.right_sites.len(), 1);
            assert_ne!(
                example.left[0].fields["offset"],
                example.right[0].fields["offset"]
            );
        }
    }
    assert_eq!(report.witnesses.len(), 5);
    let inputs: Vec<_> = report
        .witnesses
        .iter()
        .map(|w| &report.inputs[w.input_index])
        .collect();
    assert_eq!(replay(&a, &b, &input, &inputs).unwrap().verdict, Different);
}

#[test]
fn a_model_is_not_a_location_proof_and_absent_sites_stay_in_the_denominator() {
    let mut a = addressed_writes(&[0, 2], 0);
    let mut b = addressed_writes(&[1, 2], 10);
    for program in [&mut a, &mut b] {
        let cut = &program.entry;
        let atom = &mut program.events[0];
        atom.fields
            .insert("offset".into(), Value::Symbolic(local()));
        atom.prefix.defs.push(Def::DefineConst(
            local(),
            E::Ite(
                cut.bit(0).into(),
                bits64(1, 64).into(),
                bits64(0, 64).into(),
            ),
        ));
    }
    let input = InputContract::fixed_length(8);
    let r = verify(&a, &b, &input);
    assert_eq!(r.verdict, Equivalent, "{r:?}");
    for (d, base) in [(&r.left, 0), (&r.right, 10)] {
        let symbolic = d
            .trees
            .iter()
            .find(|t| t.site == site(base, "packet_write"))
            .unwrap();
        assert!(symbolic.first_location.is_none());
        for t in d.trees.iter().filter(|t| t.site.kind == "packet_write") {
            assert_eq!(t.excluded_by_location, 0);
        }
    }

    let a = partitioned(0, 0);
    let mut b = partitioned(0, 20);
    b.events[2].fields = memory(5, 1, bits(2, 8));
    let mut narrowed = input;
    narrowed.fixed_inputs.insert("packet_0".into(), 0);
    let r = verify(&a, &b, &narrowed);
    assert_eq!(r.verdict, Equivalent, "{r:?}");
    for (d, base) in [(&r.left, 0), (&r.right, 20)] {
        assert_eq!(d.counts.total, 3);
        let absent = d
            .trees
            .iter()
            .find(|t| t.site == site(base + 1, "packet_read"))
            .unwrap();
        assert_eq!(absent.first_location, None);
        assert_eq!(absent.excluded_by_location, 0);
    }
}

#[test]
fn every_first_visit_case_is_checked_on_its_own_guard() {
    let fixed = InputContract::fixed_length(8);
    let mut program = Example::new();
    let write = site(8, "packet_write");
    // The first assignment in each arm is the same only under its own guard.
    for arm in [false, true] {
        let mut cut = program.entry.arm(program.entry.bit(2), arm);
        let value = if arm { 4 } else { 6 };
        let offset = Sym::from_u32(1234 + u32::from(arm));
        cut.defs.push(Def::DefineConst(
            offset,
            E::Ite(
                program.entry.bit(2).into(),
                bits64(value, 64).into(),
                bits64(10 - value, 64).into(),
            ),
        ));
        let mut fields = memory(0, 1, bits(7, 8));
        fields.insert("offset".into(), Value::Symbolic(offset));
        let event = program.push(write, None, cut.clone(), fields);
        program.push(site(9, "finish"), Some(event), cut, action(1));
    }
    let constant = addressed_writes(&[4], 10);
    let r = verify(&program, &constant, &fixed);
    assert_eq!(r.verdict, Equivalent, "{r:?}");
    let row = r.left.trees.iter().find(|t| t.site == write).unwrap();
    assert_eq!(row.first_location.as_ref().unwrap()["offset"], 4);

    // An alternative reaching offset 6 refutes the same pairing.
    program.events[2]
        .fields
        .insert("offset".into(), bits(6, 64));
    let r = verify(&program, &constant, &fixed);
    assert_eq!(r.verdict, Different, "{r:?}");
    assert!(
        r.left
            .trees
            .iter()
            .find(|t| t.site == write)
            .unwrap()
            .first_location
            .is_none()
    );
    assert_ne!(r.inputs[r.witnesses[0].input_index]["packet_0"] & 4, 0);
}

// This certificate has exactly two possible live positions. Its private
// function may be renamed but may never be used as a logical input.
fn hash_example(owner: Sym, action_value: u64) -> Example {
    let mut p = Example::new();
    let mut claims = Vec::new();
    for i in 0..2 {
        let mut input = |role: &str, width: u32| {
            let s = Sym::from_u32(100 + p.entry.inputs.len() as u32);
            p.entry
                .inputs
                .insert(format!("map_{role}_{i}"), Value::Symbolic(s));
            p.entry.defs.push(Def::DeclareConst(s, Ty::BitVec(width)));
            E::Var(s)
        };
        input("value", 32);
        let k = input("key", 32);
        let present = input("present", 1);
        let absent = E::Eq(present.into(), bits64(0, 1).into());
        let claimed = E::Select(E::Var(owner).into(), k.into());
        let at = E::Eq(claimed.into(), bits64(i, 8).into());
        claims.push(E::Or(absent.into(), at.into()));
    }
    p.entry.defs.push(Def::DeclareConst(
        owner,
        Ty::Array(Ty::BitVec(32).into(), Ty::BitVec(8).into()),
    ));
    p.entry.defs.push(Def::Assert(E::And(
        claims[0].clone().into(),
        claims[1].clone().into(),
    )));
    p.append(site(800, "finish"), action(action_value));
    p
}
fn hash_domain() -> InputContract {
    let mut domain = InputContract::fixed_length(8);
    domain.map = Some(MapContract {
        id: 1,
        kind: MapKind::Hash,
        entries: 2,
        value_bytes: 4,
    });
    domain
}

#[test]
fn project_only_an_isolated_key_ownership_constraint() {
    let a = Sym::from_u32(500);
    let b = Sym::from_u32(600);
    let d = hash_domain();
    let left = hash_example(a, 1);
    let right = hash_example(b, 1);
    let result = verify(&left, &right, &d);
    assert_eq!(result.verdict, Equivalent, "{result:?}");

    // A private function need not assign any particular value at an
    // absent key. Importing it as a shared constant could hide differences.
    let mut leaked = hash_example(a, 1);
    let read = E::Select(E::Var(a).into(), bits64(7, 32).into());
    leaked.events[0].prefix.defs.push(Def::DefineConst(
        local(),
        E::ZeroExtend(56, read.clone().into()),
    ));
    leaked.events[0]
        .fields
        .insert("action".into(), Value::Symbolic(local()));
    assert_eq!(verify(&leaked, &leaked, &d).verdict, Unknown);

    // A second assertion cannot narrow the shared legal domain.
    let mut restricted = hash_example(b, 1);
    let Value::Symbolic(k) = restricted.entry.inputs["map_key_1"] else {
        unreachable!()
    };
    restricted
        .entry
        .defs
        .push(Def::Assert(E::Eq(E::Var(k).into(), bits64(7, 32).into())));
    assert_eq!(verify(&left, &restricted, &d).verdict, Unknown);

    // Even a similar array claim might not cover the entry. In this
    // variant a single key must belong to two positions simultaneously.
    let mut malformed = hash_example(a, 1);
    let Def::Assert(term) = malformed.entry.defs.last_mut().unwrap() else {
        unreachable!()
    };
    *term = E::And(
        E::Eq(read.clone().into(), bits64(0, 8).into()).into(),
        E::Eq(read.into(), bits64(1, 8).into()).into(),
    );
    assert_eq!(verify(&malformed, &left, &d).verdict, Unknown);

    // The erased name must not be rebound within its original prefix.
    let mut rebound = hash_example(b, 1);
    rebound.events[0]
        .prefix
        .defs
        .push(Def::DeclareConst(b, Ty::BitVec(64)));
    assert_eq!(verify(&left, &rebound, &d).verdict, Unknown);
}

#[test]
fn a_counterexample_contains_only_logical_inputs_and_rejects_conflicting_live_slots() {
    use sailspan::whole_model::tree_verification::replay;
    let left = hash_example(Sym::from_u32(500), 1);
    let right = hash_example(Sym::from_u32(600), 2);
    let d = hash_domain();
    let difference = verify(&left, &right, &d);
    assert_eq!(difference.verdict, Different, "{difference:?}");
    let mut witnesses: Vec<_> = difference
        .witnesses
        .iter()
        .map(|w| difference.inputs[w.input_index].clone())
        .collect();
    assert!(!witnesses.is_empty());
    for w in &mut witnesses {
        assert!(w.keys().eq(left.entry.inputs.keys()));
        w.insert("map_key_0".into(), 42);
        w.insert("map_key_1".into(), 42);
        w.insert("map_present_0".into(), 1);
        w.insert("map_present_1".into(), 0);
    }
    assert_eq!(
        replay(&left, &right, &d, &witnesses.iter().collect::<Vec<_>>())
            .unwrap()
            .verdict,
        Different
    );
    witnesses[0].insert("map_present_1".into(), 1);
    assert!(replay(&left, &right, &d, &witnesses.iter().collect::<Vec<_>>()).is_err());
}

// Both slots have the same stored key. That is legal exactly when at
// least one is absent. The return changes only on the selected mask.
fn responds_to_duplicate_key(second_live: bool) -> Example {
    let mut program = hash_example(Sym::from_u32(500), 1);
    let leaf = &mut program.events[0];
    let var = |name: &str| match leaf.prefix.inputs[name] {
        Value::Symbolic(v) => E::Var(v),
        _ => unreachable!(),
    };
    let first = E::Eq(var("map_present_0").into(), bits64(1, 1).into());
    let second = E::Eq(
        var("map_present_1").into(),
        bits64(u64::from(second_live), 1).into(),
    );
    let same = E::Eq(var("map_key_0").into(), var("map_key_1").into());
    let mask = E::And(first.into(), second.into());
    let selected = E::And(same.into(), mask.into());
    let result = E::Ite(selected.into(), bits64(2, 64).into(), bits64(1, 64).into());
    leaf.prefix.defs.push(Def::DefineConst(local(), result));
    leaf.fields
        .insert("action".into(), Value::Symbolic(local()));
    program
}

#[test]
fn collision_outside_the_input_domain_cannot_refute_a_tree() {
    let left = responds_to_duplicate_key(true);
    let right = hash_example(Sym::from_u32(600), 1);
    let domain = hash_domain();
    for (a, b) in [(&left, &right), (&right, &left)] {
        let r = verify(a, b, &domain);
        assert_eq!(r.verdict, Equivalent, "{r:?}");
        assert_eq!(r.left.counts.equivalent, 1);
        assert!(r.witnesses.is_empty());
    }
}

#[test]
fn an_inactive_duplicate_key_can_witness_a_real_difference() {
    let left = responds_to_duplicate_key(false);
    let right = hash_example(Sym::from_u32(600), 1);
    let domain = hash_domain();
    let r = verify(&left, &right, &domain);
    assert_eq!(r.verdict, Different, "{r:?}");
    assert!(!r.witnesses.is_empty());
    for w in &r.witnesses {
        assert_eq!(
            r.inputs[w.input_index]["map_key_0"],
            r.inputs[w.input_index]["map_key_1"]
        );
        assert_eq!(r.inputs[w.input_index]["map_present_0"], 1);
        assert_eq!(r.inputs[w.input_index]["map_present_1"], 0);
    }
}

#[test]
fn ownership_still_rejects_an_empty_pinned_contract() {
    let p = hash_example(Sym::from_u32(500), 1);
    let mut domain = hash_domain();
    for i in 0..2 {
        domain.fixed_inputs.insert(format!("map_present_{i}"), 1);
        domain.fixed_inputs.insert(format!("map_key_{i}"), 37);
    }
    let r = verify(&p, &p, &domain);
    assert_eq!(r.verdict, Unknown, "{r:?}");
    assert!(
        r.obligations
            .iter()
            .any(|o| o.contains("empty legal input domain"))
    );
    domain.fixed_inputs.insert("map_present_0".into(), 0);
    assert_eq!(verify(&p, &p, &domain).verdict, Equivalent);
}

fn write_family(d: &Directory, pc: u64) -> usize {
    d.trees
        .iter()
        .find(|t| t.site == site(pc, "packet_write"))
        .and_then(|t| t.family)
        .expect("missing write or family")
}

fn alternating_writes(order: &[u64], one_byte: bool) -> Example {
    let mut program = Example::new();
    program.exclusive = true;
    // Both writes depend on a common input. They can cross only if the
    // destinations are disjoint.
    let Value::Symbolic(x) = program.entry.inputs["packet_2"] else {
        panic!()
    };
    let y = Sym::from_u32(500);
    program
        .entry
        .defs
        .push(Def::DefineConst(y, E::Bvnot(E::Var(x).into())));
    for &id in order {
        let offset = if one_byte { 0 } else { id };
        program.append(
            site(10 + id, "packet_write"),
            memory(offset, 1, Value::Symbolic(if id == 0 { x } else { y })),
        );
    }
    program.finish();
    program
}

#[test]
fn a_second_visit_can_cross_inside_a_segment_but_never_across_a_common_cut() {
    let domain = InputContract::fixed_length(8);
    for same_byte in [false, true] {
        let left = alternating_writes(&[0, 1, 0, 1, 0], same_byte);
        let right = alternating_writes(&[0, 1, 1, 0, 0], same_byte);
        let report = verify(&left, &right, &domain);
        let id = write_family(&report.left, 10);
        let group = &report.families[id];
        assert_eq!((group.left_trees, group.right_trees), (2, 2));
        assert_eq!(group.cuts, [0, 1, 2, 4, 5]);
        assert_eq!(group.separated_pairs, 0);
        if same_byte {
            assert_eq!(report.verdict, Different, "{report:?}");
            let w = &report.witnesses[0];
            let pair = w.conflict.as_ref().unwrap();
            assert_eq!(pair.left, [2, 3]);
            assert_eq!(pair.right, [3, 2]);
        } else {
            assert_eq!(report.verdict, Equivalent, "{report:?}");
            assert_eq!(report.exchanges.len(), 1);
        }
    }
}

#[test]
fn transitive_input_support_joins_disjoint_writes_and_bounds_their_order() {
    let mut p = Example::new();
    let v = p.entry.inputs["packet_0"].clone();
    let Value::Symbolic(x) = v else { panic!() };
    let t = Sym::from_u32(600);
    let y = Sym::from_u32(640);
    p.append(site(20, "packet_write"), memory(1, 1, v));
    let mut next = p.entry.clone();
    next.defs
        .push(Def::DefineConst(t, E::Bvnot(E::Var(x).into())));
    next.defs
        .push(Def::DefineConst(y, E::Bvnot(E::Var(t).into())));
    p.push(
        site(30, "packet_write"),
        Some(0),
        next.clone(),
        memory(3, 1, Value::Symbolic(y)),
    );
    p.push(site(40, "finish"), Some(1), next, action(1));
    let r = verify(&p, &p, &InputContract::fixed_length(8));
    assert_eq!(r.verdict, Equivalent, "{r:?}");
    let group = write_family(&r.left, 20);
    assert_eq!(write_family(&r.right, 30), group);
    assert_eq!(r.families[group].cuts, [0, 1, 2]);
    assert_eq!(r.families[group].separated_pairs, 1);
}

#[test]
fn conditional_position_windows_include_the_shorter_prefix() {
    let mut p = Example::new();
    for branch in [false, true] {
        let guard = p.entry.arm(p.entry.bit(1), branch);
        let prev = branch.then(|| {
            p.push(
                site(4, "packet_write"),
                None,
                guard.clone(),
                memory(0, 1, bits(8, 8)),
            )
        });
        let last = p.push(
            site(10, "packet_write"),
            prev,
            guard.clone(),
            memory(1, 1, bits(5, 8)),
        );
        p.push(site(20, "finish"), Some(last), guard, action(1));
    }
    let r = verify(&p, &p, &InputContract::fixed_length(8));
    assert_eq!(r.verdict, Equivalent, "{r:?}");
    let id = write_family(&r.left, 4);
    assert!(
        r.left
            .trees
            .iter()
            .chain(&r.right.trees)
            .all(|t| t.family == Some(id))
    );
    // The common write can be first or second, and finish second or third.
    // A certificate uniform over the supplied positions spans both joins.
    assert_eq!(r.families[id].cuts, [0, 3]);
    assert_eq!(r.families[id].separated_pairs, 0);
}

#[test]
fn separate_families_still_need_independence_on_every_reversal() {
    let a = addressed_writes(&[0, 1, 2], 0);
    let mut b = addressed_writes(&[2, 1, 0], 10);
    let d = InputContract::fixed_length(8);
    let r = verify(&a, &b, &d);
    assert_eq!(r.verdict, Equivalent);
    assert_eq!(r.exchanges.len(), 3);
    let ids: std::collections::BTreeSet<_> = (0..3).map(|pc| write_family(&r.left, pc)).collect();
    assert_eq!(ids.len(), 3);
    for i in 0..3 {
        assert_eq!(write_family(&r.left, i), write_family(&r.right, 12 - i));
    }
    b.exclusive = false;
    let refused = verify(&a, &b, &d);
    assert_eq!(refused.verdict, Unknown);
    assert_eq!(refused.left.counts.unknown, 3);
}

#[test]
fn partial_overlap_links_split_writes_without_creating_a_pair() {
    let mut wide = Example::new();
    wide.append(site(2, "packet_write"), memory(3, 2, bits(0x0707, 16)));
    wide.finish();
    let split = addressed_writes(&[3, 4], 6);
    let r = verify(&wide, &split, &InputContract::fixed_length(8));
    assert_eq!(r.verdict, Different);
    let id = write_family(&r.left, 2);
    let group = &r.families[id];
    assert_eq!((group.left_trees, group.right_trees), (1, 2));
    assert!(group.cuts.is_empty());
    assert!(
        r.right
            .trees
            .iter()
            .filter(|t| t.site.kind == "packet_write")
            .all(|t| t.family == Some(id) && t.counterpart.is_none())
    );
}

#[test]
fn an_ambiguous_member_cannot_hide_a_conflict_between_its_unique_peers() {
    fn writes(values: &[u64]) -> Example {
        let mut p = Example::new();
        p.exclusive = true;
        for (i, &value) in values.iter().enumerate() {
            p.append(site(i as u64, "packet_write"), memory(2, 1, bits(value, 8)));
        }
        p.finish();
        p
    }
    let r = verify(
        &writes(&[3, 4, 7, 7]),
        &writes(&[4, 3, 7, 7]),
        &InputContract::fixed_length(8),
    );
    let group = &r.families[write_family(&r.left, 0)];
    assert!(group.cuts.is_empty());
    assert_eq!(group.separated_pairs, 0);
    assert_eq!(r.verdict, Different);
    assert!(r.witnesses.iter().any(|w| w.conflict.is_some()));
    for dir in [&r.left, &r.right] {
        assert_eq!(dir.counts.different, 2);
        assert_eq!(dir.counts.unknown, 2);
        assert_eq!(dir.counts.equivalent, 1);
    }
}

#[test]
fn a_forwarded_read_can_supply_the_address_of_a_disjoint_write() {
    // packet[0] = 5, i = packet[0], packet[i] = 7. Constant propagation
    // removes the shared variable, but the third operation can still depend
    // on the read. No independent-address certificate is available.
    let mut p = Example::new();
    p.append(site(0, "packet_write"), memory(0, 1, bits(5, 8)));
    p.append(site(1, "packet_read"), memory(0, 1, bits(5, 8)));
    p.append(site(2, "packet_write"), memory(5, 1, bits(7, 8)));
    p.finish();
    let r = verify(&p, &p, &InputContract::fixed_length(8));
    assert_eq!(r.verdict, Equivalent, "{r:?}");
    for d in [&r.left, &r.right] {
        let read = d
            .trees
            .iter()
            .find(|row| row.site == site(1, "packet_read"))
            .unwrap();
        assert_eq!(read.family, Some(write_family(d, 0)));
        assert_eq!(read.family, Some(write_family(d, 2)));
    }
}

#[cfg(feature = "write-order-study")]
mod write_order_study {
    use super::*;
    use sailspan::whole_model::tree_verification::{Criterion, Refutation, replay};

    fn study() -> InputContract {
        let mut c = InputContract::fixed_length(8);
        c.criterion = Criterion::WriteOrderStudy;
        c
    }

    #[test]
    fn same_interval_restricts_writes_without_giving_them_a_global_rank() {
        let a = addressed_writes(&[0, 1, 0], 0);
        let b = addressed_writes(&[1, 0, 0], 50);
        let base = verify(&a, &b, &InputContract::fixed_length(8));
        assert_eq!(base.verdict, Unknown);
        assert_eq!(base.left.counts.unknown, 2);
        let r = verify(&a, &b, &study());
        assert_eq!(r.verdict, Equivalent, "{r:?}");
        assert_eq!(r.criterion, Criterion::WriteOrderStudy);
        assert_eq!(r.left.counts.equivalent, 4);
        for (pc, other) in [(0, 51), (1, 50), (2, 52)] {
            let row = r.left.trees.iter().find(|row| row.site.pc == pc).unwrap();
            assert_eq!(row.counterpart, Some(site(other, "packet_write")));
        }
        assert!(!r.exchanges.is_empty());
        assert_eq!(replay(&a, &b, &study(), &[]).unwrap().verdict, Equivalent);
    }

    // Both sites always write 7 to p[0]. The right side may choose their
    // order by a packet bit. No one fixed correspondence works for both
    // choices, despite identical executed sequences of values.
    fn twins(bit: u32, pcs: [u64; 2], reverse: bool) -> Example {
        let mut program = Example::new();
        program.exclusive = true;
        for yes in [false, true] {
            let cut = program.entry.arm(program.entry.bit(bit), yes);
            let first = usize::from(yes && reverse);
            let mut previous = None;
            for pc in [pcs[first], pcs[1 - first]] {
                previous = Some(program.push(
                    site(pc, "packet_write"),
                    previous,
                    cut.clone(),
                    memory(0, 1, bits(7, 8)),
                ));
            }
            program.push(site(900, "finish"), previous, cut, action(1));
        }
        program
    }

    #[test]
    fn choices_need_one_fixed_partner_and_a_replay_for_every_crossed_edge() {
        let a = twins(0, [7, 2], false);
        let b = twins(0, [5, 3], true);
        let r = verify(&a, &b, &study());
        assert_eq!(r.verdict, Different, "{r:?}");
        assert_eq!(r.left.counts.different, 2);
        assert_eq!(r.right.counts.different, 2);
        assert_eq!(r.witnesses.len(), 4);
        for w in &r.witnesses {
            let x = r.inputs[w.input_index]["packet_0"];
            let left = usize::from(w.left_sites[0].pc == 2);
            let right = usize::from(w.right_sites[0].pc == 3) ^ (x as usize & 1);
            assert_eq!(w.refutation, Refutation::PrecedingWrites);
            assert_eq!(w.preceding_writes, Some([left, right]));
            assert_ne!(left, right);
            assert_eq!(w.left[0].fields, w.right[0].fields);
            assert_eq!(w.first_divergence, 0);
        }
        let mut assignments: Vec<_> = r
            .witnesses
            .iter()
            .map(|w| &r.inputs[w.input_index])
            .collect();
        assert_eq!(
            replay(&a, &b, &study(), &assignments).unwrap().verdict,
            Different
        );
        let mut other = assignments[0].clone();
        *other.get_mut("packet_0").unwrap() ^= 1;
        assignments[0] = &other;
        assert!(replay(&a, &b, &study(), &assignments).is_err());
        assert_eq!(verify(&b, &b, &study()).verdict, Equivalent);
        let c = twins(1, [3, 5], true);
        assert_eq!(verify(&b, &c, &study()).verdict, Different);
    }

    #[test]
    fn repeated_site_requires_the_count_at_each_reentry() {
        let writes = |order: [u64; 4]| {
            let mut p = Example::new();
            p.exclusive = true;
            for pc in order {
                p.append(site(pc, "packet_write"), memory(0, 1, bits(7, 8)));
            }
            p.finish();
            p
        };
        let a = writes([4, 7, 4, 7]);
        let b = writes([9, 9, 8, 8]);
        let r = verify(&a, &b, &study());
        assert_eq!(r.verdict, Different);
        assert_eq!(r.left.counts.different, 2);
        let w = r
            .witnesses
            .iter()
            .find(|w| w.left_sites[0].pc == 4 && w.right_sites[0].pc == 9)
            .unwrap();
        assert_eq!(w.first_divergence, 1);
        assert_eq!(w.preceding_writes, Some([2, 1]));
        let inputs: Vec<_> = r
            .witnesses
            .iter()
            .map(|w| &r.inputs[w.input_index])
            .collect();
        assert_eq!(
            replay(&a, &b, &study(), &inputs).unwrap().verdict,
            Different
        );
        assert_eq!(
            verify(&a, &writes([9, 8, 9, 8]), &study()).verdict,
            Equivalent
        );
    }

    // An earlier site writes a different value. Only its active interval
    // matters, and it must count even though its payload differs.
    #[test]
    fn earlier_branch_counts_its_selected_interval_once() {
        let make = |move_on: [bool; 2]| {
            let mut p = Example::new();
            p.exclusive = true;
            for odd in [false, true] {
                let cut = p.entry.arm(p.entry.bit(0), odd);
                let mut prev = None;
                let seq = if move_on[usize::from(odd)] {
                    [2, 3, 1]
                } else {
                    [1, 2, 3]
                };
                for pc in seq {
                    let (offset, n) = if pc == 1 { (u64::from(odd), 9) } else { (0, 7) };
                    prev = Some(p.push(
                        site(pc, "packet_write"),
                        prev,
                        cut.clone(),
                        memory(offset, 1, bits(n, 8)),
                    ));
                }
                p.push(site(900, "finish"), prev, cut, action(1));
            }
            p
        };
        let a = make([false, false]);
        let b = make([false, true]);
        let r = verify(&a, &b, &study());
        assert_eq!(r.verdict, Equivalent, "{r:?}");
        // Now move the write on the overlapping arm as well.
        let c = make([true, true]);
        let d = verify(&a, &c, &study());
        assert_eq!(d.verdict, Different, "{d:?}");
        let w = d
            .witnesses
            .iter()
            .find(|w| w.left_sites[0].pc == 2 && w.right_sites[0].pc == 2)
            .unwrap();
        assert_eq!(w.preceding_writes, Some([1, 0]));
        assert_eq!(d.inputs[w.input_index]["packet_0"] & 1, 0);
    }

    #[test]
    fn same_start_different_width_still_needs_the_joint_order_check() {
        let build = |seq: [u64; 3]| {
            let mut p = Example::new();
            p.exclusive = true;
            for pc in seq {
                let width = if pc == 5 { 2 } else { 1 };
                p.append(
                    site(pc, "packet_write"),
                    memory(0, width, bits(7, 8 * width as u32)),
                );
            }
            p.finish();
            p
        };
        let a = build([1, 5, 3]);
        let b = build([1, 3, 5]);
        let r = verify(&a, &b, &study());
        assert_eq!(r.verdict, Different, "{r:?}");
        assert!(!r.witnesses.is_empty());
        assert!(
            r.witnesses
                .iter()
                .all(|w| w.refutation == Refutation::ConflictingOrder)
        );
        assert_eq!(r.left.counts.different, 2);
    }
}
