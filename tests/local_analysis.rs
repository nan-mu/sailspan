use serde_json::Value;
use std::{
    collections::BTreeSet,
    io::{Seek, Write},
    path::Path,
    process::Command,
};

fn array(value: &Value) -> &[Value] {
    value.as_array().expect("array in serialized report")
}

fn number(value: &Value) -> usize {
    value.as_u64().expect("non-negative integer in report") as usize
}

fn text(value: &Value) -> &str {
    value.as_str().expect("text field in report")
}

// Each path is a standalone SMT-LIB module; Isla's v<n> names can repeat
// across paths. Give those symbols a scope before composing two modules.
fn scoped(source: &str, scope: usize) -> String {
    let separator = |c: char| c == '(' || c == ')' || c.is_ascii_whitespace();
    let mut output = String::new();
    for part in source.split_inclusive(separator) {
        let word = part.trim_end_matches(separator);
        if word
            .strip_prefix('v')
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        {
            output.push_str(&format!("p{scope}_"));
        }
        output.push_str(part);
    }
    output
}

struct PathRelation<'a> {
    value: &'a Value,
    scope: usize,
}
impl PathRelation<'_> {
    fn term(&self, value: &Value) -> String {
        scoped(text(value), self.scope)
    }
    fn condition(&self) -> String {
        self.term(&self.value["predicate"])
    }
    fn input(&self, reg: &str) -> String {
        self.term(&self.value["inputs"][reg])
    }
    fn output(&self, reg: &str) -> String {
        self.term(&self.value["registers"][reg])
    }
    fn memory(&self) -> String {
        self.term(&self.value["memory"])
    }
}

#[derive(Default)]
struct Solver {
    script: String,
    enums: BTreeSet<String>,
    scopes: usize,
    checks: Vec<(String, &'static str)>,
}

impl Solver {
    fn import<'a>(&mut self, value: &'a Value) -> PathRelation<'a> {
        let scope = self.scopes;
        self.scopes += 1;
        for line in text(&value["smtlib"]).lines() {
            if line.starts_with("(declare-datatype ") && !self.enums.insert(line.to_owned()) {
                continue;
            }
            self.script.push_str(&scoped(line, scope));
            self.script.push('\n');
        }
        PathRelation { value, scope }
    }

    fn assume(&mut self, term: &str) {
        self.script += &format!("(assert {term})\n");
    }

    fn check(&mut self, label: impl Into<String>, term: &str, expected: &'static str) {
        self.checks.push((label.into(), expected));
        self.script += &format!("(push 1)\n(assert {term})\n(check-sat)\n(pop 1)\n");
    }

    fn finish(self) {
        let mut input = tempfile::tempfile().unwrap();
        input.write_all(self.script.as_bytes()).unwrap();
        input.rewind().unwrap();
        let output = Command::new("z3")
            .args(["-in", "-smt2"])
            .stdin(input)
            .output()
            .expect("start z3");
        let results = String::from_utf8(output.stdout).unwrap();
        assert!(
            output.status.success(),
            "{results}\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let verdicts: Vec<_> = results.lines().collect();
        assert_eq!(verdicts.len(), self.checks.len(), "{results}");
        for ((label, expected), actual) in self.checks.iter().zip(verdicts) {
            assert_eq!(actual, *expected, "{label}");
        }
    }
}

const NODES: [&[usize]; 6] = [
    &[0, 1, 2, 3, 4],
    &[6],
    &[8],
    &[10, 11, 12],
    &[15, 16],
    &[18, 19, 20, 21],
];
const BOUNDARIES: [usize; 6] = [5, 7, 9, 14, 17, 22];

fn slots(ids: &Value, table: &[Value]) -> Vec<usize> {
    array(ids)
        .iter()
        .map(|id| number(&table[number(id)]["slot"]))
        .collect()
}

fn check_layout(report: &Value, object: &[u8]) {
    let program = &report["program"];
    assert_eq!(
        program["object_sha256"],
        "d37ae51e9cf13b9d2ae7f893877dc3b7ada17e03d824a241cc90dba892dedce4"
    );
    assert_eq!(array(&program["sections"]).len(), 1);
    let section = &array(&program["sections"])[0];
    assert_eq!(section["name"], "xdp");
    assert_eq!(section["slots"], 23);
    assert_eq!(section["file_offset"], 0x40);
    assert!(
        array(&section["entries"])
            .iter()
            .any(|e| e["name"] == "firewall" && e["instruction"] == 0)
    );
    let table = array(&program["instructions"]);
    assert_eq!(table.len(), 22);
    for (idx, row) in table.iter().enumerate() {
        let slot = if idx <= 12 { idx } else { idx + 1 };
        assert_eq!(number(&row["id"]), idx);
        assert_eq!(number(&row["slot"]), slot);
        assert_eq!(row["section"], section["index"]);
        let start = 0x40 + 8 * slot;
        let len = if slot == 12 { 16 } else { 8 };
        assert_eq!(number(&row["file_offset"]), start);
        let encoded: Vec<_> = array(&row["bytes"]).iter().map(number).collect();
        assert_eq!(
            encoded,
            object[start..start + len]
                .iter()
                .map(|b| usize::from(*b))
                .collect::<Vec<_>>()
        );
        assert!(!text(&row["disassembly"]).is_empty());
        let relocs = array(&row["relocations"]);
        if slot == 12 {
            assert_eq!(relocs.len(), 1);
            assert_eq!(relocs[0]["symbol"], "blacklist");
            assert_eq!(relocs[0]["kind"], 1);
            assert_eq!(relocs[0]["offset"], 0x60);
        } else {
            assert!(relocs.is_empty());
        }
        let core = array(&row["core_relocations"]);
        let expected = match slot {
            1 => Some((13, "0:1")),
            2 => Some((13, "0:0")),
            6 => Some((16, "0:2")),
            10 => Some((22, "0:9:0:0")),
            _ => None,
        };
        if let Some((type_id, access)) = expected {
            assert_eq!(core.len(), 1);
            assert_eq!(core[0]["type_id"], type_id);
            assert_eq!(core[0]["access"], access);
            assert_eq!(core[0]["kind"], 0);
        } else {
            assert!(core.is_empty());
        }
    }
    assert_eq!(
        slots(&report["core_encoded_operands"], table),
        [1, 2, 6, 10]
    );
    let nodes = array(&program["nodes"]);
    let boundaries = array(&program["boundaries"]);
    assert_eq!(nodes.len(), 6);
    assert_eq!(boundaries.len(), 6);
    for (idx, node) in nodes.iter().enumerate() {
        assert_eq!(node["id"], idx);
        assert_eq!(node["section"], section["index"]);
        assert_eq!(slots(&node["instructions"], table), NODES[idx]);
    }
    for (idx, boundary) in boundaries.iter().enumerate() {
        assert_eq!(boundary["id"], idx);
        assert_eq!(boundary["section"], section["index"]);
        let edge_slot = |field: &str| {
            boundary[field]
                .as_u64()
                .map(|id| number(&table[id as usize]["slot"]))
        };
        let slot = BOUNDARIES[idx];
        let (kind, target, next) = match slot {
            14 => ("call", None, Some(15)),
            22 => ("exit", None, None),
            _ => ("conditional", Some(22), Some(slot + 1)),
        };
        assert_eq!(boundary["kind"], kind);
        assert_eq!(edge_slot("target"), target);
        assert_eq!(edge_slot("next"), next);
        assert_eq!(
            number(&table[number(&boundary["instruction"])]["slot"]),
            BOUNDARIES[idx]
        );
    }
}

fn literal(n: u64) -> String {
    format!("#x{n:016x}")
}
fn plus(a: &str, offset: u64) -> String {
    format!("(bvadd {a} {})", literal(offset))
}

// Independent little-endian reference over the same byte-addressed entry array.
fn load(memory: &str, address: &str, n: u32) -> String {
    let bytes = (0..n)
        .rev()
        .map(|k| format!("(select {memory} {})", plus(address, k.into())));
    let word = bytes
        .reduce(|hi, lo| format!("(concat {hi} {lo})"))
        .unwrap();
    format!("((_ zero_extend {}) {word})", 64 - 8 * n)
}

fn check_nodes(report: &Value) {
    let table = array(&report["program"]["instructions"]);
    let nodes = array(&report["nodes"]);
    assert_eq!(nodes.len(), NODES.len());
    for (id, item) in nodes.iter().enumerate() {
        assert_eq!(item["id"], id);
        assert!(item["error"].is_null());
        let mut success = 0;
        let mut failure = 0;
        for path in array(&item["paths"]) {
            let observed = slots(&path["instruction_ids"], table);
            let retired = path["result"] == "Retire_Success";
            if retired {
                success += 1;
                assert!(path["error"].is_null());
                assert_eq!(observed, NODES[id]);
                assert_eq!(number(&path["pc"]), [5, 7, 9, 14, 17, 22][id]);
            } else {
                failure += 1;
                assert_eq!(id, 5, "unexpected model outcome {path}");
                assert_eq!(path["result"], "Illegal_Instruction");
                assert_eq!(observed, [18, 19, 20]);
            }
            let mut solver = Solver::default();
            let rel = solver.import(&path["relation"]);
            solver.assume(&rel.condition());
            solver.check(format!("node {id} path feasible"), "true", "sat");
            let r1 = rel.input("r1");
            let m = rel.input("memory");
            let mut memory = m.clone();
            let mut regs = std::collections::BTreeMap::new();
            match id {
                0 => {
                    regs.insert("r0", literal(2));
                    let pointer = load(&m, &r1, 4);
                    regs.insert("r2", plus(&pointer, 14));
                    regs.insert("r1", pointer);
                    regs.insert("r3", load(&m, &plus(&r1, 4), 4));
                }
                1 => {
                    regs.insert("r4", load(&m, &plus(&r1, 12), 2));
                }
                2 => {
                    regs.insert("r1", plus(&r1, 34));
                }
                3 => {
                    let reloc =
                        &table.iter().find(|row| row["slot"] == 12).unwrap()["relocations"][0];
                    let binding = rel.input(&format!(
                        "binding.{}.blacklist",
                        number(&reloc["symbol_index"])
                    ));
                    solver.check(
                        "nonzero blacklist binding",
                        &format!("(= {binding} {})", literal(0x1000)),
                        "sat",
                    );
                    regs.insert("r1", binding);
                    regs.insert("r2", plus(&rel.input("r2"), 12));
                }
                4 => {
                    regs.insert("r1", rel.input("r0"));
                    regs.insert("r0", literal(2));
                }
                5 => {
                    let old = load(&m, &r1, 4);
                    let incremented = format!("(bvadd ((_ extract 31 0) {old}) #x00000001)");
                    regs.insert("r2", format!("((_ zero_extend 32) {incremented})"));
                    if retired {
                        regs.insert("r0", literal(1));
                        for byte in 0..4 {
                            let data = format!(
                                "((_ extract {} {}) {incremented})",
                                byte * 8 + 7,
                                byte * 8
                            );
                            memory = format!("(store {memory} {} {data})", plus(&r1, byte));
                        }
                    }
                }
                _ => unreachable!(),
            }
            let mut effects = vec![format!("(= {} {memory})", rel.memory())];
            for r in (0..=10)
                .map(|n| format!("r{n}"))
                .chain(std::iter::once("rax".into()))
            {
                let expected = regs
                    .get(r.as_str())
                    .cloned()
                    .unwrap_or_else(|| rel.input(&r));
                effects.push(format!("(= {} {expected})", rel.output(&r)));
            }
            solver.check(
                format!("node {id} register and memory effects"),
                &format!("(not (and {}))", effects.join(" ")),
                "unsat",
            );
            solver.finish();
        }
        assert!(success > 0, "node {id} has no successful result");
        if id == 5 {
            assert!(failure > 0, "store can fail in the raw model");
        }
    }
}

fn check_branch(report: &Value, id: usize, predecessor: Option<&Value>) {
    let table = array(&report["program"]["instructions"]);
    let slot = BOUNDARIES[id];
    let item = &report["boundaries"][id];
    assert_eq!(item["id"], id);
    let mut solver = Solver::default();
    let paths = array(&item["paths"]);
    let relations: Vec<_> = paths
        .iter()
        .map(|p| solver.import(&p["relation"]))
        .collect();
    let entry = relations.first().expect("boundary has feasible paths");
    // Branch conditions may be split across any number of model paths. Share
    // the symbolic entry and compare the whole union for each destination.
    for rel in &relations[1..] {
        for reg in entry.value["inputs"].as_object().unwrap().keys() {
            solver.assume(&format!("(= {} {})", entry.input(reg), rel.input(reg)));
        }
    }
    let pred = predecessor.map(|p| solver.import(&p["relation"]));
    if let Some(node) = &pred {
        assert_eq!(slot, 17);
        solver.assume(&node.condition());
        for reg in entry.value["inputs"].as_object().unwrap().keys() {
            let out = if reg == "memory" {
                node.memory()
            } else {
                node.output(reg)
            };
            solver.assume(&format!("(= {} {out})", entry.input(reg)));
        }
    }
    let condition = match slot {
        5 => format!("(bvugt {} {})", entry.input("r2"), entry.input("r3")),
        7 => format!(
            "(distinct ((_ extract 31 0) {}) #x00000008)",
            entry.input("r4")
        ),
        9 => format!("(bvugt {} {})", entry.input("r1"), entry.input("r3")),
        17 => format!(
            "(= {} {})",
            pred.as_ref()
                .map(|p| p.input("r0"))
                .unwrap_or_else(|| entry.input("r1")),
            literal(0)
        ),
        _ => unreachable!(),
    };
    let mut taken = Vec::new();
    let mut fallthrough = Vec::new();
    for (p, rel) in paths.iter().zip(relations.iter()) {
        assert_eq!(p["result"], "Retire_Success");
        assert_eq!(p["entry"], "local");
        assert_eq!(slots(&p["instruction_ids"], table), [slot]);
        assert!(p["error"].is_null());
        let dest_slot = number(&table[number(&p["destination"])]["slot"]);
        assert_eq!(number(&p["pc"]), dest_slot);
        if dest_slot == 22 {
            assert_eq!(p["transfer"], "taken");
            taken.push(rel.condition());
        } else {
            assert_eq!(dest_slot, slot + 1);
            assert_eq!(p["transfer"], "fallthrough");
            fallthrough.push(rel.condition());
        }
    }
    for (paths, expected, label) in [
        (taken, condition.clone(), "taken"),
        (fallthrough, format!("(not {condition})"), "fallthrough"),
    ] {
        let union = format!("(or false {})", paths.join(" "));
        solver.check(format!("slot {slot} {label} witness"), &union, "sat");
        solver.check(
            format!("slot {slot} {label} exact predicate"),
            &format!("(xor {expected} {union})"),
            "unsat",
        );
    }
    solver.finish();
}

fn check_call_and_exit(report: &Value) {
    let table = array(&report["program"]["instructions"]);
    let call = &report["boundaries"][3];
    assert_eq!(call["id"], 3);
    assert!(!array(&call["paths"]).is_empty());
    for p in array(&call["paths"]) {
        assert_eq!(p["result"], "Call_Request");
        assert_eq!(p["transfer"], "request");
        assert_eq!(p["entry"], "local");
        assert!(p["error"].is_null());
        let detail = text(&p["detail"]);
        assert!(
            detail.contains("|CallByStaticID|") && detail.contains("#x00000001"),
            "{detail}"
        );
        assert_eq!(slots(&p["instruction_ids"], table), [14]);
        assert_eq!(p["pc"], 15);
        assert_eq!(table[number(&p["destination"])]["slot"], 15);
        let mut solver = Solver::default();
        let rel = solver.import(&p["relation"]);
        solver.assume(&rel.condition());
        solver.check("helper request feasible", "true", "sat");
        // The call suspends before any host effects. In particular r0 is still
        // the boundary's entry r0 and all five argument values remain available.
        for r in ["r0", "r1", "r2", "r3", "r4", "r5"] {
            solver.check(
                "helper preserves request state",
                &format!("(distinct {} {})", rel.input(r), rel.output(r)),
                "unsat",
            );
        }
        solver.finish();
    }
    let exit = &report["boundaries"][5];
    assert_eq!(exit["id"], 5);
    let mut entries = BTreeSet::new();
    for p in array(&exit["paths"]) {
        let entry = text(&p["entry"]);
        entries.insert(entry);
        assert_eq!(slots(&p["instruction_ids"], table), [22]);
        assert!(p["error"].is_null() && p["destination"].is_null());
        let mut solver = Solver::default();
        let rel = solver.import(&p["relation"]);
        solver.assume(&rel.condition());
        if entry == "local" {
            assert_eq!(p["result"], "Program_Exit");
            assert_eq!(p["transfer"], "exit");
            solver.check(
                "exit r0 visible",
                &format!("(distinct {} {})", rel.input("r0"), rel.output("r0")),
                "unsat",
            );
        } else {
            assert_eq!(entry, "call_frame");
            assert_eq!(p["result"], "Stack_Free_Request");
            assert_eq!(p["transfer"], "return");
            assert!(text(&p["detail"]).contains(text(&rel.value["inputs"]["callee_stack_top"])));
            solver.assume(&format!("(= {} (_ bv41 128))", rel.input("return_pc")));
            solver.check(
                "restored caller PC",
                &format!("(distinct {} (_ bv41 128))", rel.output("pc")),
                "unsat",
            );
        }
        solver.check("legal exit premise", "true", "sat");
        solver.finish();
    }
    assert_eq!(entries, BTreeSet::from(["local", "call_frame"]));
}

#[test]
fn analyzes_firewall_from_the_object_and_model() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let tmp = tempfile::tempdir().unwrap();
    let report = tmp.path().join("firewall.json");
    let object = root.join("tests/fixtures/firewall_bpf.o");
    let output = Command::new(env!("CARGO_BIN_EXE_sailspan"))
        .arg(&object)
        .arg(root.join("model/ebpf.ir"))
        .arg(&report)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result: Value = serde_json::from_reader(std::fs::File::open(report).unwrap()).unwrap();
    check_layout(&result, &std::fs::read(object).unwrap());
    check_nodes(&result);
    assert_eq!(array(&result["boundaries"]).len(), 6);
    for id in [0, 1, 2, 4] {
        check_branch(&result, id, None);
    }
    // Apply the slot 15–16 outputs to the *already independently derived*
    // slot 17 predicates. The helper's behavior never enters this proof.
    for path in array(&result["nodes"][4]["paths"]) {
        assert_eq!(path["result"], "Retire_Success");
        check_branch(&result, 4, Some(path));
    }
    check_call_and_exit(&result);
}
