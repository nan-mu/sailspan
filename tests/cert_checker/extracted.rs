//! Emit only typed literals for the extracted OCaml function. There is no
//! second implementation of certificate checking in this adapter.
use super::*;
use std::{fmt::Display, fs, io::Write, path::Path};

fn list<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(";"))
}

fn nats<T: Display>(xs: &[T]) -> String {
    list(xs, |n| format!("nat {n}"))
}

fn key(k: &Key) -> String {
    format!("(nat {},n {})", k.map_id, k.key)
}

fn region(r: &Region) -> String {
    match r {
        Region::Packet => "Pkt".into(),
        Region::Slot(k) => format!("Slot {}", key(k)),
    }
}

fn event(e: &Event) -> String {
    match e {
        ContextRead { offset, bytes } => format!("ContextRead(nat {offset},{})", nats(bytes)),
        PacketRead { offset, bytes } => format!("PacketRead(nat {offset},{})", nats(bytes)),
        PacketWrite { offset, bytes } => format!("PacketWrite(nat {offset},{})", nats(bytes)),
        MapLookup { key: k, hit } => format!("MapLookup({},{hit})", key(k)),
        MapRead {
            key: k,
            offset,
            bytes,
        } => format!("MapRead({},nat {offset},{})", key(k), nats(bytes)),
        MapWrite {
            key: k,
            offset,
            bytes,
        } => format!("MapWrite({},nat {offset},{})", key(k), nats(bytes)),
        HelperCall { helper, key: k } => format!("HelperCall(nat {helper},{})", key(k)),
        Finish { action } => format!("Finish(nat {action})"),
    }
}

fn word(w: &Word) -> String {
    list(w, |x| {
        let via = x.via.map_or("None".into(), |i| format!("Some(nat {i})"));
        format!(
            "{{ident=nat {};pc=nat {};ordinal=nat {};via={via};op={}}}",
            x.id,
            x.pc,
            x.ordinal,
            event(&x.event)
        )
    })
}

fn label(l: &Label) -> String {
    format!("(nat {},{})", l.ordinal, event(&l.event))
}

fn witness(w: &Witness) -> String {
    match w {
        Witness::Count { left, right } => format!("Count(nat {left},nat {right})"),
        Witness::Barrier { index, left, right } => {
            format!("Barrier(nat {index},{},{})", label(left), label(right))
        }
        Witness::Byte {
            index,
            region: r,
            offset,
            left,
            right,
        } => format!(
            "Byte(nat {index},{},nat {offset},nat {left},nat {right})",
            region(r)
        ),
    }
}

fn edge(e: &Edge) -> String {
    let p = &e.proof;
    let gs = list(&p.groups, |g| {
        format!("({},{})", nats(&g.left), nats(&g.right))
    });
    format!(
        "{{li=nat {};ri=nat {};proof={{left_moves={};right_moves={};groups={gs}}}}}",
        e.left,
        e.right,
        nats(&p.left_moves),
        nats(&p.right_moves)
    )
}

fn literal(c: &Certificate) -> String {
    let i = &c.assignment;
    let slots = list(&i.entry.table, |s| {
        format!("({},{})", key(&s.key), nats(&s.bytes))
    });
    let verdict = match &c.verdict {
        Claim::Equivalent {} => "Equivalent".into(),
        Claim::Different {
            from_right,
            row,
            evidence,
        } => format!(
            "Different({from_right},nat {row},{})",
            list(evidence, witness)
        ),
        Claim::JointV6 { edges } => format!("JointV6 {}", list(edges, edge)),
    };
    format!(
        "{{assignment={{packet_len=nat {};entry={{packet={};table={slots}}};left_base=n {};right_base=n {}}};lhs={};rhs={};verdict={verdict}}}",
        i.packet_len,
        nats(&i.entry.packet),
        i.left_base,
        i.right_base,
        list(&c.lhs, word),
        list(&c.rhs, word)
    )
}

fn cases() -> Vec<Certificate> {
    let mut v = vec![
        firewall(),
        mark_swap(),
        reverse_refutation(),
        pair(map_input(), overlap(12), overlap(12)),
    ];
    let mut fw = firewall();
    fw.verdict = firewall_plan();
    v.push(fw.clone());
    fw.verdict = Claim::Equivalent {};
    v.push(fw.clone());
    fw.lhs[0][4].pc += 1;
    v.push(fw);
    let mut visible = pair(map_input(), overlap(12), overlap(13));
    visible.verdict = different(Witness::Byte {
        index: 2,
        region: Region::Slot(K),
        offset: 1,
        left: 12,
        right: 13,
    });
    v.push(visible);
    let mut miss = request(0, false);
    miss.push(done(3));
    v.push(pair(input(0), miss.clone(), miss.clone()));
    miss.insert(2, map_access(2, 1, false, 0, &[0]));
    v.push(pair(input(0), miss.clone(), miss));
    for n in [2, 4, 8] {
        for map in [false, true] {
            for left in [false, true] {
                v.push(split_case(n, map, left));
            }
        }
    }
    v.extend(bad_plans());
    v.extend(bad_map_words());
    for val in [1, 2, 3] {
        let mut c = mark_swap();
        c.rhs[0][0] = store(0, 77, &[val]);
        v.push(c);
    }
    for length in [0, 1, 2, 3] {
        for offset in [0, 1, 2, 3] {
            for width in [0, 1, 2, 3] {
                let w = vec![store(0, offset, &vec![0; width]), done(1)];
                v.push(pair(input(length), w.clone(), w));
            }
        }
    }
    v
}

fn run(dir: &Path, tool: &str, args: &[&str]) -> String {
    let out = Command::new(tool)
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{tool} {args:?}\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

#[test]
#[ignore = "requires Rocq 9.2, Stdlib and ocamlc"]
fn rust_matches_extracted_checker() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    for name in ["CertCheck.v", "Extract.v"] {
        fs::copy(proof_dir().join(name), dir.join(name)).unwrap();
        run(
            dir,
            "rocq",
            &["compile", "-q", "-Q", ".", "Sailspan.Checker", name],
        );
    }
    let mut file = fs::File::create(dir.join("Run.ml")).unwrap();
    file.write_all(
        b"open Check
let rec nat i = if i = 0 then O else S (nat (i - 1))
let rec pos i = if i = 1 then XH else if i mod 2 = 0 then XO (pos (i/2)) else XI (pos (i/2))
let n i = if i = 0 then N0 else Npos (pos i)
",
    )
    .unwrap();
    let vectors = cases();
    for c in &vectors {
        writeln!(file,"let () = let c = {} in List.iter (fun m -> print_endline (string_of_bool (cert_check m c))) [Strict;Isolated]",literal(c)).unwrap();
    }
    drop(file);
    run(
        dir,
        "ocamlc",
        &["-o", "compare", "Check.mli", "Check.ml", "Run.ml"],
    );
    let output = run(dir, "./compare", &[]);
    let mut results = output.lines();
    for (i, c) in vectors.iter().enumerate() {
        for mode in [Strict, Isolated] {
            let actual = results.next().unwrap().parse::<bool>().unwrap();
            assert_eq!(actual, cert_check(mode, c), "{mode:?} case {i}: {c:?}");
        }
    }
    assert_eq!(results.next(), None);
    println!(
        "Rust and Rocq extraction agree on {} decisions",
        2 * vectors.len()
    );
}
