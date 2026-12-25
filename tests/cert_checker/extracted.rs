//! Emit only typed literals for the extracted OCaml function. There is no
//! second implementation of certificate checking in this adapter.
use super::*;
use std::{fmt::LowerHex, fs, io::Write, path::Path};

fn list<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(";"))
}

fn octets(xs: &[u8]) -> String {
    list(xs, |n| format!("nat {n}"))
}

// OCaml hexadecimal int64 literals preserve the bits of the full u64 range.
fn n(x: impl LowerHex) -> String {
    format!("n 0x{x:x}L")
}

fn key(k: &Key) -> String {
    format!("({},{})", n(k.map_id), n(k.key))
}

fn region(r: &Region) -> String {
    match r {
        Region::Packet => "Pkt".into(),
        Region::Slot(k) => format!("Slot {}", key(k)),
    }
}

fn event(e: &Event) -> String {
    match e {
        ContextRead { offset, bytes } => format!("ContextRead({},{})", n(offset), octets(bytes)),
        ContextWrite { offset, bytes } => format!("ContextWrite({},{})", n(offset), octets(bytes)),
        PacketRead { offset, bytes } => format!("PacketRead({},{})", n(offset), octets(bytes)),
        PacketWrite { offset, bytes } => format!("PacketWrite({},{})", n(offset), octets(bytes)),
        MapLookup { key: k, hit } => format!("MapLookup({},{hit})", key(k)),
        MapRead {
            key: k,
            offset,
            bytes,
        } => format!("MapRead({},{},{})", key(k), n(offset), octets(bytes)),
        MapWrite {
            key: k,
            offset,
            bytes,
        } => format!("MapWrite({},{},{})", key(k), n(offset), octets(bytes)),
        HelperCall { helper, key: k } => format!("HelperCall({},{})", n(helper), key(k)),
        Finish { action } => format!("Finish({})", n(action)),
        OutFault {
            code,
            offset,
            width,
        } => {
            format!("OutFault({},{},{})", n(code), n(offset), n(width))
        }
    }
}

fn word(w: &Word) -> String {
    list(w, |x| {
        let via = x.via.map_or("None".into(), |i| format!("Some({})", n(i)));
        format!(
            "{{ident={};pc={};ordinal={};via={via};op={}}}",
            n(x.id),
            n(x.pc),
            n(x.ordinal),
            event(&x.event)
        )
    })
}

fn label(l: &Label) -> String {
    format!("({},{})", n(l.ordinal), event(&l.event))
}

fn witness(w: &Witness) -> String {
    match w {
        Witness::Count { left, right } => format!("Count({},{})", n(left), n(right)),
        Witness::Barrier { index, left, right } => {
            format!("Barrier({},{},{})", n(index), label(left), label(right))
        }
        Witness::Byte {
            index,
            region: r,
            offset,
            left,
            right,
        } => format!(
            "Byte({},{},{},nat {left},nat {right})",
            n(index),
            region(r),
            n(offset)
        ),
    }
}

fn edge(e: &Edge) -> String {
    let p = &e.proof;
    let gs = list(&p.groups, |g| {
        format!(
            "({},{})",
            list(&g.left, |i| n(*i)),
            list(&g.right, |i| n(*i))
        )
    });
    format!(
        "{{li={};ri={};proof={{left_moves={};right_moves={};groups={gs}}}}}",
        n(e.left),
        n(e.right),
        list(&p.left_moves, |i| n(*i)),
        list(&p.right_moves, |i| n(*i))
    )
}

fn literal(c: &Certificate) -> String {
    let i = &c.assignment;
    let slots = list(&i.entry.table, |s| {
        format!("({},{})", key(&s.key), octets(&s.bytes))
    });
    let verdict = match &c.verdict {
        Claim::Equivalent {} => "Equivalent".into(),
        Claim::Different {
            from_right,
            row,
            evidence,
        } => format!(
            "Different({from_right},{},{})",
            n(row),
            list(evidence, witness)
        ),
        Claim::JointV6 { edges } => format!("JointV6 {}", list(edges, edge)),
    };
    format!(
        "{{assignment={{packet_len={};entry={{packet={};table={slots}}};left_base={};right_base={};ctx_extra={}}};lhs={};rhs={};verdict={verdict}}}",
        n(i.packet_len),
        octets(&i.entry.packet),
        n(i.left_base),
        n(i.right_base),
        octets(&i.ctx_extra),
        list(&c.lhs, word),
        list(&c.rhs, word)
    )
}

fn synthetic_cases() -> Vec<Certificate> {
    let mut v = vec![
        synthetic_firewall(),
        synthetic_difference(),
        reverse_refutation(),
        pair(map_input(), overlap(12), overlap(12)),
    ];
    let mut fw = synthetic_firewall();
    fw.verdict = synthetic_firewall_plan();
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
        let mut c = synthetic_difference();
        c.rhs[0][0] = store(0, 0, &[val]);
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
let rec pos i =
  if i = 1L then XH else
  let high = pos (Int64.shift_right_logical i 1) in
  if Int64.logand i 1L = 0L then XO high else XI high
let n i = if i = 0L then N0 else Npos (pos i)
",
    )
    .unwrap();
    let exports = exports::production();
    let probes = synthetic_cases();
    let binary = binary::cases();
    let vectors: Vec<_> = exports
        .iter()
        .map(|(_, _, c)| c)
        .chain(&probes)
        .map(|c| (c, None))
        .chain(binary.iter().map(|(expected, c)| (c, Some(*expected))))
        .collect();
    for (c, _) in &vectors {
        writeln!(file, "let () = let c = {} in", literal(c)).unwrap();
        writeln!(file, "  List.iter (fun m -> print_endline (string_of_bool (cert_check m c))) [Strict;Isolated]").unwrap();
    }
    drop(file);
    run(
        dir,
        "ocamlc",
        &["-o", "compare", "Check.mli", "Check.ml", "Run.ml"],
    );
    let output = run(dir, "./compare", &[]);
    let mut results = output.lines();
    for (i, (c, expected)) in vectors.iter().copied().enumerate() {
        for mode in [Strict, Isolated] {
            let actual = results.next().unwrap().parse::<bool>().unwrap();
            assert_eq!(actual, cert_check(mode, c), "{mode:?} case {i}: {c:?}");
            if let Some(expected) = expected {
                assert_eq!(actual, expected, "{mode:?} case {i}: {c:?}");
            }
            if let Some((name, expected_mode, _)) = exports.get(i)
                && mode == *expected_mode
            {
                assert!(actual, "extraction rejected {name}");
                println!("OCaml accepted {name} ({mode:?})");
            }
        }
    }
    assert_eq!(results.next(), None);
    println!(
        "Rust and Rocq extraction agree on {} decisions",
        2 * vectors.len()
    );
}
