//! Optional source-to-forest check. No compiled fixtures are needed or saved.
use std::{collections::BTreeMap, env, fs, process::Command};

use sailspan::whole_model::{
    Limits,
    inference::{
        Forest, analyze_xdp,
        finite::{Contract, Event, Evidence, Input, Observed, Projection, Verdict, verify},
    },
};

fn compile(test: u8, reverse: bool) -> Vec<u8> {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("read.c"),
        r#"
struct ctx { unsigned data, end; };
__attribute__((section("xdp")))
int entry(struct ctx *c) {
    unsigned char *p = (void *)(unsigned long)c->data;
    unsigned char *end = (void *)(unsigned long)c->end;
    if (p + 1 > end) return 2;
    unsigned x = *p;
#if REVERSE
    if (x != TEST) return 2;
    int result = 1;
    // Keep the branch through optimization without emitting instructions.
    __asm__ volatile("" : "+r"(result));
    return result;
#else
    return x == TEST ? 1 : 2;
#endif
}
"#,
    )
    .unwrap();
    let clang = env::var_os("CLANG").unwrap_or_else(|| "clang".into());
    let prevail = env::var_os("PREVAIL").unwrap_or_else(|| "prevail".into());
    assert!(
        Command::new(clang)
            .current_dir(dir)
            .args(["-target", "bpfel", "-mcpu=v3", "-O2", "-c", "read.c"])
            .arg(format!("-DTEST={test}"))
            .arg(format!("-DREVERSE={}", u8::from(reverse)))
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new(prevail)
            .current_dir(dir)
            .args(["read.o", "xdp", "entry"])
            .status()
            .unwrap()
            .success()
    );
    fs::read(dir.join("read.o")).unwrap()
}

fn infer(bytes: &[u8], max_steps: usize) -> Forest {
    let limits = Limits {
        packet_capacity: 1,
        max_steps,
        ..Limits::default()
    };
    let mut forest = analyze_xdp(
        bytes,
        &limits,
        Some(&BTreeMap::from([("packet_length".into(), 1)])),
    )
    .unwrap()
    .forest;
    // No executable local relations are needed to query these histories.
    forest.program = Default::default();
    forest
}

#[test]
#[ignore = "requires Clang with BPF support and PREVAIL"]
fn compare_existing_exit_trees() {
    let bytes = compile(0, false);
    let mut a = infer(&bytes, 64);
    let b = infer(&compile(1, false), 64);
    let reversed = infer(&compile(0, true), 64);
    let short = infer(&bytes, 2);
    assert!(!short.pending.is_empty());
    let exit_pcs = |f: &Forest| {
        f.query("finish")
            .leaves
            .into_iter()
            .map(|at| f.occurrence(at).unwrap().pc)
            .collect::<Vec<_>>()
    };
    assert_ne!(exit_pcs(&a), exit_pcs(&reversed));

    for projection in [Projection::Exit, Projection::Ordered] {
        let contract = Contract::one_byte([0; 8], projection);
        let project = |forest| Evidence::from_forest(forest, &contract).unwrap();
        let left = project(&a);
        let right = project(&b);
        assert_eq!(left.histories().len(), 256);
        for (input, row) in left.histories() {
            let x = input.packet[0];
            let action = |test| Event::Exit(if x == test { 1 } else { 2 });
            assert_eq!(row.last().unwrap().event, action(0));
            assert_eq!(right.histories()[input].last().unwrap().event, action(1));
            if projection == Projection::Ordered {
                assert_eq!(row.len(), 4);
                assert!(matches!(row[2].event, Event::Access {value, ..} if value == u64::from(x)));
            }
        }
        let Verdict::Different {
            input,
            left: l,
            right: r,
        } = left.compare(&right)
        else {
            panic!("same output range but different functions");
        };
        assert_eq!(input.packet, [0]);
        assert_eq!(l.last().unwrap().event, Event::Exit(1));
        assert_eq!(r.last().unwrap().event, Event::Exit(2));
        assert!(matches!(left.compare(&left), Verdict::Equivalent { .. }));
        let alternate = project(&reversed);
        let Verdict::Equivalent { pairs } = left.compare(&alternate) else {
            panic!("changing the branch layout changed the verdict");
        };
        for (source, target) in pairs {
            let observed = |(input, o): (&Input, &Observed)| (input.clone(), o.event);
            assert!(
                left.observations(source)
                    .map(observed)
                    .eq(alternate.observations(target).map(observed))
            );
        }
        assert!(matches!(
            verify(&short, &a, &contract),
            Verdict::Unknown { .. }
        ));
    }

    let contract = Contract::one_byte([0; 8], Projection::Ordered);
    let exit = a.query("finish").leaves[0].instance;
    let migration = a.instances[exit].migrations.take().unwrap();
    assert!(matches!(verify(&a, &a, &contract), Verdict::Unknown { .. }));
    a.instances[exit].migrations = Some(migration);
    let load = a.query("packet_read").leaves[0].instance;
    a.instances[load].observations.clear();
    assert!(matches!(verify(&a, &a, &contract), Verdict::Unknown { .. }));
}
