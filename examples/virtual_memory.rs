//! Convert four supplied objects, then execute accesses on their current storage.
use anyhow::{Result, ensure};
use isla_lib::{
    bitvector::b129::B129,
    smt::{
        Config, Context, Model, ModelVal, SmtResult, Solver,
        smtlib::{Ty, bits64},
    },
    source_loc::SourceLoc,
};
use sailspan::virtual_memory::{
    Access, Binding, ByteMetadata, Cell, Check, Endian, Memory, ObjectId, ObjectKind, ObjectSpec,
    Site, Term,
};

fn access(object: ObjectId, offset: Term, bytes: u32, instruction: u64) -> Access {
    Access {
        site: Site {
            block: 0,
            instruction,
        },
        binding: Binding {
            object,
            address: offset.clone(),
            offset,
            when: Term::Bool(true),
        },
        guard: Term::Bool(true),
        bytes,
        endian: Endian::Little,
        checks: vec![Check::Live {
            fault: "invalid reference".into(),
        }],
    }
}

fn metadata(tag: u64) -> ByteMetadata {
    ByteMetadata {
        initialized: Term::Bool(true),
        tag: bits64(tag, 16),
    }
}

fn equal(left: Term, right: Term) -> Term {
    Term::Eq(Box::new(left), Box::new(right))
}

fn main() -> Result<()> {
    let context = Context::new(Config::new());
    let mut solver: Solver<B129> = Solver::new(&context);
    let loc = SourceLoc::unknown();
    let mut memory = Memory::new(16)?;
    let [stack, packet, ctx, entry] = [1, 2, 3, 4].map(ObjectId);
    let packet_base = 0x8100_u64;
    let ctx_cells = packet_base
        .to_le_bytes()
        .into_iter()
        .enumerate()
        .map(|(n, byte)| {
            (
                n as u64,
                Cell {
                    byte: bits64(u64::from(byte), 8),
                    metadata: metadata(packet.0),
                },
            )
        })
        .collect();
    let key = bits64(5, 8);
    for (id, kind, cells) in [
        (stack, ObjectKind::Stack, vec![]),
        (packet, ObjectKind::Packet, vec![]),
        (ctx, ObjectKind::Context, ctx_cells),
        (
            entry,
            ObjectKind::MapValue {
                map: 7,
                key: key.clone(),
            },
            vec![],
        ),
    ] {
        let image = Term::Var(solver.declare_const(memory.image_type(), loc));
        memory.create(
            &mut solver,
            ObjectSpec {
                id,
                kind,
                live: Term::Bool(true),
                image,
                cells,
            },
        )?;
    }

    let field = memory.load(&mut solver, access(ctx, bits64(0, 64), 8, 0))?;
    println!("ctx.data: {:?}", field.outcome.path);
    let mut at_packet = access(packet, bits64(0, 64), 1, 1);
    at_packet.binding = Binding {
        object: packet,
        address: field.value.clone(),
        offset: Term::Bvsub(Box::new(field.value), Box::new(bits64(packet_base, 64))),
        when: equal(field.metadata[0].tag.clone(), bits64(packet.0, 16)),
    };
    let mut at_entry = access(entry, bits64(0, 64), 1, 2);
    at_entry.binding = memory.bind_map_value(at_entry.binding, 7, key)?;
    let at_stack = access(stack, bits64(0, 64), 1, 3);
    let next_byte = access(packet, bits64(1, 64), 1, 4);
    for (target, byte) in [
        (at_packet.clone(), 6),
        (at_entry.clone(), 22),
        (at_stack.clone(), 11),
        (next_byte, 2),
    ] {
        let write = memory.store(
            &mut solver,
            target,
            bits64(byte, 8),
            &[metadata(0)],
            Term::Bool(true),
        )?;
        println!(
            "store {byte} to {:?}: {:?}, commit {:?}",
            write.outcome.access.binding.object, write.outcome.path, write.committed
        );
    }

    let index = Term::Var(solver.declare_const(Ty::BitVec(64), loc));
    let offsets = [0, 1].map(|i| equal(index.clone(), bits64(i, 64)));
    solver.assert(Term::Or(
        Box::new(offsets[0].clone()),
        Box::new(offsets[1].clone()),
    ));
    let mut symbolic_access = access(packet, index, 1, 5);
    let changed = memory.store(
        &mut solver,
        symbolic_access.clone(),
        bits64(9, 8),
        &[metadata(0)],
        Term::Bool(true),
    )?;
    println!("store 9 at packet[i]: {:?}", changed.outcome.path);

    // The next block consumes that state, including the symbolic store.
    let mut first_byte = access(packet, bits64(0, 64), 1, 0);
    first_byte.site.block = 1;
    symbolic_access.site.block = 1;
    let first = memory.load(&mut solver, first_byte.clone())?;
    memory.store(
        &mut solver,
        first_byte,
        bits64(7, 8),
        &[metadata(0)],
        Term::Bool(true),
    )?;
    let indexed = memory.load(&mut solver, symbolic_access)?;
    let stack = memory.load(&mut solver, at_stack)?;
    let entry = memory.load(&mut solver, at_entry)?;
    for (i, condition) in offsets.into_iter().enumerate() {
        ensure!(
            solver.check_sat_with(&condition, loc) == SmtResult::Sat,
            "infeasible example input"
        );
        let mut model = Model::new(&solver);
        for (label, load) in [
            ("stack[0]", &stack),
            ("map[5][0]", &entry),
            ("packet[0] after packet[i]=9", &first),
            ("packet[i] after packet[0]=7", &indexed),
        ] {
            let ModelVal::Exp(Term::Bits64(value)) = model
                .get_exp(&load.value)
                .map_err(|err| anyhow::anyhow!("{err}"))?
            else {
                anyhow::bail!("missing model value for {label}")
            };
            println!("i={i}, {label} = {value}");
        }
    }
    Ok(())
}
