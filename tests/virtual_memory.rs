use isla_lib::{
    bitvector::b129::B129,
    smt::{Config, Context, SmtResult, Solver, smtlib::bits64},
    source_loc::SourceLoc,
};
use sailspan::virtual_memory::{
    Access, Binding, ByteMetadata, Cell, Check, Endian, Memory, ObjectId, ObjectKind, ObjectSpec,
    Path, Site, Term,
};

fn bv(value: u64, bits: u32) -> Term {
    bits64(value, bits)
}

fn yes() -> Term {
    Term::Bool(true)
}

fn metadata(initialized: bool, tag: u64) -> ByteMetadata {
    ByteMetadata {
        initialized: Term::Bool(initialized),
        tag: bv(tag, 16),
    }
}

fn access(id: ObjectId, offset: Term, bytes: u32, instruction: u64) -> Access {
    Access {
        site: Site {
            block: 0,
            instruction,
        },
        binding: Binding {
            object: id,
            address: offset.clone(),
            offset,
            when: yes(),
        },
        guard: yes(),
        bytes,
        endian: Endian::Little,
        checks: vec![],
    }
}

fn object(memory: &mut Memory, solver: &mut Solver<B129>, id: ObjectId, kind: ObjectKind) {
    initialized_object(memory, solver, id, kind, vec![]);
}

fn equal(solver: &mut Solver<B129>, actual: Term, expected: Term) {
    assert_eq!(solver.check_sat(SourceLoc::unknown()), SmtResult::Sat);
    assert_eq!(
        solver.check_sat_with(
            &Term::Neq(Box::new(actual), Box::new(expected)),
            SourceLoc::unknown()
        ),
        SmtResult::Unsat
    );
}

#[test]
fn overlapping_accesses_share_bytes_and_metadata() {
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let mut memory = Memory::new(16).unwrap();
    let packet = ObjectId(1);
    object(&mut memory, &mut solver, packet, ObjectKind::Packet);

    // The architectural operation supplies metadata for each written byte.
    let tags = vec![metadata(true, 5); 4];
    let wide = memory
        .store(
            &mut solver,
            access(packet, bv(0, 64), 4, 0),
            bv(0x11223344, 64),
            &tags,
            yes(),
        )
        .unwrap();
    let narrow = memory
        .store(
            &mut solver,
            access(packet, bv(1, 64), 1, 1),
            bv(0xffaa, 16),
            &[metadata(true, 9)],
            yes(),
        )
        .unwrap();
    // A wider byte and narrower tag can have the right packed width but
    // would corrupt the boundary between the value and initialization bit.
    let invalid = ObjectId(3);
    let image = Term::Var(solver.declare_const(memory.image_type(), SourceLoc::unknown()));
    let malformed = Cell {
        byte: bv(1, 9),
        metadata: ByteMetadata {
            initialized: yes(),
            tag: bv(0, 15),
        },
    };
    assert!(
        memory
            .create(
                &mut solver,
                ObjectSpec {
                    id: invalid,
                    kind: ObjectKind::Packet,
                    live: yes(),
                    image,
                    cells: vec![(0, malformed)],
                }
            )
            .is_err()
    );
    assert!(memory.kind(invalid).is_none());
    let wrong_tag = ByteMetadata {
        initialized: yes(),
        tag: bv(0, 15),
    };
    assert!(
        memory
            .store(
                &mut solver,
                access(packet, bv(0, 64), 2, 1),
                bv(0, 16),
                &[metadata(true, 0), wrong_tag],
                yes(),
            )
            .is_err()
    );

    let read = memory
        .load(&mut solver, access(packet, bv(0, 64), 4, 2))
        .unwrap();
    equal(&mut solver, read.value, bv(0x1122aa44, 32));
    for (offset, byte) in [0x44, 0xaa, 0x22, 0x11].into_iter().enumerate() {
        let read = memory
            .load(&mut solver, access(packet, bv(offset as u64, 64), 1, 3))
            .unwrap();
        equal(&mut solver, read.value, bv(byte, 8));
        let tag = if offset == 1 { 9 } else { 5 };
        equal(&mut solver, read.metadata[0].tag.clone(), bv(tag, 16));
    }
    let (Path::Registers(wide), Path::Registers(narrow), Path::Registers(read)) =
        (wide.outcome.path, narrow.outcome.path, read.outcome.path)
    else {
        panic!("fixed accesses must use virtual registers")
    };
    assert_eq!(read, [wide[0], narrow[0], wide[2], wide[3]]);

    let stack = ObjectId(2);
    initialized_object(
        &mut memory,
        &mut solver,
        stack,
        ObjectKind::Stack,
        vec![
            (0, cell(0x12, true, 0)),
            (1, cell(0x34, true, 0)),
            (2, cell(0x56, false, 0)),
            (3, cell(0x78, false, 0)),
        ],
    );
    let mut initialized = access(stack, bv(0, 64), 2, 4);
    initialized.endian = Endian::Big;
    initialized.checks.push(Check::Initialized {
        fault: "uninitialized".into(),
    });
    let low = memory.load(&mut solver, initialized.clone()).unwrap();
    equal(&mut solver, low.outcome.success, yes());
    equal(&mut solver, low.value, bv(0x1234, 16));
    initialized.bytes = 4;
    let wide = memory.load(&mut solver, initialized.clone()).unwrap();
    equal(&mut solver, wide.outcome.success, Term::Bool(false));
    assert_eq!(wide.outcome.faults[0].label, "uninitialized");
    equal(&mut solver, wide.outcome.faults[0].when.clone(), yes());

    let offset = Term::Var(
        solver.declare_const(isla_lib::smt::smtlib::Ty::BitVec(64), SourceLoc::unknown()),
    );
    let low_offset = eq(offset.clone(), bv(0, 64));
    let high_offset = eq(offset.clone(), bv(2, 64));
    initialized.bytes = 2;
    initialized.guard = Term::Or(Box::new(low_offset.clone()), Box::new(high_offset.clone()));
    initialized.binding.offset = offset;
    let symbolic = memory.load(&mut solver, initialized).unwrap();
    // Initialization in the current image fixes the successful read's offset.
    is_register_read(&symbolic);
    equal(&mut solver, symbolic.outcome.success, low_offset);
    equal(
        &mut solver,
        symbolic.outcome.faults[0].when.clone(),
        high_offset,
    );
}

fn eq(a: Term, b: Term) -> Term {
    Term::Eq(Box::new(a), Box::new(b))
}

fn ite(when: Term, yes: Term, no: Term) -> Term {
    Term::Ite(Box::new(when), Box::new(yes), Box::new(no))
}

fn write(
    memory: &mut Memory,
    solver: &mut Solver<B129>,
    access: Access,
    value: u64,
) -> sailspan::virtual_memory::Store {
    memory
        .store(solver, access, bv(value, 8), &[metadata(true, 0)], yes())
        .unwrap()
}

#[test]
fn fixed_and_symbolic_accesses_continue_from_one_current_image() {
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let mut memory = Memory::new(16).unwrap();
    let packet = ObjectId(1);
    let image = initialized_object(&mut memory, &mut solver, packet, ObjectKind::Packet, vec![]);

    let i = Term::Var(
        solver.declare_const(isla_lib::smt::smtlib::Ty::BitVec(64), SourceLoc::unknown()),
    );
    let i0 = eq(i.clone(), bv(0, 64));
    let i1 = eq(i.clone(), bv(1, 64));
    solver.assert(Term::Or(Box::new(i0.clone()), Box::new(i1.clone())));
    let first_input = memory
        .load(&mut solver, access(packet, bv(5, 64), 1, 0))
        .unwrap();
    // Keep the exact caller-supplied byte, including its nonzero possibilities.
    let input_cell = Term::Select(Box::new(image), Box::new(bv(5, 64)));
    let input_byte = Term::Extract(7, 0, Box::new(input_cell));
    equal(&mut solver, first_input.value.clone(), input_byte.clone());
    assert_eq!(
        solver.check_sat_with(
            &eq(first_input.value.clone(), bv(0xc7, 8)),
            SourceLoc::unknown()
        ),
        SmtResult::Sat
    );
    let same_input = memory
        .load(&mut solver, access(packet, bv(5, 64), 1, 0))
        .unwrap();
    equal(&mut solver, first_input.value.clone(), same_input.value);

    write(&mut memory, &mut solver, access(packet, bv(0, 64), 1, 1), 1);
    write(&mut memory, &mut solver, access(packet, bv(1, 64), 1, 2), 2);
    let symbolic = write(&mut memory, &mut solver, access(packet, i.clone(), 1, 3), 9);
    assert!(matches!(symbolic.outcome.path, Path::Symbolic { .. }));

    // A different block consumes the previous block's converted state.
    let mut after = access(packet, bv(0, 64), 1, 0);
    after.site.block = 1;
    let read = memory.load(&mut solver, after.clone()).unwrap();
    equal(&mut solver, read.value, ite(i0.clone(), bv(9, 8), bv(1, 8)));
    assert!(matches!(read.outcome.path, Path::Registers(_)));

    write(&mut memory, &mut solver, after.clone(), 7);
    after.binding.offset = i.clone();
    let read = memory.load(&mut solver, after.clone()).unwrap();
    equal(&mut solver, read.value, ite(i0.clone(), bv(7, 8), bv(9, 8)));
    assert!(matches!(read.outcome.path, Path::Symbolic { .. }));

    // Local uniqueness comes from the commit condition, and cannot leak out.
    let conditional = memory
        .store(
            &mut solver,
            after.clone(),
            bv(8, 8),
            &[metadata(true, 0)],
            i0.clone(),
        )
        .unwrap();
    let Path::Registers(registers) = conditional.outcome.path else {
        panic!("commit condition fixes the location");
    };
    assert_eq!(registers[0].offset, 0);
    let read = memory.load(&mut solver, after).unwrap();
    equal(&mut solver, read.value, ite(i0, bv(8, 8), bv(9, 8)));
    assert_eq!(
        solver.check_sat_with(&i1, SourceLoc::unknown()),
        SmtResult::Sat
    );

    let still_original = memory
        .load(&mut solver, access(packet, bv(5, 64), 1, 0))
        .unwrap();
    equal(&mut solver, still_original.value, input_byte);
}

fn cell(byte: u64, initialized: bool, tag: u64) -> Cell {
    Cell {
        byte: bv(byte, 8),
        metadata: metadata(initialized, tag),
    }
}

fn initialized_object(
    memory: &mut Memory,
    solver: &mut Solver<B129>,
    id: ObjectId,
    kind: ObjectKind,
    cells: Vec<(u64, Cell)>,
) -> Term {
    let image = Term::Var(solver.declare_const(memory.image_type(), SourceLoc::unknown()));
    memory
        .create(
            solver,
            ObjectSpec {
                id,
                kind,
                live: yes(),
                image: image.clone(),
                cells,
            },
        )
        .unwrap();
    image
}

fn is_register_read(load: &sailspan::virtual_memory::Load) {
    assert!(matches!(load.outcome.path, Path::Registers(_)));
}

#[test]
fn references_alias_by_object_instance_and_captured_key() {
    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let mut memory = Memory::new(16).unwrap();
    let (stack, other_stack, packet, ctx, entry) = (
        ObjectId(1),
        ObjectId(2),
        ObjectId(3),
        ObjectId(4),
        ObjectId(5),
    );
    object(&mut memory, &mut solver, stack, ObjectKind::Stack);
    object(&mut memory, &mut solver, other_stack, ObjectKind::Stack);
    object(&mut memory, &mut solver, packet, ObjectKind::Packet);
    let packet_address = 0x8120_u64;
    let pointer_cells = packet_address
        .to_le_bytes()
        .into_iter()
        .enumerate()
        .map(|(offset, byte)| (offset as u64, cell(byte.into(), true, packet.0)))
        .collect();
    initialized_object(
        &mut memory,
        &mut solver,
        ctx,
        ObjectKind::Context,
        pointer_cells,
    );

    let key =
        Term::Var(solver.declare_const(isla_lib::smt::smtlib::Ty::BitVec(8), SourceLoc::unknown()));
    let same_key =
        Term::Var(solver.declare_const(isla_lib::smt::smtlib::Ty::BitVec(8), SourceLoc::unknown()));
    solver.assert_eq(key.clone(), same_key.clone());
    solver.assert_eq(key.clone(), bv(11, 8));
    object(
        &mut memory,
        &mut solver,
        entry,
        ObjectKind::MapValue {
            map: 3,
            key: key.clone(),
        },
    );

    write(&mut memory, &mut solver, access(stack, bv(0, 64), 1, 0), 11);
    write(
        &mut memory,
        &mut solver,
        access(other_stack, bv(0, 64), 1, 1),
        44,
    );
    let key_from_stack = memory
        .load(&mut solver, access(stack, bv(0, 64), 1, 2))
        .unwrap();
    let mut first_lookup = access(entry, bv(0, 64), 1, 3);
    first_lookup.binding = memory
        .bind_map_value(first_lookup.binding, 3, key_from_stack.value)
        .unwrap();
    equal(&mut solver, first_lookup.binding.when.clone(), yes());
    let mut second_lookup = access(entry, bv(0, 64), 1, 4);
    second_lookup.binding = memory
        .bind_map_value(second_lookup.binding, 3, same_key)
        .unwrap();
    equal(&mut solver, second_lookup.binding.when.clone(), yes());
    let store = write(&mut memory, &mut solver, first_lookup.clone(), 22);
    assert!(matches!(store.outcome.path, Path::Registers(_)));
    let alias = memory.load(&mut solver, second_lookup).unwrap();
    equal(&mut solver, alias.value, bv(22, 8));
    is_register_read(&memory.load(&mut solver, first_lookup.clone()).unwrap());

    let ctx_access = access(ctx, bv(0, 64), 8, 5);
    let field = memory.load(&mut solver, ctx_access.clone()).unwrap();
    is_register_read(&field);
    equal(&mut solver, field.value.clone(), bv(packet_address, 64));
    let mut through_ctx = access(packet, bv(0, 64), 1, 6);
    through_ctx.binding = Binding {
        object: packet,
        address: field.value.clone(),
        offset: Term::Bvsub(Box::new(field.value), Box::new(bv(packet_address, 64))),
        when: eq(field.metadata[0].tag.clone(), bv(packet.0, 16)),
    };
    let packet_store = write(&mut memory, &mut solver, through_ctx, 33);
    assert!(matches!(packet_store.outcome.path, Path::Registers(_)));

    for (id, expected) in [(stack, 11), (other_stack, 44), (entry, 22), (packet, 33)] {
        let load = memory
            .load(&mut solver, access(id, bv(0, 64), 1, 7))
            .unwrap();
        is_register_read(&load);
        equal(&mut solver, load.value, bv(expected, 8));
    }
    // Replacing the key buffer contents cannot change a previously captured binding.
    write(&mut memory, &mut solver, access(stack, bv(0, 64), 1, 8), 99);
    let changed_key = memory
        .load(&mut solver, access(stack, bv(0, 64), 1, 9))
        .unwrap();
    let new_lookup = memory
        .bind_map_value(first_lookup.binding.clone(), 3, changed_key.value)
        .unwrap();
    equal(&mut solver, new_lookup.when, Term::Bool(false));
    let old_entry = memory.load(&mut solver, first_lookup).unwrap();
    equal(&mut solver, old_entry.outcome.success, yes());
    equal(&mut solver, old_entry.value, bv(22, 8));
    let read_ctx_again = memory.load(&mut solver, ctx_access).unwrap();
    equal(&mut solver, read_ctx_again.value, bv(packet_address, 64));
    equal(
        &mut solver,
        read_ctx_again.metadata[0].tag.clone(),
        bv(packet.0, 16),
    );
}

fn not(term: Term) -> Term {
    Term::Not(Box::new(term))
}

fn and(a: Term, b: Term) -> Term {
    Term::And(Box::new(a), Box::new(b))
}

#[test]
fn bounds_permissions_and_object_lifetimes_survive_conversion() {
    use isla_lib::smt::smtlib::Ty;

    let context = Context::new(Config::new());
    let mut solver = Solver::new(&context);
    let mut memory = Memory::new(16).unwrap();
    let (old, fresh, scratch) = (ObjectId(1), ObjectId(2), ObjectId(3));
    initialized_object(
        &mut memory,
        &mut solver,
        old,
        ObjectKind::Packet,
        vec![(0, cell(31, true, 0))],
    );
    initialized_object(
        &mut memory,
        &mut solver,
        scratch,
        ObjectKind::Stack,
        vec![(0, cell(0, true, 0))],
    );
    let length = Term::Var(solver.declare_const(Ty::BitVec(1), SourceLoc::unknown()));
    let in_bounds = eq(length, bv(1, 1));
    let permitted = Term::Var(solver.declare_const(Ty::Bool, SourceLoc::unknown()));
    let recycled = Term::Var(solver.declare_const(Ty::Bool, SourceLoc::unknown()));
    let address = bv(0x1000, 64);
    let mut read_old = access(old, bv(0, 64), 1, 0);
    read_old.binding.address = address.clone();
    read_old.checks.push(Check::Live {
        fault: "old reference".into(),
    });
    read_old.checks.push(Check::Condition {
        passes: in_bounds.clone(),
        fault: "bounds".into(),
    });
    let first = memory.load(&mut solver, read_old.clone()).unwrap();
    is_register_read(&first);
    equal(&mut solver, first.outcome.success, in_bounds.clone());
    equal(
        &mut solver,
        first.outcome.faults[1].when.clone(),
        not(in_bounds.clone()),
    );
    assert_eq!(first.outcome.faults[1].label, "bounds");

    let mut checked_write = read_old.clone();
    checked_write.checks.push(Check::Condition {
        passes: permitted.clone(),
        fault: "readonly".into(),
    });
    let updated = write(&mut memory, &mut solver, checked_write, 42);
    let commit = and(in_bounds.clone(), permitted.clone());
    let failed = and(in_bounds.clone(), not(permitted));
    equal(&mut solver, updated.committed, commit.clone());
    equal(
        &mut solver,
        updated.outcome.faults[2].when.clone(),
        failed.clone(),
    );
    assert_eq!(updated.outcome.faults[2].label, "readonly");

    // The supplied failure relation records an error byte in another object.
    let mut report_failure = access(scratch, bv(0, 64), 1, 1);
    report_failure.guard = updated.outcome.faults[2].when.clone();
    write(&mut memory, &mut solver, report_failure, 1);
    let scratch_read = memory
        .load(&mut solver, access(scratch, bv(0, 64), 1, 2))
        .unwrap();
    equal(
        &mut solver,
        scratch_read.value,
        ite(failed, bv(1, 8), bv(0, 8)),
    );

    let after = memory.load(&mut solver, read_old.clone()).unwrap();
    assert_eq!(after.outcome.access.binding.object, old);
    equal(
        &mut solver,
        after.value,
        ite(commit.clone(), bv(42, 8), bv(31, 8)),
    );

    memory.retire(old, recycled.clone()).unwrap();
    let image = Term::Var(solver.declare_const(memory.image_type(), SourceLoc::unknown()));
    memory
        .create(
            &mut solver,
            ObjectSpec {
                id: fresh,
                kind: ObjectKind::Packet,
                live: recycled.clone(),
                image,
                cells: vec![(0, cell(61, true, 0))],
            },
        )
        .unwrap();
    let mut read_new = access(fresh, bv(0, 64), 1, 3);
    read_new.binding.address = address;
    read_new.checks.push(Check::Live {
        fault: "not created".into(),
    });
    let new = memory.load(&mut solver, read_new).unwrap();
    equal(&mut solver, new.outcome.success, recycled.clone());
    equal(&mut solver, new.value, bv(61, 8));

    let old = memory.load(&mut solver, read_old).unwrap();
    assert_eq!(
        old.outcome.access.binding.address,
        new.outcome.access.binding.address
    );
    equal(
        &mut solver,
        old.outcome.success,
        and(not(recycled.clone()), in_bounds),
    );
    assert_eq!(old.outcome.faults[0].label, "old reference");
    equal(&mut solver, old.outcome.faults[0].when.clone(), recycled);
    equal(&mut solver, old.value, ite(commit, bv(42, 8), bv(31, 8)));
}
