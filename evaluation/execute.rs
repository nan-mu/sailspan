use anyhow::{Context, Result, bail, ensure};
use crossbeam::queue::SegQueue;
use isla_lib::{
    bitvector::{BV, b129::B129},
    config::ISAConfig,
    executor::{self, LocalFrame, TaskState},
    init::initialize_architecture,
    ir::{AssertionMode, BitsSegment, IRTypeInfo, Symtab, Val},
    ir_lexer::new_ir_lexer,
    ir_parser::IrParser,
    memory::Memory,
    primop_util::replace_mixed_bits,
    simplify::{EventTree, WriteOpts, write_event_tree},
    smt::{self, Event, Solver, Sym, smtlib::Ty},
    source_loc::SourceLoc,
    zencode,
};
use sailspan::{PreparedInstruction, PreparedNode, Relocation, invalidate_output};
use std::{fs, io::Write, path::Path, sync::Arc};

mod memory;

fn main() -> Result<()> {
    let args = std::env::args_os().skip(1).collect::<Vec<_>>();
    let [input, ir, config, output, options @ ..] = args.as_slice() else {
        bail!(
            "usage: node-execute <prepared-node> <Sail-ir> <ISA-config> <output-itl> [--encoded]"
        );
    };
    let mut encoded = false;
    let mut timeout = 20;
    for option in options {
        match option.to_str().context("option must be UTF-8")? {
            "--encoded" => encoded = true,
            option if option.starts_with("--timeout=") => timeout = option[10..].parse()?,
            option => bail!("unknown option {option}"),
        }
    }
    let (input, ir, config, output) = (
        Path::new(input),
        Path::new(ir),
        Path::new(config),
        Path::new(output),
    );
    invalidate_output(output, &[input, ir, config])?;
    let prepared: PreparedNode =
        serde_json::from_slice(&fs::read(input)?).context("decode prepared Node")?;
    prepared.validate()?;
    let trace = execute(
        &prepared,
        &fs::read_to_string(ir)?,
        &fs::read_to_string(config)?,
        encoded,
        timeout,
    )?;
    let parent = output
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent)?;
    let mut file = tempfile::NamedTempFile::new_in(parent)?;
    file.write_all(&trace)?;
    file.persist(output).context("publish Node ITL")?;
    Ok(())
}

fn execute(
    prepared: &PreparedNode,
    source: &str,
    config: &str,
    encoded: bool,
    timeout: u64,
) -> Result<Vec<u8>> {
    let mut symbols = Symtab::new();
    let mut architecture = IrParser::new()
        .parse(&mut symbols, new_ir_lexer(source))
        .map_err(|error| anyhow::anyhow!("parse Sail IR: {error}"))?;
    let input_byte = symbols.intern("zsailspan_input_byte");
    let types = IRTypeInfo::new(&architecture);
    let config =
        ISAConfig::<B129>::parse(config, None, &symbols, &types).map_err(anyhow::Error::msg)?;
    let mut arch = initialize_architecture(
        &mut architecture,
        symbols,
        types,
        &config,
        AssertionMode::Pessimistic,
        false,
    );
    let shared = &arch.shared_state;
    let configured_register = |name: &str| {
        shared
            .symtab
            .get(&zencode::encode(name))
            .and_then(|id| arch.regs.get_last_if_initialized(id))
    };
    let Some(Val::Enum(endian)) = configured_register("host_endian") else {
        bail!("ISA config must select a host endianness");
    };
    let endian_name = shared
        .type_info
        .enums
        .get(&endian.enum_id.to_name())
        .and_then(|members| members.get(endian.member))
        .map(|name| shared.symtab.to_str(*name));
    ensure!(
        endian_name == Some("zHostLittleEndian"),
        "prepared little-endian Node requires HostLittleEndian"
    );
    for name in ["__monomorphize_reads", "__monomorphize_writes"] {
        ensure!(
            matches!(configured_register(name), Some(Val::Bool(false))),
            "ISA config must set {name} to false"
        );
    }
    let node_function = shared
        .symtab
        .get(&zencode::encode("sailspan_node"))
        .context("missing Sail Node entry")?;
    let (args, ret_ty, code) = shared
        .functions
        .get(&node_function)
        .context("missing Sail Node body")?;
    let outcome = shared
        .symtab
        .get(&zencode::encode("sailspan_outcome"))
        .context("missing Sail outcome register")?;

    let mut segments = Vec::new();
    let solver_context = smt::Context::new(smt::Config::new());
    let mut solver = Solver::new(&solver_context);
    let registers = (0..11)
        .map(|i| (format!("r{i}"), 64))
        .chain([("PC".into(), 128)]);
    for (name, width) in registers {
        let id = shared
            .symtab
            .get(&zencode::encode(&name))
            .with_context(|| format!("missing Sail register {name}"))?;
        ensure!(
            arch.regs.contains_key(id),
            "missing initial register binding {name}"
        );
        let symbol = solver.declare_const(Ty::BitVec(width), SourceLoc::unknown());
        arch.regs.assign(id, Val::Symbolic(symbol), shared);
    }
    let mut sorted_registers: Vec<_> = arch.regs.iter().collect();
    sorted_registers.sort_by_key(|(id, _)| *id);
    for (id, register) in sorted_registers {
        if let Some(value) = register.read_last_if_initialized() {
            solver.add_event(Event::AssumeReg(*id, vec![], value.clone()));
        }
    }

    let words = prepared
        .instructions
        .iter()
        .map(|instruction| instruction_value(instruction, &mut solver, &mut segments, encoded))
        .collect::<Result<Vec<_>>>()?;
    let arguments = [Val::I128(words.len().try_into()?), Val::Vector(words)];
    let checkpoint = smt::checkpoint(&mut solver);
    let state = TaskState::new().with_zero_announce_exit(false);
    let mut memory = Memory::new();
    memory.set_client_info(Box::new(memory::SequentialMemory::new(input_byte)));
    let task = LocalFrame::new(node_function, args, ret_ty, Some(&arguments), code)
        .add_lets(&arch.lets)
        .add_regs(&arch.regs)
        .set_memory(memory)
        .task_with_checkpoint(0, &state, checkpoint);
    let queue = Arc::new(SegQueue::new());
    executor::start_multi(
        1,
        Some(timeout),
        vec![task],
        shared,
        queue.clone(),
        &executor::trace_value_collector,
    );
    let mut tree: Option<EventTree<B129>> = None;
    let mut retired = false;
    while let Some(path) = queue.pop() {
        let (_, value, path) = path.map_err(|error| anyhow::anyhow!("{error}"))?;
        ensure!(matches!(value, Val::Unit), "unexpected Sail Node result");
        let forward: Vec<_> = path.into_iter().rev().collect();
        let last_outcome = forward
            .iter()
            .rev()
            .find_map(|event| match event {
                Event::WriteReg(name, _, value) if *name == outcome => Some(value),
                _ => None,
            })
            .context("missing Node path outcome")?;
        if let Val::Ctor(tag, _) = last_outcome {
            retired |= zencode::decode(shared.symtab.to_str(*tag)) == "Retire_Success";
        }
        if let Some(tree) = &mut tree {
            tree.add_events(&forward);
        } else {
            tree = Some(EventTree::from_events(&forward));
        }
    }
    ensure!(retired, "Node has no completed path");
    let mut tree = tree.context("Isla emitted no event tree")?;
    tree.sort();
    let mut output = Vec::new();
    if !segments.is_empty() {
        writeln!(output, "(segments")?;
        for (label, symbol) in segments {
            writeln!(output, "  (|{label}| 32 v{symbol})")?;
        }
        writeln!(output, ")")?;
    }
    write_event_tree(&mut output, &tree, shared, &WriteOpts::default());
    writeln!(output)?;
    Ok(output)
}

fn instruction_value(
    instruction: &PreparedInstruction,
    solver: &mut Solver<B129>,
    segments: &mut Vec<(String, Sym)>,
    encoded: bool,
) -> Result<Val<B129>> {
    let raw = &instruction.bytes;
    let mut unresolved = false;
    for relocation in &instruction.relocations {
        match relocation {
            Relocation::Core { .. } => (),
            Relocation::Elf {
                elf_type: 1,
                symbol: Some(_),
                ..
            } if raw.len() == 16 && !unresolved => unresolved = true,
            _ => bail!(
                "unsupported relocation at Instruction ID {}",
                instruction.id
            ),
        }
    }
    let mut bytes = [0; 16];
    bytes[..raw.len()].copy_from_slice(raw);
    let word = u128::from_le_bytes(bytes);
    if !unresolved || encoded {
        return Ok(Val::Bits(
            B129::from_str(&format!("0x{word:032x}")).context("encode instruction bits")?,
        ));
    }
    let mut part = |half: &str| {
        let symbol = solver.declare_const(Ty::BitVec(32), SourceLoc::unknown());
        segments.push((format!("i{}_reloc_{half}", instruction.id), symbol));
        BitsSegment::Symbolic(symbol)
    };
    let effective = Val::MixedBits(vec![
        part("hi"),
        BitsSegment::Concrete(B129::new(((word >> 64) as u64) & 0xffff_ffff, 32)),
        part("lo"),
        BitsSegment::Concrete(B129::new(word as u64 & 0xffff_ffff, 32)),
    ]);
    // Express the effective encoding as a single ITL symbol. Isla's
    // mixed-bit diagnostic notation is not in isla-lang's value grammar.
    replace_mixed_bits(effective, solver, SourceLoc::unknown()).map_err(anyhow::Error::msg)
}
