//! Sequential memory for the native eBPF read_mem and write_mem primops.
//! Follows isla-testgen's private SeqMemory (ee2d7ef, src/execution.rs).
//! The frame owns the current array symbol. Isla clones it on forks and
//! new calls, and the matching checkpoint carries its definition.
use isla_lib::{
    bitvector::{BV, b129::B129},
    ir::{Name, Val},
    memory::{MemoryCallbacks, Region},
    smt::{
        Event, ReadOpts, Solver, Sym, WriteOpts,
        smtlib::{Exp, bits64},
    },
    source_loc::SourceLoc,
};

use super::{Frame, Value};
use crate::relation::value_smt;

type Array = (&'static str, u32);

pub(crate) fn xdp_storage(tag: u64) -> Result<Option<(Array, &'static str)>, String> {
    Ok(match tag {
        0 => None,
        1 => Some((("xdp_packet", 8), "xdp_packet_base")),
        2 => Some((("xdp_ctx_extra", 8), "xdp_ctx_base")),
        3 => Some((("xdp_stack", 8), "xdp_stack_top")),
        4 => Some((("xdp_rodata", 8), "xdp_rodata_base")),
        5 => Some((("xdp_map_values", 64), "xdp_map_values_base")),
        _ => return Err(format!("unknown XDP memory object {tag}")),
    })
}

/// Formal storage register and element width for the selected object.
pub(crate) fn xdp_array(tag: u64) -> Result<Option<Array>, String> {
    Ok(xdp_storage(tag)?.map(|(array, _)| array))
}

/// Each formal XDP case binds the operand's object before Sail computes
/// the address and checks the access. A fault before the primop has no effect.
pub(crate) fn install_version(
    frame: &mut Frame,
    tag: u64,
    register: Name,
    origin: Name,
    width: u32,
) -> Result<(), String> {
    let Some(&Val::Symbolic(version)) = frame.regs().get_last_if_initialized(register) else {
        return Err(format!("missing formal array {register:?}"));
    };
    let Some(Val::Bits(base)) = frame.regs().get_last_if_initialized(origin) else {
        return Err(format!("missing concrete XDP binding {origin:?}"));
    };
    let base = base.lower_u64();
    let layout = match (tag, width) {
        (3, _) => Layout::Bytes(
            base.checked_sub(crate::whole_model::STACK_SIZE as u64)
                .ok_or("XDP stack base underflow")?,
        ),
        (_, 64) => Layout::MapValues(base),
        _ => Layout::Bytes(base),
    };
    frame.memory_mut().set_client_info(Box::new(Sequential {
        register,
        version,
        layout,
    }));
    Ok(())
}

#[derive(Debug, Clone, Copy)]
enum Layout {
    Bytes(u64),
    MapValues(u64),
}

#[derive(Debug, Clone)]
struct Sequential {
    register: Name,
    version: Sym,
    layout: Layout,
}

type Term = Exp<Sym>;

struct Element {
    index: Term,
    part: Part,
}

enum Part {
    Byte(u32),
    WholeSlot,
    PartialSlot { shift: Term, width: u32 },
}

impl Layout {
    fn elements(self, address: Term, bytes: u32) -> impl Iterator<Item = Element> {
        // xdp_check_request requires an aligned lookup result and the entire
        // interval to fit in its value (at most eight bytes). A map request
        // therefore touches just one slot, even with a symbolic address.
        let count = if matches!(self, Self::MapValues(_)) {
            1
        } else {
            bytes
        };
        (0..count).map(move |i| {
            let address = if i == 0 {
                address.clone()
            } else {
                Exp::Bvadd(Box::new(address.clone()), Box::new(bits64(i.into(), 64)))
            };
            let offset = |base| Exp::Bvsub(Box::new(address.clone()), Box::new(bits64(base, 64)));
            let index = |offset| Exp::ZeroExtend(64, Box::new(offset));
            match self {
                Self::Bytes(base) => Element {
                    index: index(offset(base)),
                    part: Part::Byte(i),
                },
                Self::MapValues(base) => {
                    let offset = offset(base);
                    let slot = Exp::Bvlshr(Box::new(offset.clone()), Box::new(bits64(3, 64)));
                    let part = if bytes == 8 {
                        // A full-width request starts at lane zero by the same guard.
                        Part::WholeSlot
                    } else {
                        let lane = Exp::Bvand(Box::new(offset), Box::new(bits64(7, 64)));
                        Part::PartialSlot {
                            shift: Exp::Bvshl(Box::new(lane), Box::new(bits64(3, 64))),
                            width: 8 * bytes,
                        }
                    };
                    Element {
                        index: index(slot),
                        part,
                    }
                }
            }
        })
    }
}

impl Element {
    // Keep Select and Store as named operations on named arrays so a formal
    // relation can bind each operation to the arrival's Sail vector.
    fn select(&self, solver: &mut Solver<B129>, version: Sym) -> Term {
        let select = Exp::Select(Box::new(Exp::Var(version)), Box::new(self.index.clone()));
        Exp::Var(solver.define_const(select, SourceLoc::unknown()))
    }

    fn read(self, solver: &mut Solver<B129>, version: Sym) -> Term {
        let value = self.select(solver, version);
        match self.part {
            Part::Byte(_) | Part::WholeSlot => value,
            Part::PartialSlot { shift, width } => {
                let shifted = Exp::Bvlshr(Box::new(value), Box::new(shift));
                Exp::Extract(width - 1, 0, Box::new(shifted))
            }
        }
    }

    fn store(self, solver: &mut Solver<B129>, version: Sym, data: &Term) -> Sym {
        let element = match &self.part {
            Part::Byte(i) => Exp::Extract(8 * i + 7, 8 * i, Box::new(data.clone())),
            Part::WholeSlot => data.clone(),
            Part::PartialSlot { shift, width } => {
                let align = |x| Exp::Bvshl(Box::new(x), Box::new(shift.clone()));
                let mask = (1u64 << width) - 1;
                let preserve = Exp::Bvnot(Box::new(align(bits64(mask, 64))));
                let old = self.select(solver, version);
                let retained = Exp::Bvand(Box::new(old), Box::new(preserve));
                let inserted = align(Exp::ZeroExtend(64 - width, Box::new(data.clone())));
                Exp::Bvor(Box::new(retained), Box::new(inserted))
            }
        };
        let update = Exp::Store(
            Box::new(Exp::Var(version)),
            Box::new(self.index),
            Box::new(element),
        );
        solver.define_const(update, SourceLoc::unknown())
    }
}

impl MemoryCallbacks<B129> for Sequential {
    fn symbolic_read(
        &self,
        _: &[Region<B129>],
        solver: &mut Solver<B129>,
        value: &Value,
        _: &Value,
        address: &Value,
        bytes: u32,
        tag: &Option<Value>,
        _: &ReadOpts,
    ) {
        assert!(tag.is_none(), "unexpected tagged eBPF read");
        let address = value_smt(address).expect("bitvector memory address");
        let read = self
            .layout
            .elements(address, bytes)
            .map(|element| element.read(solver, self.version))
            .reduce(|low, high| Exp::Concat(Box::new(high), Box::new(low)))
            .expect("nonempty eBPF read");
        solver.assert_eq(value_smt(value).expect("symbolic read result"), read);
    }

    fn symbolic_write(
        &mut self,
        _: &[Region<B129>],
        solver: &mut Solver<B129>,
        success: Sym,
        _: &Value,
        address: &Value,
        data: &Value,
        bytes: u32,
        tag: &Option<Value>,
        _: &WriteOpts,
    ) {
        assert!(
            tag.is_none() && bytes > 0,
            "unexpected tagged or empty eBPF write"
        );
        let address = value_smt(address).expect("bitvector memory address");
        let data = value_smt(data).expect("bitvector write data");
        // The local interface has total flat memory. In XDP only a permitted
        // in-bounds write reaches this callback. Neither has spurious failure.
        solver.assert_eq(Exp::Var(success), Exp::Bool(true));
        for element in self.layout.elements(address, bytes) {
            self.version = element.store(solver, self.version, &data);
        }
        // Isla exposes no getter for the callback. Export only the committed
        // binding, before Isla emits WriteMem, for consumers of the trace.
        solver.add_event(Event::WriteReg(
            self.register,
            Vec::new(),
            Val::Symbolic(self.version),
        ));
    }

    fn symbolic_write_tag(
        &mut self,
        _: &[Region<B129>],
        _: &mut Solver<B129>,
        _: Sym,
        _: &Value,
        _: &Value,
        _: &Value,
    ) {
        unreachable!("eBPF has no tag writes")
    }
}

/// The native primop already declares a result and appends the ordered
/// ReadMem/WriteMem event after the callback. The pair is a deferred
/// obligation. Neither a value nor a successful store is assumed here.
#[derive(Clone, Debug)]
struct Flat;
pub(crate) fn install_flat(frame: &mut Frame) {
    frame.memory_mut().set_client_info(Box::new(Flat));
}
impl MemoryCallbacks<B129> for Flat {
    fn symbolic_read(
        &self,
        _: &[Region<B129>],
        _: &mut Solver<B129>,
        value: &Value,
        _: &Value,
        _: &Value,
        bytes: u32,
        tag: &Option<Value>,
        _: &ReadOpts,
    ) {
        assert!(tag.is_none() && matches!(value, Value::Symbolic(_)) && (1..=8).contains(&bytes));
    }
    fn symbolic_write(
        &mut self,
        _: &[Region<B129>],
        _: &mut Solver<B129>,
        _: Sym,
        _: &Value,
        _: &Value,
        _: &Value,
        bytes: u32,
        tag: &Option<Value>,
        _: &WriteOpts,
    ) {
        assert!(tag.is_none() && (1..=8).contains(&bytes));
    }
    fn symbolic_write_tag(
        &mut self,
        _: &[Region<B129>],
        _: &mut Solver<B129>,
        _: Sym,
        _: &Value,
        _: &Value,
        _: &Value,
    ) {
        unreachable!("RV32 has no tagged writes")
    }
}
