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

/// Each formal XDP case binds the operand's object before Sail computes
/// the address and checks the access. A fault before the primop has no effect.
pub(crate) fn install_version(
    frame: &mut Frame,
    tag: u64,
    register: Name,
    origin: Name,
    offset: Name,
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
    frame
        .memory_mut()
        .set_client_info(Box::new(Flat::Typed(Formal {
            register,
            version,
            layout,
            offset,
            base,
            tag,
        })));
    Ok(())
}

#[derive(Debug, Clone, Copy)]
enum Layout {
    Bytes(u64),
    MapValues(u64),
}

#[derive(Debug, Clone)]
struct Formal {
    offset: Name,
    base: u64,
    tag: u64,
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

/// A typed formal witness preserves the upstream trace's read-after-write
/// identities. Only the shared arrival layer commits an XDP effect.
#[derive(Clone, Debug)]
enum Flat {
    Typed(Formal),
    Physical { port: Name, version: Sym },
}
pub(crate) fn install_flat(frame: &mut Frame, port: Name, solver: &mut Solver<B129>) {
    use isla_lib::smt::smtlib::Ty;
    let version = solver.declare_const(
        Ty::Array(Ty::BitVec(128).into(), Ty::BitVec(8).into()),
        SourceLoc::unknown(),
    );
    frame
        .memory_mut()
        .set_client_info(Box::new(Flat::Physical { port, version }))
}
fn version_edge(solver: &mut Solver<B129>, name: Name, before: Sym, after: Sym) {
    solver.add_event(Event::Abstract {
        name,
        primitive: true,
        args: vec![Value::Symbolic(before)],
        return_value: Value::Symbolic(after),
    });
}
impl Formal {
    fn offset(&self, solver: &mut Solver<B129>, addr: &Term) {
        let expr = if self.tag == 5 {
            Exp::Bvand(addr.clone().into(), bits64(7, 64).into())
        } else {
            Exp::Bvsub(addr.clone().into(), bits64(self.base, 64).into())
        };
        let off = solver.define_const(expr, SourceLoc::unknown());
        solver.add_event(Event::WriteReg(self.offset, vec![], Val::Symbolic(off)));
    }
}
impl MemoryCallbacks<B129> for Flat {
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
        let formal = match self {
            Flat::Physical { port, version } => {
                return version_edge(solver, *port, *version, *version);
            }
            Flat::Typed(f) => f,
        };
        let address = value_smt(address).expect("bitvector memory address");
        formal.offset(solver, &address);
        let read = formal
            .layout
            .elements(address, bytes)
            .map(|element| element.read(solver, formal.version))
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
        let formal = match self {
            Flat::Physical { port, version } => {
                let before = *version;
                let address = value_smt(address).expect("RV address");
                let data = value_smt(data).expect("RV store");
                for element in Layout::Bytes(0).elements(address, bytes) {
                    *version = element.store(solver, *version, &data);
                }
                return version_edge(solver, *port, before, *version);
            }
            Flat::Typed(f) => f,
        };
        let address = value_smt(address).expect("bitvector memory address");
        let data = value_smt(data).expect("bitvector write data");
        formal.offset(solver, &address);
        // Architectural RAM accepts this transfer. XDP may still reject at arrival.
        solver.assert_eq(Exp::Var(success), Exp::Bool(true));
        for element in formal.layout.elements(address, bytes) {
            formal.version = element.store(solver, formal.version, &data);
        }
        // Isla exposes no getter for the callback. Export only the committed
        // binding, before Isla emits WriteMem, for consumers of the trace.
        solver.add_event(Event::WriteReg(
            formal.register,
            Vec::new(),
            Val::Symbolic(formal.version),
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
