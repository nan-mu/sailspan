use isla_lib::{
    bitvector::b129::B129,
    ir::{Name, Val},
    memory::{MemoryCallbacks, Region},
    primop_util::smt_value,
    smt::{
        Event, ReadOpts, Solver, Sym, WriteOpts,
        smtlib::{Exp, Ty, bits64},
    },
    source_loc::SourceLoc,
};
use std::sync::Mutex;

type Term = Exp<Sym>;

#[derive(Clone, Debug)]
struct Write {
    address: Term,
    data: Term,
    bytes: u32,
    success: Sym,
}

#[derive(Default, Clone, Debug)]
struct History {
    input_bytes: Vec<(Sym, Sym)>,
    writes: Vec<Write>,
}

#[derive(Debug)]
pub struct SequentialMemory {
    input_byte_event: Name,
    history: Mutex<History>,
}

impl SequentialMemory {
    pub fn new(input_byte_event: Name) -> Self {
        Self {
            input_byte_event,
            history: Mutex::new(History::default()),
        }
    }
}

impl Clone for SequentialMemory {
    fn clone(&self) -> Self {
        // Isla clones Memory when it freezes a sibling path. Each sibling
        // inherits the prefix and gets independent observations after it.
        Self {
            input_byte_event: self.input_byte_event,
            history: Mutex::new(self.history.lock().unwrap().clone()),
        }
    }
}

fn byte_address(address: &Term, offset: u32) -> Term {
    if offset == 0 {
        address.clone()
    } else {
        Exp::Bvadd(
            Box::new(address.clone()),
            Box::new(bits64(u64::from(offset), 64)),
        )
    }
}

fn byte(value: &Term, offset: u32) -> Term {
    Exp::Extract(8 * offset + 7, 8 * offset, Box::new(value.clone()))
}

impl MemoryCallbacks<B129> for SequentialMemory {
    fn symbolic_read(
        &self,
        _regions: &[Region<B129>],
        solver: &mut Solver<B129>,
        value: &Val<B129>,
        _read_kind: &Val<B129>,
        address: &Val<B129>,
        bytes: u32,
        tag: &Option<Val<B129>>,
        opts: &ReadOpts,
    ) {
        assert!(
            tag.is_none() && !opts.is_ifetch && !opts.is_exclusive && (1..=8).contains(&bytes),
            "unsupported sequential memory read"
        );
        let location = SourceLoc::unknown();
        let address = smt_value(address, location).expect("invalid read address");
        let result = smt_value(value, location).expect("invalid read result");
        let mut history = self.history.lock().unwrap();
        for offset in 0..bytes {
            let addr = solver.define_const(byte_address(&address, offset), location);
            let entry = solver.declare_const(Ty::BitVec(8), location);

            // The arbitrary entry memory is one function from addresses to
            // bytes. These observations preserve aliasing without array
            // operations, which the pinned ITL expression grammar lacks.
            solver.add_event(Event::Abstract {
                name: self.input_byte_event,
                primitive: true,
                args: vec![Val::Symbolic(addr)],
                return_value: Val::Symbolic(entry),
            });
            for &(previous_addr, previous_byte) in &history.input_bytes {
                let alias = Exp::Eq(Box::new(Exp::Var(addr)), Box::new(Exp::Var(previous_addr)));
                let same = Exp::Eq(Box::new(Exp::Var(entry)), Box::new(Exp::Var(previous_byte)));
                solver.assert(Exp::Or(Box::new(Exp::Not(Box::new(alias))), Box::new(same)));
            }
            history.input_bytes.push((addr, entry));

            let mut current = Exp::Var(entry);
            for write in &history.writes {
                for index in 0..write.bytes {
                    let alias = Exp::Eq(
                        Box::new(Exp::Var(addr)),
                        Box::new(byte_address(&write.address, index)),
                    );
                    let changed = Exp::And(Box::new(Exp::Var(write.success)), Box::new(alias));
                    current = Exp::Ite(
                        Box::new(changed),
                        Box::new(byte(&write.data, index)),
                        Box::new(current),
                    );
                }
            }
            solver.assert_eq(byte(&result, offset), current);
        }
    }

    fn symbolic_write(
        &mut self,
        _regions: &[Region<B129>],
        _solver: &mut Solver<B129>,
        success: Sym,
        _write_kind: &Val<B129>,
        address: &Val<B129>,
        data: &Val<B129>,
        bytes: u32,
        tag: &Option<Val<B129>>,
        _opts: &WriteOpts,
    ) {
        assert!(
            tag.is_none() && (1..=8).contains(&bytes),
            "unsupported sequential memory write"
        );
        let location = SourceLoc::unknown();
        self.history.get_mut().unwrap().writes.push(Write {
            address: smt_value(address, location).expect("invalid write address"),
            data: smt_value(data, location).expect("invalid write data"),
            bytes,
            success,
        });
    }

    fn symbolic_write_tag(
        &mut self,
        _regions: &[Region<B129>],
        _solver: &mut Solver<B129>,
        _value: Sym,
        _write_kind: &Val<B129>,
        _address: &Val<B129>,
        _tag: &Val<B129>,
    ) {
        panic!("unsupported sequential memory tag write");
    }
}
