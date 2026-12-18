//! Derive instruction storage by calling the pinned model's numbered
//! accessor. Table validation calls the inverse operation with unrelated
//! symbolic data. No register label participates in either operation.
use super::*;
use crate::whole_model::fresh_domains::sat_prefix;
use isla_lib::smt::{Checkpoint, Event};
use std::collections::BTreeSet;

mod laws;
use laws::{check, check_import};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GprWrite {
    Ignored,
    ReadOnlyDuringExecution,
    Direct,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Transport {
    /// load_ebpf_state before execution, save_ebpf_state on retirement.
    LoadSave,
    /// Initialization imports the low 32 bits. Observed writes mirror
    /// their zero extension via the model's own register callback.
    InitialAndMirrored,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Gpr {
    pub model: inference::ModelId,
    pub index: usize,
    /// None denotes architectural constant zero. No physical write target.
    pub root: Option<Name>,
    pub width: u32,
    pub write: GprWrite,
    pub transfer: Option<Transport>,
}

#[derive(Debug, Clone)]
pub struct AccessTable {
    pub model: inference::ModelId,
    pub isa: Isa,
    pub digest: String,
    pub upstream: &'static str,
    pub isla: &'static str,
    pub toolchain: &'static str,
    pub read: Name,
    pub write: Name,
    pub bank: Name,
    pub length: Name,
    pub observe: Name,
    pub dirty: Name,
    pub dirty_read: Name,
    pub link: Option<Name>,
    pub(in crate::whole_model) ports: Ports,
    registers: Vec<Gpr>,
}

impl AccessTable {
    pub fn gprs(&self) -> &[Gpr] {
        &self.registers
    }
    /// The cell carrying the value across a native instruction boundary.
    /// A constant register has no such cell.
    pub fn live_slot(&self, index: usize) -> Option<inference::Slot> {
        let gpr = self.gpr(index)?;
        let (register, index) = if gpr.transfer == Some(Transport::LoadSave) {
            (self.bank, Some(index))
        } else {
            (gpr.root?, None)
        };
        Some(inference::Slot {
            register,
            index,
            width: gpr.width,
            array: false,
        })
    }
    pub fn gpr(&self, index: usize) -> Option<&Gpr> {
        self.registers.get(index)
    }
    /// Resolve a declaration from a particular loaded model. Equal numeric
    /// IDs from two loads do not identify the same root.
    pub fn gpr_at(&self, model: inference::ModelId, root: Name) -> Option<&Gpr> {
        if model != self.model {
            return None;
        }
        self.registers.iter().find(|r| r.root == Some(root))
    }
    pub fn fingerprint(&self) -> String {
        // The declaration identities belong to this exact IR and configuration.
        let mut hash = Sha256::new();
        hash.update(self.digest.as_bytes());
        hash.update(self.upstream.as_bytes());
        hash.update(self.isla.as_bytes());
        hash.update(self.toolchain.as_bytes());
        for gpr in &self.registers {
            hash.update((gpr.index as u32).to_le_bytes());
            hash.update(gpr.width.to_le_bytes());
            hash.update(
                serde_json::to_vec(&gpr.root).expect("Isla declaration ID is serializable"),
            );
            hash.update([gpr.write as u8, gpr.transfer.map_or(u8::MAX, |v| v as u8)]);
        }
        format!("{:x}", hash.finalize())
    }
}

type Path<'a> = (Value, Frame<'a>, Checkpoint<B129>);

fn call<'a>(
    state: &State<'a>,
    frame: &Frame<'a>,
    cp: &Checkpoint<B129>,
    f: &str,
    args: &[Value],
) -> Result<Path<'a>, String> {
    let mut results = call_model(state, frame, &TaskState::new(), cp.clone(), f, args)?;
    if results.len() != 1 {
        return Err(format!(
            "expected exactly one result for {f}, got {}",
            results.len()
        ));
    }
    let (result, cp) = results.pop().unwrap();
    let (value, frame) = result?;
    Ok((value, frame, cp))
}

fn params(isa: Isa) -> (usize, u32) {
    match isa {
        Isa::Ebpf => (11, 64),
        Isa::Rv32 => (32, 32),
    }
}

fn initial<'a>(
    model: &Initialized<'a, B129>,
    isa: Isa,
    rules: &AccessTable,
) -> Result<(Frame<'a>, Checkpoint<B129>, Value), String> {
    let state = &model.shared_state;
    let entry = rules.read;
    let (args, ty, body) = state
        .functions
        .get(&entry)
        .ok_or("missing GPR read operation")?;
    let mut frame = Frame::new(entry, args, ty, None, body);
    frame.add_regs(&model.regs).add_lets(&model.lets);
    let ctx = smt::Context::new(smt::Config::new());
    let mut solver = Solver::new(&ctx);
    let mut fresh = |n| Value::Symbolic(solver.declare_const(Ty::BitVec(n), SourceLoc::unknown()));
    let (_, width) = params(isa);
    // Independent names even for equal-width registers in different banks.
    let mut ids: Vec<_> = state.registers.keys().copied().collect();
    ids.sort_unstable();
    for id in ids {
        if matches!(state.registers[&id],IrType::Bits(w) if w==width) {
            frame.regs_mut().assign(id, fresh(width), state);
        }
    }
    frame.regs_mut().assign(
        rules.bank,
        Value::Vector((0..32).map(|_| fresh(64)).collect()),
        state,
    );
    let next = fresh(width);
    frame
        .regs_mut()
        .assign(rules.observe, Value::Bool(false), state);
    frame
        .regs_mut()
        .assign(rules.dirty_read, Value::Bool(false), state);
    if let Some(id) = rules.link {
        frame.regs_mut().assign(id, Value::Bool(false), state);
    }
    Ok((frame, smt::checkpoint(&mut solver), next))
}

fn check_signature(state: &State, table: &AccessTable) -> Result<(), String> {
    let (_, width) = params(table.isa);
    let (r_args, r_ty, _) = state
        .functions
        .get(&table.read)
        .ok_or("missing GPR reader")?;
    let (w_args, w_ty, _) = state
        .functions
        .get(&table.write)
        .ok_or("missing GPR writer")?;
    if !matches!(r_args.as_slice(), [(_, IrType::I64)])
        || !matches!(r_ty,IrType::Bits(n) if *n==width)
        || !matches!(w_args.as_slice(),[(_,IrType::I64),(_,IrType::Bits(n))] if *n==width)
        || !matches!(w_ty, IrType::Unit)
        || !matches!(state.registers.get(&table.bank),Some(IrType::FixedVector(32,t)) if matches!(**t,IrType::Bits(64)))
    {
        return Err("unsupported GPR accessor or transfer-bank type".into());
    }
    Ok(())
}

pub(super) fn prepare(
    isa: Isa,
    model: &Initialized<B129>,
    identity: inference::ModelId,
) -> Result<AccessTable, String> {
    let state = &model.shared_state;
    let (count, width) = params(isa);
    let (upstream, observe, dirty, read, link, transfer) = match isa {
        Isa::Ebpf => (
            "767a79b954aeec91464303220a65f92008cbdb8f",
            "ebpf_observe_gprs",
            "ebpf_dirty_gprs",
            "ebpf_dirty_read",
            None,
            Transport::LoadSave,
        ),
        Isa::Rv32 => (
            "61a273bd1b25a4ffd70fa6ada5918ded0b101127",
            "rv32_observe_gprs",
            "rv32_dirty_gprs",
            "rv32_dirty_read",
            Some(name(state, "rv32_wrote_link")?),
            Transport::InitialAndMirrored,
        ),
    };
    let mut table = AccessTable {
        model: identity,
        isa,
        digest: isa.model_sha256(),
        upstream,
        isla: "e9b5d945394277656593a0d429466d7fa0a2b4b3",
        toolchain: "Sail / isla-sail 0.20.3-r1",
        read: name(state, "rX")?,
        write: name(state, "wX")?,
        bank: name(state, "xdp_regs")?,
        length: name(state, "xdp_len")?,
        observe: name(state, observe)?,
        dirty: name(state, dirty)?,
        dirty_read: name(state, read)?,
        link,
        ports: Ports::bind(state, isa)?,
        registers: Vec::new(),
    };
    check_signature(state, &table)?;
    let (seed, cp, new) = initial(model, isa, &table)?;
    let mut occupied = BTreeSet::new();
    for index in 0..count {
        let (value, after, path) = call(state, &seed, &cp, "rX", &[Value::I64(index as i64)])?;
        if after.get_exception().is_some() {
            return Err(format!("read exception at GPR {index}"));
        }
        let zero = isa == Isa::Rv32 && index == 0;
        let root = if zero {
            if value != bv(0, 32) {
                return Err("RV32 x0 did not read as zero".into());
            }
            None
        } else {
            let mut roots = BTreeSet::new();
            for e in sat_prefix(&path) {
                if let Event::ReadReg(id, path, v) = e
                    && path.is_empty()
                    && v == &value
                    && reg(&seed, *id) == Some(v)
                    && matches!(state.registers.get(id),Some(IrType::Bits(w)) if *w==width)
                {
                    roots.insert(*id);
                }
            }
            if roots.len() != 1 {
                return Err(format!(
                    "no unique declaration for GPR {index} ({} sources)",
                    roots.len()
                ));
            }
            let id = *roots.first().unwrap();
            if !occupied.insert(id) {
                return Err(format!("aliased GPR declaration at {index}"));
            }
            Some(id)
        };
        let write = if zero {
            GprWrite::Ignored
        } else if isa == Isa::Ebpf && index == 10 {
            GprWrite::ReadOnlyDuringExecution
        } else {
            GprWrite::Direct
        };
        table.registers.push(Gpr {
            model: identity,
            index,
            root,
            width,
            write,
            transfer: root.map(|_| transfer),
        });
    }
    check(state, &seed, &cp, &new, &table)?;
    if isa == Isa::Rv32 {
        check_import(model, &table)?;
    }
    Ok(table)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn malformed_tables_cannot_authorize_register_access() -> Result<(), String> {
        for isa in [Isa::Ebpf, Isa::Rv32] {
            with_architecture(isa, |arch| {
                let good = arch.declarations.checked()?;
                let (seed, cp, new) = initial(&arch.loaded, isa, good)?;
                let audit =
                    |table: &AccessTable| check(&arch.loaded.shared_state, &seed, &cp, &new, table);
                let mut bad = good.clone();
                let (two, three) = (bad.registers[2].root, bad.registers[3].root);
                assert_ne!(two, three);
                bad.registers[2].root = three;
                bad.registers[3].root = two;
                assert!(audit(&bad).unwrap_err().contains("GPR 2 read"));
                let mut bad = good.clone();
                bad.registers[2].root = three;
                assert!(audit(&bad).is_err());
                let mut bad = good.clone();
                bad.registers.pop();
                assert!(audit(&bad).is_err());
                let mut bad = good.clone();
                bad.registers[0].width += 1;
                assert!(audit(&bad).is_err());
                let mut bad = good.clone();
                bad.digest.push('0');
                assert!(audit(&bad).is_err());
                let mut bad = good.clone();
                bad.registers[0].model = inference::ModelId::allocate()?;
                assert!(audit(&bad).is_err());
                Ok(())
            })?;
        }
        Ok(())
    }
}
