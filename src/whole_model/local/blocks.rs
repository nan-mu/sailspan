//! Straight-line scheduling in Isla. The only instruction semantics invoked
//! here are the loaded model's xdp_step calls. A cut lives on the original
//! solver trace, before any test or definition belonging to the next call.
use super::*;
use crate::model::collect_call;
use inference::SailInstruction;
use isla_lib::{
    bitvector::{BV, b64::B64},
    error::ExecError,
    ir::{Exp, Instr, Loc, RETURN, Ty},
};
use std::sync::OnceLock;

// compile_block reads the ordered checkpoints and reconstructs each
// instruction state at its own cut. The terminal executor frame has no
// consumer here and can be released before Isla explores the next arm.
type PathResult = (Result<(), String>, Checkpoint<B129>);
type Body = Vec<Instr<Name, B129>>;

/// Bodies have to outlive all frames in an Isla invocation. They borrow no
/// arrival state, and are allocated only for an actual source or migration.
pub(in crate::whole_model) struct Bodies {
    pub(super) declarations: Arc<inference::Declarations>,
    code: BTreeMap<u64, OnceLock<Body>>,
    single: BTreeMap<u64, OnceLock<Body>>,
    pub(super) fallback: BTreeMap<u64, OnceLock<Arc<native::NativeRelation>>>,
    pub(super) cut: Name,
    pub(super) selector: Name,
}

impl Bodies {
    pub(in crate::whole_model) fn new(
        image: &Image,
        cut: Name,
        selector: Name,
        declarations: Arc<inference::Declarations>,
    ) -> Self {
        Self {
            code: image
                .instructions
                .keys()
                .map(|&pc| (pc, OnceLock::new()))
                .collect(),
            single: image
                .instructions
                .keys()
                .map(|&pc| (pc, OnceLock::new()))
                .collect(),
            fallback: image
                .instructions
                .keys()
                .map(|&pc| (pc, OnceLock::new()))
                .collect(),
            cut,
            selector,
            declarations,
        }
    }
}

fn bits(value: u64, width: u32) -> Exp<Name> {
    Exp::Bits(B64::new(value, width))
}

/// The cut also records any enclosing value which is updated through a
/// field. The event for such a write can contain just the selected field.
fn delimit(
    args: Vec<Value>,
    solver: &mut Solver<B129>,
    frame: &mut Frame<'_>,
    loc: SourceLoc,
) -> Result<Value, ExecError> {
    let [
        Value::Ref(cut),
        Value::Ref(selector),
        pc,
        Value::Ref(status),
        Value::Ref(next),
        expected,
    ] = args.as_slice()
    else {
        return Err(ExecError::Type("invalid step cut".into(), loc));
    };
    let stop = frame.get_exception().is_some()
        || reg(frame, *status).and_then(as_u64) != Some(0)
        || reg(frame, *next) != Some(expected);
    let mut fields = vec![];
    let mut memory_commit = None;
    let mut selected = None;
    let mut trace = solver.trace().to_vec().into_iter().peekable();
    while let Some(event) = trace.next() {
        match event {
            Event::Abstract { name, .. } if name == cut => break,
            // The memory callback has no mutable register-file handle.
            // Its WriteReg is the committed vector version of this request.
            // Unit is the flat RV32 bridge kind. Its commit is an arrival obligation.
            Event::WriteMem {
                write_kind: Value::Unit,
                ..
            } => continue,
            Event::WriteMem { .. } => {
                let Some(Event::WriteReg(id, path, value @ Value::Symbolic(_))) = trace.peek()
                else {
                    return Err(ExecError::Type("missing native array commit".into(), loc));
                };
                if !path.is_empty() {
                    return Err(ExecError::Type("invalid native array commit".into(), loc));
                }
                // Newest first. A later write to this array supersedes
                // an earlier version in the same operation.
                memory_commit.get_or_insert((*id, value.clone()));
            }
            Event::Abstract { name, args, .. } if name == selector => {
                if let Some(Value::Ref(id)) = args.get(1) {
                    selected = Some(*id);
                }
            }
            Event::WriteReg(id, path, _) if !path.is_empty() => {
                if let Some(value) = reg(frame, *id) {
                    fields.push((*id, value.clone()));
                }
            }
            _ => (),
        }
    }
    if let Some((id, value)) = memory_commit {
        if selected != Some(id) {
            return Err(ExecError::Type("unbound native array write".into(), loc));
        }
        operands::assign(frame, id, value, loc)?;
    }
    solver.add_event(Event::Abstract {
        name: *cut,
        primitive: true,
        args: vec![pc.clone(), Value::Bool(stop)],
        return_value: Value::Struct(fields.into_iter().collect()),
    });
    // Freeze the native prefix before the next instruction can fork.
    smt::checkpoint(solver);
    Ok(Value::Bool(stop))
}

impl<'ir> Evaluator<'ir, '_> {
    fn body(
        &self,
        steps: &[SailInstruction],
        selectors: &BTreeMap<u64, crate::whole_model::ebpf::AccessRule>,
    ) -> Result<&'ir [Instr<Name, B129>], String> {
        let first = steps.first().ok_or("empty native source")?;
        let table = if steps.len() == 1 {
            &self.bodies.single
        } else {
            &self.bodies.code
        };
        let cell = table
            .get(&first.pc)
            .ok_or("no native body for source")?;
        let step = name(self.shared, "xdp_step")?;
        let status = name(self.shared, "xdp_status")?;
        let cut = self.bodies.cut;
        let loc = SourceLoc::unknown();
        if let Some(v) = cell.get() {
            return Ok(v);
        }
        let mut code = vec![
            Instr::Decl(cut, Ty::Bool, loc),
            Instr::Decl(self.bodies.selector, Ty::Bits(8), loc),
        ];
        let mut branches = vec![];
        for (i, inst) in steps.iter().enumerate() {
            let next = steps.get(i + 1).map_or(inst.pc, |n| n.pc);
            operands::prepare(self, inst.pc, selectors.get(&inst.pc).copied(), &mut code)?;
            code.push(Instr::Call(
                Loc::Id(RETURN),
                false,
                step,
                vec![bits(self.isa, 8), bits(inst.word, 64), bits(inst.extra, 64)],
                loc,
            ));
            code.push(Instr::PrimopVariadic(
                Loc::Id(cut),
                delimit,
                vec![
                    Exp::Ref(cut),
                    Exp::Ref(self.bodies.selector),
                    bits(inst.pc, 64),
                    Exp::Ref(status),
                    Exp::Ref(self.pc),
                    bits(next, 64),
                ],
                loc,
            ));
            if i + 1 < steps.len() {
                branches.push(code.len());
                code.push(Instr::End);
            }
        }
        let end = code.len();
        for j in branches {
            code[j] = Instr::Jump(Exp::Id(cut), end, loc);
        }
        code.push(Instr::End);
        Ok(cell.get_or_init(|| code))
    }

    pub(super) fn run_block(
        &self,
        steps: &[SailInstruction],
        formals: &Formals<'ir>,
        selectors: &BTreeMap<u64, crate::whole_model::ebpf::AccessRule>,
    ) -> Result<Vec<PathResult>, String> {
        let body = self.body(steps, selectors)?;
        let pc = steps[0].pc;
        let step = name(self.shared, "xdp_step")?;
        let (_, ty, _) = &self.shared.functions[&step];
        let mut caller = formals.frame.new_call(self.bodies.cut, &[], ty, None, body);
        caller.regs_mut().assign(self.pc, bv(pc, 64), self.shared);
        if let Some((id, width)) = self.abi.interface().architectural_pc {
            caller
                .regs_mut()
                .assign(name(self.shared, id)?, bv(pc, width), self.shared);
        }
        self.abi.select_site(pc, &mut caller)?;
        Ok(collect_call(
            self.shared,
            &caller,
            &self.task,
            formals.start.clone(),
            |result, solver| {
                let exit = result.and_then(|(v, _)| {
                    if matches!(v, Value::Unit) {
                        Ok(())
                    } else {
                        Err("step returned non-unit".into())
                    }
                });
                (exit, smt::checkpoint(solver))
            },
        ))
    }
}
