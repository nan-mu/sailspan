//! Index the calls of one native Isla run. Each retained interval refers
//! to the actual trace of its path. It never includes a later step's guard.
use super::*;
use crate::whole_model::inference::{Declarations, SailInstruction};
use std::ops::Range;

/// One Isla call within a straight-line execution. Indices here count
/// chronological events in the retained solver trace, including declarations.
#[derive(Clone)]
pub struct NativeCut {
    pub instruction: SailInstruction,
    pub declarations: Arc<Declarations>,
    pub parent: Option<FactorChoice>,
    pub(super) roles: Arc<Roles>,
    pub(super) trace: Checkpoint<B129>,
    pub(super) range: Range<usize>,
    pub(super) arguments: BTreeMap<Slot, Sym>,
    pub(super) flat_port: Option<Name>,
    pub(super) storage: Option<(Name, Sym)>,
    pub(super) register_request: Option<super::request::RegisterRequest>,
}

impl NativeCut {
    /// Raw, unnormalized events of this xdp_step, in occurrence order.
    pub fn operations(&self) -> impl DoubleEndedIterator<Item = &Event<B129>> {
        let mut trace = fresh_domains::sat_prefix(&self.trace);
        trace.reverse();
        trace
            .into_iter()
            .skip(self.range.start)
            .take(self.range.len())
    }
    /// All native events and bindings through this instruction, including
    /// the formal declarations and any operations it inherits.
    pub fn prefix(&self) -> impl DoubleEndedIterator<Item = &Event<B129>> {
        let mut trace = fresh_domains::sat_prefix(&self.trace);
        trace.reverse();
        trace.into_iter().take(self.range.end)
    }
    pub fn definitions(&self) -> impl DoubleEndedIterator<Item = &Def> {
        self.prefix().filter_map(|e| match e {
            Event::Smt(d, ..) => Some(d),
            _ => None,
        })
    }
    /// Initial declarations, the chosen parent calls, and per-call
    /// bindings. No instruction or successor condition is included.
    pub fn inherited(&self) -> impl DoubleEndedIterator<Item = &Def> {
        let mut tr = fresh_domains::sat_prefix(&self.trace);
        tr.reverse();
        tr.into_iter()
            .take(self.range.start)
            .filter_map(|e| match e {
                Event::Smt(d, ..) => Some(d),
                _ => None,
            })
    }

    pub fn formal_inputs(&self) -> &BTreeMap<Slot, Sym> {
        &self.arguments
    }
}

pub(super) struct Slice<'a> {
    pub raw: Vec<&'a Event<B129>>,
    pub origin: NativeCut,
    pub tag: u64,
    pub marker: *const Event<B129>,
    pub carried: std::collections::HashSet<Sym>,
}

pub(super) struct Run<'a, 'ir> {
    eval: &'a Evaluator<'ir, 'a>,
    steps: &'a [SailInstruction],
    formals: &'a Formals<'ir>,
    positions: Vec<&'a Event<B129>>,
    start: usize,
    step: Name,
    path: &'a Checkpoint<B129>,
    child: usize,
    carried: std::collections::HashSet<Sym>,
    roles: Arc<Roles>,
    selector: Name,
    cut: Name,
}

impl<'a, 'ir> Run<'a, 'ir> {
    pub(super) fn new(
        eval: &'a Evaluator<'ir, 'a>,
        steps: &'a [SailInstruction],
        formals: &'a Formals<'ir>,
        path: &'a Checkpoint<B129>,
        roles: Arc<Roles>,
    ) -> Result<Self, String> {
        let mut positions = fresh_domains::sat_prefix(path);
        let start = positions.len() - inference::suffix(&formals.start, path)?.len();
        positions.reverse();
        Ok(Self {
            eval,
            steps,
            formals,
            positions,
            start,
            step: name(eval.shared, "xdp_step")?,
            path,
            child: 0,
            carried: Default::default(),
            selector: eval.bodies.selector,
            cut: eval.bodies.cut,
            roles,
        })
    }

    pub(super) fn advance(
        &mut self,
        parent: Option<FactorChoice>,
        frame: &mut Frame<'ir>,
    ) -> Result<Option<Slice<'a>>, String> {
        if self.start == self.positions.len() {
            return Ok(None);
        }
        let raw = &self.positions[self.start..];
        let begin = raw
            .iter()
            .position(|e| matches!(e,Event::Function{name,call:true} if *name==self.step))
            .ok_or("missing native call at segment cut")?;
        let mut tag = 0;
        let mut storage = None;
        let mut arguments = self.formals.slots.clone();
        for &event in &raw[..begin] {
            if let Event::Abstract { name: id, args, .. } = event
                && *id == self.selector
            {
                tag = args.first().and_then(as_u64).ok_or("missing selection")?;
                if tag != 0 {
                    let (Some(Value::Ref(array)), Some(Value::Symbolic(version))) =
                        (args.get(1), args.last())
                    else {
                        return Err("missing selected memory version".into());
                    };
                    storage = Some((*array, *version));
                }
                if tag == 5 {
                    for (v, field, width) in
                        [(2, "xdp_ebpf_map_pointer", 64), (3, ebpf::LOOKUP_KEY, 32)]
                    {
                        let Some(Value::Symbolic(id)) = args.get(v) else {
                            return Err("missing selection input".into());
                        };
                        arguments.insert(
                            Slot {
                                register: name(self.eval.shared, field)?,
                                index: None,
                                width,
                                array: false,
                            },
                            *id,
                        );
                    }
                }
            }
        }
        let n = raw[begin..]
            .iter()
            .position(|e| matches!(e,Event::Abstract{name,..} if *name==self.cut))
            .ok_or("native call did not reach a step cut")?;
        let marker = raw[begin + n];
        let Event::Abstract {
            args,
            return_value: Value::Struct(fields),
            ..
        } = marker
        else {
            return Err("malformed step cut".into());
        };
        let instruction = *self
            .steps
            .get(self.child)
            .ok_or("extra step in native segment")?;
        if args.first().and_then(as_u64) != Some(instruction.pc) {
            return Err("incorrect native step boundary".into());
        }
        let range = self.start + begin..self.start + begin + n;
        let body = &self.positions[range.clone()];
        let prior = self.carried.clone();
        for &event in body {
            match event {
                Event::WriteReg(id, path, value) if path.is_empty() => {
                    frame
                        .regs_mut()
                        .assign(*id, value.clone(), self.eval.shared);
                }
                Event::Smt(Def::DefineConst(id, _) | Def::DeclareConst(id, _), ..) => {
                    self.carried.insert(*id);
                }
                _ => (),
            }
        }
        for (&id, whole) in fields {
            frame.regs_mut().assign(id, whole.clone(), self.eval.shared);
        }
        self.child += 1;
        self.start = range.end + 1;
        let origin = NativeCut {
            instruction,
            declarations: self.eval.declarations.clone(),
            parent,
            roles: self.roles.clone(),
            trace: self.path.clone(),
            range,
            arguments,
            storage,
            flat_port: self.eval.shared.symtab.get("zsailspan_flat_version"),
            register_request: None,
        };
        Ok(Some(Slice {
            raw: body.iter().rev().copied().collect(),
            origin,
            tag,
            marker: std::ptr::from_ref(marker),
            carried: prior,
        }))
    }
}
