//! Create formal slots on the original Isla register file. A slot is
//! shared by all alternatives for this particular storage selection.
use super::*;
use isla_lib::smt::smtlib::Ty;

pub(in crate::whole_model) struct Formals<'ir> {
    pub(in crate::whole_model) frame: Frame<'ir>,
    pub(in crate::whole_model) start: Checkpoint<B129>,
    pub(in crate::whole_model) slots: BTreeMap<Slot, Sym>,
    pub(in crate::whole_model) lazy: BTreeSet<Name>,
}

impl<'ir> Formals<'ir> {
    pub(super) fn for_object(
        shared: &State<'ir>,
        template: &Frame<'ir>,
        tag: u64,
        selector: Option<ebpf::AccessRule>,
    ) -> Result<Self, String> {
        let ctx = smt::Context::new(smt::Config::new());
        let mut solver = Solver::new(&ctx);
        let mut frame = unfreeze_frame(&freeze_frame(template));
        let gprs = name(shared, "xdp_regs")?;
        let dirty = name(shared, "ebpf_dirty_gprs")?;
        let mut inputs = BTreeMap::new();
        let mut declare = |register, index, width, ty| {
            let array = matches!(ty, Ty::Array(..));
            let symbol = solver.declare_const(ty, SourceLoc::unknown());
            inputs.insert(
                Slot {
                    register,
                    index,
                    width,
                    array,
                },
                symbol,
            );
            Value::Symbolic(symbol)
        };
        let mut formal_gprs = match reg(template, gprs) {
            Some(Value::Vector(values)) => values.clone(),
            _ => return Err("missing XDP register vector".into()),
        };
        for (index, value) in formal_gprs.iter_mut().take(11).enumerate() {
            *value = declare(gprs, Some(index), 64, Ty::BitVec(64));
        }
        let formal_dirty = declare(dirty, None, 16, Ty::BitVec(16));
        frame
            .regs_mut()
            .assign(gprs, Value::Vector(formal_gprs), shared);
        frame.regs_mut().assign(dirty, formal_dirty, shared);
        frame
            .regs_mut()
            .assign(name(shared, "xdp_ebpf_object")?, bv(tag, 8), shared);
        let mut arrays: Vec<_> = crate::model::memory::xdp_array(tag)?.into_iter().collect();
        if tag == 3 {
            arrays.push(("xdp_stack_initialized", 1));
        }
        for (register, width) in arrays {
            let register = name(shared, register)?;
            let ty = Ty::Array(Box::new(Ty::BitVec(128)), Box::new(Ty::BitVec(width)));
            frame
                .regs_mut()
                .assign(register, declare(register, None, width, ty), shared);
        }
        if selector.is_some_and(|rule| rule.direction == Direction::LookupKey)
            && reg(template, name(shared, "xdp_map_is_array")?) == Some(&Value::Bool(false))
            && let Some(size) = reg(template, name(shared, "xdp_map_entries")?).and_then(as_u64)
            && size != 0
        {
            // Membership depends on the business keys and presence flags.
            // The entry's value bytes only matter on a subsequent access.
            for (register, width) in [("xdp_map_keys", 32), ("xdp_map_present", 1)] {
                let register = name(shared, register)?;
                let Some(Value::Vector(values)) = reg(template, register) else {
                    return Err("missing hash table vector".into());
                };
                let mut formal = values.clone();
                for (index, element) in formal
                    .get_mut(..size as usize)
                    .ok_or("short hash table vector")?
                    .iter_mut()
                    .enumerate()
                {
                    *element = declare(register, Some(index), width, Ty::BitVec(width));
                }
                frame
                    .regs_mut()
                    .assign(register, Value::Vector(formal), shared);
            }
        }
        let scalars: &[(&str, u32)] = match tag {
            1 => &[("xdp_len", 64)],
            5 => &[("xdp_ebpf_map_pointer", 64)],
            _ => &[],
        };
        for &(register, width) in scalars {
            let register = name(shared, register)?;
            frame.regs_mut().assign(
                register,
                declare(register, None, width, Ty::BitVec(width)),
                shared,
            );
        }
        // The pointer is an input to Sail's bounds check. The business
        // key is a projection operand bound from that same lookup.
        if tag == 5 {
            declare(name(shared, ebpf::LOOKUP_KEY)?, None, 32, Ty::BitVec(32));
        }
        crate::model::memory::install_xdp(shared, &mut frame, tag)?;
        let start = smt::checkpoint(&mut solver);
        Ok(Self {
            frame,
            start,
            slots: inputs,
            lazy: BTreeSet::new(),
        })
    }
}
