//! One loaded model and its checked, program-independent access rules.
use super::*;
use inference::Declarations;
use isla_lib::{
    init::Initialized,
    ir::{Def, Ty as IrType},
};
use std::{collections::HashMap, sync::Arc};
mod ports;
mod registers;
pub(super) use ports::{Port, Ports};
pub use registers::{AccessTable, Gpr, GprWrite, Transport};

/// An initialized Isla model. The callback scope ensures that frames and
/// code borrow this very load. Programs do not share input or solver state.
pub struct Architecture<'ir> {
    pub(super) isa: Isa,
    pub(super) loaded: Initialized<'ir, B129>,
    pub(super) pc: Name,
    cut: Name,
    selector: Name,
    declarations: Arc<Declarations>,
}

pub fn with_architecture<T>(
    isa: Isa,
    run: impl for<'ir> FnOnce(&Architecture<'ir>) -> Result<T, String>,
) -> Result<T, String> {
    load_architecture(isa, true, run)
}

pub(super) fn load_architecture<T>(
    isa: Isa,
    reductions: bool,
    run: impl for<'ir> FnOnce(&Architecture<'ir>) -> Result<T, String>,
) -> Result<T, String> {
    let ebpf = matches!(isa, Isa::Ebpf);
    let ir = isa.model();
    let lookup_key = zencode::encode(ebpf::LOOKUP_KEY);
    let mut symbols = Symtab::new();
    let mut defs = IrParser::new()
        .parse(&mut symbols, new_ir_lexer(ir))
        .map_err(|e| e.to_string())?;
    let declared = inventory(&defs)?;
    xdp::isla::declare(&mut defs, &mut symbols, ebpf)?;
    let storage = xdp::isla::consumers(&symbols);
    vector::install(
        &mut defs,
        true,
        &storage,
        symbols.intern("zsailspan_vector_item"),
    );
    if ebpf {
        symbols.intern(&lookup_key);
    } else {
        rv32::specialize_fragments(&mut defs, &symbols)?;
        if reductions {
            rv32::reductions::install(&mut defs, &mut symbols)?;
        }
    }
    pmp::install(&mut defs, &symbols);
    remainder::install(&mut defs);
    let types = IRTypeInfo::new(&defs);
    let pc = symbols
        .get(&zencode::encode("xdp_pc"))
        .ok_or("model lacks xdp_pc")?;
    let mut config = local_config(pc);
    let step = symbols
        .get(&zencode::encode("xdp_step"))
        .ok_or("model lacks xdp_step")?;
    config.trace_functions.insert(step);
    for role in ["zload_ebpf_state", "zsave_ebpf_state"] {
        if let Some(id) = symbols.get(role) {
            config.trace_functions.insert(id);
        }
    }
    symbols.intern("zsailspan_flat_version");
    let cut = symbols.intern("zsailspan_step_cut");
    let selector = symbols.intern("zsailspan_object_selector");

    let arch = initialize_architecture(
        &mut defs,
        symbols,
        types,
        &config,
        AssertionMode::Pessimistic,
        true,
    );

    let identity = inference::ModelId::allocate()?;
    let declarations = Declarations::load(
        identity,
        &arch.shared_state,
        &declared,
        registers::prepare(isa, &arch, identity)?,
    )?;
    run(&Architecture {
        isa,
        loaded: arch,
        pc,
        cut,
        selector,
        declarations,
    })
}

fn inventory(defs: &[Def<Name, B129>]) -> Result<HashMap<Name, IrType<Name>>, String> {
    let mut all = HashMap::new();
    for d in defs {
        if let Def::Register(id, ty, _) = d
            && all.insert(*id, ty.clone()).is_some()
        {
            return Err("duplicate Sail register declaration".into());
        }
    }
    Ok(all)
}

impl Architecture<'_> {
    pub fn declarations(&self) -> &Arc<Declarations> {
        &self.declarations
    }

    pub(super) fn with_image<T>(
        &self,
        image: &image::Image,
        binding: &Binding,
        limits: &Limits,
        concrete: Option<&BTreeMap<String, u64>>,
        run: impl for<'ir> FnOnce(
            &State<'ir>,
            &Inputs,
            u64,
            Name,
            local::MachineState<'ir>,
            &'ir local::blocks::Bodies,
        ) -> Result<T, String>,
    ) -> Result<T, String> {
        if self.isa != binding.isa {
            return Err("program ISA differs from the prepared model".into());
        }
        let bodies =
            local::blocks::Bodies::new(image, self.cut, self.selector, self.declarations.clone());
        initialize_image(self, &bodies, image, binding, limits, concrete, run)
    }
}
