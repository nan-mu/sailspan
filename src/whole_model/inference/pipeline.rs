//! Keep the initialized Sail frame in scope through forward inference. Only
//! the owned graph, relations and forest cross the boundary to observation queries.
use super::*;

/// Compiled segments and control steps before graph construction.
pub struct XdpSources<'ir, 'run> {
    nodes: SourceNodes,
    program: LocalProgram,
    execution: Execution<'ir, 'run>,
}

/// The structural graph paired with the exact relations it indexes.
pub struct XdpPlan<'ir, 'run> {
    graph: SourceGraph,
    program: LocalProgram,
    execution: Execution<'ir, 'run>,
}

pub(super) struct Execution<'ir, 'run> {
    pub entities: &'run Entities,
    pub evaluator: Evaluator<'ir, 'run>,
    pub initial: MachineState<'ir>,
    pub original: BTreeMap<String, Value>,
    pub limits: &'run Limits,
}

/// Completed forward traversal. No live evaluator or machine input remains.
pub struct ForwardInference {
    graph: SourceGraph,
    pub(super) forest: Forest,
}

impl<'ir, 'run> XdpSources<'ir, 'run> {
    pub fn nodes(&self) -> &SourceNodes {
        &self.nodes
    }

    pub fn program(&self) -> &LocalProgram {
        &self.program
    }

    /// Keep the static artifacts without running forward inference.
    pub fn into_parts(self) -> (SourceNodes, LocalProgram) {
        (self.nodes, self.program)
    }

    /// Connect existing nodes and indexes their candidates.
    pub fn build_graph(self) -> XdpPlan<'ir, 'run> {
        XdpPlan {
            graph: self.nodes.into_graph(),
            program: self.program,
            execution: self.execution,
        }
    }
}

impl XdpPlan<'_, '_> {
    pub fn graph(&self) -> &SourceGraph {
        &self.graph
    }

    pub fn program(&self) -> &LocalProgram {
        &self.program
    }

    /// Apply the compiled relations to each feasible arrival.
    pub fn infer(self) -> Result<ForwardInference, String> {
        let forest = evaluate(&self.graph, self.program, self.execution)?;
        Ok(ForwardInference {
            graph: self.graph,
            forest,
        })
    }
}

impl ForwardInference {
    pub fn graph(&self) -> &SourceGraph {
        &self.graph
    }

    pub fn forest(&self) -> &Forest {
        &self.forest
    }

    /// Index actual prefixes, including those before a stop.
    pub fn finish(self) -> Inference {
        let Self { graph, forest } = self;
        let trees = forest.input_trees();
        let faults = forest
            .instances
            .iter()
            .enumerate()
            .filter_map(|(id, node)| node.fault.as_ref().map(|_| id))
            .collect();
        let pending = (0..forest.pending.len()).collect();
        Inference {
            graph,
            forest,
            trees,
            pending,
            faults,
        }
    }
}

/// Analyze one linked eBPF object and deliver all observation trees.
pub fn analyze_xdp(
    machine: &[u8],
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
) -> Result<Inference, String> {
    let forward = with_xdp_sources(machine, limits, pins, |sources| {
        sources.build_graph().infer()
    })?;
    Ok(forward.finish())
}

/// Run the same linked eBPF semantics on a portable interpreter stream.
/// The supplied layout is mandatory and validates the code extent, entry
/// and any map-index relocation. It does not model an interpreter watchdog.
pub fn analyze_portable(
    machine: &[u8],
    layout: &str,
    binding: &Binding,
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
) -> Result<Inference, String> {
    if !matches!(binding.isa, crate::whole_model::Isa::Ebpf) {
        return Err("eBPF stream requires an eBPF binding".into());
    }
    if limits.packet_capacity > MAX_PACKET_LENGTH {
        return Err("packet capacity exceeds the Sail model".into());
    }
    std::panic::catch_unwind(|| {
        let image = checked_image(machine, binding, limits, Some(layout))?;
        with_linked(&image, binding, limits, pins, |execution| {
            Ok(execution.compile()?.build_graph().infer()?.finish())
        })
    })
    .map_err(panic_detail)?
}

/// Decode the object and compile its native relations once.
/// The callback can inspect each stage or return the owned [ForwardInference]
/// to build trees after the Sail environment has gone out of scope.
pub fn with_xdp_sources<T>(
    machine: &[u8],
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
    run: impl FnOnce(XdpSources<'_, '_>) -> Result<T, String> + std::panic::UnwindSafe,
) -> Result<T, String> {
    std::panic::catch_unwind(|| {
        let (binding, limits, image) = load(machine, limits)?;
        with_linked(&image, &binding, &limits, pins, |execution| {
            run(execution.compile()?)
        })
    })
    .map_err(panic_detail)?
}

fn with_linked<T>(
    image: &Image,
    binding: &Binding,
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
    run: impl FnOnce(Execution<'_, '_>) -> Result<T, String>,
) -> Result<T, String> {
    with_initial(
        ebpf::IR,
        image,
        binding,
        limits,
        pins,
        InitialMode::VectorBranches,
        |shared, original, isa, pc, state| {
            from_entry(
                image, binding, limits, pins, shared, original, isa, pc, state, run,
            )
        },
    )
}

impl<'ir, 'run> Execution<'ir, 'run> {
    pub(super) fn compile(self) -> Result<XdpSources<'ir, 'run>, String> {
        let nodes = SourceNodes::decode(self.evaluator.image);
        let program = LocalProgram::compile_parts(
            &nodes.sources,
            &nodes.migrations,
            &self.evaluator,
            &self.initial.frame,
        )?;
        Ok(XdpSources {
            nodes,
            program,
            execution: self,
        })
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn from_entry<'a, T>(
    image: &Image,
    binding: &Binding,
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
    shared: &State<'a>,
    original: &crate::relation::Inputs,
    isa: u64,
    pc: isla_lib::ir::Name,
    mut state: MachineState<'a>,
    run: impl FnOnce(Execution<'a, '_>) -> Result<T, String>,
) -> Result<T, String> {
    let logical_inputs = inputs(limits);
    let original = logical_inputs
        .iter()
        .map(|input| {
            let value = pins
                .and_then(|pins| pins.get(&input.name))
                .map(|&value| bv(value, input.width))
                .unwrap_or_else(|| Value::Symbolic(original[&input.name]));
            (input.name.clone(), value)
        })
        .collect();
    state.provenance = Some(ebpf::Registers::entry(image, binding, limits.map.as_ref()));
    let entities = Entities::new(shared, &graph::XDP_INTERFACE)?;
    let evaluator = Evaluator {
        shared,
        image,
        isa,
        pc,
        events: None,
        packet: None,
        inference_interface: Some(&entities),
        task: TaskState::new().with_zero_announce_exit(false),
        remaining_expansions: limits.max_paths,
    };
    run(Execution {
        entities: &entities,
        evaluator,
        initial: state,
        original,
        limits,
    })
}

#[cfg(test)]
pub(super) fn analyze_linked(
    graph: &SourceGraph,
    image: &Image,
    binding: &Binding,
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
) -> Result<Forest, String> {
    with_linked(image, binding, limits, pins, |execution| {
        let program = LocalProgram::compile(graph, &execution.evaluator, &execution.initial.frame)?;
        evaluate(graph, program, execution)
    })
}
