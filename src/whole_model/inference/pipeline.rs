//! Keep the initialized Sail frame in scope through forward inference. Only
//! the owned graph, relations and forest cross the boundary to observation queries.
use super::*;

#[cfg(test)]
#[path = "formal_tests.rs"]
mod formal_tests;
#[cfg(test)]
#[path = "reuse_tests.rs"]
mod reuse_tests;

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

    /// Materialize every eligible step, including statically unreachable ones.
    /// Both publication and graph construction do this automatically.
    pub fn compile_all(&mut self) {
        self.compile_reporting(|_| {});
    }

    /// Receive per-segment boundaries and durations on this ordinary
    /// preparation pass. Already prepared relations require no work.
    pub fn compile_reporting(&mut self, mut notify: impl FnMut(PreparationEvent)) {
        self.program.prepare_all(
            &self.nodes.migrations,
            &self.execution.evaluator,
            &mut notify,
        );
    }

    /// Keep the static artifacts without running forward inference.
    pub fn into_parts(mut self) -> (SourceNodes, LocalProgram) {
        self.compile_all();
        (self.nodes, self.program)
    }

    /// Connect existing nodes and indexes their candidates.
    pub fn build_graph(mut self) -> XdpPlan<'ir, 'run> {
        self.compile_all();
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
        self.program.require_prepared()?;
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

/// Obtain the static graph without evaluating local execution relations.
/// The layout and binding have the same meaning as in [infer].
pub fn source_graph(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
) -> Result<SourceGraph, String> {
    std::panic::catch_unwind(|| {
        let image = checked_image(machine, binding, limits, layout)?;
        decode_linked(&image, binding, limits)
    })
    .map_err(panic_detail)?
}

pub(super) fn decode_linked(
    image: &Image,
    binding: &Binding,
    limits: &Limits,
) -> Result<SourceGraph, String> {
    with_linked(image, binding, limits, None, |execution| {
        Ok(execution.decode()?.into_graph())
    })
}

/// Decode one linked machine. The Sail binding selects the model at
/// initialization only. Each invocation owns its local symbol namespace.
pub fn with_sources<T>(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
    pins: Option<&BTreeMap<String, u64>>,
    run: impl FnOnce(XdpSources<'_, '_>) -> Result<T, String>,
) -> Result<T, String> {
    if limits.packet_capacity > MAX_PACKET_LENGTH {
        return Err("packet capacity exceeds the Sail model".into());
    }
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let image = checked_image(machine, binding, limits, layout)?;
        with_linked(&image, binding, limits, pins, |execution| {
            run(execution.compile()?)
        })
    }))
    .map_err(panic_detail)?
}

impl crate::whole_model::Architecture<'_> {
    /// Reuse the checked architecture across independent program images.
    /// Only model definitions and their access rules survive between calls.
    pub fn with_sources<T>(
        &self,
        machine: &[u8],
        layout: Option<&str>,
        binding: &Binding,
        limits: &Limits,
        pins: Option<&BTreeMap<String, u64>>,
        run: impl FnOnce(XdpSources<'_, '_>) -> Result<T, String>,
    ) -> Result<T, String> {
        if limits.packet_capacity > MAX_PACKET_LENGTH {
            return Err("packet capacity exceeds the Sail model".into());
        }
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let image = checked_image(machine, binding, limits, layout)?;
            self.with_image(
                &image,
                binding,
                limits,
                pins,
                |shared, original, isa, pc, state, bodies| {
                    from_entry(
                        &image,
                        binding,
                        limits,
                        pins,
                        shared,
                        original,
                        isa,
                        pc,
                        state,
                        bodies,
                        |execution| run(execution.compile()?),
                    )
                },
            )
        }))
        .map_err(panic_detail)?
    }
}

/// Analyze either model with precisely the same graph, frontier, relation
/// composition and observation index. No ISA-specific result is produced.
pub fn infer(
    machine: &[u8],
    layout: Option<&str>,
    binding: &Binding,
    limits: &Limits,
    pins: &BTreeMap<String, u64>,
) -> Result<Inference, String> {
    with_sources(machine, layout, binding, limits, Some(pins), |sources| {
        Ok(sources.build_graph().infer()?.finish())
    })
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

/// Decode the object. Use [XdpSources::compile_all] for all native relations.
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
        image,
        binding,
        limits,
        pins,
        |shared, original, isa, pc, state, bodies| {
            from_entry(
                image, binding, limits, pins, shared, original, isa, pc, state, bodies, run,
            )
        },
    )
}

impl<'ir, 'run> Execution<'ir, 'run> {
    fn decode(&self) -> Result<SourceNodes, String> {
        SourceNodes::decode(
            self.evaluator.image,
            self.evaluator.abi.interface(),
            self.evaluator.shared,
            self.evaluator.declarations.clone(),
            &self.initial.frame,
            self.initial.checkpoint(),
        )
    }
    pub(super) fn compile(self) -> Result<XdpSources<'ir, 'run>, String> {
        let nodes = self.decode()?;
        let program =
            LocalProgram::compile_parts(&nodes.sources, &nodes.migrations, &self.evaluator)?;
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
    bodies: &'a super::super::blocks::Bodies,
    run: impl FnOnce(Execution<'a, '_>) -> Result<T, String>,
) -> Result<T, String> {
    let abi = super::super::abi::Abi::link(
        image,
        binding,
        limits,
        shared,
        original,
        &mut state,
        bodies.declarations.checked()?,
    )?;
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
    let entities = Entities::new(shared, abi.interface(), bodies.declarations.checked()?)?;
    let evaluator = Evaluator {
        declarations: Arc::clone(&bodies.declarations),
        bodies,
        abi,
        shared,
        image,
        isa,
        pc,
        inference_interface: &entities,
        task: TaskState::new().with_zero_announce_exit(false),
    };
    run(Execution {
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
        let program = LocalProgram::compile(graph, &execution.evaluator)?;
        evaluate(graph, program, execution)
    })
}

impl Forest {
    /// A pending location is a file offset, while the linked graph and
    /// the eBPF observation keys use section-relative instruction PCs.
    pub(super) fn with_targets(mut self, graph: &SourceGraph) -> Self {
        let program = &self.program;
        let steps = program
            .sources
            .values()
            .flat_map(|s| &s.factors)
            .chain(program.migrations.values());
        let positions: BTreeMap<_, _> = steps
            .clone()
            .map(|s| (s.instruction.file_offset, s.instruction.pc))
            .collect();
        let exits = graph
            .sources
            .values()
            .flat_map(|s| &s.candidates)
            .filter(|c| c.finish)
            .map(|c| ObservationKey {
                pc: c.pc,
                ordinal: 0,
                kind: "finish",
            });
        self.targets = observation::Targets::collect(
            self.pending.iter().enumerate().map(|(id, p)| {
                let start = match p.edge {
                    Some(e) => e.target,
                    None => positions.get(&p.location).copied(),
                };
                (id, start)
            }),
            graph
                .sources
                .values()
                .map(|s| (s.ir.iter().map(|i| i.pc), s.exits.as_slice())),
            graph
                .migrations
                .iter()
                .map(|(&pc, m)| (pc, m.edges.as_slice())),
            exits.clone().map(|c| (c.pc, c)).chain(
                program
                    .sources
                    .values()
                    .flat_map(|s| s.observation_candidates())
                    .map(|c| {
                        let pc = c.choice.pc;
                        (
                            pc,
                            ObservationKey {
                                pc,
                                ordinal: c.observation.ordinal,
                                kind: c.observation.kind,
                            },
                        )
                    }),
            ),
            steps
                .filter(|s| s.unresolved.is_some())
                .map(|s| s.instruction.pc),
        );
        for site in exits {
            self.targets.register(site);
        }
        self
    }
}
