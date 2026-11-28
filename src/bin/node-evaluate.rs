use anyhow::{Result, bail};
use sailspan::evaluation::{EvaluationTools, evaluate_nodes};
use std::path::Path;

fn main() -> Result<()> {
    let args = std::env::args_os().skip(1).collect::<Vec<_>>();
    let [
        object,
        table,
        nodes,
        output,
        footprint,
        ir,
        config,
        composer,
        solver,
    ] = args.as_slice()
    else {
        bail!(
            "usage: node-evaluate <ebpf-object> <instruction-table> <node-artifact> <output-directory> \
             <isla-footprint> <model.ir> <isa-config> <itl-composer> <z3>"
        );
    };
    let tools = EvaluationTools {
        footprint: Path::new(footprint),
        ir: Path::new(ir),
        config: Path::new(config),
        composer: Path::new(composer),
        solver: Path::new(solver),
    };
    let run = evaluate_nodes(
        Path::new(object),
        Path::new(table),
        Path::new(nodes),
        Path::new(output),
        &tools,
    )?;
    println!("evaluated {} Nodes", run.nodes.len());
    Ok(())
}
