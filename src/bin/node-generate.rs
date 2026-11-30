use anyhow::{Context, Result, bail};
use sailspan::{Source, disassemble, invalidate_output, write_artifact_files};
use std::{fs, path::Path};

fn main() -> Result<()> {
    let args = std::env::args_os().skip(1).collect::<Vec<_>>();
    let [object, table, nodes] = args.as_slice() else {
        bail!("usage: node-generate <ebpf-object> <instruction-table> <node-artifact>");
    };
    let (object, table, nodes) = (Path::new(object), Path::new(table), Path::new(nodes));
    invalidate_output(nodes, &[object, table])?;
    invalidate_output(table, &[object, nodes])?;
    let bytes = fs::read(object).context("read eBPF Object")?;
    let instructions = disassemble(&bytes, Source::Object)?;
    let artifact = write_artifact_files(table, nodes, &instructions)?;
    println!(
        "{} instructions, {} nodes, {} boundaries",
        instructions.instructions.len(),
        artifact.nodes.len(),
        artifact.boundaries.len()
    );
    Ok(())
}
