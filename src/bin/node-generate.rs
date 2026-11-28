use anyhow::{Context, Result, bail};
use sailspan::{Source, disassemble, write_artifacts};
use std::{fs, path::Path};

fn main() -> Result<()> {
    let args = std::env::args_os().skip(1).collect::<Vec<_>>();
    let [object, output] = args.as_slice() else {
        bail!("usage: node-generate <ebpf-object> <output-directory>");
    };
    let bytes = fs::read(object).context("read eBPF Object")?;
    let table = disassemble(&bytes, Source::Object)?;
    let artifact = write_artifacts(Path::new(output), &table)?;
    println!(
        "{} instructions, {} nodes, {} boundaries",
        table.instructions.len(),
        artifact.nodes.len(),
        artifact.boundaries.len()
    );
    Ok(())
}
