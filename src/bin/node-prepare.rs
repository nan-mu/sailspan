use anyhow::{Context, Result, bail};
use sailspan::prepare_node;
use std::path::Path;

fn main() -> Result<()> {
    let args = std::env::args_os().skip(1).collect::<Vec<_>>();
    let [object, table, nodes, node_id, output] = args.as_slice() else {
        bail!(
            "usage: node-prepare <object> <instruction-table> <node-artifact> <node-id> <output>"
        );
    };
    prepare_node(
        Path::new(object),
        Path::new(table),
        Path::new(nodes),
        node_id.to_str().context("Node ID must be UTF-8")?,
        Path::new(output),
    )
}
