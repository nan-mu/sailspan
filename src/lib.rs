mod artifact;
mod ebpf;
mod elf;
pub mod evaluation;
mod nodes;
mod release;

#[cfg(test)]
mod test_support;

pub use artifact::{
    Addend, Boundary, BoundaryKind, Entry, Flow, Instruction, InstructionTable, Node, NodeArtifact,
    ProgramSection, Relocation, Source, Symbol, read_artifacts, write_artifacts,
};
pub use elf::disassemble;
pub use nodes::generate_nodes;
pub use release::{FIREWALL, ReleaseInput};

fn sha256(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    format!("{:x}", Sha256::digest(bytes))
}
