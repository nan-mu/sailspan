use object::{Object, ObjectSection};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn object(args: &[&str], source: &str) -> Vec<u8> {
    let mut assembler = Command::new("llvm-mc")
        .args(args)
        .arg("-filetype=obj")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("install LLVM with the requested target");
    writeln!(assembler.stdin.take().unwrap(), "{source}").unwrap();
    let output = assembler.wait_with_output().unwrap();
    assert!(output.status.success());
    output.stdout
}

pub fn assemble(source: &str) -> Vec<u8> {
    let bytes = object(
        &["-triple=riscv32", "-mattr=+m,+c"],
        &format!(".option norelax\n.option norvc\n{source}"),
    );
    let elf = object::File::parse(bytes.as_slice()).unwrap();
    let code = elf.section_by_name(".text").unwrap();
    assert!(code.relocations().next().is_none());
    code.data().unwrap().to_vec()
}

#[allow(dead_code)]
pub fn xdp(source: &str) -> Vec<u8> {
    object(
        &["-triple=bpfel"],
        &format!(
            r#"
    .section xdp, "ax", @progbits
    .globl entry
    .type entry,@function
entry:
    {source}
    .size entry, .-entry
    "#
        ),
    )
}
