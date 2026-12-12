use anyhow::{Result, anyhow};
use sailspan::rv32::{self, Binding, Isa, Limits};
use serde::Deserialize;
use std::{collections::BTreeMap, env, fs, io};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Config {
    binding: Binding,
    #[serde(default)]
    limits: Limits,
    #[serde(default)]
    pins: BTreeMap<String, u64>,
}

fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let mut config = Config {
        binding: Binding::new(Isa::Rv32, "0".into()),
        limits: Limits::default(),
        pins: BTreeMap::new(),
    };
    let machine = if let Some(path) = args.next() {
        fs::read(path)?
    } else {
        config.limits.packet_capacity = 0;
        config.limits.parameters.insert("value".into(), 32);
        config
            .binding
            .parameter_registers
            .insert("value".into(), 11);
        // c.li a0,3 / mul a0,a0,a1 / beq a0,zero,+6 / c.addi a0,1 / c.jr ra
        vec![
            0x0d, 0x45, 0x33, 0x05, 0xb5, 0x02, 0x63, 0x03, 0x05, 0x00, 0x05, 0x05, 0x82, 0x80,
        ]
    };
    let layout = args
        .next()
        .filter(|path| path != "-")
        .map(fs::read_to_string)
        .transpose()?;
    if let Some(path) = args.next() {
        config = serde_json::from_slice(&fs::read(path)?)?;
    }
    if args.next().is_some() {
        anyhow::bail!("usage: rv32_trace [IMAGE [LAYOUT|- [CONFIG]]]");
    }
    let trace = rv32::run(
        &machine,
        layout.as_deref(),
        &config.binding,
        &config.limits,
        &config.pins,
    )
    .map_err(|e| anyhow!("{e}"))?;
    serde_json::to_writer_pretty(io::stdout().lock(), &trace)?;
    Ok(())
}
