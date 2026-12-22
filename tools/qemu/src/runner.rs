use super::*;

fn hook(src: &str) -> Result<String> {
    let needle = "        if !host.step() {";
    ensure!(
        src.matches(needle).count() == 1,
        "expected one dispatch hook"
    );
    Ok(src.replace(
        needle,
        &format!(
            r#"        unsafe extern "C" {{ fn observe(pc: usize, regs: *const u64); }}
        unsafe {{ observe(insn_ptr * 8, reg.as_ptr()); }}
{needle}"#
        ),
    ))
}

pub fn build(out: &Path, xpost: &Path) -> Result<()> {
    fs::create_dir_all(out)?;
    let dir = tempfile::Builder::new()
        .prefix("guest.")
        .tempdir_in(out)?
        .keep();
    fs::create_dir(dir.join("src"))?;
    fs::create_dir(dir.join("rbpf"))?;
    fs::copy(xpost.join("Cargo.lock"), dir.join("Cargo.lock"))?;
    fs::copy("tools/qemu/guest.rs", dir.join("src/main.rs"))?;
    fs::copy(
        "tools/qemu/guest_bounds.rs",
        dir.join("src/guest_bounds.rs"),
    )?;
    let mut cp = Command::new("cp");
    cp.arg("-R");
    for file in ["examples", "README.md", "src", "Cargo.toml"] {
        cp.arg(xpost.join("rbpf").join(file));
    }
    execute(cp.arg(dir.join("rbpf")))?;
    execute(
        Command::new("git")
            .arg("-C")
            .arg(xpost)
            .args(["rev-parse", "HEAD"])
            .stdout(create(&dir.join("xpost-revision"))?),
    )?;
    let path = dir.join("rbpf/src/interpreter.rs");
    let source = fs::read_to_string(&path)?;
    fs::write(
        dir.join("interpreter.sha256"),
        format!("{}  {}\n", digest(source.as_bytes()), path.display()),
    )?;
    fs::write(path, hook(&source)?)?;
    fs::write(
        dir.join("Cargo.toml"),
        r#"[workspace]
exclude=["rbpf"]
[package]
name="guest"
version="0.1.0"
edition="2024"
[dependencies]
rbpf={path="rbpf",default-features=false,features=["mcu"]}
"#,
    )?;
    fs::write(dir.join("guest.ld"), include_str!("../guest.ld"))?;
    execute(
        Command::new("cargo")
            .current_dir(&dir)
            .env_remove("CARGO_TARGET_DIR")
            .env(
                "RUSTFLAGS",
                "--cfg portable_atomic_unsafe_assume_single_core",
            )
            .args([
                "rustc",
                "--offline",
                "--release",
                "--target",
                "riscv32imc-unknown-none-elf",
                "-p",
                "guest",
                "--",
                "-C",
                "link-arg=-Tguest.ld",
            ]),
    )?;
    let elf = read(dir.join("target/riscv32imc-unknown-none-elf/release/guest"))?;
    create(&out.join("guest.elf"))?.write_all(&elf)?;
    Ok(())
}

fn start(out: &Path, name: &str) -> Result<()> {
    fs::create_dir_all(out)?;
    ensure!(
        !out.join("container").exists() && !out.join("setup.log").exists(),
        "used output directory"
    );
    let mount = format!("{}:/evidence", out.canonicalize()?.display());
    execute(Command::new("docker").args([
        "run",
        "-d",
        "--name",
        name,
        "-v",
        &mount,
        "debian:bookworm-slim",
        "sleep",
        "infinity",
    ]))
}
fn logged(cmd: &mut Command, path: &Path) -> Result<()> {
    let file = create(path)?;
    execute(cmd.stdout(file.try_clone()?).stderr(file))
}
fn prepare(out: &Path, name: &str) -> Result<()> {
    let log = create(&out.join("setup.log"))?;
    for args in [
        &["apt-get", "update"][..],
        &[
            "apt-get",
            "install",
            "-y",
            "--no-install-recommends",
            "qemu-system-misc",
            "gdb-multiarch",
        ],
        &["qemu-system-riscv32", "--version"],
        &["gdb-multiarch", "--version"],
    ] {
        execute(
            Command::new("docker")
                .args(["exec", "-e", "DEBIAN_FRONTEND=noninteractive", name])
                .args(args)
                .stdout(log.try_clone()?)
                .stderr(log.try_clone()?),
        )?;
    }
    writeln!(create(&out.join("container"))?, "{name}")?;
    Ok(())
}
fn remove(name: &str) -> Result<()> {
    execute(Command::new("docker").args(["rm", "-f", name]))
}
pub fn setup(out: &Path) -> Result<()> {
    let name = env::var("SAILSPAN_QEMU_CONTAINER")
        .unwrap_or_else(|_| format!("sailspan-qemu-{}", std::process::id()));
    start(out, &name)?;
    if let Err(e) = prepare(out, &name) {
        remove(&name)?;
        return Err(e);
    }
    Ok(())
}
pub fn with_container<T>(out: &Path, name: &str, run: impl FnOnce() -> Result<T>) -> Result<T> {
    start(out, name)?;
    let result = prepare(out, name).and_then(|_| run());
    let cleanup = remove(name);
    let value = result?;
    cleanup?;
    Ok(value)
}
pub fn all(root: &str, csv: &str, xpost: &str, out: &Path) -> Result<()> {
    fs::create_dir(out)?;
    let inventory = out.join("stage1-results39.csv");
    fs::copy(csv, &inventory)?;
    logged(
        Command::new("cargo").args([
            "test",
            "--locked",
            "--offline",
            "--manifest-path",
            "tools/qemu/Cargo.toml",
        ]),
        &out.join("controls.log"),
    )?;
    logged(
        Command::new("cargo").args([
            "build",
            "--release",
            "--locked",
            "--offline",
            "--example",
            "qemu_paths",
        ]),
        &out.join("build.log"),
    )?;
    let driver = || -> Result<Command> {
        let mut cmd = Command::new(env::current_exe()?);
        cmd.env("SAILSPAN_QEMU_OUT", out);
        Ok(cmd)
    };
    logged(driver()?.args(["build", xpost]), &out.join("guest.log"))?;
    with_container(
        out,
        &format!("sailspan-leaves-{}", std::process::id()),
        || {
            logged(
                Command::new("cargo")
                    .env("SAILSPAN_QEMU_OUT", out)
                    .env("SAILSPAN_QEMU_DRIVER", env::current_exe()?)
                    .args([
                        "test",
                        "--locked",
                        "--offline",
                        "--test",
                        "rv32_forest",
                        "--test",
                        "t01",
                        "--",
                        "qemu_all_",
                        "--ignored",
                        "--nocapture",
                        "--test-threads=1",
                    ]),
                &out.join("fixtures.log"),
            )?;
            logged(
                driver()?
                    .env("SAILSPAN_ALL_LEAVES", "1")
                    .args(["infer-batch", root])
                    .arg(inventory)
                    .arg("42"),
                &out.join("infer.log"),
            )?;
            logged(
                driver()?.args(["leaves", root, "--all"]),
                &out.join("replay.log"),
            )?;
            leaves::report(out)
        },
    )
}
#[test]
fn unique_hook() {
    let s = "        if !host.step() {";
    assert!(hook("").is_err());
    assert!(hook(&s.repeat(2)).is_err());
    assert!(
        hook(s)
            .unwrap()
            .contains("observe(insn_ptr * 8, reg.as_ptr());")
    );
}

// Keep inference and debugger lifetimes separate. Only one QEMU instance
// can use the container's loopback stub at a time.
pub fn exb2_all(root: &Path, xpost: &Path, out: &Path) -> Result<()> {
    fs::create_dir(out)?;
    logged(
        Command::new("cargo").args([
            "build",
            "--release",
            "--locked",
            "--offline",
            "--example",
            "qemu_paths",
        ]),
        &out.join("build.log"),
    )?;
    build(out, xpost)?;
    let mut pairs = Vec::new();
    for mode in leaves::MODES {
        for program in leaves::PROGRAMS {
            let pair = format!("{program}-{mode}");
            let status = sweep::infer(
                root,
                out,
                &pair,
                exb2::LENGTH as u64,
                &["42", "--all-leaves", "--exb2"],
            )?
            .wait()?;
            ensure!(status.success(), "{pair} inference failed");
            pairs.push(pair);
        }
    }
    let names = pairs.iter().map(String::as_str).collect::<Vec<_>>();
    with_container(
        out,
        &format!("sailspan-exb2-{}", std::process::id()),
        || leaves::exb2_run(out, root, &names),
    )?;
    leaves::exb2_report(out)
}
