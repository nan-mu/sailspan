use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    fs::{self, File},
    io::Write,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
};

mod check;
mod exb2;
#[cfg(test)]
#[path = "../guest_bounds.rs"]
mod guest_bounds;
mod leaves;
mod mi;
mod runner;
mod sweep;
mod trace;
mod tx;

fn digest(data: &[u8]) -> String {
    hex::encode(Sha256::digest(data))
}
fn read(path: impl AsRef<Path>) -> Result<Vec<u8>> {
    let p = path.as_ref();
    fs::read(p).with_context(|| p.display().to_string())
}
fn hash(path: impl AsRef<Path>) -> Result<String> {
    Ok(digest(&read(path)?))
}
fn load(path: impl AsRef<Path>) -> Result<Json> {
    let p = path.as_ref();
    serde_json::from_slice(&read(p)?).with_context(|| p.display().to_string())
}
fn create(path: &Path) -> Result<File> {
    File::create_new(path).with_context(|| format!("creating {}", path.display()))
}
fn save(path: &Path, value: &Json) -> Result<()> {
    create(path)?.write_all(&serde_json::to_vec_pretty(value)?)?;
    Ok(())
}
fn num(v: &Json) -> Result<u64> {
    v.as_u64()
        .with_context(|| format!("expected unsigned integer, got {v}"))
}
fn array(v: &Json) -> Result<&[Json]> {
    v.as_array().context("expected array").map(Vec::as_slice)
}
fn string(v: &Json) -> Result<&str> {
    v.as_str().context("expected string")
}
fn default_num(v: &Json, k: &str, default: u64) -> Result<u64> {
    v.get(k).map(num).unwrap_or(Ok(default))
}
fn code_base(doc: &Json) -> Result<u64> {
    default_num(&doc["binding"], "code_base", 0)
}
fn le(data: &[u8]) -> Result<u64> {
    ensure!(data.len() <= 8);
    let mut buf = [0; 8];
    buf[..data.len()].copy_from_slice(data);
    Ok(u64::from_le_bytes(buf))
}
fn indexed(doc: &Json, i: usize) -> Result<&Json> {
    array(&doc["paths"])?.get(i).context("invalid path index")
}
type Site = (u64, u64, String);
fn site(s: &Json) -> Result<Site> {
    Ok((
        num(&s["pc"])?,
        num(&s["ordinal"])?,
        string(&s["kind"])?.into(),
    ))
}
fn ensure_name(pair: &str) -> Result<()> {
    ensure!(
        !pair.is_empty()
            && pair
                .bytes()
                .all(|x| x.is_ascii_alphanumeric() || matches!(x, b'_' | b'-')),
        "invalid pair {pair}"
    );
    Ok(())
}
fn execute(cmd: &mut Command) -> Result<()> {
    let status = cmd.status().with_context(|| format!("starting {cmd:?}"))?;
    ensure!(status.success(), "{cmd:?} exited with {status}");
    Ok(())
}
fn output_dir() -> Result<PathBuf> {
    env::var_os("SAILSPAN_QEMU_OUT")
        .filter(|path| !path.is_empty())
        .map(PathBuf::from)
        .context("set SAILSPAN_QEMU_OUT to the QEMU evidence directory")
}
fn main() -> Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let args = args.iter().map(String::as_str).collect::<Vec<_>>();
    match args.as_slice() {
        ["setup"] => runner::setup(&output_dir()?),
        ["build", xpost] => runner::build(&output_dir()?, Path::new(xpost)),
        ["run", root, pair] => trace::run(Path::new(root), &output_dir()?, pair, 0),
        ["run", root, pair, i] => trace::run(Path::new(root), &output_dir()?, pair, i.parse()?),
        ["check", prefix, i] => {
            check::files(Path::new(prefix), i.parse()?, true)?;
            Ok(())
        }
        ["sweep", root, csv, seed, names @ ..] => sweep::sweep(
            &output_dir()?,
            Path::new(root),
            Path::new(csv),
            seed.parse()?,
            names,
        ),
        ["infer-batch", root, csv, seed, names @ ..] => sweep::batch(
            &output_dir()?,
            Path::new(root),
            Path::new(csv),
            seed.parse()?,
            names,
        ),
        ["coverage", root, csv] => sweep::coverage(&output_dir()?, Path::new(root), Path::new(csv)),
        ["replay-tx", root, archive, dest] => {
            tx::replay(Path::new(root), Path::new(archive), Path::new(dest))
        }
        ["audit-tx", archive, dest] => {
            tx::audit(Path::new(archive), Path::new(dest), trace::LogFormat::Mi)
        }
        ["audit-tx-legacy", archive, dest] => tx::audit(
            Path::new(archive),
            Path::new(dest),
            trace::LogFormat::Unversioned,
        ),
        ["leaves", "--fixture", root, names @ ..] => {
            leaves::run(&output_dir()?, Path::new(root), names, true)
        }
        ["leaves", root, names @ ..] => leaves::run(&output_dir()?, Path::new(root), names, false),
        ["exb2", root, names @ ..] => leaves::exb2_run(&output_dir()?, Path::new(root), names),
        ["exb2-all", root, xpost, dir] => {
            runner::exb2_all(Path::new(root), Path::new(xpost), Path::new(dir))
        }
        ["audit-exb2", dir] => leaves::exb2_report(Path::new(dir)),
        ["leaf-report", dir] => leaves::report(Path::new(dir)),
        ["audit-leaves", dir, names @ ..] => leaves::audit(Path::new(dir), names, false),
        ["audit-leaves-legacy", dir, names @ ..] => leaves::audit(Path::new(dir), names, true),
        ["all-leaves", root, csv, xpost, dest] => runner::all(root, csv, xpost, Path::new(dest)),
        _ => bail!("expected a QEMU subcommand and arguments (see tools/qemu/README.md)"),
    }
}
