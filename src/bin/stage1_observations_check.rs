use anyhow::{Context, Result, ensure};
use serde::{Deserialize, de::DeserializeOwned};
use sha2::{Digest, Sha256};
use std::{
    collections::{HashMap, HashSet},
    env, fs,
    path::Path,
};

const MODES: [&str; 3] = ["ebpf", "jit", "llvm-aot"];
const HERE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/docs/stage1-observations");
#[derive(Deserialize)]
struct Input {
    program: String,
    mode: String,
    source_sha256: String,
    image_sha256: String,
    layout_sha256: String,
}
#[derive(Deserialize)]
struct Site {
    program: String,
    mode: String,
    packet_bytes: u64,
    kind: String,
    pc: usize,
    pc_hex: String,
    ordinal: u64,
    encoding: String,
}
#[derive(Deserialize)]
struct Tree {
    program: String,
    mode: String,
    packet_bytes: u64,
    kind: String,
    count: usize,
    pc_ordinal: String,
    leaves_cases: String,
}
fn read<T: DeserializeOwned>(dir: &Path, name: &str) -> Result<Vec<T>> {
    let path = dir.join(name);
    let mut csv = csv::Reader::from_path(&path).with_context(|| path.display().to_string())?;
    let headers = csv.headers()?;
    ensure!(
        headers.iter().all(|h| !h.is_empty())
            && headers.iter().collect::<HashSet<_>>().len() == headers.len(),
        "invalid headers in {name}"
    );
    csv.deserialize()
        .collect::<csv::Result<_>>()
        .with_context(|| format!("invalid {name}"))
}
fn pair(s: &str) -> Result<(usize, u64)> {
    let (a, b) = s
        .split_once(':')
        .context("expected two colon-separated integers")?;
    Ok((a.parse()?, b.parse()?))
}
fn instruction(bin: &[u8], pc: usize, raw: &[u8]) -> Result<()> {
    ensure!(
        !raw.is_empty() && bin.get(pc..).and_then(|tail| tail.get(..raw.len())) == Some(raw),
        "instruction mismatch at {pc}"
    );
    Ok(())
}
fn inputs<'a>(
    images: &'a [Input],
    root: Option<&Path>,
) -> Result<HashMap<(&'a str, &'a str), Vec<u8>>> {
    let mut bins = HashMap::new();
    for r in images {
        let (p, m) = (r.program.as_str(), r.mode.as_str());
        ensure!(
            Path::new(p).file_name() == Some(p.as_ref()) && !p.is_empty() && MODES.contains(&m),
            "invalid image {p}/{m}"
        );
        let mut bin = Vec::new();
        for (path, hash) in [
            (format!("{p}/{p}.c"), &r.source_sha256),
            (format!("{p}/images/{m}.bin"), &r.image_sha256),
            (format!("{p}/images/{m}.json"), &r.layout_sha256),
        ] {
            ensure!(
                hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()),
                "invalid SHA-256 for {path}"
            );
            if let Some(root) = root {
                let data = fs::read(root.join(&path)).with_context(|| path.clone())?;
                ensure!(
                    format!("{:x}", Sha256::digest(&data)) == *hash,
                    "SHA-256 mismatch at {path}"
                );
                if path.ends_with(".bin") {
                    bin = data;
                }
            }
        }
        ensure!(
            bins.insert((p, m), bin).is_none(),
            "duplicate image {p}/{m}"
        );
    }
    ensure!(
        bins.len() == 39 && bins.keys().map(|k| k.0).collect::<HashSet<_>>().len() == 13,
        "expected 13 programs with three modes each"
    );
    Ok(bins)
}
fn check(dir: &Path, root: Option<&Path>) -> Result<[(usize, usize); 3]> {
    let images = read::<Input>(dir, "inputs.csv")?;
    let bins = inputs(&images, root)?;
    let sites = read::<Site>(dir, "sites.csv")?;
    let trees = read::<Tree>(dir, "trees.csv")?;
    let mut seen = HashSet::new();
    let mut expected = HashSet::new();
    for r in &sites {
        let image = (r.program.as_str(), r.mode.as_str());
        let bin = bins
            .get(&image)
            .with_context(|| format!("unknown image {image:?}"))?;
        seen.insert(image);
        let hex = r
            .pc_hex
            .strip_prefix("0x")
            .or_else(|| r.pc_hex.strip_prefix("0X"))
            .unwrap_or(&r.pc_hex);
        ensure!(
            usize::from_str_radix(hex, 16)? == r.pc,
            "PC mismatch for {image:?} at {}",
            r.pc
        );
        let raw = hex::decode(&r.encoding)?;
        ensure!(
            !raw.is_empty() && r.pc.checked_add(raw.len()).is_some(),
            "invalid instruction at {}",
            r.pc
        );
        if root.is_some() {
            instruction(bin, r.pc, &raw).with_context(|| format!("{image:?}"))?;
        }
        let key = (image, r.packet_bytes, r.kind.as_str(), r.pc, r.ordinal);
        ensure!(
            !r.kind.is_empty() && expected.insert(key),
            "invalid or duplicate site {key:?}"
        );
    }
    ensure!(seen.len() == bins.len(), "missing images in sites.csv");
    let mut actual = HashSet::new();
    for r in &trees {
        let image = (r.program.as_str(), r.mode.as_str());
        let pairs = r.pc_ordinal.split_whitespace();
        let shapes = r.leaves_cases.split_whitespace();
        ensure!(
            r.count > 0 && pairs.clone().count() == r.count && shapes.clone().count() == r.count,
            "count mismatch for {image:?}"
        );
        for (pos, shape) in pairs.zip(shapes) {
            let (leaves, cases) = pair(shape)?;
            ensure!(
                leaves > 0 && leaves as u64 <= cases,
                "invalid leaves/cases {shape}"
            );
            let (pc, ordinal) = pair(pos)?;
            let key = (image, r.packet_bytes, r.kind.as_str(), pc, ordinal);
            ensure!(
                expected.contains(&key) && actual.insert(key),
                "unexpected or duplicate tree {key:?}"
            );
        }
    }
    ensure!(
        actual.len() == expected.len(),
        "missing site {:?}",
        expected.difference(&actual).next()
    );
    Ok(MODES.map(|mode| {
        let keys = actual.iter().filter(|k| k.0.1 == mode);
        let pcs = keys
            .clone()
            .map(|&((p, _), _, _, pc, _)| (p, pc))
            .collect::<HashSet<_>>();
        (pcs.len(), keys.count())
    }))
}
fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let root = args.next();
    ensure!(
        args.next().is_none(),
        "usage: stage1_observations_check [artifacts-directory]"
    );
    let stats = check(Path::new(HERE), root.as_deref().map(Path::new))?;
    println!(
        "39 images, {} sites matched",
        stats.iter().map(|x| x.1).sum::<usize>()
    );
    for (mode, (pcs, sites)) in MODES.into_iter().zip(stats) {
        println!("{mode} {pcs} instruction PCs, {sites} sites");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn published_counts_and_numeric_keys() -> Result<()> {
        let dir = tempfile::tempdir()?;
        for name in ["inputs.csv", "sites.csv", "trees.csv"] {
            fs::copy(Path::new(HERE).join(name), dir.path().join(name))?;
        }
        let trees = dir.path().join("trees.csv");
        let original = fs::read_to_string(&trees)?;
        fs::write(&trees, original.replacen("8:0,1:1", "008:00,1:1", 1))?;
        assert_eq!(
            check(dir.path(), None)?,
            [(198, 201), (283, 286), (198, 201)]
        );
        for (from, to) in [
            ("pc_ordinal", "missing"),
            ("pc_ordinal", "count"),
            ("8:0,1:1", "8:0:1,1:1"),
            ("8:0,1:1", "8:0,1:1:1"),
            ("8:0,1:1", "8:0,2:1"),
            ("8:0,1:1", "8:0,0:1"),
            ("finish,1,8:0", "finish,2,8:0"),
            ("8:0,1:1", "8:-1,1:1"),
            ("8:0,1:1", "8:1,1:1"),
        ] {
            let changed = original.replacen(from, to, 1);
            assert_ne!(changed, original);
            fs::write(&trees, changed)?;
            assert!(check(dir.path(), None).is_err(), "{to}");
        }
        Ok(())
    }
    #[test]
    fn artifact_failures() -> Result<()> {
        let root = tempfile::tempdir()?;
        let mut rows = read::<Input>(Path::new(HERE), "inputs.csv")?;
        let p = &rows[0].program;
        fs::create_dir(root.path().join(p))?;
        fs::write(root.path().join(p).join(format!("{p}.c")), b"wrong")?;
        assert!(
            inputs(&rows, Some(root.path()))
                .unwrap_err()
                .to_string()
                .contains("SHA-256 mismatch")
        );
        rows[0].image_sha256 = "x".repeat(64);
        assert!(inputs(&rows, None).is_err());
        instruction(b"abcd", 2, b"cd")?;
        for (pc, raw) in [(usize::MAX, &b"x"[..]), (3, b"dd"), (0, b""), (0, b"b")] {
            assert!(instruction(b"abcd", pc, raw).is_err());
        }
        Ok(())
    }
}
