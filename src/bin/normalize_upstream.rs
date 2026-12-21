use regex::bytes::Regex;
use std::{env, fs, path::Path};
const PREFIX: &[u8] = b"zupstream_jib_param_";
fn jib(ir: Vec<u8>) -> Result<Vec<u8>, String> {
    if ir.windows(PREFIX.len()).any(|w| w == PREFIX) {
        return Err("unexpected parameter normalization name in compiler output".into());
    }
    let f = Regex::new(r"(?ms-u)^(fn [^()\n]+\()([^()\n]*)(\) \{\n)(.*?)(^\})").unwrap();
    let tok = Regex::new(r#"(?-u)"(?:[^"\\]|\\.)*"|[a-zA-Z_][a-zA-Z_0-9]*"#).unwrap();
    let generated = Regex::new(r"\Az3zE[0-9]+\z").unwrap();
    let mut out = Vec::with_capacity(ir.len());
    let separator = Regex::new(", ").unwrap();
    let mut last = 0;
    for m in f.captures_iter(&ir) {
        let whole = m.get(0).unwrap();
        out.extend_from_slice(&ir[last..whole.start()]);
        let args = m.get(2).unwrap().as_bytes();
        let mut names = std::collections::HashMap::new();
        for (i, n) in separator.split(args).enumerate() {
            if generated.is_match(n) {
                names.insert(n.to_vec(), format!("zupstream_jib_param_{i}").into_bytes());
            }
        }
        if names.is_empty() {
            out.extend_from_slice(whole.as_bytes())
        } else {
            let rename = |part: &[u8]| {
                let mut r = Vec::with_capacity(part.len());
                let mut p = 0;
                for t in tok.find_iter(part) {
                    r.extend_from_slice(&part[p..t.start()]);
                    r.extend_from_slice(
                        names.get(t.as_bytes()).map_or(t.as_bytes(), Vec::as_slice),
                    );
                    p = t.end();
                }
                r.extend_from_slice(&part[p..]);
                r
            };
            out.extend_from_slice(m.get(1).unwrap().as_bytes());
            out.extend_from_slice(&rename(args));
            out.extend_from_slice(m.get(3).unwrap().as_bytes());
            out.extend_from_slice(&rename(m.get(4).unwrap().as_bytes()));
            out.extend_from_slice(m.get(5).unwrap().as_bytes());
        }
        last = whole.end();
    }
    out.extend_from_slice(&ir[last..]);
    while out.last() == Some(&b'\n') {
        out.pop();
    }
    out.push(b'\n');
    Ok(out)
}
fn rv32(ir: Vec<u8>) -> Result<Vec<u8>, String> {
    let p = Regex::new(r"(?ms-u)^struct zPMA \{[^}]+\}").unwrap();
    let fields = [
        b"zmisaligned_atomicity_granule_sizze_exp" as &[u8],
        b"zvector_misaligned_atomicity_granule_sizze_exp",
    ];
    let pm = p
        .find(&ir)
        .ok_or("expected fixed-width integer PMA fields")?;
    if fields.iter().any(|f| {
        !ir[pm.start()..pm.end()]
            .windows(f.len() + b": %i64".len())
            .any(|w| w.starts_with(f) && w.ends_with(b": %i64"))
    }) {
        return Err("expected fixed-width integer PMA fields".into());
    }
    let reg =
        Regex::new(r"(?ms-u)^register zpma_regions : %list\(%struct zPMA_Region\) \{\n(.*?)(^\})")
            .unwrap();
    let caps = reg
        .captures(&ir)
        .ok_or("expected generated PMA region constants")?;
    let body = caps.get(1).unwrap().as_bytes();
    let fr = Regex::new(concat!(
        r"(?-u)\b(?:zmisaligned_atomicity_granule_sizze_exp|",
        r"zvector_misaligned_atomicity_granule_sizze_exp) = (zz4[0-9]+)\b"
    ))
    .unwrap();
    let names: Vec<Vec<u8>> = fr.captures_iter(body).map(|c| c[1].to_vec()).collect();
    if names.len() < 2
        || names.len() % 2 != 0
        || names.iter().collect::<std::collections::HashSet<_>>().len() != names.len()
    {
        return Err("expected distinct constants for each region's MAG fields".into());
    }
    let mut b = body.to_vec();
    for name in names {
        // The field matcher restricts names to zz4 followed by ASCII digits.
        let ns = std::str::from_utf8(&name).map_err(|e| e.to_string())?;
        let uses = Regex::new(&format!(r"(?-u)\b{ns}\b")).map_err(|e| e.to_string())?;
        if uses.find_iter(&b).count() != 3 {
            return Err(format!("unexpected use of PMA constant {ns}"));
        }
        let lit = Regex::new(&format!(
            r"(?m-u)^  {ns} : %i (`[^\n]+);\n  {ns} = zz5i64zDzKz5i\(([0-9]+)\) (`[^\n]+);$"
        ))
        .map_err(|e| e.to_string())?;
        let c = lit
            .captures(&b)
            .ok_or_else(|| format!("missing widened MAG initializer for {ns}"))?;
        if !matches!(
            std::str::from_utf8(&c[2])
                .ok()
                .and_then(|s| s.parse::<u32>().ok()),
            Some(0..=12)
        ) {
            return Err(format!("MAG exponent out of range for {ns}"));
        }
        let replacement = [
            &b"  "[..],
            &name,
            b" : %i64 ",
            &c[1],
            b";\n  ",
            &name,
            b" = ",
            &c[2],
            b" ",
            &c[3],
            b";",
        ]
        .concat();
        let range = c.get(0).unwrap().range();
        b.splice(range, replacement);
    }
    let range = caps.get(1).unwrap().range();
    let mut out = ir;
    out.splice(range, b);
    Ok(out)
}

use anyhow::{Context, Result as Fallible, ensure};
use std::io::Write;
const UPSTREAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/model/upstream");
fn stage(root: &Path, input: &Path) -> Fallible<Vec<u8>> {
    let source = fs::read(root.join(input))?;
    let include = b"$include \"xdp-hash.sail\"\n";
    let mut hits = source
        .windows(include.len())
        .enumerate()
        .filter(|(_, w)| *w == include);
    let (i, _) = hits.next().context("missing XDP hash include")?;
    ensure!(hits.next().is_none(), "duplicate XDP hash include");
    let hash = fs::read(root.join("xdp-hash.sail"))?;
    Ok([&source[..i], &hash, &source[i + include.len()..]].concat())
}
fn run(args: &[std::ffi::OsString]) -> Fallible<()> {
    let (dest, data) = match args {
        [mode, input, output] if mode == "stage-environment" => (
            Path::new(output),
            stage(Path::new(UPSTREAM), Path::new(input))?,
        ),
        [mode, input] if mode == "jib" || mode == "rv32-config" => {
            let data = fs::read(input)?;
            let normalized = if mode == "jib" { jib(data) } else { rv32(data) };
            (Path::new(input), normalized.map_err(anyhow::Error::msg)?)
        }
        _ => anyhow::bail!(
            "usage: normalize_upstream (jib|rv32-config) FILE | stage-environment INPUT OUTPUT"
        ),
    };
    let mut tmp = tempfile::NamedTempFile::new_in(dest.parent().context("invalid output path")?)?;
    tmp.write_all(&data)?;
    if let Ok(meta) = fs::metadata(dest) {
        tmp.as_file().set_permissions(meta.permissions())?;
    }
    tmp.persist(dest)?;
    Ok(())
}
fn main() -> Fallible<()> {
    run(&env::args_os().skip(1).collect::<Vec<_>>())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn jib_scope_and_bytes() {
        assert_eq!(jib(b"fn f(x, z3zE1) {\n \"\xff z3zE1\" z3zE1 z3zE10\n}\nfn g(x) {\n z3zE1\n}\n\n".to_vec()).unwrap(),
 b"fn f(x, zupstream_jib_param_1) {\n \"\xff z3zE1\" zupstream_jib_param_1 z3zE10\n}\nfn g(x) {\n z3zE1\n}\n");
        assert!(jib(PREFIX.to_vec()).is_err());
    }
    #[test]
    fn mag_literals() {
        let original=b"struct zPMA {zmisaligned_atomicity_granule_sizze_exp: %i64, zvector_misaligned_atomicity_granule_sizze_exp: %i64}\nregister zpma_regions : %list(%struct zPMA_Region) {\n  zz41 : %i `\xff;\n  zz41 = zz5i64zDzKz5i(12) `a;\n  zz42 : %i `b;\n  zz42 = zz5i64zDzKz5i(0) `c;\n  zmisaligned_atomicity_granule_sizze_exp = zz41, zvector_misaligned_atomicity_granule_sizze_exp = zz42\n}\n";
        let out = rv32(original.to_vec()).unwrap();
        let expected = b"  zz41 : %i64 `\xff;\n  zz41 = 12 `a;\n  zz42 : %i64 `b;\n  zz42 = 0 `c;";
        assert!(out.windows(expected.len()).any(|w| w == expected));
        assert!(rv32(out).is_err());
        for bad in ["13", "9999999999999999999999999"] {
            let data = Regex::new("12")
                .unwrap()
                .replace(original, bad.as_bytes())
                .into_owned();
            assert!(rv32(data).is_err());
        }
    }
    #[test]
    fn round_trip_published_pma_register() {
        let ir = fs::read(Path::new(UPSTREAM).join("../rv32-xdp.ir")).unwrap();
        let register = Regex::new(r"(?ms-u)^register zpma_regions .*?^\}").unwrap();
        let range = register.find(&ir).unwrap().range();
        let field = Regex::new(r"granule_sizze_exp = (zz4[0-9]+)\b").unwrap();
        let mut body = ir[range.clone()].to_vec();
        for c in field.captures_iter(&ir[range.clone()]) {
            let name = std::str::from_utf8(&c[1]).unwrap();
            let narrow = Regex::new(&format!(
                r"(?m)^  {name} : %i64 (.*);\n  {name} = ([0-9]+) (.*);$"
            ))
            .unwrap();
            let widened = format!("  {name} : %i $1;\n  {name} = zz5i64zDzKz5i($2) $3;");
            assert!(narrow.is_match(&body));
            body = narrow.replace(&body, widened.as_bytes()).into_owned();
        }
        let mut generated = ir.clone();
        generated.splice(range, body);
        assert!(rv32(generated).unwrap() == ir);
    }
    #[test]
    fn stage_real_sources_and_preserve_failed_output() {
        for file in ["ebpf-environment.sail", "xdp-environment.sail"] {
            let data = stage(Path::new(UPSTREAM), Path::new(file)).unwrap();
            let hash = include_bytes!("../../model/upstream/xdp-hash.sail");
            assert!(data.windows(hash.len()).any(|w| w == hash));
        }
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("file");
        fs::write(&path, PREFIX).unwrap();
        for mode in ["jib", "rv32-config"] {
            assert!(run(&[mode.into(), path.clone().into_os_string()]).is_err());
        }
        assert!(
            run(&[
                "stage-environment".into(),
                "xdp-hash.sail".into(),
                path.clone().into_os_string()
            ])
            .is_err()
        );
        assert_eq!(fs::read(path).unwrap(), PREFIX);
    }
}
