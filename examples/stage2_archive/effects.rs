//! Reuse the authenticated archive grants and bindings, including for
//! negative controls that substitute an independently pinned left object.
use super::*;
use sailspan::whole_model::inference::Inference;
use sailspan::whole_model::tree_verification::effects::{self as check, MapIsolation, Options};

struct Request<'a> {
    left: Option<&'a str>,
    range: bool,
    both: bool,
    partitions: bool,
    replay: bool,
}

impl<'a> Request<'a> {
    fn parse(flags: &'a [String]) -> Result<Self> {
        let mut request = Self {
            left: None,
            range: false,
            both: false,
            partitions: false,
            replay: false,
        };
        let mut args = flags.iter();
        while let Some(arg) = args.next() {
            match arg.as_str() {
                "--left" if request.left.is_none() => {
                    request.left = Some(args.next().context("missing left fixture")?)
                }
                "--range" if !request.range => request.range = true,
                "--also-isolated-map" if !request.both => request.both = true,
                "--partition-writes" if !request.partitions => request.partitions = true,
                "--replay" if !request.replay => request.replay = true,
                _ => bail!("invalid or repeated effects option {arg}"),
            }
        }
        Ok(request)
    }

    fn inputs(&self, root: &Path, name: &str) -> Result<(String, Experiment)> {
        let domain = if self.range {
            Domain::Range
        } else {
            Domain::Historical
        };
        let mut run = prepare(root, name, domain)?;
        let mut label = name.to_string();
        if let Some(other) = self.left {
            let left = prepare(root, other, domain)?;
            ensure!(
                !run.metadata["limits"].is_null()
                    && left.metadata["limits"] == run.metadata["limits"]
                    && left.metadata["length"] == run.metadata["length"]
                    && left.contract.fixed_inputs == run.contract.fixed_inputs,
                "incompatible archive input domains"
            );
            // Both grants stay attached to their own pinned machines.
            run.metadata = json!({"left_fixture":left.metadata,"right_fixture":run.metadata});
            run.a = left.a;
            run.left = left.left;
            label = format!("{other}-vs-{name}");
        }
        Ok((label, run))
    }
}

struct Evidence<'a> {
    left: &'a Inference,
    right: &'a Inference,
    contract: &'a InputContract,
    metadata: &'a Value,
    options: Options,
}
impl Evidence<'_> {
    fn envelope(&self, report: &check::Report) -> Value {
        json!({"fixture":self.metadata,"options":self.options,"result":report})
    }

    fn verify(&self, saved: &Value) -> Result<check::Report> {
        ensure!(
            saved["fixture"] == *self.metadata && saved["options"] == json!(self.options),
            "effects fixture or options mismatch"
        );
        let r = check::replay_with(
            self.left,
            self.right,
            self.contract,
            self.options,
            &saved["result"],
        )
        .map_err(anyhow::Error::msg)?;
        ensure!(*saved == self.envelope(&r), "effects envelope mismatch");
        Ok(r)
    }

    fn process(&self, output: &Path, file: &str, replay: bool) -> Result<()> {
        let path = output.join(file);
        if !replay {
            let report = check::analyze_with(self.left, self.right, self.contract, self.options);
            fs::create_dir_all(output)?;
            let mut temp = tempfile::NamedTempFile::new_in(output)?;
            serde_json::to_writer(&mut temp, &self.envelope(&report))?;
            temp.flush()?;
            temp.persist_noclobber(&path)?;
            if let Some(reason) = report.reason {
                bail!("{file} needs review: {reason}");
            }
        }
        let bytes = fs::read(&path)?;
        let saved = serde_json::from_slice(&bytes)?;
        let r = self.verify(&saved)?;
        println!(
            "{}",
            json!({"report":file,"report_sha256":sha(&bytes),"verdict":r.verdict,
            "erased":r.erased,"mismatch":r.witness.as_ref().map(|w| &w.mismatch_kind),
            "replay":"checked"})
        );
        Ok(())
    }
}

pub(super) fn run(root: &Path, name: &str, output: &Path, flags: &[String]) -> Result<()> {
    let request = Request::parse(flags)?;
    visit(root, name, &request, |evidence, file| {
        evidence.process(output, file, request.replay)
    })
}

fn visit(
    root: &Path,
    name: &str,
    request: &Request<'_>,
    mut apply: impl FnMut(Evidence<'_>, &str) -> Result<()>,
) -> Result<()> {
    let (label, ex) = request.inputs(root, name)?;
    let pins = &ex.contract.fixed_inputs;
    let left = infer(&ex.a, None, &ex.left, &ex.limits, pins).map_err(anyhow::Error::msg)?;
    let right =
        infer(&ex.b, Some(&ex.layout), &ex.right, &ex.limits, pins).map_err(anyhow::Error::msg)?;
    for isolated in [false, true]
        .into_iter()
        .filter(|&isolated| !isolated || request.both)
    {
        let kind = if isolated { "map-effects" } else { "effects" };
        let evidence = Evidence {
            left: &left,
            right: &right,
            contract: &ex.contract,
            metadata: &ex.metadata,
            options: Options {
                maps: isolated.then_some(MapIsolation::EXCLUSIVE),
                partition_packet_writes: request.partitions,
            },
        };
        apply(evidence, &format!("{label}.{kind}.json"))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
