# Complete v0.1.3 release matrix

The matrix compares each released eBPF ELF against all three published images (LLVM AOT, JIT, and the interpreter's map-indexed eBPF stream). Each pair uses the released entry offset, program-specific layout, a shared input state and strict ordered XDP observations. The runner checks every saved SMT query in a separate Z3 process. Each reported difference must also pass standalone replay and certificate checking. The runner saves the certificate queries alongside the verification report and rechecks them in separate Z3 processes.

Fetch the 13 archives listed in `assets.tsv` from the [v0.1.3 release](https://github.com/nan-mu/libbpf-mcu/releases/tag/v0.1.3). Run in the repository root with Python 3.11+, 7-Zip, LLVM's `llvm-readelf` and `llvm-objcopy`, Z3 and the Cargo toolchain:

```sh
mkdir -p /tmp/libbpf-mcu-v013
gh release download v0.1.3 -R nan-mu/libbpf-mcu --pattern '*.7z' -D /tmp/libbpf-mcu-v013
cargo build --locked
python3 scripts/release_matrix.py /tmp/libbpf-mcu-v013 /tmp/sailspan-v013-results
```

The runner and acceptance checker expect `ebpf-xdp.ir` and `rv32-xdp.ir` in
`model/` by default. `./model/rebuild-rv32-xdp.sh` builds the
chip-independent RV32IMC release model. The portable slot and its separately
identified helper symbol are zero-based. Use
`--pr4-baseline` on both commands to explicitly reproduce the historical
single-model PR4 results. `--model-dir` selects a rebuild directory. The
upstream files must match the release builds in the trusted checkout.
Renamed historical and diagnostic models are rejected.

Supply a new results directory for each run. The script verifies the archive hashes against the release asset digests and checks every indexed member's size and hash. It inventories all extracted files, including each C source, index and build report. For all 13 RV32 relocatable objects, it reconstructs the released base-zero LLVM AOT image from the ELF code, license and map sections, including the ELF relocations for map addresses and helper calls. It independently reconstructs each interpreter image from its ELF XDP section and map relocations. The resulting images must match the release bytes exactly.

The five network workloads use packet lengths 0 through 1518. The eight EXB2 workloads use 0 through 8258, covering their required 8258-byte request and all shorter packets. Each of these also has three supplemental empty-packet comparisons to exercise the executable length-rejection path. The EXB2 interpreter manifests include checked loop hints for the original packet domain. The runner separately re-solves the induction queries from both sides. The eight EXB2 LLVM AOT comparisons use candidate requests in separate input files. Their original contracts remain in the manifests. The empty-packet controls execute without those candidates. The matrix preserves the 256-entry hash map for firewall and the 256-entry array for just_tx. An `undecided` result records open obligations and carries no equivalence claim.

The output includes the pinned models and verifier used for that run, 63 independent pair manifests and compressed formal reports, SHA-256 inventory, and a verdict and replay summary. To inspect and repeat a witness, for example:

```sh
cd /tmp/sailspan-v013-results
gzip -dc just_tx-jit.json.gz > just_tx-jit.result.json
./sailspan replay just_tx-jit.pair.json just_tx-jit.result.json
```

### Formal release acceptance

The release ledger checks the original archive bytes, ABI, original domains and machine-bound proof receipts. Run `python3 scripts/release_ledger.py check ARCHIVES results/v0.1.3 --binary TRUSTED_CLI --support SUPPORT --generated GENERATED` from the repository root. A pending original pair or short control gives exit status 1. [Execution and recovery](../../../../docs/release-ledger.md) · [Per-row results and reports](../../../../results/v0.1.3/)

### Historical symbolic matrix audit

Run the historical symbolic auditor from the repository root with the trusted verifier
and Z3 used to generate the matrix. The checker reconstructs the pinned inputs
in a fresh directory, checks the archived inputs against them, and compares the
submitted evidence with newly generated reports and certificates. Each
summary field is recomputed from the rechecked evidence. The checker executes
only the trusted verifier supplied by the reviewer. It returns nonzero for a
missing, mismatched, or unresolved row and reports the 39 original-domain
comparisons and 24 short controls separately.

```sh
python3 scripts/check_release_matrix.py /tmp/libbpf-mcu-v013 /tmp/sailspan-v013-results --binary target/debug/sailspan
PYTHONPATH=scripts python3 -m unittest discover -s scripts/release_checks -p test_release_matrix.py
```

The checker relies on the trusted verifier and model for program semantics.
The independent concrete execution controls below exercise those semantics.

### Full-size EXB2 execution controls

For each of the eight EXB2 workloads, the concrete control supplies one valid
8258-byte request, executes two rounds, and collects every packet store as
(offset, width, value). It executes the released interpreter image with the
libbpf-mcu scalar eBPF interpreter from commit
`ce6693a5aa8c8dea259e28e5aa4521a162f7f671`, instrumented to record stores.
Unicorn 2.1.4 executes the published, mapless RV32IMC images at their base-zero
layouts. Each of the 24 runs must return XDP_PASS, report success and complete
both rounds. The harness compares ordered packet writes and final packet hashes.

Install Unicorn 2.1.4 in a Python environment with `rustc` on PATH. Pass the
extracted archive directory (one directory per workload) and a libbpf-mcu Git
checkout containing the interpreter commit. The run uses the local Git object
database.

```sh
python scripts/exb2_concrete.py /tmp/sailspan-v013-results/artifacts /path/to/libbpf-mcu > controls.json
```

Every tested AOT run first wrote byte 40 as 0. The matching eBPF run first
wrote byte 39 as 255. All eight JIT traces matched their eBPF counterparts
on these inputs, and final packet hashes matched for all three modes.
[Recorded inputs, traces and comparisons](../../../../.audit/taskbook/mcp/sailspan/pr4/exb2-concrete.json.gz)

### Firewall hit and miss controls

With the same environment, run `python scripts/firewall_concrete.py /tmp/sailspan-v013-results/artifacts /path/to/libbpf-mcu`. Each published image receives an IPv4 packet and a hash map with all 256 entries populated. A missing key must pass with every entry unchanged. A key in the last occupied slot must drop and increment exactly that counter from 255 to 256. Both engines invoke the pinned upstream helper implementation. The control checks the lookup arguments and result, action, entire map and packet against the expected response. All six cases passed. [Concrete results](../../../../.audit/taskbook/mcp/sailspan/pr4/firewall-controls.json)
