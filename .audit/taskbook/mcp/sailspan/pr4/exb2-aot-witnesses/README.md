# EXB2 AOT differences at the original packet bound

Each row compares the original eBPF ELF with the released LLVM AOT image
and its original layout. The shared contract is mapless and admits packet
lengths 0 through 8258. Each witness fixes an admissible full-size EXB2
request, all packet bytes and the eight extra context bytes. The verifier
checks the original contract and checks admissibility of the witness
subdomain under that contract. Its coverage and determinism queries use
the witness subdomain. A difference in this subdomain decides the
existential counterexample to the original contract.

Both images bind the logical packet to `0x20000`, the context to `0x2000`
and the stack extent to `0x3c00..0x4000` (exclusive upper bound).
The AOT image starts at `0x10000`. The packet extent is
`0x20000..0x22042` (exclusive upper bound). The context supplies the
corresponding 32-bit packet start and end. The prior independent oracle
uses different physical bases and reports byte offsets within the same
logical packet.

The first event differs in all eight rows. The ELF executes an eBPF
`STXB` with displacement 39 and writes 255. The AOT image executes RV32
`SB` from `x0` with displacement 40 and writes zero. The instruction bytes
and original byte offsets are in [summary.json](summary.json). Both
transitions reach the packet branch of `access` in [xdp.sail](../../../../../../model/xdp.sail),
which updates a byte and emits its offset, width and value. Later writes
and the final actions were compared against the independent interpreter and
Unicorn traces from `scripts/exb2_concrete.py`. The standalone replay also
reproduced both full event lists and the first difference.

## Reproduce

Use the unmodified release matrix manifests and extracted artifacts for
v0.1.3. The preparer retains the original artifact paths and address
bindings after resolving them against the matrix directory. It selects the
current Jib and supplies the witness separately from the contract.

```sh
./model/rebuild-xdp.sh
cargo build --locked
cargo test --locked
python3 scripts/exb2_witness_pairs.py "$matrix" model/xdp.ir .work/exb2-aot
for name in bsort copy fletcher32 log2 matmul noop prime strcmp; do
    pair=".work/exb2-aot/$name.pair.json"
    verify=".work/exb2-aot/$name.verify.json"
    target/debug/sailspan verify "$pair" > "$verify"
    target/debug/sailspan replay "$pair" "$verify" > ".work/exb2-aot/$name.replay.json"
done
```

The JSON reports contain the SMT-LIB scripts and responses, including
unsatisfiable replay divergence queries for both sides. This validation
checks the model executions, archive identities, instruction encodings
and oracle agreement. Independent proof certificate checking is a
separate acceptance step. The load-time checker reports `undecided` for
each eBPF object and is recorded separately from execution.
