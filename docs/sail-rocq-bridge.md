# Connecting the PR5 Sail models to Rocq

Research run on 2026-12-04, using Sailspan model sources at `be6b773ea648df80261091ff51d13f8140af2f1c`. The complete adapted eBPF project generated and compiled in Rocq. A kernel-checked probe reads an actual XDP event after executing the generated `xdp_emit` from an arbitrary state. Full RV32 generation stopped at an unsupported register type in the pinned compiler. The common R1–R6 proof gate remains open. No Rust implementation or production Sail change was needed for these observations.

## Inputs and tools

| Component | Identity actually used |
| --- | --- |
| sail-ebpf | `767a79b954aeec91464303220a65f92008cbdb8f`, archived Git tree, including upstream register accessors, decoder and execution |
| sail-riscv | `61a273bd1b25a4ffd70fa6ada5918ded0b101127`, upstream archive SHA-256 `7401f627bef12c29e310d36f50ca90b20c6e9616da5409227fcd682b66fe16f8` |
| Adaptation | Both production project patches, both memory implementations and adapters, common XDP environment, generated production RV32 profile SHA-256 `c45591ead1eb0ef64238783ea32cb174dd1ae5d3542775dc694b6ed2f4bd3451` |
| Sail tools | Cached arm64 Wolfi image ID `sha256:5e07884a9f19753ba8e01acc864aac4bbd6d751cabb5cece05c488e64a9007d5`. APK reports `sail-0.20.3-r1` and `isla-sail-0.20.3-r1`. Both commands report Sail `0.20.3`, `3df54034910b31a1e00d948ee965b2e9603d68e0`. In-image Z3 reports `5.4.1` |
| Isla runtime | Cargo lock and local checkout of `isla-lib` at `e9b5d945394277656593a0d429466d7fa0a2b4b3` |
| Host proof tools | opam `sf` switch, Rocq core/runtime `9.2.0`, Stdlib `9.1.0`, OCaml `5.2.1`, Dune `3.23.1`. The separate Coq `8.19.0` switch is outside the supported range of the pinned Sail library |
| Support sources | `rocq-sail-stdpp.0.20.3`, `rocq-stdpp.1.13.0` and `rocq-stdpp-bitvector.1.13.0`, built from upstream tarballs with both SHA-512s checked against the released opam metadata |

The local Docker image ID identifies a build on this machine. The portable base manifest and APK pins are in the production scripts. Reconstruct the adapted trees from their archives before running either backend. Copying an older temporary build can silently miss changes to an adapter. [eBPF rebuild](../model/rebuild-ebpf-xdp.sh) · [RV32 rebuild](../model/rebuild-rv32-xdp.sh) · [isla-lib pin](../Cargo.toml) · [support package](https://github.com/rems-project/coq-sail/blob/0.20.3/rocq-sail-stdpp.opam)

## Reproduce the source and backend trials

Run from the pinned Sailspan checkout using Bash. Set `EBPF_GIT` to the local clone or bare Git directory containing the eBPF pin and `RV_ARCHIVE` to the RISC-V codeload archive from the rebuild script. `git -C` works with a bare clone. For the local linked-submodule Git directory, the trial used `git --git-dir="$EBPF_GIT" archive`. All generated files go under a fresh temporary directory.

```bash
set -eu -o pipefail
root=$PWD
d=$(mktemp -d)
u=$root/model/upstream
docker build --iidfile "$d/toolchain-id" - <<'DOCKERFILE'
FROM cgr.dev/chainguard/wolfi-base@sha256:f451ed0bb366a673c00f8c785c525714aee443096c7e2376b7b98aa0b74c88d7
RUN apk add --no-cache sail=0.20.3-r1 isla-sail=0.20.3-r1
DOCKERFILE
img=$(cat "$d/toolchain-id")
mkdir -p "$d"/{ebpf,rv32,eo,ro,decoder}
git -C "$EBPF_GIT" archive 767a79b954aeec91464303220a65f92008cbdb8f model |
  tar -xf - -C "$d/ebpf"
test "$(shasum -a 256 "$RV_ARCHIVE" | cut -d' ' -f1)" = \
  7401f627bef12c29e310d36f50ca90b20c6e9616da5409227fcd682b66fe16f8
tar -xzf "$RV_ARCHIVE" -C "$d/rv32" --strip-components=1
patch -s -d "$d/ebpf/model" -p1 < "$u/ebpf-project.patch"
patch -s -d "$d/rv32/model" -p1 < "$u/rv32-platform.patch"
cp "$u/xdp-environment.sail" "$d/ebpf/model/xdp_environment.sail"
cp "$u/xdp-environment.sail" "$d/rv32/model/xdp_environment.sail"
cp "$u/ebpf-memory.sail" "$d/ebpf/model/mem/mem_interface.sail"
cp "$u/ebpf-adapter.sail" "$d/ebpf/model/ebpf_adapter.sail"
cp "$u/rv32-memory.sail" "$d/rv32/model/core/rv32_xdp_memory.sail"
cp "$u/rv32-adapter.sail" "$d/rv32/model/postlude/rv32_xdp_adapter.sail"
python3 "$u/rv32-xdp-profile.py" "$u/rv32-probe.json" > "$d/rv32/model/rv32_profile.json"

run=(docker run --pull never --rm --network none --read-only --tmpfs /tmp
     --cap-drop ALL --security-opt no-new-privileges)
rocq_model() {
  local isa=$1 output=$2
  shift 2
  "${run[@]}" -v "$d/$isa/model:/model:ro" -v "$d/$output:/out" -w /tmp \
    "$img" sail --rocq --rocq-output-dir /out "$@"
}
rocq_model ebpf eo --all-modules -o ebpf_xdp /model/ebpf.sail_project
rocq_model ebpf decoder --all-modules --rocq-isla ebpf_trace_values \
  -o ebpf_xdp /model/ebpf.sail_project
```

The two eBPF runs produced identical main and types files, with SHA-256 `fa18ff67676764d974a1cff53c9c55c7eb1cdc03295e0040ca34dea708ec7b0e` and `8b1bcd1197d837ee075c52a50f1d16a9e1b2a3325d1b986462d1360d9cf57990`. The optional `ebpf_trace_values.v` contains `FromIslaValu` decoders and `IslaEnum` tables. It imports `isla_lang.lang` and `IslaTranslation`; e.g. its struct instance checks the constructor and fields and can fail. The file was inspected as generated text. It supplies no Jib evaluator, instruction theorem, trace completeness proof or validator of `xdp_step`. [Decoder generator](https://github.com/rems-project/sail/blob/3df54034910b31a1e00d948ee965b2e9603d68e0/src/sail_coq_backend/pretty_print_coq.ml#L5082)

Run the RV32 command separately. It exits 1 and produces neither model file.

```bash
expect_rejection() {
  local log=$1 diagnostic=$2 code
  shift 2
  if "$@" >"$log" 2>&1; then
    echo "Unexpected success: $*" >&2
    return 1
  else
    code=$?
    [[ $code == 1 ]] && grep -F "$diagnostic" "$log"
  fi
}
expect_rejection "$d/full.log" 'Unsupported register type (range(0, (16 - 1)), tdata)' \
  rocq_model rv32 ro --all-modules -o rv32_xdp --config /model/rv32_profile.json \
  /model/riscv.sail_project
```

The first fatal diagnostic points at `extensions/Sdtrig/sdtrig_regs.sail:30.40-62`, `written_trigger_index : option((trigger_index, tdata))`. The rejected type is `(range(0, (16 - 1)), tdata)`. Production sets `Sdtrig.supported=false` and `num_triggers=16`. The Rocq emitter groups register types for generating the concrete state, expands synonyms and calls `State.id_of_regtyp`. This function recurses into type arguments and handles identifiers and type applications. A tuple takes its error branch. A type alias that expands back to this tuple would reach the same branch. The backend explicitly ignores the general `--grouped-regstate` flag. [Upstream declaration](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/extensions/Sdtrig/sdtrig_regs.sail#L30) · [Emitter](https://github.com/rems-project/sail/blob/3df54034910b31a1e00d948ee965b2e9603d68e0/src/sail_coq_backend/pretty_print_coq.ml#L4421) · [Type naming](https://github.com/rems-project/sail/blob/3df54034910b31a1e00d948ee965b2e9603d68e0/src/lib/state.ml#L113) · [Flag handling](https://github.com/rems-project/sail/blob/3df54034910b31a1e00d948ee965b2e9603d68e0/src/sail_coq_backend/sail_plugin_coq.ml#L257)

The run also warned about undefined declarations, including reservation, terminal, floating-point and external memory functions. Reachability for this profile requires separate evidence. Upstream's generic CMake target requests undefined axioms and imports `riscv_extras`, whose definitions include constant-zero host time. A full bridge must account for every dependency actually used by a theorem. The model has a Rocq-only termination measure of 100 on its outer emulator loop. PR5 steps through `try_step`; the emulator measure cannot establish termination of an XDP workload. [Upstream build](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/CMakeLists.txt#L382) · [Handwritten extras](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/handwritten_support/riscv_extras.v) · [Outer loop](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/postlude/step.sail#L437)

## What Rocq can inspect on eBPF

`ebpf_xdp_types` defines a dependent `register` / `type_of_register` family, `regstate`, typed `register_lookup`, `register_set` and their pair `register_accessors`. The generated lemmas `register_lookup_set` and `irrelevant_register_set` provide same-register read-after-write and preservation at a distinct register. Whole registers include the packet vector of 8258 bytes, stack vector of 1024 bytes, 32 abstract GPR slots, map vectors, and two event slots. Per-byte updates, overlaps and address-derived indices inside one register need further lemmas. [Common Sail environment](../model/upstream/xdp-environment.sail)

The generated `M A` is `@monad register type_of_register A unit`. The main file defines `xdp_access addr n writing input word`, `xdp_initialize_ebpf`, and `xdp_step isa word extra`. The last calls the generated upstream word execution through the adapter and handles dirty registers, events and the actual successor. The type of width `n` in Rocq is `Z`. The Sail range restriction `1 <= n <= 8` appears as a comment in the generated signature. A theorem exposed at this interface must establish that restriction from the caller. The same issue applies to constrained indices used to read and update vectors. [Memory adapter](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/model/upstream/ebpf-memory.sail) · [ISA entry](https://github.com/nan-mu/sailspan/blob/be6b773ea648df80261091ff51d13f8140af2f1c/model/upstream/ebpf-adapter.sail)

The support library's `liftState register_accessors` interprets the emitted register prompts against that generated record. `monadS` consumes a sequential state and a choice source and returns a list of results, successor states and successor choice sources. Results include exceptions and failures. The fixed default choice selects zero-like values. A proof of the full domain must quantify over the admissible choices or prove independence from them. `liftState` erases footprints, barriers and effective-address announcements. For a trace-sensitive theorem, use the event semantics or prove those erasures preserve the observation in question. XDP packet writes and helper events are modeled explicitly inside the Sail state. [Prompt constructors](https://github.com/rems-project/coq-sail/blob/0.20.3/src/Prompt_monad.v) · [State and choices](https://github.com/rems-project/coq-sail/blob/0.20.3/src/State_monad.v#L80) · [Lifting equations](https://github.com/rems-project/coq-sail/blob/0.20.3/src/State_lifting.v#L73)

## Reproduce the compiled eBPF control

The host switch initially reported `Cannot find a physical path bound to logical path base with prefix stdpp`. The following Dune workspace resolved the missing dependency entirely under the temporary directory. Run with the versioned Rocq and Dune above on PATH. Only the stdpp backend is needed.

```bash
mkdir -p "$d/deps"
cd "$d/deps"
curl -fLsS https://codeload.github.com/rocq-iris/stdpp/tar.gz/refs/tags/stdpp-1.13.0 -o stdpp.tgz
curl -fLsS https://codeload.github.com/rems-project/coq-sail/tar.gz/refs/tags/0.20.3 -o support.tgz
shasum -a 512 -c <<'SUMS'
90ea028ab46043c97e362ec83b2fa8f9b6e209f60264385bddf16856d7b2cfa1072e7013e8cc055651b9370f86729cdbee04b105f394e366090c248f5a70f07a  stdpp.tgz
6fed1bb47425339bd0353a81a703dcbb2addf31cc7fe0f059d8891d13c7e110d5e304571b44060660285cfa322d9e351595bc2a7321296aed5255cc8d3bad0a5  support.tgz
SUMS
tar -xzf stdpp.tgz
tar -xzf support.tgz
printf '(lang dune 3.21)\n' > dune-workspace
dune build --root . -j 6 coq-sail-0.20.3/src-stdpp/{Base,Real,State_lifting,ConcurrencyInterface,ConcurrencyInterfaceV2}.vo
b=$PWD/_build/default
q=(-Q "$b/stdpp-stdpp-1.13.0/stdpp" stdpp
   -Q "$b/stdpp-stdpp-1.13.0/stdpp_bitvector" stdpp.bitvector
   -Q "$b/coq-sail-0.20.3/src-stdpp" SailStdpp)
cd "$d/eo"
rocq c "${q[@]}" -q ebpf_xdp_types.v
rocq c "${q[@]}" -q ebpf_xdp.v
cat > Probe.v <<'ROCQ'
From SailStdpp Require Import Base State_lifting State_monad.
Require Import ebpf_xdp_types ebpf_xdp.
Import ListNotations.
Definition after_event (s : sequential_state regstate) :=
  (register_lookup xdp_event (ss_regstate s)).(xdp_observation_kind).
Lemma emit_records_kind k o n v (s : sequential_state regstate) cs :
  List.map (fun '(r, st, _) => (r, after_event st))
    (liftState register_accessors (xdp_emit k o n v) s cs) =
  [(Value tt, k)].
Proof. destruct s as [regs mem tags output]. destruct regs. reflexivity. Qed.
Print Assumptions emit_records_kind.
Print Assumptions register_lookup_set.
Print Assumptions irrelevant_register_set.
Print Assumptions xdp_step.
ROCQ
rocq c "${q[@]}" -q Probe.v
rocq check "${q[@]}" -silent -o -Q . '' Probe
```

All three compilations and the recursive compiled-library check exited 0. All four `Print Assumptions` commands printed `Closed under the global context`. The library check reported predicative Set, rewrite rules disabled, and no dependencies on type-in-type, unsafe (co)fixpoints or assumed positivity. Its broader loaded-library context lists five axioms, namely `functional_extensionality_dep`, `ClassicalDedekindReals.sig_not_dec`, `ClassicalDedekindReals.sig_forall_dec`, `Eq_rect_eq.eq_rect_eq` and `Classical_Prop.classic`. The control establishes the kind of one actual event write. Proving when a program reaches that write, its address, its data and its successor remains part of the main task.

## RV32 module diagnostics

The fixed project loader accepts module names as positional arguments in place of `--all-modules`. Two independent probes used the **same production profile and staged tree**. Selecting `core` reached a second tuple-register error at `core/counters.sail:197.38-57`, `written_event_index : option((hpmidx, event_csr))`, rejected payload `(range(3, 31), event_csr)`. A workaround targeting only `written_trigger_index` would leave another unsupported shape. Selecting `xdp_environment` produced a real shared-environment main and types file. This selection excludes the instruction step, physical memory adapter, fragments and retirement. [Module loader](https://github.com/rems-project/sail/blob/3df54034910b31a1e00d948ee965b2e9603d68e0/src/bin/sail.ml#L498) · [Counter declaration](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/core/counters.sail#L197)

```bash
mkdir -p "$d"/{env,core}
rocq_model rv32 env --rocq-lib riscv_extras -o rv32_env \
  --config /model/rv32_profile.json /model/riscv.sail_project xdp_environment
# Separate diagnostic, expected exit 1
expect_rejection "$d/core.log" 'Unsupported register type (range(3, 31), event_csr)' \
  rocq_model rv32 core --rocq-lib riscv_extras -o rv32_core \
  --config /model/rv32_profile.json /model/riscv.sail_project core
```

The v2 model selects `Defs.monad exception` over `Interface.iMon`, with constructors `Ret` and `Next`. Its register reads and writes use typed `RegRead` and `RegWrite` outcomes. Further outcomes include memory read/write with success or abort, `Choose`, `Discard`, and exceptions. The eBPF probe's `State_lifting.liftState` accepts the earlier prompt monad. A common relation must supply and justify an interpretation for each side. In particular, this environment-only instance defaults several `Arch` members to `unit` and uses a 64-bit address size. It cannot witness the production RV32 memory interface. [V2 interface](https://github.com/rems-project/coq-sail/blob/0.20.3/src-stdpp/ConcurrencyInterfaceV2.v#L142) · [V2 register operations](https://github.com/rems-project/coq-sail/blob/0.20.3/src-stdpp/ConcurrencyInterfaceBuiltinsV2.v#L143)

The generated environment types and the pinned handwritten extras compiled. Compiling the generated main directly then failed at line 6386 in `hex_bits_str` with an unresolved `tmod_int`. The pinned RISC-V prelude specifies `Z.rem` under target name `rocq` and uses `tmod_int` as its fallback. The pinned emitter consults the `coq` extern name. Loading a separate transparent definition with exactly that remainder implementation allowed the **unchanged** generated file to compile. This tests one primitive for this module. [RISC-V primitive declaration](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/prelude/prelude.sail#L46) · [Fixed emitter lookup](https://github.com/rems-project/sail/blob/3df54034910b31a1e00d948ee965b2e9603d68e0/src/sail_coq_backend/pretty_print_coq.ml#L1659)

```bash
cd "$d/deps"
dune build --root . -j 4 coq-sail-0.20.3/src-stdpp/{ConcurrencyInterfaceBuiltinsV2,ConcurrencyInterfaceTypesV2}.vo
cd "$d/env"
cp "$d/rv32/handwritten_support/riscv_extras.v" .
rocq c "${q[@]}" -q riscv_extras.v
rocq c "${q[@]}" -q rv32_env_types.v
cat > BridgePrimitives.v <<'ROCQ'
From Stdlib Require Import ZArith.
Definition tmod_int := Z.rem.
ROCQ
rocq c "${q[@]}" -q BridgePrimitives.v
rocq c "${q[@]}" -q -require-import BridgePrimitives rv32_env.v
cat > RVProbe.v <<'ROCQ'
From SailStdpp Require Import Base.
Require Import rv32_env_types rv32_env.
Lemma emit_outcome k o n v :
  exists ev : xdp_observation,
    xdp_emit k o n v = Interface.Next (Interface.RegWrite xdp_event None ev) Interface.Ret /\
    xdp_observation_kind ev = k /\ xdp_observation_offset ev = o /\
    xdp_observation_value ev = v.
Proof. eexists. repeat split; reflexivity. Qed.
Print Assumptions emit_outcome.
Print Assumptions xdp_access.
ROCQ
rocq c "${q[@]}" -q RVProbe.v
rocq check "${q[@]}" -silent -o -Q . '' RVProbe
```

The generated main and types SHA-256 values were `7512eef8d78598557a8512f99127ef4723388b61296996400be5ce867164d952` and `c239f8bc1d9ecb2d71714eefb104e6fa6bdf3d6ad6cdb162b5bcfab8dd92e165`. Both assumption queries printed `Closed under the global context`. Recursive `rocq check` exited 0 with the same five library axioms and empty unsafe-feature reports as on eBPF. The probe identifies the actual typed register, event kind, byte offset and value in the emitted v2 outcome. It says nothing about reachability of this event in a whole instruction.

## Production Jib comparison

These invocations reproduce the relative source paths and output prefixes in the two production scripts. The input to each compiler is the same staged tree that supplied the corresponding Rocq run. Source-location metadata makes the Jib working directory and relative project path relevant to a byte comparison.

```bash
"${run[@]}" -v "$d/ebpf/model:/sources:ro" -w /tmp "$img" sh -ec '
  cp -R /sources/. .
  isla-sail --all-modules --isla-preserve xdp_step --isla-preserve xdp_initialize_ebpf \
    -o ebpf-xdp ebpf.sail_project >&2
  cat ebpf-xdp.ir' > "$d/ebpf.ir"
python3 "$u/normalize-jib.py" "$d/ebpf.ir"
cmp "$d/ebpf.ir" "$root/model/ebpf-xdp.ir"

"${run[@]}" -v "$d/rv32/model:/sources:ro" -w /tmp "$img" sh -ec '
  mkdir model
  cp -R /sources/. model/
  isla-sail --all-modules --config model/rv32_profile.json --isla-preserve xdp_step \
    --isla-preserve xdp_initialize -o rv32-xdp-probe model/riscv.sail_project >&2
  cat rv32-xdp-probe.ir' > "$d/rv32.ir"
python3 "$u/normalize-rv32-config.py" "$d/rv32.ir"
python3 "$u/normalize-jib.py" "$d/rv32.ir"
cmp "$d/rv32.ir" "$root/model/rv32-xdp.ir"
```

Both comparisons exited 0. Normalized eBPF SHA-256 was `db9736dfb473c87d55dc38d9d8ee3b5736fac4b1c725df194c592b781a20ebfe`; RV32 was `4e6adde56e7ee90594cba3009841b7e9928861fd7e13f02e62de035ed15840b7`. Both Jibs contain `zxdp_access` and `zxdp_step`; RV32 also contains `ztry_step` and the real RAM functions. The common normalizer renames generated formals and their uses. The RV32-specific one changes the *representation* of two classes of PMA exponent initializers to match their `%i64` fields. A simulation over the shipped Jib must cover this transformation, its value bounds and uses. [Alpha renaming](../model/upstream/normalize-jib.py) · [PMA initializer repair](../model/upstream/normalize-rv32-config.py)

## Remaining semantic connection

1. **Source semantics.** Use the generated typed state, entry points and effects with a specified ISA configuration. For R1, relate actual bytes and vectors to logical object/offset/version slots and prove successful and failing operations over all legal initial states. Carry the Sail range, object and initialization invariants from the callers. Full RV32 needs a representation-preserving treatment of tuple registers, e.g. an audited emitter extension or a named record encoding with a checked forward/backward state relation across its initialization, reads, writes and matches. Either route needs fresh generation and evidence for the resulting pin or adaptation. The module diagnostics above establish specific obstacles, without showing every later one.
2. **Candidate validation.** One route is to accept untrusted Jib/Isla/Rust candidates through a Rocq checker whose soundness is stated directly against the generated source step. The checker must cover every source successor under each input binding, guard, externally visible effect and failure for equivalence, and actual reachable transitions for a difference witness. It must bind machine bytes, model and profile, adapters, layout/ABI, source and successor state, and the validated object used by `verify`. Parsing and serialization either enter the checked path or remain explicit trust assumptions. A second route would formalize the consumed Jib fragment, its primops and normalization, then prove its step refines the source step and connects to Isla evaluation. Neither correspondence was established in these trials. [Sailspan model invocation](../src/whole_model/local.rs) · [Isla executor](https://github.com/rems-project/isla/blob/e9b5d945394277656593a0d429466d7fa0a2b4b3/isla-lib/src/executor.rs)
3. **Trace validation precedent.** Islaris describes per-instruction translation validation against a Sail-generated Rocq RISC-V model. Its published setup uses a different Isla revision and ISA snapshots. A branch-sampled execution or a decoded event covers only the paths it validates. PR5 still needs all relevant symbolic branches for its equivalence claim, including implicit jumps, resets, function assumptions and index instantiation. Local feasibility and alias queries are permitted. A proof that uses their answers must account for the bounds, guards and solver outcomes that justify the summary. [Islaris paper](https://www.pure.ed.ac.uk/ws/portalfiles/portal/280240840/Islaris_SAMMLER_DOA25022022_VOR_CC_BY.pdf) · [Authors' setup and tested pins](https://github.com/rems-project/islaris#setup) · [Fixed Isla jump implementation](https://github.com/rems-project/isla/blob/e9b5d945394277656593a0d429466d7fa0a2b4b3/isla-lib/src/executor.rs#L1065)
4. **Trusted boundary.** The kernel checks the propositions about the imported Gallina terms. Using those terms as the source specification still trusts the fixed Sail frontend (including its constraint checker), target-specific elaboration, the Rocq emitter, support primitives and the stated platform/input contract, unless separately validated. Correspondence with Jib and host behavior needs either the candidate-checking chain above or an explicit simulation. Loop/branch coverage, termination, final observation projection, helper ABI, partially committed accesses and the shared input relation are independent proof obligations. Matching artifact hashes establish identity and reproducibility. No formal program-pair verdict follows from the hashes or either probe. [Production RV32 memory backend](../model/upstream/rv32-memory.sail) · [RV32 step adapter](../model/upstream/rv32-adapter.sail) · [Existing packet-delivery scope](xdp-packet-delivery.md)

## Full RV32 exporter experiment

An isolated build of Sail 0.20.3 added a tuple case to `State.id_of_regtyp`. The
case recursively encodes the component type names with decimal length prefixes.
All other files under the compiler's `src/` directory matched the fixed Sail
archive. The experiment kept the upstream register declarations and the production
profile. It generated both full RV32 Gallina files, and Rocq compiled
`rv32_xdp_types.v`. The first failure compiling the main file was
`least_significant_zero` at line 7592, where the output width of an emitted
`autocast` was ambiguous.

For diagnosis, four generated calls to `lowest_index_of` and `highest_index_of`
were given the original input width. Loading the upstream handwritten extras and
transparent `Z.quot` and `Z.rem` primitives moved checking to
`trig_reset_val` at line 34849. The generated pure top-level value uses the
pure early-return bind on `make_textra (zeros' 32) : M TExtra`. The fixed platform
generates `hartSupports Ext_S = returnM false`. The diagnostic proves that the
original constructor returns its computed value with no effect at this input.
Rocq checked `reset_textra_pure` and printed `Closed under the global context`
before stopping at line 39322 on the unresolved impure primitive
`plat_term_write`. Its call in the HTIF terminal branch has a C++ platform
implementation and no bound Rocq definition. Preserving the platform effect or
proving its exclusion over the entire legal address/transition domain remains
open. The failed full module yields no compiled main library. [Reset source](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/extensions/Sdtrig/sdtrig_types.sail#L359) · [Terminal dispatch](https://github.com/riscv/sail-riscv/blob/61a273bd1b25a4ffd70fa6ada5918ded0b101127/model/sys/platform.sail#L351)

To reproduce the diagnostic, use a separate OCaml switch with the Sail 0.20.3
build dependencies including Ott. Keep the Rocq switch used to build the support
libraries on PATH for the `rocq` commands. The two patches apply only to scratch
sources. The first names tuples in the exporter. The second supplies the four
width arguments and checks the specialization of the monadic reset. Neither patch
enters the published Jib build or the successful proof-check entry point.

```bash
pin=3df54034910b31a1e00d948ee965b2e9603d68e0
curl -fLsS "https://codeload.github.com/rems-project/sail/tar.gz/$pin" -o "$d/compiler.tgz"
(cd "$d" && echo 'face756e7ac2d01470fc27caeabf345c02befc0c46ff9b701913f0cb2533d221  compiler.tgz' | shasum -a 256 -c -)
tar -xzf "$d/compiler.tgz" -C "$d"
compiler="$d/sail-$pin"
patch -p1 -d "$compiler" < "$root/proof/diagnostics/grouped-tuples.patch"
mkdir -p "$d/plugins" "$d/full-rv"
# The separate Sail build switch in this run was named default.
targets=()
for backend in c coq lean lem smt; do
  plugin_target="src/sail_${backend}_backend/sail_plugin_${backend}.cmxs"
  targets+=("$plugin_target")
  ln -sf "$compiler/_build/default/$plugin_target" "$d/plugins/"
done
(cd "$compiler" && opam exec --switch=default -- dune build --release src/bin/sail.exe "${targets[@]}")
(cd "$d/full-rv" && SAIL_DIR="$compiler" SAIL_PLUGIN_DIR="$d/plugins" \
  "$compiler/_build/default/src/bin/sail.exe" --rocq --all-modules \
  --config "$d/rv32/model/rv32_profile.json" -o rv32_xdp "$d/rv32/model/riscv.sail_project")
cd "$d/full-rv"
rocq compile -q "${q[@]}" rv32_xdp_types.v
# After compilation of riscv_extras.v in the environment control above:
patch -p1 < "$root/proof/diagnostics/rv32-elaboration.patch"
printf 'From Stdlib Require Import ZArith.\nDefinition tdiv_int := Z.quot.\nDefinition tmod_int := Z.rem.\n' > Primitives.v
# Full main: currently exits 1 at the platform terminal call.
expect_rejection "$d/full-main.log" 'The reference plat_term_write was not found' \
  rocq compile -q "${q[@]}" -Q "$d/env" '' -require-import riscv_extras -l Primitives.v rv32_xdp.v
```

The diagnostic also compiles the exact prefix ending after the HTIF range
predicates. `disabled_terminal_window` proves that the next operation is a
typed read of `htif_tohost_base` and that a `None` response yields `false` for
arbitrary address and width. The upstream reset writes `None`; `enable_htif`
can write `Some`. Establishing preservation from the actual program entry
through every reachable transition is still required.

```bash
awk '/^Definition MSIP_BASE :/{found=1; exit} {print} END {if (!found) exit 1}' rv32_xdp.v >rv32_prefix.v
rocq compile -q "${q[@]}" -Q "$d/env" '' -require-import riscv_extras -l Primitives.v rv32_prefix.v
cp "$root/proof/diagnostics/RvPlatform.v" .
rocq compile -q "${q[@]}" -Q "$d/env" '' RvPlatform.v
rocq check "${q[@]}" -Q "$d/env" '' -Q . '' -silent -o RvPlatform
```

## Check the PR5 proof sources

After building the pinned dependencies and generating the two checked models
above, run the following from the Sailspan checkout. The entry point verifies
the generated source digests, recompiles the models and project theories in an
empty directory, and runs the recursive compiled-library checker. The RV32
argument selects the shared environment module. Full RV32 instruction retirement
and the Jib/Isla correspondence remain open.

```bash
proof/check.sh "$d/deps/_build/default" "$d/eo" "$d/env"
```
