# Original Jib memory access

JIT composition requires a successful check of the original `zaccess` body at the packet and context bases, Sail packet extent, and stack tops of the invocation. The JIT fragment checker still uses factored access calls. The separate architecture for this check runs `zaccess`, `zemit` and their callees from the same Jib before any call is replaced. On these paths it uses the existing lowering of finite byte-vector lookup and update to SMT array select and store.

For each direction and width 1, 2, 4 or 8, the check admits every offset whose access fits the object. Packet accesses additionally satisfy `offset + width <= packet_length <= packet_extent`. Context reads can use all 16 bytes. Bytes 0–7 encode the low 32 bits of packet start and end in little-endian order. Context writes start at byte 8 or later. Source stack accesses use the 512-byte data stack. The native lemma covers the entire 592-byte frame, which contains the relocated data stack and all private save and spill slots. The check allows unaligned offsets within each region. Native alignment is a separate obligation of the local rules and source memory proof.

Packet length, legal offsets, store inputs, the instruction word and all three initial byte arrays are free. The length bound in the lemma is the entire Sail extent, which can exceed the invocation's input capacity. The resulting universal claim can also be applied at later accesses after overlapping reads or writes. The ordinary vector of each object is the finite projection of the array. The checker verifies that each executed array operation stays in the corresponding 8,258-, 16- or 1,024-byte projection. It checks the little-endian return value and extensional equality of all three arrays to the expected update, including preservation of every untouched byte. It compares every field of both observation slots and checks the writes to those slots in trace order. Both slots begin cleared as at a normal single-access instruction. A packet or context store emits exactly one observation in the first slot. Loads and stack stores emit none. Writes to unrelated registers, reads of registers outside the modelled prestate, unexpected fresh variables and unmodelled effects fail the check.

Each feasible successor must return normally and satisfy the postconditions. The coverage query checks the disjunction of the successor path predicates under the original premise, sharing the prestate symbols and renaming path-local definitions. A missing path, feasible exception or exit, timeout or unknown cannot establish a lemma. The report stores each negated obligation under `jit_steps.validation.access_lemma.Ok.queries`.

## Composition premises

The check applies after the invocation layout has been validated and to normal mapless accesses. Existing proof obligations establish the actual source access address, range, direction and alignment at reachable prestates. The local fragment proof must relate the native accesses to those arguments, including the stack relocation and the ordered byte lanes of split accesses. Its private word relation needs the actual prologue, zero initial stack, proven save and spill addresses, and preservation across fragments. The program proof also needs valid event reset at instruction entry, complete instruction and fragment successors, and the source termination proof. The access check excludes helpers, read-only data, illegal addresses and writes into the synthesized context header. A legal input reaching one of those operations needs separate evidence. This run did not perform the eight release-row compositions or the final independent matrix acceptance.

## Local execution

On the checkout based at `902b9e0`, the following ran against the tracked Jib. Cargo used the cached locked dependencies and Homebrew Z3.

```sh
export LIBRARY_PATH=/opt/homebrew/opt/z3/lib
export PATH=/opt/homebrew/opt/z3/bin:$PATH
cargo test --offline --locked --lib whole_model::jit::access_lemma -- --nocapture
cargo test --offline --locked --test xdp_verify jit_rules_recheck_published_native_bytes -- --nocapture
cargo test --offline --locked
cargo clippy --offline --locked --all-targets -- -D warnings
cargo fmt --all -- --check
```

The access tests printed these diagnostics after running the modified Jib for each negative control.

```text
mutation original Jib access Packet write 4: countermodel to local ordered observation
mutation original Jib access Packet write 4: countermodel to local return value
mutation original Jib access Packet write 4: countermodel to local whole memory update
mutation original Jib access Packet write 4: countermodel to local whole memory update
mutation original Jib access Packet write 4: feasible Sail access did not return
mutation original Jib access Packet write 4: unexpected number or order of Sail observations
Checked 48 access premises, 140 successor and coverage queries
test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 29 filtered out
```

The two whole-memory countermodels came from changing the stored bytes and replacing the access's packet-length read with zero. The 48 positive premises used separate source and native stack tops. The integration test passed with the original ranked `just_drop` pair and rejected the corrupted native return instruction. A separate invocation of the CLI with the same unmodified pair, boundary offsets `[64,72,72]`, and an empty ranked cut set returned `equivalent` with composition established. Running `z3 -in -smt2` separately on its 86 serialized access queries yielded 86 `unsat` responses, including the 32 coverage obligations for the common-stack-top layout.

The same three access tests passed against a read-only snapshot of the parallel helper Jib rebuild with SHA-256 `151e903c9bccbf39d05fcf8a853b2b01ff619e50bb72a8a22e8966a0e77fd6d5`. The test fixture was redirected temporarily and restored after that run.
