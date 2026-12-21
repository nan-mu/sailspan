# Sailspan research vocabulary

Each program has an execution forest. An observation input tree starts at
program entry and ends at occurrences of the selected observation. Execution
can continue beyond a leaf. The role index uses `ObservationKey`. In the
instruction view, roles at the same PC share direction prefixes and retain
distinct terminals. Keep every case reference at a terminal.
See [观察输入树](https://gitea.nas.nan-mu.cc/mcp/sailspan/wiki/观察输入树)
and [单程序推理结果](https://gitea.nas.nan-mu.cc/mcp/sailspan/wiki/单程序推理结果).

For cross-artifact correspondence, use a Program Alignment Automaton style
relation. An alignment state pairs static observation-tree positions and an
alignment invariant. An alignment edge carries finite observation-path
fragments on both sides and may be one-to-many. Its proof obligations include
coverage of omitted paths, terminal-state/output relation, and feasibility of
the selected fragments.

Do not describe these objects as control-flow trees. Control transfers and
arrival relations are inputs to the observation forest. The research object is
the forest of static observation trees and their path families.

Use `family-cuts` for synchronization and `commutation` for comparisons of
whole events. The `byte-traces` views retain whole covering events. Combining
separate accesses needs its own refinement proof. Keep original occurrences
and their sources available for replay.

Guards are symbolic labels on arrivals and tree edges. They are not a runtime
patch mechanism. New algorithms must be expressed as a proved relation over
trees, path families, visits, event words, or byte-trace refinements.

Machine/source provenance is an independent obligation. A machine event that
has no corresponding operation in the pinned source, build input, or artifact
manifest remains a provenance mismatch until the correspondence is repaired.

Project-owned tooling is Rust. Python under third-party environments is not
project code. Tests and measured probes use Rust binaries and `cargo test`.
