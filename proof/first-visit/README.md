# Indexing observation trees by a verified first location

Run `proof/first-visit/check.sh` with Rocq 9.2 and its standard library.
The script imports the existing forest model and positive-map index,
compiles all four new modules, prints the assumptions of each named
result and rechecks the dependency closure in the kernel.

## Semantics

Each static tree projects a history either to absence or to a nonempty
word of visits. Choose any common coordinate function of the observation
kind and the word. For example, retain the logical byte offset and width
of the first access, or the map identity and business key of the first
lookup. The concrete index compares positive codes. Collisions can add
work. Equal logical observations of the same kind must have equal codes.

A tree gets a fixed label only when a visit is possible and the chosen
coordinate is the same on every valid history where the tree occurs.
A missing label keeps all peers of that kind. Absence on every input
cannot justify an arbitrary label.

## Results

- [Locations.v](Locations.v) proves `two_queries`. A feasible example
  and the exclusion of every differing first coordinate are necessary
  and sufficient. The saved alternatives must describe exactly the
  original occurrences at this cut. Soundness needs valid samples and
  sound exclusion. Completeness also needs correct absence and
  counterexample answers, and neither query may be unresolved.
  `Undecided` remains distinct from proved variation.
- [Postings.v](Postings.v) builds the kind group and looks up the
  coordinate plus unrestricted peers. It proves exact candidate
  membership, no duplicate pairs, and a strict reduction whenever a
  same-kind pair has incompatible proved coordinates.
- [Selection.v](Selection.v) proves that this index retains every
  directional refinement. It preserves mutual uniqueness and the
  common-history conditions in both directions, including on
  nondeterministic forests. `coordinate_obstruction` proves that one
  input and one source history suffice against all same-kind peers with
  incompatible coordinates. A target visit must be absent or differ
  on that coordinate. The result does not assert the existence of
  valid target histories when the target has none.
- [LocationExamples.v](LocationExamples.v) checks wildcard lookups,
  multiple sites with the same label, absent visits, later visits with
  different values, a self-comparison rejected by sampling alone,
  and unresolved queries.

The proof only discards impossible pairs. Every remaining pair still
requires full refinement, including the occurrence guard and subsequent
visits. A location is no proof of independence, order preservation,
tree coverage or program equivalence. Instantiating the result with
concrete ISA producers and their solver encoding remains a separate
proof obligation.
