# Indexing confirmed occurrences

Run `./proof/confirmed-occurrences/check.sh` with Rocq 9.2 and its standard
library. Compilation, assumption queries and recursive kernel checking run
in a temporary directory.

A finite observation is identified by a static site, the complete word of
directed edges on its prefix and a reference to its own event. Equality
on sites and edges is decidable. A direction may encode the source,
branch and destination together. This distinguishes two arms leading to
the same address. References have arbitrary type.

The executable model folds the occurrence list from the right, prepending
each reference to its exact bucket. A new site receives its first leaf in
the same operation. A later visit can have a different word, including a
strict extension of an earlier word. The independent specification filters
the original list by site and word.

| Statement | Guarantee |
| --- | --- |
| `first_occurrence` | A new site gets one leaf with its first witness. |
| `sites_unique`, `exact_domain`, `site_iff` | Exactly the sites of supplied occurrences are present, each once. |
| `every_delivered_tree` | Each tree has at least one leaf. Each word occurs at most once, and each leaf has the exact nonempty list of references for its word. |
| `exact_cases`, `repeat_count` | Queries preserve order and multiplicity, even for repeated references. |
| `reference_ownership`, `absent_history_iff` | A returned reference has a matching occurrence. An absent bucket has none. |
| `unique_owner` | Under freshness of the supplied references, one reference cannot belong to different sites or histories. |
| `empty_family` | The directory is empty exactly when the occurrence list is empty. |

Static candidates and unresolved execution prefixes are separate inputs
to the surrounding analysis. They cannot introduce a witness. The model
assumes its finite list already contains the confirmed occurrences and
their correct direction words. Relating an actual history index to those
words, establishing coverage of machine executions, and verifying the
Rust implementation remain separate obligations.
