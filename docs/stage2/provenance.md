# Machine artifact provenance

The Stage 1 observation inventory is a historical artifact set. Its source
revision is `917cceb77ec0016820a0b0092916873111004022`, as linked from the
inventory README. The recorded `just_tx` source hash is
`76f3ffe190865db78e9b528939d161122871d304306270d93b9c8b9545fa041b`.

That pinned `just_tx.c` contains the `rxcnt` ARRAY map, key `17`, a map lookup,
and the counter increment. The map read and write events in the historical
Sailspan artifacts therefore belong to that pinned source.

Commit [2363761](https://github.com/nan-mu/libbpf-mcu/commit/23637617238c45e6bedbab4188df19167fb40351)
removed `rxcnt` from `just_tx.c`. The source at that revision has SHA-256
`d4adb29d261cd1da074ff7c7c8d1e8b90f85368bf6ed14af4d09e9cd6ad579db`.
For a new build, record a separate artifact manifest and regenerate the
observations alongside that manifest.

The provenance contract is therefore `(source revision, source hash, object
hash, image hash, layout hash)`. A matching program name alone is insufficient.
