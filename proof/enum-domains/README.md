# Independent finite types in a shared solver

Suppose two producers both name a private selector 37. One declares two members, the other three. Returning 2 for the first two members and 3 for the third distinguishes these programs at a single fixed input. A solver that looks up types by the number alone can report that both actions are forced to 2. Interchanging the producers then makes both actions appear variable.

This directory proves a name allocation and import rule for this problem. A producer **copy** owns its local names. The two valuations used to check determinacy have different owners, too. A stored registration fixes the cardinality for future prefixes of its owner. Every prefix must independently authorize the types it uses.

## Definitions and results

| File | Mathematical interface |
| --- | --- |
| [Registry.v](Registry.v) | `declare_exact` accepts exactly positive sizes compatible with the existing binding. `fresh_slot`, `owner_separation` and `declare_sound` prove freshness, separation and stability of earlier lookup results. |
| [Prefix.v](Prefix.v) | `load_exact` characterizes success in terms of consistent declarations and agreement with the registry. `repeat_load` permits repeated declarations. `order_independent` shows that a disjoint owner's successful load cannot change acceptance. |
| [Types.v](Types.v) | `sort_exact` resolves both sides of nested arrays. `equality_exact` preserves and reflects equality of the resolved type results, with nominal tags. `literal_accepted` requires a declaration here and a member below its bound. |
| [Tuples.v](Tuples.v) | `order_exact` establishes equality of decoded private domains when numeric slots change. `nonempty` constructs inhabitants of positive finite types, products, bit vectors and total arrays. |
| [Expressions.v](Expressions.v) | `sequence_accepted` and `sequence_exact` prove that traversal succeeds exactly for resolvable operands and produces the same resolved syntax. Type and member nodes can occur anywhere, including inside an unused operand. |
| [Copies.v](Copies.v) | `copy_pair` assigns separate slots to two fresh owners. `copy_type` identifies the underlying choice carriers by structural recursion. `inverse` and `onto` provide transport in both directions. |
| [Behavior.v](Behavior.v) | `checked_path` and `checked_determinacy` apply the derived transports to the [quantified path language](../quantifiers/README.md). The guard, ordered events and terminal use a single valuation. `residual_preserved` keeps the target existential inside the negation. |
| [Examples.v](Examples.v) | `missing_choice`, `collapsed` and `reversed` exhibit the failed comparison. Other examples cover a malformed prefix, array indexing, read after write, multiple declaration orders and a bad ordinal below an unused operand. |

Equality of local numbers is insufficient to establish type identity. A resolved enum retains its owner, local name and size throughout type checking. Choosing a value of that type uses an ordinal below its size. The transport between copies is about these carriers only. It imposes no equality between their actual private valuations.

## Reproducible check

Run with Rocq 9.2 and its standard library.

```sh
proof/enum-domains/check.sh
```

The script compiles the two imported libraries and all local files in a fresh temporary directory, prints the assumptions of every named result in these modules and runs the recursive kernel checker. It rejects axioms, type-in-type, unsafe recursion and assumed positivity.

## Scope

The registry uses unbounded natural numbers. The result applies to successful allocation. A finite allocator needs an explicit failure path on exhaustion.

The syntax traversal handles type and member positions. Other atoms are opaque and must be independent of local enum numbering. Variable renaming is a separate question. The behavioral proof uses typed total operations in the quantified path language. The proofs establish the type transport and its effect on that language. A complete refinement would also relate native Isla terms, declarations and solver operations to the syntax and semantics here. This does not establish a correspondence for the executor, for a concrete ISA model, or for arbitrary SMT function declarations.
