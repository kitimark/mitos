# Phase 4 library decisions

[Architecture](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#library-boundaries) · [Release criteria](../plan/phase-4.md#mitos-owned-json-codec) · [Existing pins](../core/lake-manifest.json) · [Earlier library review](proof-libraries.md)

The [first audit](https://github.com/kitimark/mitos/issues/1332) covered a different
resolver. This review starts from the [shared query contract](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#shared-query-contract).
Use existing proofs wherever their statements preserve the information that a
maintainer needs. Keep Mitos responsible for what counts as evidence and for
the correctness of its own public JSON responses.

## Reuse map

| Need | Existing starting point | Remaining obligation |
|---|---|---|
| Each occurrence, including repeated reads | [GoEnv `mem_run`](../examples/acme/Plugins/GoEnv.lean), [GoImport `mem_scan`](../examples/acme/Plugins/GoImport.lean), [GoMod `run_eq`](../examples/acme/Plugins/GoMod.lean), [GhaUses `reads_iff`](../examples/acme/Plugins/GhaUses.lean) | Recover the full current fact each proof constructs. Prove transfer to the new schema and grouping, then reaccept the plugins. The current [completeness contract](../core/Mitos/Core/Obligations.lean) only asks for kind and identity. |
| Go and proto locations | [GoLex](../examples/acme/Models/GoLex.lean) token ordering and anchoring, [`spanText_eq`](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/MitosRun/Admit.lean) | Prove the receiver, slot, scope and definition belong to the call. Existing [GoEnv](../examples/acme/Models/GoEnv.lean) can count a shadowed `os`. A wire codec cannot prove where a proto service was declared. |
| Scoped YAML binding | [Line positions](../core/Mitos/Core/Lines.lean) and [GhaUses splitting lemmas](../examples/acme/Models/GhaUses.lean) | Check key and target bytes under one mapping. [L4YAML tokens](../gate/vendor/l4yaml/L4YAML/Token/Token.lean) carry spans, but [`lastPos?`](../gate/vendor/l4yaml/L4YAML/Parser/State.lean) uses the last token's start as a node endpoint. Do not infer a scalar's byte length from it. |
| Positive joins and withdrawal | Mathlib [list products](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/List/ProdSigma.lean), [`Finset.filter_product`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Finset/Prod.lean#L152-L161) and `Finset.filter_comm` | Apply survival to whole premise tuples, then commute it with the fixed match predicate. A set equality alone loses order and multiplicity. Prove the ordered executable result separately. |
| Fast lookup | Std [`List.groupByKey`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Data/HashMap/Basic.lean#L348-L361), `HashMap.getElem?_alter`, [Mitos's index proof](https://github.com/kitimark/mitos/blob/e53795cbdb09eca40bf388bac821f11cbe95b121/run/MitosRun/ResolveIndexed.lean) | Generalize ordered bucket lookup to the scoped keys. Retain duplicate support. For compound joins prove the remaining predicates and equivalence of all answers and assumptions. |
| Impact | [`Relation.TransGen`](../core/Mitos/Core/Graph.lean) and Mathlib `TransGen.mono` | Keep provider and through-repository steps. An isolated root must remain distinct from a real cycle. Revisit [CSLib bounded paths](https://github.com/leanprover/cslib/blob/96d264a41f1584f752bfc3f1542e13349eed8526/Cslib/Foundations/Relation/RelatesInSteps.lean) for later wrappers. |
| CLI and replay | [Cli parsing](https://github.com/leanprover/lean4-cli/blob/34f029c3662d55f9d83b8231c636030769aaa555/Cli/Basic.lean#L1560-L1567), [Mitos argument handling](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/MitosRun/Cli.lean) and [strict decoding and replay](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run/MitosRun/Verify.lean) | Retain required-field validation and machine-readable errors. Replay independently from trusted pins. No response can confer verification on itself. |

## Lean source pilot

Use [the pinned cases](lean-source-study.md) to test these choices. Keep compiler
APIs outside trusted extraction until the [proof obligations](https://github.com/kitimark/mitos/blob/ab4599a426faf61a95c8ead25517a8cfb4500dd0/docs/architecture.md#lean-source-analysis)
for their claims are met.

| Need | Reuse | Check separately |
|---|---|---|
| Import occurrence | [Gate header parsing](../gate/MitosGate/ImportsCli.lean) and [Lean's header syntax](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Elab/Import.lean#L29-L43) | A list of names loses spans and modifiers. Retain repeated imports and prove coverage for the supported grammar. |
| Provider and impact | [Lake pin checks and module inventory](../gate/MitosGate/Manifests.lean), [loaded modules](../gate/MitosGate/Loaded.lean) and the existing reachability proof | Check the source root and build context. Prove the typed module step and its projection. Keep the repository impact theorem. |
| Declaration and proof navigation | [Lean reference metadata](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Server/References.lean#L206-L216), [constant traversal](../gate/MitosGate/SuitesAudit.lean) | Match artifacts to pinned inputs, convert editor ranges to checked UTF-8 spans and disclose omitted bodies, generated helpers and unresolved references. |

## Why own the response codec

A round trip through a JSON value may still lose information in the printed bytes.
Conversely, a parser can read its own output while accepting invalid input. The
Mitos schema, the exact byte functions and the reader's acceptance rules each need
a statement. Prefer the existing Lean string and UTF-8 lemmas, list and array
operations, and numeric lemmas before writing a new primitive.

In an isolated Lean 4.37.1 check, a derived record decoder accepted an unexpected
`error` field beside `result`. Nested options `none` and `some none` both encoded
as null. Model success and failure as distinct constructors and check fields before
discarding their names. Keep Lean's existing JSON support for tools and comparisons
where its contract fits.
