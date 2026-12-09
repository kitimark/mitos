# Owner calls for P3-004 (#665)

These are the calls that stay with the owner under "What stays with the user". Agents decide
everything else. The task file, [`../P3-004-run-spec.md`](../P3-004-run-spec.md), records each of
those decisions and its reason (Design, the decisions Q1 to Q12), and
[`RATIONALE.md`](RATIONALE.md) records the synthesis.

The row's PR changes `core/Mitos/Core/Spec/Run.lean`, `core/Mitos/Core/Spec.lean` and
`statements.lock`. So it needs your `spec-approved` label, and you merge it (What stays with the
user, Spec approval). That label settles the meaning of every definition and statement in the
row. One choice in that meaning has a measured alternative, so it is asked here.

The call has a recommended default. If you say nothing, the default stands and the work goes on.

## 1. An edge whose key names a missing fact: drop it, or keep it with no chain

**Why it is yours.** It is the meaning of `Run.graph`, `Run.Evidence` and
`Run.EveryEdgeEvidenced`, which the lock pins by value. A change under `core/Mitos/Core/` or to
`statements.lock` needs your `spec-approved` label (What stays with the user, Spec approval).

**The two shapes.**

- **Drop (the default).** `Evidence.chain : Chain`, and `graph` is a `filterMap`. An edge whose
  key names an id that no fact has is left out. Under `Spec.Sound` and `WellFormed`, no edge is
  left out (`graph_keeps_edges`). For the runner's only call, `graph Impl.resolve (admit rs)`,
  `graph_keeps_edges_impl` proves it for every input.
- **Keep.** `Evidence.chain : Option Chain`, and `graph` is a `map`. Every edge is kept, with
  `none` when its key names a missing fact.

**What each costs.** Both were built on the sketch, once each, and both build with 0 `sorry`
(`sketch/CHECK.md`, "B's alternative, measured"; the diffs are in `sketch/alt-option-chain/`).

| | Drop (default) | Keep, with `Option` |
|---|---|---|
| `graph_keeps_edges` | needs `Sound` and `WellFormed` | no hypotheses |
| `eq_graph_iff` | needs `Sound` and `WellFormed` | no hypotheses |
| `EveryEdgeEvidenced` | every record has a chain | adds `∃ c, x.chain = some c ∧` |
| `graph_chain_facts_read` | reads every record's chain | adds `∀ c, x.chain = some c →` |
| what `run/` handles and `graph.json` prints | a chain on every record | also a `none` case, which `Impl.resolve` never produces |
| `Run.lean` | 392 lines at the head (325 in the sketch) | 328 lines on the sketch: a private `chain_of_mem_graph` is added |
| lock lines | 57 at the head (51 in the sketch) | on the sketch, the same 51 names; the type or value of 9 differs |
| change from the default | none | on the sketch, 85 lines of `Run.lean` (41 removed, 44 added) and 8 of `Proofs/Run.lean`; at the head, also the six fixtures that build an `Evidence` with a `Chain` |

**Where they differ.** They differ only on an unsound resolver or ill-formed facts, and neither
reaches the runner. There, the default leaves the edge out of the graph, and the alternative
keeps it with no chain. On the runner's call, both give the same edges, each with its chain.

**Recommended default.** Drop. On the runner's only call, the `none` case never happens, so the
alternative adds a dead branch to `graph.json` and to every consumer. The default's hypotheses
are the ones the runner already has, `resolve_sound` and `admit_wellFormed`.

**How you answer.** For the default, add `spec-approved` to the row's PR when it is green. For the
alternative, say so on #665 or on the design PR before the row's PR opens. The builder then
applies the two measured diffs. That is the cheapest time to answer, because no PR round has
been spent yet.

**If you say nothing.** The default stands. The row's PR builds the drop shape and stops at green,
assigned to you for `spec-approved` and the merge.

## Later steps that stay with you (no question now)

- **The row's PR.** It is class B, so you add `spec-approved` and merge it (What stays with the
  user, Spec approval).
- **A CI step for the compiled-code probe.** It is item 1 of the follow-up issue
  [#1034](https://github.com/kitimark/mitos/issues/1034). The step would run
  `sketch/probe/CompiledCode.lean`'s walk at every head. It changes `gate/` or `.github/`, so you
  merge it (What stays with the user, Trust infrastructure). Until it lands, the row's PR owner runs
  the grep and the probe by hand at the head and puts their output in the PR body.
- **A plan PR**, item 2 of [#1034](https://github.com/kitimark/mitos/issues/1034). It fixes
  `plan/phase-3.md:289-293`, which names a Mathlib lemma that the proofs no longer use, and the
  stale "Waits for" text at `:74-102`. You merge it (What stays with the user, Agent rules and
  plans).
