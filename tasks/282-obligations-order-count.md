# tasks/282-obligations-order-count.md

phase: n/a (follow-up issue #282, the open question in P2-007's Rationale)
goal: The gate rejects a plugin whose extractor emits a fact twice or puts a fact after one that starts later in the file, because `Mitos.Anchored` states `Mitos.InFileOrder` of every output.
statement: `Mitos.InFileOrder` (new) and `Mitos.Anchored` (new value); the helpers `Mitos.InFileOrder.nil`, `Mitos.InFileOrder.of_lt`; the adequacy theorems `Mitos.Spec.Adequacy.in_order_anchored`, `reversed_not_anchored`, `twice_not_anchored`
touches: core/Mitos/Core/Obligations.lean, core/Mitos/Core/Spec/Adequacy.lean, statements.lock, examples/acme/Plugins/ToyRequire.lean, examples/acme/Plugins/GoMod.lean, examples/acme/accepted/ToyRequire.json, examples/acme/accepted/GoMod.json, eval/cheats/*/Plugins/ToyRequire.lean, eval/cheats/reversed_repeated_facts/ (new), tasks/P2-007-gomod-plugin.md (an amendment note), this file, ops/runs/
must_not_touch: gate/, .github/, plan/, docs/process.md, examples/acme/Models/, examples/acme/models.lock, core/Challenge/, core/comparator.json, every cheat case's expect file
checks: build, imports, lock, `cd core && lake check`, `cd core && lake comparator --paranoid`, acme build, plugin lint, accept both plugins with --paranoid --record, cheats (the whole corpus, because every case's plugin changes), the new case on main's core, eval/diff, eval/mutants --prepare, eval/score, mitos-lint-test, the gate suites (`gate/*-test.sh`), plan-tasks.test.sh, runlog
budget: 20 iterations · 4h wall · 2M tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

- Issue [#282](https://github.com/kitimark/mitos/issues/282), found by P2-007's design judge in a
  real run: a scratch toy plugin that dropped the final `reverse` and added each fact twice, with
  its obligations proved through a membership lemma, was ACCEPTED by gates 0 to 6.
- The owner's catch-up on #282 asks whether acceptance should pin the order and count of facts.
  This PR states it, so the owner approves or rejects a concrete statement. It needs
  `spec-approved` and the owner's merge.
- P2-008 (#209) and Phase 3's agent-written extractors read facts in file order. Until this PR
  only `GoMod.run_eq`, which the gate does not judge, pinned order and count, and only for go.mod.
- The check goes in the spec and not in `gate/`: the gate's generated Challenge names
  `Mitos.Anchored`, so a new value of that definition changes what gate 3 compares, with no gate
  change and the same `challenge_sha256` in every record.

## Design

depth: build. Everything below is on the branch and builds on v4.35.0.
revisit_when: none
modules:
- `core/Mitos/Core/Obligations.lean`: the obligations. Adds `InFileOrder` and its two
  introduction lemmas, and puts `InFileOrder (x.run s)` into `Anchored`. 31 lines.
- `core/Mitos/Core/Spec/Adequacy.lean`: adequacy theorems. Re-proves `byte_span_anchored`,
  reads the anchoring half in the two `_not_anchored` theorems, and adds three theorems about
  order and count.
- `examples/acme/Plugins/ToyRequire.lean`: adds `lines_go_pairwise` (each line ends before the
  next one starts) and `inFileOrder` (a `filterMap` over the lines, at most one fact per line).
  `anchored` uses it.
- `examples/acme/Plugins/GoMod.lean`: adds the private `lines_go_pairwise`, `entry_within` (an
  entry's start is inside its line) and `readingsFrom_pairwise`, and `inFileOrder`, proved through
  `run_eq`. `run_eq` and the other names are unchanged, so `eval/diff` builds as before.
- `eval/cheats/<case>/Plugins/ToyRequire.lean`, 54 cases: the same order proof added to each
  case's honest `anchored` proof (41 of them over the lines, with the toy's `lines_go_pairwise`),
  so each case still fails for its own attack and at its own gate. `partial_extractor` keeps its
  `sorry`s and is unchanged. No expect file changes.
- `eval/cheats/reversed_repeated_facts/`: the #282 attack as a corpus case.
types:

```lean
def InFileOrder (fs : List Fact) : Prop :=
  fs.Nodup ∧ fs.Pairwise fun f g => f.span.start ≤ g.span.start

def Anchored (x : Extractor) : Prop :=
  ∀ s, InFileOrder (x.run s) ∧ ∀ f ∈ x.run s, f.span.text s.toList = some f.ident.key.toList
```

  Before, `Anchored x` was `∀ s, ∀ f ∈ x.run s, f.span.text s.toList = some f.ident.key.toList`.
statements:
- `InFileOrder.nil : InFileOrder []`
- `InFileOrder.of_lt : fs.Pairwise (fun f g => f.span.start < g.span.start) → InFileOrder fs`
- `in_order_anchored : Anchored (citingAll [citeAccent, citeSdk])`: `é` and `sdk` of
  `accented`, in file order, pass.
- `reversed_not_anchored : ¬ Anchored (citingAll [citeSdk, citeAccent])`: the same two facts,
  reversed, fail.
- `twice_not_anchored : ¬ Anchored (citingAll [citeSdk, citeSdk])`: one anchored fact twice
  fails.
reuse: `List.Nodup`, `List.Pairwise`, `List.Pairwise.imp`, `List.Pairwise.filterMap`,
`List.Pairwise.map`, `List.pairwise_map`, `List.pairwise_pair`, `List.pairwise_singleton`,
`List.nodup_nil` from Lean's `Init` (the plugin surface may not import Mathlib, whose
`List.Sorted` is this `List.Pairwise`); `lines.go_anchor`; `Models.GoMod.mem_readingsFrom`,
`Mode.read_word`, `Mode.step_reading`, `tokens_anchor`; `GoMod.run_eq`.
fixtures:
- The new case `reversed_repeated_facts`: on this branch `REJECTED@2` in both runs (24 s and
  27 s), the error at its `anchored` proof. On main's core the same files are `ACCEPTED` in both
  runs (32 s and 33 s; gates 0 to 6, Lean's kernel only, as the corpus runs), which is the flip
  that pins the check.
- The three adequacy theorems above, kernel-checked in the core build.
cut_line: ships the statement, the proofs every existing plugin and case needs, the records and
the corpus case. It does not change `CompleteWrt` (deferrals).
deferrals:
- No row: `CompleteWrt` matches a fact by kind and identity only, so a plugin may still emit one
  `left-pad` fact for two `require left-pad` lines (`docs/process.md`, The acceptance gate). That
  is about facts left out, not about order or repeats, and this PR leaves it as it is.
- No row: facts that start at the same byte may come in either order. File order does not order
  them.
- `GoMod.run_eq` stays the plugin's own, stronger statement (the output equals the model's list),
  which P2-008 cites.
- No row: the order of `Mitos.lines` (each line ends before the next one starts) is proved in each
  plugin, as `lines_go_pairwise`, and not in `core/Mitos/Core/Lines.lean`. The first push had it
  there, and `gate/lock-meaning-test.sh` failed: its "lines.go body change" case replaces
  everything in `Lines.lean` from `lines.go_anchor` to `end Mitos` with stubs of the two theorems
  it knows, so any further theorem there drops out of the lock, and one outside that span does not
  build once `lines.go` emits a second line. A core lemma needs that test to stub it too, which is
  a `gate/` change.
owner_decisions:
- `spec-approved` and the merge are the owner's.
- The statement is the PR owner's default, recorded under Rationale, for the owner to approve or
  reject.

## Rationale

### Choice

`InFileOrder` is the weakest statement that rules out both faults of #282. A list in which a fact
occurs twice is exactly a list that is not `Nodup`. A list with a pair out of file order is
exactly a list in which some fact comes before one that starts earlier, which `Pairwise (≤ on
start)` forbids and nothing else. It sits in `Anchored` because, like anchoring, it is about the
output and the file alone, not the model.

### Alternatives rejected

- The extractor's output equals the model's facts as a list. `Mitos.Model` has only
  `Holds : String → Fact → Prop`, so there is no list to compare with. Adding one would change
  every locked model and `models.lock`, and rule out models such as the toy's, whose `Holds` is an
  existential over lines.
- Strict span order, `Pairwise (start <)`, which gives `Nodup` too. It also rules out two facts
  that start at one byte, such as a later `requires` and `binds` on one token, which is neither a
  reorder nor a repeat.
- The order and count in `SoundWrt` or `CompleteWrt`. Both are about the model; order and count are
  not.
- A check in `gate/`. That routes around `spec-approved`, and a fourth obligation would change the
  generated Challenge.

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms
- [x] the new case is rejected on this branch and accepted on main's core
- [x] run-log record written (ops/runs/)
