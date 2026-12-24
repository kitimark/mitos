# CI verdict cache: skip a check that already passed on the same inputs

**Status.** Design, 23 December 2026. Stage 1 is built, in the PR that adds this file, and no check
is cached yet. The text below describes CI before stage 1. The owner accepted the four
recommendations on 23 December 2026 (Decisions).

**Goal.** A pull request runs only the checks whose inputs have no earlier pass. A theorem says that
the result equals a full run. A nightly run uses no cache and tests what the theorem assumes.

## Answer

Yes, this works, and half of it exists. `gate/MitosGate/Workflow/CiSelect.lean` already skips a lane
when the diff touches nothing the lane reads, and `skipped_lane_sees_base` proves that the lane
would see the same files as on the base. Three things are missing:

1. **The base must have passed.** The theorem says "same files as the base", not "passes". Today
   nothing checks that the base passed. The last five `ci` runs on `main` failed (see
   Do first).
2. **The unit is too big.** Any Lean change under `gate/` selects every lane.
3. **The nightly is not cache-free.** Its `full` job and the daily `ci` run both restore `main`'s
   `.lake` tree.

The design replaces "the diff misses this lane" with "this check has a receipt for exactly these
inputs", and gives each slow check its own inputs.

## What CI costs today

From the 55 successful full PR runs of 23 December, 14:25 to 19:29 UTC, medians:

| | |
|---|---|
| Start of the run to `gate` | 714 s (459 to 1281) |
| `build` | 63 s |
| Last lane: wait for a runner, then run | 47 s, then 416 s |
| Last lane to `gate` | 54 s |
| Lane that finished last | `eval` in 33 runs, `eval-1` in 14 |

Slow steps, median of six recent runs: mutant suites 346 s, `lean-tests-3` 167 s, runner suites
164 s, cheat shards 164, 149 and 138 s, kernel replay of core 161 s, oracles 140 s, accept 94 s.
Each lane also spends about 37 s on setup.

## What it would save

A replay of the last 200 merges to `main` (16 to 23 December), using the step times above. "Per
check" assumes that every unchanged check has a receipt, so it is an upper bound.

| | Lane time per run, mean | Longest lane, median | Lanes, mean |
|---|---|---|---|
| Today | 37.1 min | 391 s | 12.0 |
| Per check | 23.7 min | 212 s | 8.6 |

- Whole-lane skipping is not enough. With the same lanes and only the gate split below, runner time
  falls 16% and the median longest lane does not move, because `eval-1` still runs in 72% of merges.
- How often each check would run, against 85 to 90% today: kernel replay 26%, core comparator 28%,
  oracles 29%, mutants 40%, accept 52%, cheats 54%, runner suites 54%, scorecard 57%.
- `lean-tests` stays at 85% and becomes the longest lane. Most of its suites read the working tree,
  so they need declared inputs first. If they could all be skipped, the mean would be 14.4 min.
- 17% of merges change a pin or a file that defines how lanes run. Those run everything, as now.

Time to `gate` should fall by up to about 3 minutes in the median run. It is an estimate: queueing,
`build`, `rules` and `prove` stay.

## Design

### Check, view, key, receipt

- **Check.** One slow step with one verdict, such as `mutants`. A table in Lean, in the style of
  `CiSelect`, names what each check reads.
- **View.** The rows a check may read: path, file mode and SHA-256 of each tracked file. Every view
  also holds the pins, `ci.yml`, `ci-lane.sh`, the setup action and the install scripts. So a
  change to how a check runs is a change to its inputs.
- **Projection.** The job deletes every tracked file outside the view before its first step, as
  lanes do now. A check that reads an undeclared file then fails in the PR that adds the read.
- **Receipt.** The check's name and its whole view, written only after a pass. A lookup compares the
  whole view, as `CacheEntry.cacheHit` does. A failure is never stored.
- **Selection.** The base commit's code computes the keys before any PR code runs. An unreadable
  ledger, an unknown check or any error means that the check runs.

### Split the judging program from the CI program

`docs/process.md` keeps all of `gate/` shared because every lane runs one linked binary. A second
executable, `mitos-judge`, removes that reason. It holds `accept`, `accept-ci`, `cheats`, `core`,
`lint`, `extract`, `built-scan` and `sandbox`. The workflow checks, YAML reader, suite verifier and
vendor check stay in `mitos-gate`.

I built it in a scratch copy with only a new root file and a `[[lean_exe]]` entry. It links, lists
the 38 cases of cheat shard 0, and `accept --all --lint-only` passes. The judging code imports 48 of
the 78 gate modules. The judging lanes can then delete the other 30, so projection enforces the
split.

### Where receipts live

**In an artifact of a `main` run, not in the Actions cache.** A PR run looks in its own cache scope
before `main`'s
([GitHub: dependency caching](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching)),
so an earlier run of the same PR could plant a receipt that hides the real one. The selector instead
downloads the ledger by run ID, and accepts only a completed run of this repository, of this workflow
file, on `main`. `.github/scripts/nightly-baseline.sh` already does this for the scorecard. The
selecting job needs `actions: read`.

This is the lesson of [CVE-2025-36852](https://nvd.nist.gov/vuln/detail/cve-2025-36852): a build
cache that PR runs can write lets a PR poison `main`.

**Who writes.** A Land merge starts no `ci` run on `main`, so a new `main` workflow writes receipts,
started the way `main-cache.yml` is. For each check at `main`'s current tree it:

1. keeps the receipt if the ledger has one;
2. else takes the pass from the merged PR's own green `ci` run, if the keys are equal;
3. else runs the check.

Step 2 matters for cost. 23 December had 149 PR runs and 52 merges. Per-check skipping saves at most
about 33 runner-hours on those. Running every miss again on `main` would cost up to 20 of them. Step
2 trusts nothing new about the merge: that run is why the PR could merge.

### Nightly

- Runs every check on `main` from a cold tree, with no ledger and no restored `.lake`.
- Then compares. A check that fails and has a receipt for the same key is an alarm of its own: the
  job names the receipt and empties the ledger, so every PR runs in full until it is fixed.
- By `red_nightly` below, that alarm has few possible causes: a dishonest receipt, a hash collision,
  or a verdict that depends on something outside the view, such as the runner image, the network or
  chance.
- A receipt expires after 7 days, so a change of runner image cannot hide behind one for longer.

## What is proved, and what is assumed

`gate_eq_full` below: with honest receipts and a hash without collisions, the cached gate and the
full run give the **same verdict** on every tree. `honest_cons` shows that storing a pass keeps the
ledger honest. Lean 4.37.1 accepts the file, with only `propext` and `Quot.sound`.

| Assumption | What supports it |
|---|---|
| A check depends only on its view | Projection covers tracked files in the working tree. The nightly covers Git objects, network, clock and runner image |
| The same view gives the same verdict | The nightly. A flaky check breaks it |
| Every receipt records a real pass | Only a `main` run writes the ledger |
| SHA-256 has no collision among our files | Standard |

The theorem is about this model. The shell and YAML around it are glue, and tests cover them.

### Threat model

In scope: a PR that plants or edits a receipt; a PR that changes the table to skip its own checks; a
check that reads an undeclared tracked file; a red `main`; a missing or malformed ledger; a fork's
branch named `main`.

Out of scope: someone who can already push to `main` or change `.github/` with the owner's merge; a
compromised GitHub or runner image; PR code that forges its own run's evidence, which today's
`prove` does not stop either.

## Options I rejected

- **Key on the compiled judge instead of its source.** It would let comment and proof edits reuse
  receipts. I built six merged PRs that touch judging code, each with its parent. The binary changed
  in all six, including "Correct comments that the code contradicts" (#1471), which also changed one
  call. It saves nothing here, and that key exists only after PR code has run.
- **Keep the diff rule and only shrink the areas.** Cheaper, but a red base still counts as a pass.
- **Receipts written by PR runs for their own later pushes.** Useful, since there are about three
  runs per merge, but it opens the planting problem above. Revisit after stage 4.
- **Lake's artifact cache in CI.** It speeds up builds, and `build` takes 63 s. The time is in
  checks. `LAKE_NO_CACHE=1` stays.

## Do first

These do not depend on the design, and the nightly cannot be the backstop without them. Stage 1
fixes the first two. The third is open.

- **`main` is red.** `rules` fails in `vendor-provenance.sh`: `gate/vendor/l4yaml/PIN` names the
  upstream branch `v4.36.0`, which upstream deleted. The pinned commit is on upstream's `main`.
  PRs pass because the step runs there only when vendored files change.
- **Nobody is told.** The nightly's `ci-on-main` job only starts the `ci` run and ends green
  (#1038, item 1). It must wait for the result.
- **The nightly is always red.** Its `canary` job, an early warning for the next Lean, failed in all
  five latest runs, so a real alarm would be missed. The verdict of `main` needs a workflow of its own.

## Stages

Each is one PR or a few, and useful alone. All touch paths the owner merges.

1. **Fix the backstop.** The pin, a nightly that waits for `main`'s run, and a cold tree for its
   `full` job. The canary's verdict is still open.
2. **Split the slow checks.** Merge #1492 (kernel replay). Add `mitos-judge`. Give the mutants, the
   oracles, the scorecard, the comparator and the judging lanes their own rows in `CiSelect`. This
   needs no receipts and should bring most of the saving, still with the red-base gap.
3. **Receipts in shadow mode.** Write the ledger on `main`. PRs print what they would skip and run
   it anyway. Go on when 100 PR runs and 7 nightlies show no skipped check that failed, except where
   today's rule would skip it too.
4. **Skip on receipts.** `prove` requires, for each check, a pass in this run or a receipt that
   matches. Add the cases below as tests.
5. **Lean test suites.** Declare each suite's inputs, slowest first: `Extract` 164 s,
   `SandboxProbes` 91 s, `NativeDriver` 74 s, `CoreContract` 60 s, `RunBoundary` 56 s.

Tests for stage 4, each of which must make the check run or `prove` fail: one changed byte in a view;
a changed file mode; a receipt of another check; a receipt from a PR run or from a fork's `main`; a
truncated ledger; a base whose check failed; a skipped check with no receipt,
unless the PR changes only docs (Decisions, 2).

## Decisions

The owner accepted these on 23 December 2026.

1. **`main` reuses the merged PR's green run as a receipt** when the keys are equal. Running those
   checks again would cost up to 20 runner-hours on a day like 23 December.
2. **A docs-only PR skips every lane, as today,** even when `main` has no receipt yet. This is the one
   skip without a receipt, so `gate_eq_full` does not cover it.
3. **`mitos-judge` becomes a second trusted executable.** It holds only code that `mitos-gate` has.
4. **A receipt expires after 7 days.**

## The Lean model

It imports only `Init`. Save it as a file and run `lean -DwarningAsError=true <file>`.

```lean
module

public section

/-! Prototype: when may CI take a check's earlier pass instead of running it? Imports only `Init`. -/
namespace MitosGate.Workflow.VerdictCache

/-- What a job can see: `(name, content)` rows. A row is a tracked file, a built binary, or a fact
of the environment such as `env:toolchain`. -/
abbrev Tree := List (String × String)

/-- A check: its name, the rows it may read, and its verdict on exactly those rows. -/
structure Check where
  name : String
  reads : String → Bool
  body : Tree → Bool

/-- The rows CI leaves in the job. It deletes the others before the first step. -/
def Check.view (c : Check) (t : Tree) : Tree := t.filter fun row => c.reads row.1

/-- A run: the body on the projected tree. -/
def Check.passes (c : Check) (t : Tree) : Bool := c.body (c.view t)

/-- A receipt: this check passed on these rows, each content replaced by its digest. -/
structure Receipt where
  check : String
  inputs : List (String × String)
  deriving DecidableEq, Repr

def receipt (h : String → String) (c : Check) (t : Tree) : Receipt :=
  ⟨c.name, (c.view t).map fun row => (row.1, h row.2)⟩

/-- Compare the whole receipt. The name of a cache entry only finds it. -/
def hit (h : String → String) (store : List Receipt) (c : Check) (t : Tree) : Bool :=
  store.contains (receipt h c t)

/-- The checks a run must execute. -/
def todo (h : String → String) (store : List Receipt) (cs : List Check) (t : Tree) : List Check :=
  cs.filter fun c => !hit h store c t

/-- The gate: every check without a receipt ran and passed. -/
def gate (h : String → String) (store : List Receipt) (cs : List Check) (t : Tree) : Bool :=
  (todo h store cs t).all (·.passes t)

/-- The nightly: every check runs. No receipt is an argument. -/
def full (cs : List Check) (t : Tree) : Bool := cs.all (·.passes t)

/-- Every receipt came from a pass of a check of this name, by the same definition. -/
def Honest (h : String → String) (store : List Receipt) (cs : List Check) : Prop :=
  ∀ r ∈ store, ∀ c ∈ cs, r.check = c.name → ∃ t, c.passes t = true ∧ r = receipt h c t

/-- A check cannot see a change outside what it reads: by projection, not by assumption. -/
theorem passes_congr {c : Check} (hv : c.view t = c.view u) : c.passes t = c.passes u := by
  simp only [Check.passes, hv]

/-- Equal digests mean equal rows, when the digest has no collision. -/
theorem view_of_receipt (hinj : ∀ a b, h a = h b → a = b) {c : Check}
    (e : receipt h c t = receipt h c u) : c.view t = c.view u := by
  have e := congrArg Receipt.inputs e
  simp only [receipt] at e
  refine (List.map_inj_right ?_).mp e
  intro a b hab
  exact Prod.ext (Prod.mk.inj hab).1 (hinj _ _ (Prod.mk.inj hab).2)

/-- A hit stands for a pass on the tree at hand. -/
theorem hit_sound (hinj : ∀ a b, h a = h b → a = b) (ok : Honest h store cs) (hc : c ∈ cs)
    (hh : hit h store c t = true) : c.passes t = true := by
  obtain ⟨u, pass, e⟩ := ok _ (List.contains_iff_mem.mp hh) c hc rfl
  rw [passes_congr (view_of_receipt hinj e), pass]

/-- The main theorem: the cached gate and the full run give the same verdict. -/
theorem gate_eq_full (hinj : ∀ a b, h a = h b → a = b) (ok : Honest h store cs) :
    gate h store cs t = full cs t := by
  rw [Bool.eq_iff_iff]
  simp only [gate, full, todo, List.all_eq_true, List.mem_filter, Bool.not_eq_true', and_imp]
  refine ⟨fun g c hc => ?_, fun f c hc _ => f c hc⟩
  cases hh : hit h store c t with
  | true => exact hit_sound hinj ok hc hh
  | false => exact g c hc hh

/-- With no receipts, every check runs. The nightly is the cached gate on an empty store. -/
theorem todo_nil : todo h [] cs t = cs := by simp [todo, hit]

/-- Storing the receipt of a pass keeps the store honest, when check names are unique. -/
theorem honest_cons (ok : Honest h store cs) (uniq : ∀ a ∈ cs, ∀ b ∈ cs, a.name = b.name → a = b)
    (hc : c ∈ cs) (pass : c.passes t = true) : Honest h (receipt h c t :: store) cs := by
  intro r hr d hd hn
  rcases List.mem_cons.mp hr with rfl | hr
  · obtain rfl := uniq c hc d hd hn
    exact ⟨t, pass, rfl⟩
  · exact ok r hr d hd hn

/-- What a red nightly after a green gate proves: a digest collided or a receipt is not honest. -/
theorem red_nightly (g : gate h store cs t = true) (f : full cs t = false) :
    ¬((∀ a b, h a = h b → a = b) ∧ Honest h store cs) := by
  rintro ⟨hinj, ok⟩
  rw [gate_eq_full hinj ok, f] at g
  contradiction

/- The case that path selection alone gets wrong: the diff misses the check, but the base is red. -/
private def judge : Check := ⟨"judge", (· == "p"), (· == [("p", "good")])⟩
#guard gate id [] [judge] [("p", "bad"), ("doc", "new")] == false
#guard gate id [receipt id judge [("p", "good")]] [judge] [("p", "good"), ("doc", "new")]
#guard todo id [receipt id judge [("p", "good")]] [judge] [("p", "good"), ("doc", "new")] |>.isEmpty
#guard gate id [receipt id judge [("p", "good")]] [judge] [("p", "bad")] == false

#print axioms gate_eq_full
#print axioms honest_cons
#print axioms red_nightly
end MitosGate.Workflow.VerdictCache
```

In this model a check's `body` never changes. In CI the program is part of the check, so its sources
must be rows of the view. That is why `mitos-judge` has to be a separate program with its own list of
modules.
