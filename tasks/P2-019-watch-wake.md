# tasks/P2-019-watch-wake.md

phase: 2 (Watch track, #502; milestone 6)
goal: What a caller asks to hear is a closed type whose typed flags read back (`Watch/Topic.lean`), and which facts wake a caller, and of which kind, is decided by identity (the app GitHub names, or an id the caller recorded), quiet posts and the echoes of its own writes, never by the footer; the 19 Topic and Wake statements are proved.
statement: none locked. Named and audited in `gate/MitosGate/Watch.lean`: the 4 statements of `Watch/Topic.lean` and the 15 of `Watch/Wake.lean`, TheTrailerFlagsReadBack (moderate) among them.
touches: gate/MitosGate/Watch/Topic.lean, gate/MitosGate/Watch/Wake.lean, gate/MitosGate/Watch.lean (two imports, and the compiled-code check of its audit in the third, fourth and fifth rounds), gate/watch-test.sh (the list of audited names, and the eleven cases of that check), gate/MitosGate/CtorIdx.lean and gate/MitosGate/Yaml.lean (the fifth round: `main`'s rule for Lean's generated `ctorIdx`, moved out of the YAML audit into a module that both audits import), tasks/P2-019-watch-wake.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, .github/, lakefile.toml, docs/process.md, `tasks/502-watch.md` and `tasks/502-watch/`, every existing gate/ module outside `touches` (`Watch/Time.lean`, `Watch/Route.lean`, `Watch/Voice.lean`, `Watch/KeyMap.lean`, `Watch/Observe.lean` and its two halves, `Watch/Gh.lean`, `Watch/View.lean`, `Watch/View/Health.lean`, `Watch/Feed.lean`, `Watch/Shared.lean` and `WatchCli.lean` among them: imported, never moved or edited), and every path outside `touches` (`tasks/502-watch.md`, must_not_touch)
checks: `lake build`, `lake exe mitos-gate imports`, `lake exe mitos-gate lock --check`, `lake exe mitos-lint-test`, `lake exe mitos-gate cheats` (locally since the row touches `gate/`; it needs `bwrap`), `bash gate/watch-test.sh`, `shellcheck -x gate/watch-test.sh`, `python3 -I .github/scripts/gate-tests.test.py`, `bash .claude/scripts/plan-tasks.test.sh`, `lake exe mitos-gate runlog --head ops/runs`; the Topic and Wake decide fixtures; the results are under Design (checks)
budget: 20 iterations · 2h wall · 1.0M tokens (re-budgeted at the upgrade, see Design, budget; `tasks/502-watch.md` had 95 · 5h · 4M)
escalation: hint → automation → stronger model → pair → split → revisit statement (a statement that looks false gets its counterexample written here and goes to the owner)

## Context
- Plan row P2-019 in `plan/phase-2.md` (Watch track), issue [#568](https://github.com/kitimark/mitos/issues/568). It is PR 7a of `tasks/502-watch/PR-SEQUENCE.md` (Rows). Tracker [#502](https://github.com/kitimark/mitos/issues/502), milestone [Watch: one Lean waiter for GitHub (#502)](https://github.com/kitimark/mitos/milestone/6).
- Waited for: PR 0b ([#583](https://github.com/kitimark/mitos/pull/583), amendment 1, merged on 28 November 2026 at 13:00 UTC, which carries the owner's answer to 5a: each agent's own topics) and P2-018 ([#567](https://github.com/kitimark/mitos/issues/567)), whose PR [#731](https://github.com/kitimark/mitos/pull/731) merged on 29 November 2026 at 20:47 UTC. The upgrade ran on that PR's head `70a9e6b` (revisit_when).
- Amendment 1 (`tasks/502-watch/AMENDMENT-1.md`, landed by PR 0b) changed this row: it adds `Watch/Topic.lean` (kinds, scope, what rides, the subscription and its typed flags), and `Wake` gives each fact its kind; 19 statements, was 13. The body of #568 still has the row as it was before the amendment: its Files line names only `Watch/Wake.lean` and `Watch.lean`, and its Check line says "the 13 Wake statements". This file, amendment 1 and row 7a of `PR-SEQUENCE.md` are right: 19 statements, and `Watch/Topic.lean` is part of the row. The issue body is the root's to correct.
- Role: PR owner, hard (`opus`, `xhigh`). The row touches `gate/`, so it is trust-critical: it also needs an `opus` verifier at `xhigh` or above, and the owner merges it.
- The design: `tasks/502-watch.md` (the Design block) and `tasks/502-watch/` (`DESIGN.md` with the owner's questions, `AMENDMENT-1.md`, `PR-SEQUENCE.md`, `HANDOVER.md`, `REVIEW-LOG.md` and `sketch/`). This file is the row's slice at build depth. Where it differs from those files, this file is right for this row, and Design (deviations) lists each difference.
- The Architect's upgrade wrote the Lean of the slice on the real paths: every body, the 19 statements proved, 27 decide fixtures, and the 19 new names in the suite's audit list. It ran 38 wrong versions, each alone. The build (P2-019-builder-1) answered the two reviews of that commit (review of the upgrade), added cases to the fixtures for 49 more wrong versions (87 in all, each alone), and ran every check again, on `70a9e6b`. The PR owner (P2-019-pr-owner-1) judged the `/no-comments` pass and took what it accepted (no-comments), rebased the one commit onto `main` at `4abd63c` with no conflict, ran every check and the 87 wrong versions again there (checks, wrong versions), and opened the PR, [#756](https://github.com/kitimark/mitos/pull/756), at `a97e789`. The second PR owner (P2-019-pr-owner-2) answered the two verdicts at that head in a second commit on it, still on `4abd63c` (verdicts at `a97e789`): the Opus verifier's one blocking finding, that nothing pinned `Scope.coversChange` for the repo scope or for an item scope of more than one pull, and two of the minor findings, with the plain theorem `Scope.coversChange_iff` and five cases in `eachFactHasItsKind` (wrong versions 88 to 91); then it ran every check and the 91 wrong versions again. Both verifiers failed that head, `9a7b826`, on one class (#759): functions in the threat model that only point cases pinned. The third PR owner (P2-019-pr-owner-3) took the third and last round: a plain theorem that states each such function on every input (characterizing theorems), a fixture case for each named wrong version (92 to 113), and one commit for the second and third rounds on `a97e789`, whose message names no model (verdicts at `9a7b826`). Two hunters then attacked that commit before it was pushed. Each wrong version that still built gave a function another body in compiled code with `@[implemented_by]`, which no theorem sees, so the same round added a check of compiled code to the audit of `Watch.lean`, with eight cases in `gate/watch-test.sh` (compiled code, the hunters on the third round). The Opus verifier passed that head, `3bfa651`, and the Sonnet verifier failed it on one blocking finding: the check did not refuse `@[init]` on a constant, so three wrong versions of `Topic.lean` built and passed every check (verdicts at `3bfa651`). The owner chose a fourth, narrow round on the PR. The fourth PR owner (P2-019-pr-owner-4) added the refusal of init code and a ninth planted case, and listed every way Lean v4.35.0 lets a constant's compiled code differ from its definition, with what the check does with each (compiled code), in one more commit on `3bfa651`, with no rebase. Its CI was red (ci run 46357525266): CI builds the head merged into `main`, which had moved to Lean v4.36.0 (P2-011, `8a1ec21`), and v4.36.0 gives every inductive type with more than one constructor an `unsafe` `T.ctorIdx._impl` and puts `@[implemented_by]` on `T.ctorIdx`, so the check refused Lean's own code. The owner chose a fifth round on v4.36.0. The fifth PR owner (P2-019-pr-owner-5) rebased the three commits onto `main` at `6548f64` with no conflict, built them with Lean v4.36.0 from its GitHub release, moved `main`'s rule for that generated code out of the YAML audit into `gate/MitosGate/CtorIdx.lean`, which both audits now use, added two planted cases, and checked the list of compiled code again against v4.36.0's sources (compiled code), in a fourth commit.

## Design
PR 7a's slice of `tasks/502-watch.md`; its row in `tasks/502-watch/PR-SEQUENCE.md` sets the files, the gate and the check.
depth: build. The slice type-checks with the repository's toolchain (Lean v4.35.0) on `main` at `4abd63c`: `lake build` passes with the files below. Every body is written. The 19 statements, the 27 decide fixtures and 81 plain theorems (52 of them the third round's) are proved with no `sorry`, and the audit lists 77 names (58 of P2-013 to P2-018, 19 of this row). Since the third round the audit also refuses a declaration that compiled code runs from other code than its definition (compiled code). Since the fifth round the commits are on `main` at `6548f64` and build with `main`'s Lean v4.36.0 and Mathlib v4.36.0 (checks).
revisit_when: settled. #731 (P2-018) merged on 29 November 2026 at 20:47 UTC; on `main` at `4abd63c`, onto which the PR owner rebased the commit with no conflict, every file under `gate/` is the file of `70a9e6b` but `gate/MitosGate/Lock.lean` and `gate/lock-package-test.sh` (#621), which this row neither reads nor changes, and `tasks/502-watch.md`, `tasks/502-watch/`, `docs/process.md` and `.claude/scripts/plan-tasks.test.sh` are the same; every check ran again there (checks). Question 11 (`peers` off by default): the owner answered the open questions of amendment 1 on #583 with "ok, follow your recommendation." ([comment](https://github.com/kitimark/mitos/pull/583#issuecomment-7239620197), 28 November 2026 13:00 UTC), and this upgrade reads it as yes to 11, the root's recommendation (`tasks/502-watch.md`, owner_decisions, still lists 11 as open). The default topic, re-checked against that answer: `Topic` hears `Kinds.everyButPeers` on `.repo`, and `Subscription` lets `Rides.byDefault` (`outside`) ride; `theDefaultIsACatchAll` pins all of it, `peers` off included. An issue comment the owner makes through the Claude app is `peers` for a Claude caller and wakes none that does not hear `peers`; the owner's review-route posts through it are `words`, because the review routes have no app key (`via` is absent, so the speaker is `untold`), as question 11 says. If the owner meant otherwise, the change is `Kinds.everyButPeers` and that fixture, nothing else. What this row reads from P2-013 to P2-018, for whoever changes one of these later: `Land.Pr`; `Epoch`, `Excerpt.of`, `Said`, `Post` (`place`, `id`, `speaker`, `excerpt`), `Post.of`, `Speaker` (`typed`, `app`, `untold`), `Place`, and the fixtures `codexCatchUp`, `ownerQuotesAFooter` and `agentReviewReply` (Voice); `ItemKind` (`post`, `close`, `openPull`), `Refused`, `ClosedPull` (`number`, `merged`), `Names` with `Names.of` and `Names.mem_of`, `Author`, `PullFacts` (`author`, `labels`, `assignees`), `Run` (`pending`, `done` with a `String`), `Checks.get`, `Listed` and `Listed.all`, `Fixed`, `Sha40` (Observe); `Delta`, `Change`, `HeadFacts`, `Health`, `Began`, `View.diff` and the fixtures `shaA`, `shaB`, `pull7`, `fixed7`, `read7` and `greenGate` (View); `Shared` (`gen`, `polls`, `failStreak`, `view`), `Shared.step`, `Poll` and the fixtures `s0`, `okStep` and `tNow` (Shared and Feed); and the audit of `Watch.lean`.
library: Lean core only. `gate/` may import only `Init`, `Std`, `Lean` and `MitosGate` (`gateImports` in `gate/MitosGate/Imports.lean`, the same on `main` at `4abd63c`), so Mathlib and Batteries are closed to every file of this row, and the row adds no library import: `Watch/Topic.lean` imports `MitosGate.Land` (for `Land.Pr`), `Watch/Wake.lean` imports `MitosGate.Watch.Shared` and `MitosGate.Watch.Topic`, and `Watch.lean` adds `MitosGate.Watch.Topic` and `MitosGate.Watch.Wake` to its imports. For the third round's check of compiled code it also imports three modules of Lean itself, `Lean.Compiler.ExternAttr`, `Lean.Compiler.ImplementedByAttr` and `Lean.Util.Recognizers`, and for the fourth round's a fourth, `Lean.Compiler.InitAttr` (compiled code), all of which `gateImports` allows. The fifth round's check reuses `main`'s rule for Lean's generated `ctorIdx`, `generatedCtorIdxImpl`, which the YAML audit has had since the L4YAML bump, rather than writing a second copy: the rule and its helpers move unchanged from `gate/MitosGate/Yaml.lean` into `gate/MitosGate/CtorIdx.lean`, which imports only modules of Lean, and `Yaml.lean` and `Watch.lean` import it (compiled code). The core names the proofs use, all from `Init`, are listed under reuse; among them `List.mergeSort` (`Init.Data.List.Sort.Basic`) with `List.mergeSort_cons`, `List.pairwise_mergeSort` and `List.mem_mergeSort` (`Init.Data.List.Sort.Lemmas`). One own definition is kept where core has one: `WriteRecord.inOrder`, an insertion sort by `WriteRecord.precedes` (with `WriteRecord.insert`), because core's `List.mergeSort` is defined by well-founded recursion and does not reduce under `decide +kernel` (tried at the upgrade: the kernel's reduction gets stuck in `unassignThenAssignInOnePollIsQuiet`), core's `Array.insertionSort` has no lemma, and Mathlib's `List.insertionSort` is closed to `gate/`. Its bridge theorem is `WriteRecord.inOrder_eq_mergeSort` (`inOrder rs = rs.mergeSort WriteRecord.precedes`, with `precedes_trans`, `precedes_total` and `insert_append`), in `Wake.lean`, which may import core; `WriteRecord.mem_inOrder` is `List.mem_mergeSort` through it. No other own definition or lemma has a library match (a later Mathlib refactor, below). Four of the third round's checks have a core lemma for a proof: `Kinds.items_sublist` and `Rides.items_sublist` (`List.filter_sublist`), `Subscription.ofFlags?_eq` (`List.foldlM_append`) and `applyWrites_eq` (`List.foldl_append`). Each states a fact about this row's own definition, kept to pin that definition (#759), and no proof uses it. `applyWrites_eq` is not the upgrade's deleted `applyWrites_cons` (ruling 11): it states the last write, not the first, and no proof rewrites with it. Refactor-first rows this row waits for: none.

### modules

| File | The one topic it owns | Lines as built | Budget for this row | Layout copies |
|---|---|---|---|---|
| `gate/MitosGate/Watch/Topic.lean` | what a caller asks to hear: kinds, scope, rides, the subscription, its typed flags and their read-back, the overlap hint | 466 (398 before `namespace Fixture`) | 470 | `Observe.lean`'s `Listed` (now in `Observe/Pulls.lean`) |
| `gate/MitosGate/Watch/Wake.lean` | identity, quiet posts, echoes of one's writes and their order, which changes wake, the kind of each fact (with the closed `Conclusion`), tiers | 922 (662 before `namespace Fixture`) | 930 | `Land` wake plus `Carry.lean` |
| `gate/MitosGate/Watch.lean` | imports of the pure modules and their audit (`MitosGate.WatchAudit`) | 102 (57 before the third round's check, 94 before the fourth round's, 96 before the fifth round's) | 105 | `Snapshot.lean` |
| `gate/watch-test.sh` | the suite; this row adds its 19 audited names and the eleven cases of the compiled-code check | 693 (638 before the row, 646 before the third round's check, 677 before the fourth round's case, 681 before the fifth round's two) | 700 | `gate/speech-test.sh` |
| `gate/MitosGate/CtorIdx.lean` | the rule that trusts Lean's generated `T.ctorIdx` and `T.ctorIdx._impl` (`generatedCtorIdxImpl` and its helpers) | 121, new in the fifth round: the 108 lines that left `Yaml.lean`, its imports and its namespace | 121 | `Surface.lean` |
| `gate/MitosGate/Yaml.lean` | the YAML reader and its audit (`main`'s, not this row's) | 802 (910 on `main`): 108 lines move out, its imports and three `open` lines change | not set by this row: the round only takes lines out | (`main`'s) |

`tasks/502-watch.md` budgets `Topic.lean` at 320 and `Wake.lean` at 400, with the sketches at 220 and 242 before any proof. `Topic.lean` stays within its 320: 320 after the build's fixture cases, and 305 after the `/no-comments` pass took out its one doc comment. The proofs (about 300 lines with the plain theorems) and the 19 fixtures (about 220) put `Wake.lean` at 767 at the upgrade and 780 after the build's cases (768 after the `/no-comments` pass, and 778 after the second round's plain theorem and five cases), so 780 is the Architect's new number (`tasks/502-watch.md`, modules: the Architect re-budgets each file at its upgrade). The third round re-budgets both files (deviations 12): `Topic.lean` is 466 of a new 470, with 156 lines of plain theorems and 5 of fixture cases, and `Wake.lean` 922 of a new 930, with 127 and 17. These lines are the class fix of #759, a theorem that states each function's result on every input, so that a wrong version of any function the threat model names fails the build (characterizing theorems). Each one is a check, so a larger file is the right trade here. The same round re-budgets `Watch.lean`, 94 of a new 100, and `gate/watch-test.sh`, 677 of a new 690 (deviation 13): 37 lines of the audit's compiled-code check, and 31 of its eight cases (compiled code). The fourth round adds 2 lines to `Watch.lean` (96) and 4 to the suite (681), within those budgets (deviation 14). The fifth round adds 6 lines to `Watch.lean` (102: the import of `MitosGate.CtorIdx`, and five lines that let Lean's generated `ctorIdx` pass) and 12 to the suite (693: two planted cases), past 100 and 690, so it raises the two budgets to 105 and 700 (deviation 15). Each case pins one half of the rule; one case for both would have to accept either of two errors, whichever constant the walk meets first. `Wake.lean` is past 400 lines, and `tasks/502-watch.md` plans no split for it. A split, for example the echoes (`Write`, `WriteRecord`, the order, `liveWrites`, `applyWrites`, `explains`, `explainsClose` and their lemmas, about 260 lines) into `Watch/Echo.lean`, or the fixtures into `Watch/Wake/Fixtures.lean`, needs a file outside `touches`, so it is an open question for the owner and not done here (owner_decisions). A file that passes its budget for this row is a deviation the PR body reports.

### types

As they type-check. `Pr` is `Land.Pr`. Everything not defined here is P2-013's to P2-018's, unchanged.

```
-- Watch/Topic.lean
inductive Scope | repo | items (ns : List Pr)                                   -- DecidableEq, Repr
Scope.covers : Scope → Pr → Bool
Scope.meets : Scope → Scope → Bool              -- repo meets every scope; two item lists meet on a shared number
inductive Kind | words | agents | peers | passed | failed | pulls | outside | alarms   -- DecidableEq, Repr
Kind.every : List Kind                          -- the eight, in that order
Kind.name : Kind → String                       -- "words", …, "alarms"
Kind.ofName? (s : String) : Option Kind         -- Kind.every.find? (·.name == s)
structure Kinds where words agents peers passed failed pulls outside alarms : Bool := false   -- DecidableEq, Repr
Kinds.has : Kinds → Kind → Bool
Kinds.add : Kinds → Kind → Kinds
Kinds.ofList (ks : List Kind) : Kinds           -- ks.foldl Kinds.add {}
Kinds.items (ks : Kinds) : List Kind            -- Kind.every.filter ks.has
Kinds.everyButPeers : Kinds
structure Rides where passed failed outside alarms : Bool := false              -- DecidableEq, Repr
Rides.has : Rides → Kind → Bool                 -- false for words, agents, peers and pulls
Rides.add? : Rides → Kind → Option Rides        -- none for words, agents, peers and pulls
Rides.ofKinds? (ks : List Kind) : Option Rides  -- ks.foldlM Rides.add? {}
Rides.items (r : Rides) : List Kind             -- Kind.every.filter r.has
Rides.byDefault : Rides                         -- { outside := true } (default 6)
structure Topic where hears : Kinds := Kinds.everyButPeers; on : Scope := .repo  -- DecidableEq, Repr
Topic.catchAll (t : Topic) : Bool               -- on is repo, and it hears every kind but peers
structure Subscription where topic : Topic := {}; rides : Rides := Rides.byDefault   -- DecidableEq, Repr
inductive Flag | topics (ks : List Kind) | on (ns : List Pr) | ride (ks : List Kind)  -- DecidableEq, Repr
Subscription.flags (sub : Subscription) : List Flag
  -- topics unless everyButPeers, on unless repo, ride unless byDefault, in that order
Subscription.add? (sub : Subscription) : Flag → Option Subscription
  -- none: an empty topics, an on that is empty or not strictly increasing, a ride kind that cannot ride
Subscription.ofFlags? (fs : List Flag) : Option Subscription   -- fs.foldlM Subscription.add? {}
Subscription.canonical (sub : Subscription) : Bool
  -- hears is not empty, and an items scope is not empty and strictly increasing
Topic.overlap (app app' : String) (t t' : Topic) : List Kind
  -- []: either is a catch-all, or the scopes do not meet; else the kinds both hear,
  --   agents and peers only when the two apps are one

-- Watch/Wake.lean
structure Consumer where app name : String                                       -- DecidableEq, Repr
structure PostRecord where place : Place; id : Nat                               -- DecidableEq, Repr
inductive Write                                                                  -- DecidableEq, Repr
  | assign (p : Pr) (login : String) | unassign (p : Pr) (login : String)
  | label (p : Pr) (name : String) | unlabel (p : Pr) (name : String) | merge (p : Pr) | close (p : Pr)
structure WriteRecord where gen : String; pollsAtWrite seq : Nat; write : Write     -- DecidableEq, Repr
  -- pollsAtWrite (the design's afterPoll): Shared.polls when the write was recorded; seq orders the writes of one poll interval
WriteRecord.live (gen : String) (ackedPoll : Nat) (r : WriteRecord) : Bool  -- r.gen == gen && ackedPoll ≤ r.pollsAtWrite + 1
WriteRecord.precedes (r s : WriteRecord) : Bool -- (r.pollsAtWrite, r.seq) ≤ (s.pollsAtWrite, s.seq)
WriteRecord.insert (r : WriteRecord) : List WriteRecord → List WriteRecord
WriteRecord.inOrder : List WriteRecord → List WriteRecord   -- insertion sort; = List.mergeSort by precedes
liveWrites (gen : String) (ackedPoll : Nat) (rs : List WriteRecord) : List Write
  -- the writes of the live records, by (pollsAtWrite, seq), whatever order rs lists them in
quiet (recorded : List PostRecord) (p : Post) : Bool   -- typed: false; app and untold: ⟨place, id⟩ is recorded
Names.add (n : Names) (x : String) : Names;  Names.drop (n : Names) (x : String) : Names
PullFacts.apply (p : Pr) (f : PullFacts) : Write → PullFacts   -- one write, if it is about p
applyWrites (p : Pr) (ws : List Write) (b : PullFacts) : PullFacts   -- ws.foldl (PullFacts.apply p) b
Write.about : Write → Pr
explains (ws : List Write) : Change → Bool
  -- a pull change with a before and an after, a write about that pull, and applyWrites p ws before = after
explainsClose (ws : List Write) (c : ClosedPull) : Bool   -- a merge by .merge only, a close by .close only
inductive Conclusion                                                             -- DecidableEq, Repr
  | success | skipped | neutral | failure | cancelled | timedOut | actionRequired | stale | unseen (text : String)
Conclusion.ofText : String → Conclusion         -- GitHub's names, lowercase; any other text is unseen
Conclusion.passes : Conclusion → Bool           -- success, skipped and neutral; every constructor listed
finishedWhere (want : Conclusion → Bool) (b : Option HeadFacts) (a : HeadFacts) : Bool
  -- a check of Listed.all is done in a with a wanted conclusion, and b is not the same sha done the same
finishedNew failedNew passedNew : Option HeadFacts → HeadFacts → Bool   -- want: any, ¬passes, passes
Change.wakes : Change → Bool
Change.pr? : Change → Option Pr
Scope.coversChange (sc : Scope) (ch : Change) : Bool
Change.leaves : Change → Option Pr
Post.kind (app : String) (p : Post) : Kind      -- app s: peers if s = app, else agents; typed, untold: words
Author.kind : Author → Kind                     -- own: pulls; outside: outside
inductive LineKinds | one (k : Kind) | passedAndFailed                          -- DecidableEq, Repr
LineKinds.items : LineKinds → List Kind
Change.lineKinds? : Change → Option LineKinds
  -- none: a head with nothing newly finished or with no after, a pull with no before and no after
Change.kinds (ch : Change) : List Kind          -- the items of lineKinds?, or []
Refused.lineKind (x : Refused) : Kind           -- post: words; close: pulls; openPull: outside
inductive Tier | words | owned | outside                                         -- DecidableEq, Repr
```

### statements

Word for word as they type-check, each `def Name : Prop` with `theorem name : Name` beside it. All 19 are proved, with no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound` (the audit). The meaning of each is the sketch's. 16 are the sketch's text; three changed by the least change, two because reshape 1 takes `Wake.passingConclusions` out (reshape), and one by the rename that the `/no-comments` pass asked for (no-comments):

- AChangeIsAboutItsOwnKind: `c ∈ passingConclusions` became `(Conclusion.ofText c).passes = true`.
- AHeadLineFailsOnANewFailure: `c ∉ passingConclusions` became `(Conclusion.ofText c).passes = false`.
- ARecordIsSpentTwoPollsLater: `r.afterPoll` became `r.pollsAtWrite`, the field's new name (ruling 12).

```
-- Watch/Topic.lean
def KindNamesReadBack : Prop :=
  ∀ k : Kind, k ∈ Kind.every ∧ Kind.ofName? k.name = some k

def ACatchAllHearsEveryKindButPeers : Prop :=
  ∀ t : Topic, t.catchAll = true → t.on = .repo ∧ ∀ k : Kind, k ≠ .peers → t.hears.has k = true

def OnlyChecksAlarmsAndOutsideRide : Prop :=
  ∀ (r : Rides) (k : Kind), r.has k = true →
    k = .passed ∨ k = .failed ∨ k = .outside ∨ k = .alarms

def TheTrailerFlagsReadBack : Prop :=
  ∀ sub : Subscription, sub.canonical = true → Subscription.ofFlags? sub.flags = some sub

-- Watch/Wake.lean
def TypedWordsAreNeverQuiet : Prop :=
  ∀ recorded (p : Post), p.speaker = .typed → quiet recorded p = false

def QuietNeedsARecord : Prop :=
  ∀ recorded (p : Post), quiet recorded p = true →
    p.speaker ≠ .typed ∧ ⟨p.place, p.id⟩ ∈ recorded

def UntoldIsHeardUnlessRecorded : Prop :=
  ∀ recorded (p : Post), p.speaker = .untold →
    (quiet recorded p = true ↔ ⟨p.place, p.id⟩ ∈ recorded)

def QuietIgnoresTheText : Prop :=
  ∀ recorded (p : Post) e, quiet recorded p = quiet recorded { p with excerpt := e }

def TheSpeakerDecidesThePostKind : Prop :=
  ∀ (app : String) (p : Post),
    (p.speaker = .app app → p.kind app = .peers) ∧
    (∀ s, p.speaker = .app s → s ≠ app → p.kind app = .agents) ∧
    ((∀ s, p.speaker ≠ .app s) → p.kind app = .words)

def AChangeIsAboutItsOwnKind : Prop :=
  (∀ d, ∀ k ∈ (Change.head d).kinds, k = .passed ∨ k = .failed) ∧
  (∀ p b (a : HeadFacts) n c, a.checks.get n = some (.done c) →
    (Conclusion.ofText c).passes = true →
    (∀ x, b = some x → x.sha ≠ a.sha ∨ x.checks.get n ≠ some (.done c)) →
    .passed ∈ (Change.head ⟨p, b, some a⟩).kinds) ∧
  (∀ d, (Change.health d).kinds = [.alarms]) ∧
  (∀ p b (a : PullFacts), (Change.pull ⟨p, b, some a⟩).kinds = [a.author.kind]) ∧
  (∀ p (b : PullFacts), (Change.pull ⟨p, some b, none⟩).kinds = [b.author.kind])

def AHeadLineFailsOnANewFailure : Prop :=
  ∀ p b (a : HeadFacts), .failed ∈ (Change.head ⟨p, b, some a⟩).kinds ↔
    ∃ n c, a.checks.get n = some (.done c) ∧ (Conclusion.ofText c).passes = false ∧
      ∀ x, b = some x → x.sha ≠ a.sha ∨ x.checks.get n ≠ some (.done c)

def FinishedCheckWakes : Prop :=
  ∀ p b (a : HeadFacts) n c, a.checks.get n = some (.done c) →
    (∀ x, b = some x → x.sha ≠ a.sha ∨ x.checks.get n ≠ some (.done c)) →
    Change.wakes (.head ⟨p, b, some a⟩) = true

def OnlyPendingIsQuiet : Prop :=
  ∀ p b (a : HeadFacts), Change.wakes (.head ⟨p, b, some a⟩) = false →
    ∀ n c, a.checks.get n = some (.done c) →
      ∃ x, b = some x ∧ x.sha = a.sha ∧ x.checks.get n = some (.done c)

def EchoAddsOnlyWhatWasWritten : Prop :=
  ∀ ws p (b a : PullFacts), explains ws (.pull ⟨p, some b, some a⟩) = true →
    (∀ x ∈ a.labels.items, x ∉ b.labels.items → .label p x ∈ ws) ∧
    (∀ x ∈ a.assignees.items, x ∉ b.assignees.items → .assign p x ∈ ws)

def EchoDropsOnlyWhatWasWritten : Prop :=
  ∀ ws p (b a : PullFacts), explains ws (.pull ⟨p, some b, some a⟩) = true →
    (∀ x ∈ b.labels.items, x ∉ a.labels.items → .unlabel p x ∈ ws) ∧
    (∀ x ∈ b.assignees.items, x ∉ a.assignees.items → .unassign p x ∈ ws)

def NoLiveWriteNoEcho : Prop :=
  (∀ ch, explains [] ch = false) ∧ ∀ c, explainsClose [] c = false

def ARecordIsSpentTwoPollsLater : Prop :=
  ∀ gen acked (r : WriteRecord), r.pollsAtWrite + 2 ≤ acked → r.live gen acked = false

def ARecordOfAnotherGenerationIsDead : Prop :=
  ∀ gen acked (r : WriteRecord), r.gen ≠ gen → r.live gen acked = false

def OnlyAMergeExplainsAMerge : Prop :=
  ∀ ws (c : ClosedPull), explainsClose ws c = true →
    (c.merged = true → .merge c.number ∈ ws) ∧ (c.merged = false → .close c.number ∈ ws)
```

How each was proved, for the verifier: KindNamesReadBack by `cases k` and `decide +kernel` per kind; ACatchAllHearsEveryKindButPeers from `Topic.catchAll_iff`; OnlyChecksAlarmsAndOutsideRide by `cases k` and `simp`; TheTrailerFlagsReadBack (moderate) by the proof plan of `tasks/502-watch.md`: `Kinds.ofList_items` (256 Bool cases) and `Rides.ofKinds?_items` (16), `Kinds.items_ne_nil` for a `Kinds` that is not empty, then a split on the scope and on whether `hears` and `rides` are their defaults, each closed by `simp`. QuietIgnoresTheText is `rfl`, and the quiet statements, the post kind and the record statements unfold one definition. The head statements go through `finishedWhere_iff` and `Change.kinds_head`; OnlyPendingIsQuiet takes the contrapositive with `Classical.byContradiction`. The echo statements go through `explains_pull` and the four `applyWrites_*` lemmas, by induction on the writes. The axioms, by `#print axioms`: `propext` alone for KindNamesReadBack, OnlyChecksAlarmsAndOutsideRide, ARecordOfAnotherGenerationIsDead and OnlyAMergeExplainsAMerge; `propext` and `Quot.sound` for ACatchAllHearsEveryKindButPeers, TheTrailerFlagsReadBack, AChangeIsAboutItsOwnKind, AHeadLineFailsOnANewFailure, FinishedCheckWakes and ARecordIsSpentTwoPollsLater; all three for the other nine. No statement is EXPENSIVE, and none needs a raised `maxHeartbeats` or `maxRecDepth`.

What each statement leaves open, and what closes it (the statement alone allows the wrong definition; the fixture or the plain theorem named rules it out, and the wrong version named shows it):

- TypedWordsAreNeverQuiet, QuietNeedsARecord, UntoldIsHeardUnlessRecorded and QuietIgnoresTheText all hold for a `quiet` that is false for every app post, so an agent's recorded catch-up would wake its own writer (wrong version 21). `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot` and `rootCatchUpWakesCodex` rule it out. QuietIgnoresTheText is `rfl`, and it is not empty: it pins that `quiet` never reads the text, so it fails for each footer rule (wrong versions 11 and 37).
- AChangeIsAboutItsOwnKind and AHeadLineFailsOnANewFailure are stated against `Conclusion.ofText` and `Conclusion.passes`, which they do not pin: a `passes` that is true for `cancelled` (wrong version 26) or for a text never seen (27) satisfies both. The plain theorem `Conclusion.passes_ofText` (a text passes exactly when it is `success`, `skipped` or `neutral`) and `aCancelledOrUnseenConclusionFails` rule both out. Whether `passes_ofText` becomes a named statement is the owner's (question 1).
- AChangeIsAboutItsOwnKind gives `passed` for a newly passed check, one way only: a `passedNew` that is true for every newly finished check, so that a lone red gate is both `passed` and `failed`, satisfies all 19 statements (wrong version 46; in the full build only the proof shapes of `finishedNew_iff` and `aChangeIsAboutItsOwnKind` fail, not the statements). `aRedGateFailsAndAGreenHeadPasses` and `aCancelledOrUnseenConclusionFails` rule it out. The converse as a statement is the owner's (question 1).
- AChangeIsAboutItsOwnKind's first part holds for the sketch's fillers, a `[.passed]` for a head with nothing newly finished or with no head after it (wrong versions 32 and 33). `aFinishedCheckOnANewHeadWakes` pins `lineKinds? = none` for both.
- FinishedCheckWakes holds for a head line that always wakes, and OnlyPendingIsQuiet then has nothing to prove (wrong version 38). `aFinishedCheckOnANewHeadWakes` rules it out: the same sha done the same, a pending check and a head that left do not wake.
- EchoAddsOnlyWhatWasWritten, EchoDropsOnlyWhatWasWritten and NoLiveWriteNoEcho hold for an `explains` that is always false, so every echo would wake its writer (wrong version 13); OnlyAMergeExplainsAMerge and the close half of NoLiveWriteNoEcho hold for an `explainsClose` that is always false. `echo224`, `echo239`, `unassignThenAssignInOnePollIsQuiet` and `aWriteThenTenQuietMinutesStillExplainsItsEcho` rule out the first, `echo224` and `aMergeIsExplainedOnlyByAMerge` the second. They also hold for an `explains` that needs every live write to be about the pull, so that the writer's echo on one pull wakes it while it has a live write on another (the #224 noise, wrong version 45): `echo224`'s case with a live label on #225 rules it out. A `Names.drop` that drops every name breaks EchoDropsOnlyWhatWasWritten (wrong version 66), and `echo239`'s unlabel of `y` from `x` and `y` pins it in a fixture too.
- ARecordIsSpentTwoPollsLater and ARecordOfAnotherGenerationIsDead hold for a `live` that is always false, and for one spent a poll early (wrong version 15). The plain theorem `WriteRecord.live_iff` (live exactly when the generation is the same and the acked poll is at most `pollsAtWrite + 1`) and `aRecordIsLiveForTwoPolls` rule both out.
- No statement reads `liveWrites`' order or what it holds: `unassignThenAssignInOnePollIsQuiet` and `writesOfTwoPollsKeepTheirOrder` pin the order (wrong versions 18 to 20), and the plain theorems `mem_liveWrites` and `WriteRecord.inOrder_eq_mergeSort` state what it holds and in which order.
- No statement here reads that a failed poll leaves `Shared.polls`, which is what keeps a record alive through ten quiet minutes: P2-018's FailedPollKeepsTheView states it, and `aWriteThenTenQuietMinutesStillExplainsItsEcho` ties it to a record (wrong version 14).
- KindNamesReadBack holds for any distinct names, `agents` and `peers` swapped among them (wrong version 44). `kindsAreEightWithDistinctNames` pins the eight kinds and their text, the vocabulary of `--topics` and `--ride` (`Kind.every.map Kind.name`), and that `Kind.ofName?` refuses `Words` and the empty text; `Render` and `WatchCli.flags?` print and parse that text (P2-021, P2-022).
- ACatchAllHearsEveryKindButPeers holds for a `catchAll` that is always false. The plain theorem `Topic.catchAll_iff` (both ways) and `theDefaultIsACatchAll` rule it out; a catch-all that ignores the scope (wrong version 5) fails `catchAll_iff` and `aWordsAgentAndAPrOwnerOverlapOnWords`.
- OnlyChecksAlarmsAndOutsideRide holds for a `Rides.has` that is always false. TheTrailerFlagsReadBack rules it out with the other definitions, and `theDefaultIsACatchAll` pins that `outside` rides by default.
- TheTrailerFlagsReadBack speaks only of canonical values, so it does not say that `ofFlags?` refuses an empty `--topics`, an unsorted or repeated `--on`, or a kind that cannot ride: `parsedFlagsAreCanonical` and `wordsAndPullsCannotRide` do (wrong versions 6 and 9). The statement does rule out a parse that drops `--on`, which no fixture of the sketch did: `aPrOwnersFlagsReadBack` now does (wrong version 2). It does not fix the order of the printed flags, since the parse reads them in any order: `aPrOwnersFlagsReadBack` pins `topics`, `on`, `ride` (wrong version 50). It also holds for a `canonical` too narrow to cover what the parse makes; `parsedFlagsAreCanonical` checks one parse (wrong version 47), and P2-022 proves it for every parse (deferrals).
- `Topic.overlap`, `Scope.meets`, `Scope.covers`, `Refused.lineKind`, `Author.kind`, `Change.pr?`, `Scope.coversChange`, `Change.leaves` and the wake of a pull change are in no statement. `aWordsAgentAndAPrOwnerOverlapOnWords` pins `Topic.overlap` and `Scope.meets`: a catch-all overlaps nobody, two apps share no `agents`, item scopes meet only on a shared pull, and the repo meets an item scope on either side (wrong versions 5, 7, 42, 43, 48, 57, 76 and 82). `eachFactHasItsKind` pins `Refused.lineKind` and `Author.kind` (29, 36 and 61); `Change.pr?` for the three health kinds that name a pull and for one that names none (40); `Scope.coversChange` for a pull, a head and a health inside and outside an item scope, for a pull in the middle of the three an item scope lists, and for the repo scope on a health that names no pull and on a head (39, 73, 74, 88 and 89), and the plain theorem `Scope.coversChange_iff` states it both ways; `Scope.covers` (49); `Change.leaves` for a pull that left, one that opened and one that changed, and a head that left (41 and 90); the wake of a pull that opened or left (59 and 78) and of an alarm raised, cleared or changed while raised (30 and 91); and that a pull with no before and no after is no line (77). `unassignThenAssignInOnePollIsQuiet` pins that a change of assignees alone wakes (51). In P2-020's lens a wrong one decides who hears what: a PR owner waiting with `--on 512` would hear repo-wide alarms, or miss its own head's `unread` or `rabbitSkipped` alarm, or read an opened pull as one that left; a wait on `--on 7,8` would miss every change on #8 (89), and the catch-all would miss the `stale` and `queued` alarms, which name no pull (88). At `a97e789` the fixtures pinned `Scope.coversChange` only for item scopes of one pull, so 88 and 89 passed every check (verdicts at `a97e789`). At `9a7b826` they still left wrong versions of `Topic.overlap`, `Rides.add?`, `Change.pr?`, `Change.wakes` and `Change.leaves` that passed every check (92 to 109, verdicts at `9a7b826`). Since the third round, each of these functions, and every other one the threat model names, has a plain theorem that states it on every input (characterizing theorems).

No statement looks false against the bodies, so none is marked suspect and no counterexample is written here.

### plain theorems

Not audited, named for what they say, all proved. In `Watch/Topic.lean`: `Kind.mem_every`, `Kinds.mem_items` and `Rides.mem_items` (what `items` holds, both ways, for P2-020's lens and P2-021's text), `Kinds.ofList_items`, `Kinds.items_ne_nil` and `Rides.ofKinds?_items` (the three steps of TheTrailerFlagsReadBack, each over every Bool case by `decide +kernel`: 256, 256 and 16 cases), and `Topic.catchAll_iff`. In `Watch/Wake.lean`: `Listed.mem_all` (every listed check is in `Listed.all`, CodeRabbit included: #687 item 29), `Conclusion.passes_ofText`, `finishedWhere_iff`, `Change.wakes_head` (`rfl`), `Change.kinds_head`, `finishedNew_iff` (a check newly finished either passed or failed), `Change.lineKinds?_isSome_of_wakes` (a change that wakes is a line), `Scope.coversChange_iff` (a scope covers a change exactly when it is the repo, or it lists the pull the change names; the second round, wrong versions 88 and 89), `Names.mem_add`, `Names.mem_drop`, `applyWrites_labels_added`, `applyWrites_assignees_added`, `applyWrites_labels_dropped`, `applyWrites_assignees_dropped`, `explains_pull`, `WriteRecord.precedes_trans`, `WriteRecord.precedes_total`, `WriteRecord.insert_append`, `WriteRecord.inOrder_eq_mergeSort` (the bridge to core's `List.mergeSort`), `WriteRecord.mem_inOrder`, `mem_liveWrites` and `WriteRecord.live_iff`. `tasks/502-watch.md` names NamesOfIgnoresOrderAndRepeats (P2-016's statement in `Observe/Pulls.lean`) as the echo statements' need; the echo proofs need only membership, which P2-016's `Names.mem_of` gives, so they do not use it.

The third round adds 52 more, 25 in `Topic.lean` and 27 in `Wake.lean`: for each function the threat model names, one theorem or two that state its result on every input. The next section lists them.

### characterizing theorems

The third round's class fix ([#759](https://github.com/kitimark/mitos/issues/759)). The PR body's threat model names functions as in scope, but until the third round point fixture cases pinned most of them, so each verifier found one more wrong version that no case reached (verdicts at `9a7b826`). Each function that the threat model names now has a plain theorem that states its result on every input, as an iff or one equation per constructor. So a wrong version of any of them fails the full build, whether or not a fixture case reaches it. The theorems state what the types block says each function does. None changes a definition, and no proof of the 19 statements uses one. Every existing plain theorem was checked as well: the rows marked "kept" already stated their function on every input, and the others (`Kind.mem_every`, the two `mem_items`, the three round trips of TheTrailerFlagsReadBack, `Conclusion.passes_ofText`, `Names.mem_add`, `Names.mem_drop`, the four `applyWrites_*` lemmas, `explains_pull`, `precedes_trans`, `precedes_total`, `mem_liveWrites`, `Change.lineKinds?_isSome_of_wakes`) state a property, one direction or membership only, so each got a theorem beside it.

| Function (threat-model bullet) | Theorem | What it states |
|---|---|---|
| `Scope.covers` (not named; 112) | `Scope.covers_iff` | the repo covers every pull, and an item scope exactly the pulls it lists |
| `Scope.meets` (1) | `Scope.meets_iff`, `Scope.meets_comm` | two scopes meet when one is the repo or they share a pull |
| `Kind.every`, `Kind.name` (1) | `Kind.names` (with KindNamesReadBack) | the eight kinds in their order, each with its text |
| `Kind.ofName?` (1) | `Kind.ofName?_eq_some_iff` | a text reads as a kind exactly when it is that kind's name |
| `Kinds.has` (1) | `Kinds.has_eq` | each kind reads its own field |
| `Kinds.add` (1) | `Kinds.has_add` | adding `k` makes `k` heard and changes no other kind |
| `Kinds.ofList` (1) | `Kinds.has_ofList` | `--topics` hears exactly the kinds it lists, so it replaces the default |
| `Kinds.items` (1) | `Kinds.mem_items` (kept), `Kinds.items_sublist` | the kinds heard, in `Kind.every`'s order, each once |
| `Kinds.everyButPeers` (1) | `Kinds.has_everyButPeers` | every kind but `peers` |
| `Rides.has` (1) | `Rides.has_eq` | `passed`, `failed`, `outside` and `alarms` read their fields; the other four never ride |
| `Rides.add?` (1) | `Rides.add?_eq_none_iff`, `Rides.has_add?` | refused exactly for `words`, `agents`, `peers` and `pulls`; otherwise the kind is added and nothing else changes |
| `Rides.ofKinds?` (1) | `Rides.ofKinds?_eq_none_iff`, `Rides.has_ofKinds?` | refused exactly when a listed kind cannot ride; otherwise exactly the listed kinds ride, so `--ride` replaces the default |
| `Rides.items` (1) | `Rides.mem_items` (kept), `Rides.items_sublist` | the kinds that ride, in `Kind.every`'s order, each once |
| `Rides.byDefault` (1) | `Rides.has_byDefault` | only `outside` |
| the defaults of `Topic` and `Subscription` (1) | `Subscription.defaults` | every kind but `peers` on the repo, and `Rides.byDefault` |
| `Topic.catchAll` (1) | `Topic.catchAll_iff` (kept) | the repo scope, and every kind but `peers` heard |
| `Subscription.flags` (1) | `Subscription.flags_eq` | `topics` unless the default, `on` unless the repo, `ride` unless the default, in that order |
| `Subscription.add?` (1) | `Subscription.add?_eq` | one equation per flag: an empty `--topics`, and an empty, unsorted or repeated `--on`, are refused; `--topics` and `--ride` replace |
| `Subscription.ofFlags?` (1) | `Subscription.ofFlags?_eq` | no flag is the default, and each flag applies to what the flags before it made |
| `Subscription.canonical` (1) | `Subscription.canonical_iff` | hears a kind, and an item scope is non-empty and strictly increasing |
| `Topic.overlap` (1) | `Topic.mem_overlap`, `Topic.overlap_sublist`, `Topic.overlap_comm` | a kind is in the overlap exactly when the scopes meet, neither topic is a catch-all, both hear it, and it is not `agents` or `peers` across two apps; in `Kind.every`'s order; the same either way round |
| `quiet` (2) | `quiet_iff` | quiet exactly when the post is not typed and its own record (place and id) is there |
| `Post.kind` (2) | TheSpeakerDecidesThePostKind (a statement) | `peers` for the caller's app, `agents` for another app, `words` otherwise |
| `explains` (3) | `explains_iff` | only a pull change with a before and an after, with a live write about that pull, whose writes turn the before into the after |
| `explainsClose` (3) | `explainsClose_iff` | a merge by its `.merge`, a close by its `.close` |
| `applyWrites` (3) | `applyWrites_eq` | no write leaves the facts, and the last write applies to what the ones before it made |
| `PullFacts.apply` (3) | `PullFacts.apply_eq` | one equation per write: a label, unlabel, assign or unassign changes its pull only; a merge or close changes nothing |
| `Names.add`, `Names.drop` (3) | `Names.add_drop` | the sorted names without repeats, with the name added or dropped |
| `Write.about` (3) | `Write.about_eq` | the pull each write names |
| `WriteRecord.live` (3) | `WriteRecord.live_iff` (kept) | the same generation, and the acked poll at most `pollsAtWrite + 1` |
| `WriteRecord.precedes` (3) | `WriteRecord.precedes_iff` | `(pollsAtWrite, seq)` in order |
| `WriteRecord.inOrder` (3) | `WriteRecord.inOrder_eq_mergeSort` (kept) | core's stable `List.mergeSort` by `precedes` |
| `liveWrites` (3) | `liveWrites_eq` | the writes of the live records, sorted by `precedes` |
| `Conclusion.ofText` (4) | `Conclusion.ofText_known`, `Conclusion.ofText_unseen` | GitHub's eight texts, and `unseen` for any other |
| `Conclusion.passes` (4) | `Conclusion.passes_iff`, `Conclusion.passes_ofText` (kept) | `success`, `skipped` and `neutral` only |
| `finishedWhere` (4) | `finishedWhere_iff` (kept) | a listed check done with a wanted conclusion, and not the same sha done the same before |
| `failedNew`, `passedNew` (4) | `failedNew_iff`, `passedNew_iff` | the same, for a conclusion that fails and one that passes |
| `finishedNew` (4) | `finishedNew_iff` (kept) | `failedNew` or `passedNew` |
| `Change.wakes`, a head (4) | `Change.wakes_head` (kept), `Change.wakes_head_none` | a head wakes exactly when a check newly finished; a head that left never |
| `LineKinds.items` (4) | `LineKinds.items_eq` | one kind, or `passed` then `failed` |
| `Change.lineKinds?` (4, 5) | `Change.lineKinds?_head`, `Change.lineKinds?_eq` | a head by what newly failed and passed, a pull by the author after (or before, when it left), a health `alarms` |
| `Change.kinds` (4) | `Change.kinds_eq`, `Change.kinds_head` (kept) | the items of `lineKinds?`, or none |
| `Author.kind` (5) | `Author.kind_eq` | own: `pulls`; another account's: `outside` |
| `Refused.lineKind` (5) | `Refused.lineKind_eq` | a post at any place: `words`; a close: `pulls`; an open pull: `outside` |
| `Change.pr?` (5) | `Change.pr?_pull`, `Change.pr?_head`, `Change.pr?_health` | a pull and a head name their pull whatever their before and after; `noRun`, `rabbitSkipped` and `unread` name theirs; `queued` and `stale` none |
| `Scope.coversChange` (5) | `Scope.coversChange_iff` (kept) | the repo covers every change; an item scope exactly the changes that name one of its pulls |
| `Change.leaves` (5) | `Change.leaves_eq_some_iff` | only a pull with a before and no after leaves |
| `Change.wakes`, a pull and a health (5) | `Change.wakes_pull`, `Change.wakes_health` | a pull wakes when it opens or leaves, whoever's it is, or when its labels or assignees change; a health exactly when it is raised |

Four of them are their definition's equation, because nothing simpler states the function: `Subscription.flags_eq`, `Subscription.add?_eq`, `PullFacts.apply_eq` and `Names.add_drop`. A wrong version still fails each, since the equation is fixed text. `Subscription.ofFlags?_eq` and `applyWrites_eq` state a fold by its empty list and its last step. Outside this row's functions, nothing is restated: `Shared.step` (a failed poll spends no record) is P2-018's FailedPollKeepsTheView, and `Listed.all`, `Checks.get` and `Names.of` are P2-016's. `WriteRecord.insert` is called only by `WriteRecord.inOrder`, which `inOrder_eq_mergeSort` states on every input. No function the threat model names is left without such a theorem, so nothing is blocked.

### compiled code

A theorem reads a function's kernel definition. The waiter runs compiled code, and Lean compiles some declarations from other code than their definition. Two hunters attacked the third round's first commit (`2295846`, not pushed), and each wrong version they found that still built put `@[implemented_by f]` on a function the threat model names, with another body `f` beside it: `Kinds.has`, `Kind.name`, `Subscription.canonical`, `Topic.overlap`, `Subscription.ofFlags?`, `Scope.covers` and `Rides.add?` in `Topic.lean`, and `quiet`, `Post.kind`, `Change.wakes`, `WriteRecord.live`, `liveWrites`, `explains` and `Scope.coversChange` in `Wake.lean` (wrong versions 114 to 127). The kernel definition does not change, so every theorem and fixture still holds, while compiled code gives the other result. The PR owner applied each alone at `2295846`: `lake build MitosGate.Watch` exit 0 for all 14, and a scratch `#eval` gave the wrong value for each, for example `true` for `({} : Kinds).has .words` and `"peer"` for `Kind.peers.name` (checks). No theorem can tell, so the fix is in the audit.

The audit in `Watch.lean` now also reads what compiled code runs. It starts from every declaration in `MitosGate.Watch` and walks every constant that their types and bodies use, through every other module, and it stops at a constant of a module under `Init`, `Std` or `Lean`, which it trusts. It refuses a constant on the way that:

- is `unsafe`;
- has `@[implemented_by]` or `@[extern]`;
- is the `_unsafe_rec` body of a `partial` definition, which compiled code runs while the kernel sees an opaque constant;
- is an `_unsafe_rec` body that Lean did not make for a total definition. Lean compiles a definition from its `_unsafe_rec` body whenever one exists (`Lean.Compiler.LCNF.ToDecl`), and a body written by hand has a source range where Lean's own has none.

A `@[csimp]` theorem `@f = @g` makes compiled code run `g` where it calls `f`. A `local` or `scoped` one is gone from the environment of a later module, so the audit does not read the attribute. It reads every theorem of that shape outside `Init`, `Std` and `Lean`, whether it has the attribute or not: each must use only `propext`, `Classical.choice` and `Quot.sound`, so that `f` and `g` give the same results, and the walk reads `g` too. The one swap the walk meets today is `MitosGate.ContentId`'s pair, proved with those axioms. The audit runs when `Watch.lean` builds, so each of the 14 now fails `lake build MitosGate.Watch`, with `error: MitosGate.Watch.<function> may run other code than its definition: [implemented_by …]`, and so does wrong version 128, a `local csimp` proved by `sorry` (wrong versions). Eight cases in `gate/watch-test.sh` pin each refusal on a planted scratch file: an `implemented_by`; an `implemented_by` on a helper outside `MitosGate.Watch` that a Watch definition calls, which only the walk reaches; an `extern`; an `unsafe` definition; a `partial` one; a compiled body written by hand; a `csimp` whose swapped-in code has an `implemented_by`; and a swap theorem proved by `sorry`, with no attribute.

The fourth round adds init code, after the Sonnet verifier's three wrong versions at `3bfa651` (129 to 131; verdicts at `3bfa651`). `@[init f]` or `@[builtin_init f]` on a constant gives it no compiled body: Lean compiles it as a value from outside (`toDecl` in `Lean/Compiler/LCNF/ToDecl.lean`), and the module's initializer stores there what `f` returns when the program starts (`emitDeclInit` in `LCNF/EmitC.lean`; an executable's `main` runs the initializers with `builtin` set, so `builtin_init` runs too). The kernel definition stays, so every theorem and fixture holds, while compiled code reads the other value. A scratch package with `supportInterpreter = true`, as `mitos-gate` has, shows it: `@[init]` and `@[builtin_init]` on `def peersA : Bool := false`, beside the theorem `peersA = false`, print `true` from its executable (checks). So the walk now also refuses a constant that has an init function, and a declaration of the IO-unit form, an `IO Unit` with `@[init]` or `@[builtin_init]` and no argument, which the initializer runs although no definition calls it. The commands `initialize` and `builtin_initialize` make one form or the other. A ninth case in `gate/watch-test.sh` pins the refusal with a planted `@[init]`.

Every way Lean v4.35.0 lets a constant's compiled code differ from its kernel definition, read from the toolchain's `src/lean/Lean/Compiler/` (`LCNF/ToDecl.lean`, `LCNF/ToLCNF.lean`, `LCNF/Simp/SimpValue.lean`, `LCNF/ToMono.lean`, `LCNF/ToImpure.lean`, `LCNF/Main.lean`, `LCNF/Passes.lean`, `LCNF/EmitC.lean`, and every attribute registered under `Lean/Compiler/` with the environment extension it keeps), and what the check does with each. The check refuses these, in every constant the walk reaches outside `Init`, `Std` and `Lean`:

1. `unsafe` (a planted case).
2. `@[implemented_by]`: a call compiles to the other body (`simp`'s `implementedBy` step, `LCNF/Simp/SimpValue.lean`), and one on a `casesOn` gives its type other constructors (`ToMono`, for computed fields) (two planted cases). A `@[computed_field]` is refused already by the axiom check, since its `casesOn._override` uses `lcProof` (checks).
3. `@[extern]` (a planted case). `@[tagged_return]` is valid only on an extern: `ToImpure` refuses it on a body.
4. `partial`: Lean compiles the `_unsafe_rec` body (`getDeclInfo?` in `ToDecl`) (a planted case).
5. An `_unsafe_rec` body written by hand (a planted case).
6. `@[csimp]` `@f = @g`, global, `local` or `scoped` (`ToLCNF`): the proof must use only the standard axioms, and the walk reads `g` (two planted cases).
7. Since the fourth round, init code (`Lean/Compiler/InitAttr.lean`): `@[init f]` and `@[builtin_init f]` on a constant, with or without arguments, also when `attribute` adds it later, on a helper outside `MitosGate.Watch` that a Watch declaration uses, or in a `module` file; `initialize c : T ← f` and `builtin_initialize c : T ← f`, which put such an attribute on an `opaque`; and the IO-unit form, `initialize do …`, `builtin_initialize do …` or `@[init]` on an `IO Unit` (the ninth planted case, wrong versions 129 to 135, checks).

The check does not refuse these, each for its reason:

8. `@[export]`. It gives a declaration's C function another name (`toCName` in `EmitC`), and the function still runs its own body. A name that Lean's libraries or another module already define is a duplicate symbol when the executable links, because `mitos-gate` links Lean's libraries statically: in the scratch package, an `@[export]` under `l_Nat_reprFast` and one under `lean_nat_big_add` each failed the link with `ld.lld: error: duplicate symbol`. So it cannot swap code without failing the build. A planted `@[export]` passes the audit (checks).
9. What changes how a body is compiled, not which body: `@[inline]`, `@[noinline]`, `@[macro_inline]`, `@[always_inline]`, `@[inline_if_reduce]`, `@[specialize]`, `@[nospecialize]`, `@[weak_specialize]`, `@[never_extract]`, `@[unbox]` (no effect in v4.35.0), borrow annotations and the `compiler.*` options. The check trusts Lean's compiler to keep a body's meaning.
10. `noncomputable`: it has no compiled code, and Lean refuses to compile a definition that uses it (`checkComputable` in `ToLCNF`), so nothing runs in its place.
11. `opaque` with none of the attributes above: it is compiled from its own value, which the walk reads (`value? (allowOpaque := true)`). The same holds for the `_unsafe_rec` that Lean makes for a total definition (it has no source range), which is compiled from the definition's own body.
12. The constants that the compiler handles by name (`Quot.mk`, `Quot.lift`, `Nat`, the `UInt` types, `Array`, `String`, `Float`, `Thunk`, `Task`, `Decidable` and the like): all are in `Init`, which the check trusts, and a module cannot declare them again.
13. Metaprograms in a walked module: `@[cpass]`, which installs a compiler pass from code that the elaborator runs, in that module and in every module that imports it (`LCNF/Passes.lean`), and `run_cmd`, `#eval` or `elab` code that edits the environment, for example to erase an attribute after its callers compiled (the Opus verifier's bypass at `3bfa651`) or to write compiled code into the compiler's extensions. The same door already defeats the audit's statement and axiom checks on `main`, so the class stays out of this row; a lint over the Watch files is the follow-up (#754).
14. Code that the program runs outside the walk: `main`, the I/O shell (`MitosGate.WatchCli`), and an init action of a declaration outside `MitosGate.Watch` that no Watch declaration uses. The audit reads what Watch declarations run. Such an action can change what a Watch function returns only through `unsafe` or `extern` code that no Watch declaration calls, which `main` could run as well; the rows of the shell review that code.

The walk reads every imported module at its private level: `Watch.lean` is not a `module`, so Lean imports every module with all its bodies and attribute entries. An `@[init]` in a `module` file, which that file's exported level leaves out (`filterExport` in `InitAttr.lean`), is refused too (checks).

The check refuses the code of items 1 to 7. It trusts Lean's compiler and runtime, the modules under `Init`, `Std` and `Lean`, the audit's own code in `Watch.lean` and, since the fifth round, the rule in `CtorIdx.lean`, and that no metaprogram in a walked module edits the environment or the compiler (item 13). A hand-written `Kinds.has._unsafe_rec` in `Topic.lean` (a probe of the PR owner's) did not get as far as the audit: `Topic.lean` did not finish compiling in 600 s, with this check and without it, so `lake build` fails there either way. The planted case pins the refusal in a scratch file, where such a body compiles.

The fifth round, on Lean v4.36.0. `main` moved to v4.36.0 (P2-011, `8a1ec21`), whose `mkCtorIdx` (`src/lean/Lean/Meta/Constructions/CtorIdx.lean`) has a step that v4.35.0's does not: for an inductive type with more than one constructor that is not a runtime builtin type, it adds `T.ctorIdx._impl`, which is `unsafe`, opaque, `always_inline` and protected and reads the object's tag with `getObjTagNat` (an `unsafe opaque` of `Init.Prelude`), and it puts `@[implemented_by T.ctorIdx._impl]` on `T.ctorIdx`, whose kernel definition stays the `casesOn` table. So the check refused Lean's own code, first with `MitosGate.Watch.Place.ctorIdx._impl may run other code than its definition: [unsafe]` (ci run 46357525266, and the same line from `lake build MitosGate.Watch` on v4.36.0 here). A copy of the walk that lists every refusal instead of stopping at the first read 7382 constants and refused 53, all of this kind and nothing else: the `implemented_by` of 27 `T.ctorIdx`, 26 in `MitosGate.Watch` and `MitosGate.ContentId.LineKind.ctorIdx`, which a Watch function uses, and the `unsafe` of the 26 `T.ctorIdx._impl` in `MitosGate.Watch`; the rule below holds for each of the 53 (checks). `main` already trusts exactly this pair, in the YAML audit. `generatedCtorIdxImpl env n target` holds only when `n` is `T.ctorIdx` for an inductive type `T` with more than one constructor that is not a runtime builtin type; `target` is `T.ctorIdx._impl`; `n` is safe and `target` is `unsafe` and opaque, of the same type and universe parameters, with no `extern`, no `implemented_by` and `always_inline`; both are protected and have no source range; `getObjTagNat` is the one of `Init.Prelude`; `target`'s value is exactly that tag read under the same binders; and `n`'s value is exactly the `casesOn` table that gives each constructor its index. The round moves the rule and its helpers, unchanged, into `gate/MitosGate/CtorIdx.lean`, which `Yaml.lean` and `Watch.lean` import, so there is one copy (library). In the walk, `T.ctorIdx`'s `implemented_by` is not a reason when the rule holds for it and its target, and `T.ctorIdx._impl`'s `unsafe` is not a reason when the rule holds for `T.ctorIdx` and it. The second half does not also ask that `T.ctorIdx` names it in `implemented_by`: Lean always does, and a `T.ctorIdx._impl` that nothing names is code that nothing runs, since only an `unsafe` body or an `implemented_by` can call it and each of those is refused. Every other reason still applies to both, such as `extern` or init code. The walk does not read an `implemented_by` target, so it meets a `T.ctorIdx._impl` only among `MitosGate.Watch`'s own declarations. Two cases in `gate/watch-test.sh` pin the two halves: a `T.ctorIdx` written by hand, with `@[implemented_by]` on a `T.ctorIdx._impl` written by hand whose value is the same tag read, outside `MitosGate.Watch` and used by a Watch function, is refused with `[implemented_by PlantedT.ctorIdx._impl]`; and a `MitosGate.Watch.Planted.ctorIdx._impl` written by hand, with the same value, is refused with `[unsafe]`. Each has a source range and is not protected. A wrong version of each half that trusts a constant by its name alone passes the audit, and the suite fails at that half's case (wrong versions 136 and 137). The YAML audit accepts and refuses what it did on `main`: the move changes no line of its logic, and its own guards, which run when `Yaml.lean` builds, pass (checks). That it has no check of init code is #760, outside this row.

The list above, read again in v4.36.0's `src/lean/` and compared with v4.35.0's. The files it names (`LCNF/ToDecl.lean`, `LCNF/Simp/SimpValue.lean`, `LCNF/ToMono.lean`, `LCNF/Passes.lean`, `LCNF/EmitC.lean` and `InitAttr.lean`) are the same, and so are the attributes and environment extensions registered under `Lean/Compiler/`, 16 in each version. What changed:

- Item 2: the generated `T.ctorIdx` above, trusted by `generatedCtorIdxImpl` and nothing wider. No other construction in v4.36.0 adds `unsafe` code or an `implemented_by`: the diff of `src/lean/Lean` adds `safety := .unsafe` and `setImplementedBy` only in `CtorIdx.lean`, and `@[implemented_by]` only on two helpers of Lean's own.
- Items 10 and 12: `checkComputable` in `ToLCNF` now lets `withPtrEq` through, a `noncomputable` definition in `Init/Util.lean` that the compiler replaces by `withPtrEqUnsafe` (`visitWithPtrEq`, `LCNF/WithPtrEq.lean`, new). It returns `true` without calling `k` when its two arguments are the same object, after the compiler checks that pointer equality implies equality at their type, and its proof argument says `a = b → k () = true`. It is in `Init`, which the check trusts, like the other constants the compiler handles by name (item 12).
- Item 3: `@[tagged_return]` is still valid only on an `extern` (`ToImpure`).
- Items 4, 5 and 11: `partial` and `_unsafe_rec` are made as before. `PreDefinition/Basic.lean` only gains an option not to abstract nested proofs twice.
- Item 9: the other changes under `Lean/Compiler/` change how a body is compiled, not which body runs: constructor fields spilled to extra objects (`ToImpure`, `ToImpureType`, `LCNF/Basic.lean`), `Char` constant folding, the default-alternative pass, reference counting (`ExplicitRC`, `CoalesceRC`), the IR checker, tracing, the caches of new environment entries, and the lookup of the `meta` marker.

Items 1, 6, 7, 8, 13 and 14 read as before. The check still refuses items 1 to 7 and nothing more.

### reuse

`tasks/502-watch.md` (reuse), as used: `Land.Pr`; the layouts of the `Land` wake, `Carry.lean` and `Observe/Pulls.lean`'s `Listed`; P2-013's `Post`, `Post.of`, `Speaker`, `Place` and Voice's fixtures; P2-016's `ItemKind`, `Refused`, `ClosedPull`, `Names.of` with `Names.mem_of`, `Author`, `PullFacts`, `Run`, `Checks.get`, `Listed.all`; P2-017's `Change`, `Delta`, `HeadFacts`, `Health`, `View.diff` and View's fixtures; P2-018's `Shared`, `Shared.step` and its fixtures `s0` and `okStep`; the audit of `Watch.lean`. From Lean's own library, with no Mathlib: `List.mergeSort`, `List.mergeSort_cons`, `List.pairwise_mergeSort`, `List.mem_mergeSort`, `List.pairwise_append`, `List.pairwise_cons`, `List.any_eq_true`, `List.all_eq_true`, `List.mem_filter`, `List.mem_cons`, `List.mem_cons_self`, `List.mem_cons_of_mem`, `List.cons_append`, `List.foldl_cons`, `List.foldlM`, `List.Pairwise` and its decidability, `Bool.and_eq_true`, `Bool.or_eq_true`, `Bool.not_eq_eq_eq_not`, `Bool.and_eq_false_iff`, `beq_iff_eq`, `beq_eq_false_iff_ne`, `bne_iff_ne`, `decide_eq_true_eq`, `decide_eq_false_iff_not`, `and_congr_right`, `and_assoc`, `Classical.byContradiction`, `omega` and `decide +kernel`.

### fixtures

Decide fixtures, all in `namespace Fixture`, all proved by `decide +kernel` and audited (27: 8 in `Topic.lean`, 19 in `Wake.lean`). The 18 that `tasks/502-watch.md` (fixtures) and row 7a's Check column name are among them, each with the cases the sketch had and more; 9 are new.

- `Watch/Topic.lean` (8):
  - `theDefaultIsACatchAll` (sketch): the default subscription is a catch-all, prints no flag, does not hear `peers` (question 11), lets `outside` ride and nothing else (default 6).
  - `wordsAndPullsCannotRide` (sketch): `--ride failed,words` and `--ride pulls` are refused, and since the third round `--ride agents` and `--ride peers` (wrong versions 94 and 95).
  - `rideNoneLetsNothingRide` (new): `--ride` with no kind lets nothing ride, prints as `[.ride []]`, and `failed`, `outside` and `alarms` read back.
  - `aFailuresAgentsFlagsReadBack` (sketch): a topic of `failed` and `alarms` prints `[.topics [.failed, .alarms]]` and reads back.
  - `aPrOwnersFlagsReadBack` (new, for wrong version 2): a PR owner's `--on 512` prints `[.on [512]]` and reads back; a subscription with all three flags prints them as `topics`, `on`, `ride` (wrong version 50).
  - `parsedFlagsAreCanonical` (sketch): what `ofFlags?` makes is canonical; an empty `--topics`, an empty, unsorted or repeated `--on`, and `--ride pulls` are refused.
  - `aWordsAgentAndAPrOwnerOverlapOnWords` (sketch): a words agent and a PR owner overlap on `words`, with either one first; the root's catch-all overlaps nobody; across two apps, `agents` is no overlap; two PR owners on different pulls do not overlap, and on a shared pull they do; since the third round, a catch-all in the second place overlaps nobody either (93), and across two apps `peers` is no overlap (92).
  - `kindsAreEightWithDistinctNames` (new): eight kinds, distinct names, the name of each, and `Kind.ofName?` refuses `Words` and the empty text.
- `Watch/Wake.lean` (19):
  - `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex` (sketch): `peers` for a Claude caller and `agents` for Codex; quiet only with its own record, not with a record of another place or id; since the third round, an app post on the review-comment route is quiet with its own record (113).
  - `codexWakesTheRoot` and `rootCatchUpWakesCodex` (sketch, #501, #336): each catch-up is `agents` for the other app and wakes it; each is quiet for its own writer with its record.
  - `typedWordsWithAFooterAreNeverQuiet` (new): the owner's typed words that quote the footer are `words` and wake even with their id recorded.
  - `recordedReviewReplyIsQuiet` and `unrecordedReviewReplyWakes` (sketch, default 5b): a review-route reply is `words`, quiet with its record and loud without it or with a record of another place.
  - `aRedGateFailsAndAGreenHeadPasses` and `aGreenGateBesideARedCheckIsBoth` (sketch): a red gate is `failed`, a green one `passed`, and one head with a green gate and a red scorecard is one line of both (`LineKinds.passedAndFailed`).
  - `aLabelRunsSkippedProvePasses` (sketch): a label run's skipped `prove` is `passed`, and so is a skipped CodeRabbit check, also alone (#687 item 29).
  - `aCancelledOrUnseenConclusionFails` (new, reshape 1): `cancelled`, `startup_failure`, `timed_out`, `action_required`, `stale` and `Success` are `failed`; a `neutral` scorecard is `passed` (#712 item 12, in Wake's terms).
  - `aFinishedCheckOnANewHeadWakes` (sketch): a new sha with the same green gate wakes as `passed`; the same sha done the same does not, and is no line; nor is a pending check; a re-run at the same sha with another conclusion wakes; a head that left does not wake and is no line (reshape 2).
  - `eachFactHasItsKind` (new): an own pull is `pulls` and an outside one `outside`; a pull that leaves wakes and leaves, and one that opens or changes does not leave, nor does a head that left; a raised alarm wakes and a cleared one does not, both `alarms`, and one that changed while raised does not wake; `noRun`, `rabbitSkipped` and `unread` name their pull, `stale` and `queued` none; a pull, a head and a `noRun` are in the item scope of their pull, and a pull on #8 is in the item scope `[7, 8, 9]`, where #8 is neither first nor last; a health that names no pull is in no item scope, and the repo scope covers it and a head; `Scope.covers` holds for the repo and for a listed pull only; a refused post is `words`, a refused close `pulls`, an unreadable open pull `outside`. Since the third round: a pull that changed or left and a head that is new or left name their pull (96 to 99, and 110 with pull 8); a raised `queued`, `noRun`, `rabbitSkipped` and `unread` alarm wakes (100 to 103); another account's pull wakes when it opens or leaves (104 and 105); a label or an assignee swapped for another wakes (106 and 107); a cleared `noRun` alarm and a pull with no before and no after do not leave (108 and 109); a refused issue comment is `words` (111); `.items [7, 8, 9]` does not cover #10 (112).
  - `echo224` (sketch): the root's recorded assign, label and merge on #224 are quiet for it and loud with no records; one more label is not explained, and neither are writes on another pull; a live write on another pull does not stop the echo from being explained.
  - `echo239` (sketch): the root's label `x,y` is quiet for it and loud for others; its labels `x` and `y` do not explain `x,y`; an unlabel of `y` from `x` and `y` explains `x` alone.
  - `unassignThenAssignInOnePollIsQuiet` (sketch): the re-ping's change of assignees alone wakes; its two records of one poll, listed assign first, are applied unassign first by `seq`, explain the change at the acked polls 4 and 5, do not explain it as listed, and are spent at 6; the re-ping seen halfway is not explained (ruling 10).
  - `writesOfTwoPollsKeepTheirOrder` (new): a later poll's write with a lower `seq` comes after an earlier poll's.
  - `aRecordIsLiveForTwoPolls` (new): a record of poll 4 is live for the acked polls 3 to 5, spent at 6, dead for another generation.
  - `aMergeIsExplainedOnlyByAMerge` (new): a merge only by its `.merge`, a close only by its `.close`, of the same pull.
  - `aWriteThenTenQuietMinutesStillExplainsItsEcho` (sketch, #726): a label written after a good poll, then ten failed polls a minute apart, then a good poll that shows the label: `polls` and the view did not move, `failStreak` is 10, the one change is the label, the record explains it and no record does not, and it is spent the poll after.

The fixtures compare kinds, flags, `Bool`s and `Write` lists, never an `Excerpt`. Only wrong versions 11 and 37 make the kernel evaluate `Excerpt.of` on a body, and their fixtures still fail within seconds. `maxHeartbeats` and `maxRecDepth` are at their defaults, and no fixture decides over a range but `tenFailedPolls`, a fold over `List.range 10`. Timings are under checks.

### checks

Run by the third PR owner on a 4-CPU container that other agents share, one `lake` command at a time under the shared lock (`flock … timeout …`), on the tree of the third round's commit, on `a97e789` and `main` at `4abd63c` with no rebase, after the last edit to a Lean file (Done when). They ran twice in the round: on its first commit, `2295846`, which the hunters attacked, and again on the final tree, with the audit's check of compiled code. The first table gives the third round's final run, and the second table the fourth round's; in the first, the rows of the wrong versions 1 to 113 and of the 27 of the PR owner's are the first run's, at `2295846`, whose `Topic.lean` and `Wake.lean` are the final tree's (wrong versions). The second PR owner ran the same checks at `9a7b826` with the same results, apart from the line counts, the run-log counts and the wrong versions (91 then). The first PR owner ran them at `a97e789` (87 then), and the build ran them on `70a9e6b` (P2-019-builder-1).

| Command | Result |
|---|---|
| `timeout 1500 lake build` | exit 0, `Build completed successfully (743 jobs)`, 8 s after the wrong versions' builds; the one warning, in `core/Mitos/Core/Graph.lean`, which `main` has |
| `lake exe mitos-gate imports` | exit 0, `0 import violation(s) in core/ and gate/` |
| `lake exe mitos-gate lock --check` | exit 0, `statements.lock up to date (262 declarations)` |
| `lake exe mitos-lint-test` | exit 0, `all 269 cases behave as expected`, 18 s |
| `bash gate/watch-test.sh` | exit 0, `148 passed, 0 failed`, 36 s; its audit case names 77 statements (`ok the audit finds a theorem for each of the 77 statements, and no other statement`); the eight cases of the compiled-code check pass, each with exactly one error, the one it expects (compiled code). At `2295846` it was `140 passed, 0 failed` |
| `shellcheck -x gate/watch-test.sh` | no finding, exit 0 |
| `python3 -I .github/scripts/gate-tests.test.py` | exit 0, `Ran 11 tests`, `OK` |
| `bash .claude/scripts/plan-tasks.test.sh` | exit 0, 42 `ok` lines, none failed; with `PLAN_TASKS_ROOT` set to the worktree, exit 0 and no output, so the `library:` line is read as filled |
| `lake exe mitos-gate runlog --head ops/runs` | exit 0, `run log OK: 434 file(s), 493 record(s), one per (task, role, attempt)`, with the records of the planner, the builder and the three PR owners |
| the same with `--base` set to the merge base's `ops/runs`, as CI runs it | exit 0, `every day file matches the merge base and every record file is kept (429 file(s) compared)` |
| `git diff --name-status --no-renames origin/main...HEAD -- ops/runs ':!ops/runs/README.md'` | five lines, all `A` |
| the audit, through a scratch file that prints `auditedStatements` | exit 0, `count 77`, the 19 of this row among them |
| the audit on scratch copies of `Watch.lean` with `Topic.lean` and `Wake.lean` inlined | the unchanged copy: exit 0. `theTrailerFlagsReadBack` proved by `sorry`: exit 1, `error: MitosGate.Watch.theTrailerFlagsReadBack depends on the axiom sorryAx`. The characterizing theorem `Change.wakes_health` proved by `sorry`: exit 1, `error: MitosGate.Watch.Change.wakes_health depends on the axiom sorryAx`, so the audit reads the plain theorems too. The theorem `onlyAMergeExplainsAMerge` taken out: exit 1, `error: the statement MitosGate.Watch.OnlyAMergeExplainsAMerge has no theorem`. The copies were removed |
| `#print axioms` on the 19 theorems, in a scratch file that also checks each against its statement | exit 0; each set of axioms is a subset of `propext`, `Classical.choice` and `Quot.sound`; the plain theorem `Scope.coversChange_iff` has `propext` and `Quot.sound`, and `eachFactHasItsKind` has all three |
| `#print axioms` on the third round's 52 new plain theorems and `Scope.coversChange_iff` (characterizing theorems) | exit 0; each set is a subset of `propext`, `Classical.choice` and `Quot.sound`: 12 use no axiom, 17 `propext` alone, 15 `propext` and `Quot.sound`, and 9 all three |
| the 19 statements, at `a97e789`, at `9a7b826` and at this commit | each `def … : Prop` block is the same, byte for byte, and the third round adds no `Prop` definition. In `gate/`, the third round removes four lines, each the last line of a fixture, which gains ` ∧` and new cases |
| `native_decide`, `sorry`, `admit`, `axiom`, `set_option` in the row's Lean files | none |
| comments that the second and third rounds add, in the diff against `a97e789` | none: no added line in `gate/` starts with `--`, `/-` or `#` |
| the 22 wrong versions named at `9a7b826` (92 to 113), each alone there | 92 to 112 each pass: `lake build MitosGate.Watch` exit 0, and `bash gate/watch-test.sh` exit 0 with `140 passed, 0 failed`. 113 fails `lake build MitosGate.Watch` only at the proof of `quietNeedsARecord` (`Wake.lean:443`), with no fixture (verdicts at `9a7b826`) |
| the 113 wrong versions 1 to 113, each alone at `2295846`, from the edits in this file (wrong versions) | full build: each of the 113 fails `lake build MitosGate.Watch` at the declarations of the table below. Fixtures alone: the baseline builds, and 110 of the 113 fail the fixtures of the table, the other three (60, 67 and 81) a statement. The suite: each of the 113 exits 1 at `FAIL lake build mitos-gate`. The declarations and fixtures match the table on all 113. 440 s, 341 s and 452 s. Each file's hash matched after the run, and `git status` was the same |
| the hunters' 14 `implemented_by` versions (114 to 127), each alone at `2295846` | each passes: `lake build MitosGate.Watch` exit 0, 4.7 to 7.5 s. A scratch `#eval` of each function, importing the edited module, gives the wrong value, where the clean tree gives the right one: `({} : Kinds).has .words` is `true`, `Kind.peers.name` is `"peer"`, `({ topic := { hears := {} } } : Subscription).canonical` is `true`, `Topic.overlap "a" "b" {} {}` has 8 kinds, `(Subscription.ofFlags? [.topics []]).isSome` is `true`, `(Scope.items [1]).covers 2` is `true`, `(Rides.add? {} .words).isSome` is `true`, `quiet` of `agentReviewReply` with its own record is `false`, a post of the app `claude-code` is `peers` for `claude`, a raised `stale` alarm does not wake, a record of poll 4 is live at poll 9, `liveWrites` keeps the listed order, `explains [.merge 9]` holds for an unchanged pull #7, and `.items [7, 8]` does not cover a change on #8 (the hunters on the third round) |
| wrong version 128, alone at `2295846` and on the final tree | at `2295846`: `lake build MitosGate.Watch` exit 0, and compiled `({ words := true } : Kinds).items.length` is `0`. On the final tree: exit 1, `error: … filterSwap can swap compiled code and depends on the axiom sorryAx` |
| wrong versions 114 to 128, each alone on the final tree, from the edits in this file (wrong versions) | full build: each fails `lake build MitosGate.Watch` at the audit only, at the declaration of the table, 93 s for the 15. Fixtures alone: the baseline builds, and none fails, 57 s. The suite: each exits 1 at `FAIL lake build mitos-gate`, 99 s. Each file's hash matched after the run |
| wrong versions 1 to 34 again in the full build, on the final tree | each fails at the declarations of the table (stopped there; the files they edit are the same at `2295846`) |
| a hand-written `Kinds.has._unsafe_rec` in `Topic.lean` (the PR owner's probe) | `lake build MitosGate.Watch` timed out at 600 s, in `Topic.lean`, with the check and without it; not in the list (compiled code) |
| 27 more wrong versions of the third PR owner's, at least one for each function of characterizing theorems, each alone | each fails `lake build MitosGate.Watch`. Six fail only a characterizing theorem, with no fixture: `ofFlags?` that applies the flags in reverse, `Scope.meets` on two item lists of the same length, a `Names.add` that keeps a duplicate, a `liveWrites` with duplicates erased, a `Write.about` that gives the wrong pull for a close, and a `stale` alarm that wakes on a change while raised. These are not in the list below: no reviewer named them |
| `Subscription.ofFlags?_canonical`, the reviewer's proof for P2-022 (deferrals), in a scratch file | exit 0, axioms `propext` and `Quot.sound` |
| `lake env lean` on a scratch file that `#eval`s `Scope.coversChange` | the repo scope covers a `stale` and a `queued` alarm and a head (`(true, true, true)`); `.items [7, 8]` and `.items [7, 8, 9]` cover a pull on #8, `.items [7, 9]` does not, and `.items [7, 8]` does not cover a `stale` alarm (`(true, true, false, false)`); a head that left does not leave, and an alarm that changed while raised does not wake (`(none, false)`) |
| `lake exe mitos-gate cheats` | cannot pass here, exit 1, `cheat corpus: FAILURES`: 114 runs of 57 cases in 12 s, 48 rows marked `FAIL`; 66 of the logs hold ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` The corpus runs in CI. It passed there at `a97e789` and at `9a7b826` (Done when) |
| `cd core && lake check` | cannot run here, exit 2: ``error: `lake check` needs `bwrap` to sandbox the code it checks, and it was not found.`` The row changes no file under `core/` |
| `cd core && lake comparator --paranoid` | cannot run here, exit 2: ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` |
| `lake env lean` on each file, three runs, after the build | exit 0 each, no output: `Watch/Topic.lean` 2.94, 2.86 and 3.02 s; `Watch/Wake.lean` 3.31, 3.33 and 3.59 s; `Watch.lean` (the audit, with its check of compiled code) 2.13, 2.01 and 2.21 s, where it took 1.45 to 1.51 s without that check at `2295846`; wall clock under the lock |
| line counts against the budgets (modules) | `Topic.lean` 466 of 470, `Wake.lean` 922 of 930, `Watch.lean` 94 of 100, `gate/watch-test.sh` 677 of 690 |

The fourth PR owner ran them again on the fourth round's tree, its one commit on `3bfa651`, on `main` at `4abd63c` with no rebase, on the same container under the same lock. It builds with Lean v4.35.0, the toolchain installed here; `main` has moved to v4.36.0 (P2-011), which CI's build of the head merged into `main` tests.

| Command | Result |
|---|---|
| `timeout 1500 lake build` | exit 0, `Build completed successfully (743 jobs)`, 7 s after the wrong versions' builds; the one warning, in `core/Mitos/Core/Graph.lean`, which `main` has |
| `lake exe mitos-gate imports` | exit 0, `0 import violation(s) in core/ and gate/` |
| `lake exe mitos-gate lock --check` | exit 0, `statements.lock up to date (262 declarations)` |
| `lake exe mitos-lint-test` | exit 0, `all 269 cases behave as expected`, 19 s |
| `bash gate/watch-test.sh` | exit 0, `149 passed, 0 failed`, 38 s; the ninth case of the compiled-code check, `the audit refuses an init function`, gets exactly the one error it expects. With `Watch.lean` of `3bfa651` put back for one run: exit 1, `148 passed, 1 failed`, and the one failure is that case, whose audit exits 0 |
| `shellcheck -x gate/watch-test.sh` | no finding, exit 0 |
| `python3 -I .github/scripts/gate-tests.test.py` | exit 0, `Ran 11 tests`, `OK` |
| `bash .claude/scripts/plan-tasks.test.sh` | exit 0, 42 `ok` lines, none failed; with `PLAN_TASKS_ROOT` set to the worktree, exit 0 and no output |
| `lake exe mitos-gate runlog --head ops/runs` | exit 0, `run log OK: 435 file(s), 494 record(s), one per (task, role, attempt)` |
| the same with `--base` set to the merge base's `ops/runs` | exit 0, `every day file matches the merge base and every record file is kept (429 file(s) compared)` |
| the same with `--base` set to `main`'s `ops/runs` and `--head` the `ops/runs` of the head merged into `main` (`git merge-tree`), as CI's merge build sees them | exit 0, `run log OK: 443 file(s), 502 record(s), one per (task, role, attempt), every day file matches the merge base and every record file is kept (437 file(s) compared)`, with `main` at `809b2ad` |
| `git diff --name-status --no-renames origin/main...HEAD -- ops/runs ':!ops/runs/README.md'` | six lines, all `A` |
| `git merge-tree --write-tree origin/main HEAD` | exit 0, no conflict, with `main` at `809b2ad` |
| the audit, through a scratch file that prints `auditedStatements` | exit 0, `count 77` |
| `native_decide`, `sorry`, `admit`, `axiom`, `set_option` in `Topic.lean`, `Wake.lean` and `Watch.lean` | none |
| comments that the fourth round adds | none: no added line in its diff starts with `--`, `/-` or a doc comment |
| the 19 statements | each `def … : Prop` block the same, byte for byte; `Topic.lean` and `Wake.lean` are those of `3bfa651` |
| wrong versions 129 to 135, each alone at `3bfa651`, before the fix | each passes `lake build MitosGate.Watch`, exit 0 in 7 to 8 s. 129 to 131 also pass `lake build` (743 jobs) and `bash gate/watch-test.sh` (`148 passed, 0 failed`). `lake env lean --run` on a scratch `main` that imports `Topic.lean`: with 129, the default subscription hears `peers` (`true`); with 130, it lets nothing ride (`[]`); with 131, `Kind.every` has 7 kinds and `Kind.ofName? "alarms"` is `none`. The clean tree gives `false`, `[outside]` and 8 kinds |
| wrong versions 114 to 135, each alone on the fourth round's tree, from the edits in this file (wrong versions) | full build: each fails `lake build MitosGate.Watch` at the audit only, at the declaration of the table, 134 s for the 22. Fixtures alone: the baseline builds, and none fails, 81 s. The suite: each exits 1 at `FAIL lake build mitos-gate`, 143 s. 0 differences from the table, and each file's hash matched after the run |
| scratch planted files, each importing `MitosGate.Watch` and running the audit, before and after the fix | before: each passes (`count 77`). After: each exits 1 with `… may run other code than its definition: [init]`: `@[init]` and `@[builtin_init]` on a constant, `attribute [init …]` added later, `@[init]` on a constant with an argument, `@[init]` on a helper outside `MitosGate.Watch`, `initialize` and `builtin_initialize` with a value, `initialize` and `builtin_initialize` with `do` (the IO-unit form, named by its private `initFn`), and `@[init]` on an `IO Unit`. A `@[computed_field]` exits 1 before and after, with `PlantedTree.casesOn._override depends on the axiom lcProof`. A planted `@[export]` passes before and after, as item 8 of compiled code says. A clean file passes |
| an `@[init]` in a new `module` file that `Topic.lean` imports, which `Kinds.everyButPeers` reads for `peers` (the file removed after) | before the fix: `lake build MitosGate.Watch` exit 0, and compiled code hears `peers`. After: exit 1, `MitosGate.peersOff may run other code than its definition: [init]` |
| a scratch package with `supportInterpreter = true`, as `mitos-gate` has, outside the repository | `@[init]` and `@[builtin_init]` on `def peersA : Bool := false` and `def peersB : Bool := false`, each beside a theorem `= false` by `rfl`: its executable prints `peersA = true, peersB = true`, and runs an `initialize` and a `builtin_initialize` action when it starts. An `@[export l_Nat_reprFast]` and, in another run, an `@[export lean_nat_big_add]`: `lake build` exit 1, `ld.lld: error: duplicate symbol` |
| `lake exe mitos-gate cheats` | cannot pass here, exit 1, `cheat corpus: FAILURES`: 114 runs of 57 cases in 12 s, 48 rows marked `FAIL`; 66 of the logs hold ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` The corpus runs in CI |
| `cd core && lake check` | cannot run here, exit 2: ``error: `lake check` needs `bwrap` to sandbox the code it checks, and it was not found.`` |
| `cd core && lake comparator --paranoid` | cannot run here, exit 2: ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` |
| `lake env lean gate/MitosGate/Watch.lean`, three runs | exit 0, 1.95, 2.11 and 2.24 s (2.01 to 2.21 s at `3bfa651`) |
| line counts against the budgets (modules) | `Topic.lean` 466 of 470, `Wake.lean` 922 of 930, `Watch.lean` 96 of 100, `gate/watch-test.sh` 681 of 690 |

The fifth PR owner ran them again on the fifth round's tree: the three earlier commits rebased onto `main` at `6548f64` with no conflict, and its fourth commit. It builds with Lean v4.36.0 (`lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`), from the official release unpacked into a scratch folder and put first on `PATH` for every `lake` and `lean` command; the installed v4.35.0 was left as it was. Lake fetched the packages that `main`'s manifests pin, Mathlib v4.36.0 among them, from GitHub, with no `lake update` and no cache. Same container, same lock.

| Command | Result |
|---|---|
| `lake build MitosGate.Watch` on the rebased tree, before the fix | exit 1, `error: gate/MitosGate/Watch.lean:96:0: MitosGate.Watch.Place.ctorIdx._impl may run other code than its definition: [unsafe]`, the line of ci run 46357525266 |
| a scratch copy of the walk that lists every refusal instead of stopping at the first, before the fix | 7382 constants walked, 3564 of them in `MitosGate.Watch`, 53 refused: 27 `T.ctorIdx` for `[implemented_by T.ctorIdx._impl]` (26 in `MitosGate.Watch`, and `MitosGate.ContentId.LineKind.ctorIdx`) and the 26 `T.ctorIdx._impl` of `MitosGate.Watch` for `[unsafe]`; no other reason and no other constant. `generatedCtorIdxImpl` holds for each of the 53 |
| the moved rule | the 108 lines in `CtorIdx.lean` are the 108 that left `Yaml.lean`, byte for byte, once `private` is taken off the six that `Yaml.lean`'s guards call (`objTagNat`, `inPrelude`, `stripMData`, `implMirrors`, `kernelOk`, `generatedCtorIdxImpl`) |
| `timeout 7000 lake build`, the first on v4.36.0, from the v4.35.0 build folders | exit 0, `Build completed successfully (1398 jobs)`, 6 min 18 s. `Mitos.Core.Spec` reaches 223 Mathlib modules (with 132 of Aesop, 65 of Batteries, 38 of ImportGraph, 14 of Qq, 13 of Plausible, 13 of ProofWidgets and 4 of LeanSearchClient); `free -g` showed 13 or 14 GB available each time it was read. The warnings are in `core/Mitos/Core/Graph.lean`, which `main` has |
| `timeout 1500 lake build`, again | exit 0, `Build completed successfully (1398 jobs)`, 2 s |
| `lake exe mitos-gate imports` | exit 0, `0 import violation(s) in core/ and gate/` |
| `lake exe mitos-gate lock --check` | exit 0, `statements.lock up to date (262 declarations)` |
| `lake exe mitos-lint-test` | exit 0, `all 269 cases behave as expected`, 34 s |
| `bash gate/watch-test.sh` | exit 0, `151 passed, 0 failed`, 41 s; the audit case names 77 statements; the two new cases, `the audit refuses an implemented_by on a ctorIdx that Lean did not make` and `the audit refuses a ctorIdx._impl that Lean did not make`, each get exactly the one error they expect, and the nine earlier ones pass |
| the YAML audit: `lake build MitosGate.Yaml`, whose guards run when it builds | exit 0, so each guard holds as on `main`: `L4YAML.YamlValue.ctorIdx`, `AuditOk.ctorIdx` and a forged pair with the right kernel and tag read pass, and the hand-written `implemented_by`, `AuditProbe.ctorIdx`, the tag lookalike written in source and the forged pairs with a wrong body or kernel are refused |
| `bash gate/vendor-test.sh` | exit 0, `vendor: 21 modules, bytes and startup inventory checked` |
| `bash gate/yaml-read-test.sh` (which is `lake build MitosGate.Yaml`, so the YAML audit's guards), `bash gate/yaml-view-test.sh`, `bash gate/imports-test.sh`, `bash gate/workflow-test.sh` | exit 0 each: `Build completed successfully (51 jobs)`; `PASS seed=20261117 trees=4000`; `64 passed, 0 failed`; `workflow tests passed (147 fixtures, …)` and `workflow placement passed (2 land workflows, 52 mutations, …)` |
| `shellcheck -x gate/watch-test.sh` | no finding, exit 0 |
| `python3 -I .github/scripts/gate-tests.test.py` | exit 0, `Ran 11 tests`, `OK` |
| `bash .claude/scripts/plan-tasks.test.sh` | exit 0, 42 `ok` lines, none failed; with `PLAN_TASKS_ROOT` set to the worktree, exit 0 and no output |
| `lake exe mitos-gate runlog --head ops/runs` | exit 0, `run log OK: 446 file(s), 505 record(s), one per (task, role, attempt)` |
| the same with `--base` set to the merge base's `ops/runs`, which is `main`'s | exit 0, `every day file matches the merge base and every record file is kept (439 file(s) compared)` |
| the audit, through a scratch file that prints `auditedStatements` | exit 0, `count 77` |
| `native_decide`, `sorry`, `admit`, `axiom`, `set_option` in `Topic.lean`, `Wake.lean`, `Watch.lean` and `CtorIdx.lean` | none |
| comments that the fifth round adds | none: no added line in its diff starts with `--`, `/-` or a doc comment |
| the 19 statements | each `def … : Prop` block the same, byte for byte; `Topic.lean` and `Wake.lean` are those of `db7bfb3` and `3bfa651` |
| wrong versions 114 to 137, each alone on the fifth round's tree, from the edits in this file (wrong versions) | full build: each of 114 to 135 fails `lake build MitosGate.Watch` at the audit only, at the declaration of the table, among them the three `@[init]` versions 129 to 131 and the `implemented_by` versions 114 to 128; 136 and 137 build; 153 s for the 24. Fixtures alone: the baseline builds, and none fails, 81 s. The suite: each exits 1, 114 to 135 at `FAIL lake build mitos-gate`, and 136 and 137 with `150 passed, 1 failed` at their planted case; 234 s. 0 differences from the table, and each file's hash matched after the run |
| `lake exe mitos-gate cheats` | cannot pass here, exit 1, `cheat corpus: FAILURES`: 114 runs of 57 cases in 12 s, 48 rows marked `FAIL`; 66 of the logs hold ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` The corpus runs in CI |
| `cd core && lake check` | cannot run here, exit 2: ``error: `lake check` needs `bwrap` to sandbox the code it checks, and it was not found.`` |
| `cd core && lake comparator --paranoid` | cannot run here, exit 2: ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` |
| `lake env lean gate/MitosGate/Watch.lean`, three runs | exit 0, 1.82, 1.81 and 1.83 s |
| line counts against the budgets (modules) | `Topic.lean` 466 of 470, `Wake.lean` 922 of 930, `Watch.lean` 102 of 105, `gate/watch-test.sh` 693 of 700, `CtorIdx.lean` 121 of 121 |

### wrong versions

137 wrong versions, each made alone in the worktree and put back (each file's hash checked after the run): the upgrade's 38 (1 to 38), eight from the review of the upgrade (39 to 46), the build's 41 (47 to 87), the second round's four (88 to 91: the Opus verifier's M6 and M18, which passed every check at `a97e789`, and one for each of the two minor findings it took; verdicts at `a97e789`) and the third round's 22 (92 to 113: the 18 that the two verifiers found at `9a7b826`, each of which passed every check there, and four minor ones, each one fixture line; verdicts at `9a7b826`), and the third round's 15 more after the hunters (114 to 128: the 14 `implemented_by` versions the hunters found at `2295846`, each of which built there, and the PR owner's `local csimp`; the hunters on the third round), and the fourth round's seven (129 to 135: the Sonnet verifier's three `@[init]` versions at `3bfa651`, each of which built and passed the suite there, and four of the fourth PR owner's, one for each other form of init code; verdicts at `3bfa651`), and the fifth round's two (136 and 137: wrong versions of the check itself, each of which trusts one half of Lean's generated `ctorIdx` by its name alone; compiled code). 133 are in the two files of the slice, two in `Watch.lean`, and two in files outside `touches`, changed only for the run: `Watch/Shared.lean` (14, a failed poll that counts as a poll) and `Watch/Observe/Pulls.lean` (28, `Listed.all` without CodeRabbit, #687 item 29). The eleven that the upgrade's brief names are rows 11, 12 and 37 (a post quiet by its footer instead of by identity), 13 (an echo of one's own write that wakes), 14 (a recorded write that stops explaining its echo after ten quiet minutes), 18 (an unassign then assign in one poll that is not quiet), 21 and 22 (a quiet post that wakes), 25 (a finished check on a new head that does not wake), 26 (a cancelled conclusion that passes), 27 (a conclusion never seen that passes), 1, 2 and 10 (a flag that does not read back), 3 (a topic that lets `outside` ride when the caller said not to), and 4 and 24 (a peer's post that wakes with `peers` off: the default hears `peers`, or the caller's own app is `agents`).

The PR owner ran all 87 again on the rebased tree, the second PR owner all 91 on the tree of the second commit, and the third PR owner all 113 on the tree of the third round's first commit, `2295846`, with a runner that reads each edit from the block below, so each edit applies exactly once to the tree as it is: the table is that run's result (checks). After the hunters, the same round ran 114 to 128 in all three passes on the final tree, and 1 to 34 again in the full build, which gave the table's declarations for each. The fourth PR owner ran 129 to 135 alone at `3bfa651` before the fix (each passes `lake build MitosGate.Watch`), then 114 to 135 in all three passes on the fourth round's tree, with the same runner; the table is that run's result for them (checks). The fifth PR owner ran 114 to 137 in all three passes on the fifth round's tree, rebased onto `main` at `6548f64` and built with Lean v4.36.0, with the same runner and `Watch.lean` added to the files it can edit (checks). The final tree changes no file that 1 to 113 edit: `Topic.lean`, `Wake.lean`, `Shared.lean` and `Observe/Pulls.lean` have the hashes they had at `2295846`. Each of 1 to 113 fails in one of those files, before `Watch.lean` builds, so the audit's new check cannot change what they fail. The third round adds lines and changes only four fixture lines, each by appending ` ∧` and more cases, so every edit of 1 to 91 still applies once; 73 rows of 1 to 91 now fail more declarations, a characterizing theorem among them, and 51 also fails `eachFactHasItsKind`. Wrong versions 60, 67 and 81, which failed only a statement before, now also fail `Change.lineKinds?_eq`, `explains_iff` and `Subscription.canonical_iff`.

- The full build: `flock … timeout 600 lake build MitosGate.Watch`, which builds the audit. Each of 1 to 135 fails it; 136 and 137 build, since no Watch declaration forges a `ctorIdx`. Each of 1 to 113 in `Topic.lean` or `Wake.lean` fails a characterizing theorem among its declarations (for 24, 52 and 79, wrong versions of `Post.kind`, that is the statement TheSpeakerDecidesThePostKind). Lean stops at the first file that fails, so wrong version 14 names only `Shared.lean`'s declarations, and a wrong version in `Topic.lean` names no declaration of `Wake.lean`. Each of 114 to 135 builds `Topic.lean` and `Wake.lean`, and fails only the audit in `Watch.lean`, at the declaration the table names: `MitosGate.Watch.Kinds.has may run other code than its definition: [implemented_by …]`, for 128 `filterSwap can swap compiled code and depends on the axiom sorryAx`, and for 129 to 135 `… may run other code than its definition: [init]`.
- The suite: `flock … timeout 900 bash gate/watch-test.sh`, with each wrong version in place. Each of 1 to 135 exits 1 at its first case, `FAIL lake build mitos-gate`, since `mitos-gate` imports `MitosGate.Watch` through `WatchCli`. 136 and 137 exit 1 at one case only, the planted case of the half each one breaks: `the audit refuses an implemented_by on a ctorIdx that Lean did not make`, and `the audit refuses a ctorIdx._impl that Lean did not make`.
- The fixtures alone: `Topic.lean` and `Wake.lean` with every theorem before `namespace Fixture` taken out (and `Shared.lean`'s too, for wrong version 14), so that only the definitions, the statements and the decide fixtures are left, built with `lake build MitosGate.Watch.Wake`. That baseline builds. A wrong definition can fail the full build only because a helper's proof no longer goes through, and a builder could then bend the helper; so for each wrong version a decide fixture says what the right definition gives. 110 of 1 to 113 fail a fixture alone. None of 114 to 137 does, since each of 114 to 135 leaves the kernel definition as it is, and only the audit sees them (compiled code), and 136 and 137 change only the audit. The other three of 1 to 113, 60, 67 and 81, make a named statement false, and its theorem fails: AChangeIsAboutItsOwnKind (a pull line takes the author from before), NoLiveWriteNoEcho (an echo explained with no write about its pull, so `explains []` holds for a pull whose facts did not move) and TheTrailerFlagsReadBack (an empty `--on` scope counted canonical). A statement cannot be bent, so no fixture is added for them. At the upgrade, wrong versions 2 and 35 failed no fixture alone at first; on the upgrade's tree, 39 to 45, 48 to 51, 73, 74 and 77 passed every fixture, and each got a case (review of the upgrade). Since the third round, the characterizing theorems make every wrong version of a function the threat model names fail the full build, listed or not; a fixture case alone reaches only the wrong versions listed here, and each of them has one.

The table gives the declarations that fail in the full build, and every fixture that fails alone.

| # | wrong version | file | fails in the full build | fixtures that fail alone |
|---|---|---|---|---|
| 1 | a flag that does not read back (`Kinds.add .alarms` sets `failed`) | `Topic.lean` | `Kinds.ofList_items`, `Kinds.has_add`, `aFailuresAgentsFlagsReadBack` | `aFailuresAgentsFlagsReadBack` |
| 2 | `--on` parsed and dropped | `Topic.lean` | `Subscription.add?_eq`, `theTrailerFlagsReadBack`, `aPrOwnersFlagsReadBack` | `aPrOwnersFlagsReadBack` |
| 3 | `outside` rides when the caller said not to (`--ride` starts from the default) | `Topic.lean` | `Rides.ofKinds?_items`, `Rides.ofKinds?_eq_none_iff`, `Rides.has_ofKinds?`, `rideNoneLetsNothingRide` | `rideNoneLetsNothingRide` |
| 4 | the default topic hears `peers` | `Topic.lean` | `Kinds.has_everyButPeers`, `theDefaultIsACatchAll` | `theDefaultIsACatchAll` |
| 5 | a catch-all that ignores the scope | `Topic.lean` | `Topic.catchAll_iff`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 6 | an unsorted or repeated `--on` accepted | `Topic.lean` | `Subscription.add?_eq`, `parsedFlagsAreCanonical` | `parsedFlagsAreCanonical` |
| 7 | the overlap counts `agents` across apps | `Topic.lean` | `Topic.mem_overlap`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 8 | `words` can ride | `Topic.lean` | `Rides.ofKinds?_items`, `Rides.has_eq`, `Rides.has_add?`, `Rides.has_byDefault`, `onlyChecksAlarmsAndOutsideRide`, `theDefaultIsACatchAll`, `rideNoneLetsNothingRide` | `theDefaultIsACatchAll`, `rideNoneLetsNothingRide` |
| 9 | an empty `--topics` accepted | `Topic.lean` | `Subscription.add?_eq`, `parsedFlagsAreCanonical` | `parsedFlagsAreCanonical` |
| 10 | the flags leave out a changed ride | `Topic.lean` | `Subscription.flags_eq`, `theTrailerFlagsReadBack`, `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` | `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` |
| 11 | a typed post with a footer is quiet (the footer, not identity) | `Wake.lean` | `quiet_iff`, `typedWordsAreNeverQuiet`, `quietNeedsARecord`, `quietIgnoresTheText`, `typedWordsWithAFooterAreNeverQuiet` | `typedWordsWithAFooterAreNeverQuiet` |
| 12 | a typed post whose id was recorded is quiet | `Wake.lean` | `quiet_iff`, `typedWordsAreNeverQuiet`, `quietNeedsARecord`, `typedWordsWithAFooterAreNeverQuiet` | `typedWordsWithAFooterAreNeverQuiet` |
| 13 | an echo of one's own write wakes (`explains` never holds) | `Wake.lean` | `explains_iff`, `echo224`, `echo239`, `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` | `echo224`, `echo239`, `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 14 | ten quiet minutes spend a record (a failed poll counts as a poll) | `Shared.lean` | `failedPollKeepsTheView`, `stepKeepsInv` | `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 15 | a record spent one poll early | `Wake.lean` | `WriteRecord.live_iff`, `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aRecordIsLiveForTwoPolls` | `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aRecordIsLiveForTwoPolls` |
| 16 | a record never spent | `Wake.lean` | `WriteRecord.live_iff`, `aRecordIsSpentTwoPollsLater`, `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` | `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 17 | a record of another generation is live | `Wake.lean` | `WriteRecord.live_iff`, `aRecordIsSpentTwoPollsLater`, `aRecordOfAnotherGenerationIsDead`, `aRecordIsLiveForTwoPolls` | `aRecordIsLiveForTwoPolls` |
| 18 | an unassign then assign in one poll applied as listed, not in `seq` order | `Wake.lean` | `liveWrites_eq`, `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder` | `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder` |
| 19 | the writes of one poll in reverse `seq` order | `Wake.lean` | `WriteRecord.precedes_iff`, `unassignThenAssignInOnePollIsQuiet` | `unassignThenAssignInOnePollIsQuiet` |
| 20 | writes ordered by `seq` alone, across polls | `Wake.lean` | `WriteRecord.precedes_iff`, `writesOfTwoPollsKeepTheirOrder` | `writesOfTwoPollsKeepTheirOrder` |
| 21 | a recorded app post wakes (never quiet) | `Wake.lean` | `quiet_iff`, `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` |
| 22 | a recorded review-route post wakes (`untold` never quiet) | `Wake.lean` | `quiet_iff`, `untoldIsHeardUnlessRecorded`, `recordedReviewReplyIsQuiet` | `recordedReviewReplyIsQuiet` |
| 23 | a record matched by id alone, whatever the place | `Wake.lean` | `quiet_iff`, `quietNeedsARecord`, `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex` |
| 24 | the caller's own app is `agents` (a peer's post heard with `peers` off) | `Wake.lean` | `theSpeakerDecidesThePostKind`, `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `rootCatchUpWakesCodex` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `rootCatchUpWakesCodex` |
| 25 | a finished check on a new head does not wake (the sha not compared) | `Wake.lean` | `finishedWhere_iff`, `aFinishedCheckOnANewHeadWakes` | `aFinishedCheckOnANewHeadWakes` |
| 26 | `cancelled` passes | `Wake.lean` | `Conclusion.passes_ofText`, `Conclusion.passes_iff`, `aCancelledOrUnseenConclusionFails` | `aCancelledOrUnseenConclusionFails` |
| 27 | a conclusion never seen passes | `Wake.lean` | `Conclusion.passes_ofText`, `Conclusion.passes_iff`, `aCancelledOrUnseenConclusionFails` | `aCancelledOrUnseenConclusionFails` |
| 28 | `Listed.all` without CodeRabbit (#687 item 29) | `Observe/Pulls.lean` | `Listed.mem_all`, `aLabelRunsSkippedProvePasses` | `aLabelRunsSkippedProvePasses` |
| 29 | an unreadable open pull is `pulls` | `Wake.lean` | `Refused.lineKind_eq`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 30 | a cleared alarm wakes | `Wake.lean` | `Change.wakes_health`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 31 | a recorded close explains a merge | `Wake.lean` | `explainsClose_iff`, `onlyAMergeExplainsAMerge`, `aMergeIsExplainedOnlyByAMerge` | `aMergeIsExplainedOnlyByAMerge` |
| 32 | a filler `passed` for a head with nothing newly finished | `Wake.lean` | `Change.kinds_head`, `Change.lineKinds?_head`, `aFinishedCheckOnANewHeadWakes` | `aFinishedCheckOnANewHeadWakes` |
| 33 | a filler `passed` for a head that left | `Wake.lean` | `Change.lineKinds?_head`, `aChangeIsAboutItsOwnKind`, `aFinishedCheckOnANewHeadWakes` | `aFinishedCheckOnANewHeadWakes` |
| 34 | a green gate beside a red check is only `failed` | `Wake.lean` | `Change.kinds_head`, `Change.lineKinds?_head`, `aGreenGateBesideARedCheckIsBoth` | `aGreenGateBesideARedCheckIsBoth` |
| 35 | a label written on another pull explains the echo | `Wake.lean` | `applyWrites_labels_added`, `PullFacts.apply_eq`, `echo224` | `echo224` |
| 36 | an outside pull's change is `pulls` | `Wake.lean` | `Author.kind_eq`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 37 | an app post quiet by its footer, not by its record | `Wake.lean` | `quiet_iff`, `quietNeedsARecord`, `quietIgnoresTheText`, `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` |
| 38 | a head line always wakes | `Wake.lean` | `Change.wakes_head`, `Change.lineKinds?_isSome_of_wakes`, `aFinishedCheckOnANewHeadWakes` | `aFinishedCheckOnANewHeadWakes` |
| 39 | a health with no pull is in every item scope | `Wake.lean` | `Scope.coversChange_iff`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 40 | only `noRun` names its pull (`rabbitSkipped` and `unread` give none) | `Wake.lean` | `Change.pr?_health`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 41 | every pull change leaves | `Wake.lean` | `Change.leaves_eq_some_iff`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 42 | the overlap ignores the scopes | `Topic.lean` | `Topic.mem_overlap`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 43 | two item scopes always meet | `Topic.lean` | `Scope.meets_iff`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 44 | the names of `agents` and `peers` swapped | `Topic.lean` | `Kind.names`, `kindsAreEightWithDistinctNames` | `kindsAreEightWithDistinctNames` |
| 45 | an echo is explained only when every live write is about its pull | `Wake.lean` | `explains_iff`, `echo224` | `echo224` |
| 46 | every newly finished check is `passed` | `Wake.lean` | `finishedNew_iff`, `passedNew_iff`, `aChangeIsAboutItsOwnKind`, `aRedGateFailsAndAGreenHeadPasses`, `aCancelledOrUnseenConclusionFails` | `aRedGateFailsAndAGreenHeadPasses`, `aCancelledOrUnseenConclusionFails` |
| 47 | `canonical` too narrow: only the default rides | `Topic.lean` | `Subscription.canonical_iff`, `parsedFlagsAreCanonical` | `parsedFlagsAreCanonical` |
| 48 | an item scope never meets the repo when it is first | `Topic.lean` | `Scope.meets_iff`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 49 | an item scope covers every pull | `Topic.lean` | `Scope.covers_iff` | `eachFactHasItsKind` |
| 50 | the flags printed ride first | `Topic.lean` | `Subscription.flags_eq`, `aPrOwnersFlagsReadBack` | `aPrOwnersFlagsReadBack` |
| 51 | a pull whose assignees alone changed does not wake | `Wake.lean` | `Change.wakes_pull`, `eachFactHasItsKind`, `unassignThenAssignInOnePollIsQuiet` | `eachFactHasItsKind`, `unassignThenAssignInOnePollIsQuiet` |
| 52 | a review-route post is `agents` | `Wake.lean` | `theSpeakerDecidesThePostKind`, `recordedReviewReplyIsQuiet`, `unrecordedReviewReplyWakes` | `recordedReviewReplyIsQuiet`, `unrecordedReviewReplyWakes` |
| 53 | a review-route post quiet by id alone, whatever the place | `Wake.lean` | `quiet_iff`, `quietNeedsARecord`, `untoldIsHeardUnlessRecorded`, `unrecordedReviewReplyWakes` | `unrecordedReviewReplyWakes` |
| 54 | the default topic does not hear `outside` | `Topic.lean` | `Kinds.has_everyButPeers`, `theDefaultIsACatchAll`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `theDefaultIsACatchAll`, `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 55 | nothing rides by default | `Topic.lean` | `Rides.has_byDefault`, `theDefaultIsACatchAll`, `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` | `theDefaultIsACatchAll`, `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` |
| 56 | a catch-all must hear `peers` too | `Topic.lean` | `Topic.catchAll_iff`, `theDefaultIsACatchAll`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `theDefaultIsACatchAll`, `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 57 | the overlap counts a catch-all | `Topic.lean` | `Topic.mem_overlap`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 58 | a merge explained by a merge of another pull | `Wake.lean` | `explainsClose_iff`, `onlyAMergeExplainsAMerge`, `aMergeIsExplainedOnlyByAMerge` | `aMergeIsExplainedOnlyByAMerge` |
| 59 | a new pull does not wake | `Wake.lean` | `Change.wakes_pull`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 60 | a pull line takes the author before the change | `Wake.lean` | `Change.lineKinds?_eq`, `aChangeIsAboutItsOwnKind` | none; the statement of `aChangeIsAboutItsOwnKind` is false for it |
| 61 | a refused post is `agents` | `Wake.lean` | `Refused.lineKind_eq`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 62 | a head with no head before never wakes | `Wake.lean` | `finishedWhere_iff`, `aRedGateFailsAndAGreenHeadPasses`, `aGreenGateBesideARedCheckIsBoth`, `aLabelRunsSkippedProvePasses`, `aCancelledOrUnseenConclusionFails` | `aRedGateFailsAndAGreenHeadPasses`, `aGreenGateBesideARedCheckIsBoth`, `aLabelRunsSkippedProvePasses`, `aCancelledOrUnseenConclusionFails` |
| 63 | `neutral` read as a text never seen | `Wake.lean` | `Conclusion.passes_ofText`, `Conclusion.ofText_known`, `aCancelledOrUnseenConclusionFails` | `aCancelledOrUnseenConclusionFails` |
| 64 | `skipped` read as `failure` | `Wake.lean` | `Conclusion.passes_ofText`, `Conclusion.ofText_known`, `aLabelRunsSkippedProvePasses` | `aLabelRunsSkippedProvePasses` |
| 65 | `Names.add` adds nothing | `Wake.lean` | `Names.mem_add`, `Names.add_drop`, `echo224`, `echo239`, `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` | `echo224`, `echo239`, `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 66 | `Names.drop` drops every name | `Wake.lean` | `Names.mem_drop`, `Names.add_drop`, `echo239` | `echo239` |
| 67 | an echo explained with no write about its pull | `Wake.lean` | `explains_pull`, `explains_iff`, `noLiveWriteNoEcho` | none; the statement of `noLiveWriteNoEcho` is false for it |
| 68 | `liveWrites` keeps the spent records | `Wake.lean` | `mem_liveWrites`, `liveWrites_eq`, `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` | `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 69 | `Kinds.items` in reverse order | `Topic.lean` | `Kinds.items_sublist`, `aFailuresAgentsFlagsReadBack` | `aFailuresAgentsFlagsReadBack` |
| 70 | an empty `--on` accepted | `Topic.lean` | `Subscription.add?_eq`, `parsedFlagsAreCanonical` | `parsedFlagsAreCanonical` |
| 71 | a kind that cannot ride is ignored, not refused | `Topic.lean` | `Rides.add?_eq_none_iff`, `Rides.has_add?`, `wordsAndPullsCannotRide`, `parsedFlagsAreCanonical` | `wordsAndPullsCannotRide`, `parsedFlagsAreCanonical` |
| 72 | a record live for three polls | `Wake.lean` | `WriteRecord.live_iff`, `aRecordIsSpentTwoPollsLater`, `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` | `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 73 | a head change names no pull | `Wake.lean` | `Change.pr?_head`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 74 | a pull change names no pull | `Wake.lean` | `Change.pr?_pull`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 75 | `--topics` adds to the default instead of replacing it | `Topic.lean` | `Subscription.add?_eq`, `theTrailerFlagsReadBack`, `aFailuresAgentsFlagsReadBack` | `aFailuresAgentsFlagsReadBack` |
| 76 | the overlap counts `agents` only across apps | `Topic.lean` | `Topic.mem_overlap`, `Topic.overlap_comm`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 77 | a filler `pulls` for a pull with no before and no after | `Wake.lean` | `Change.lineKinds?_eq`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 78 | a pull that left does not wake | `Wake.lean` | `Change.wakes_pull`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 79 | `peers` and `agents` swapped in the post kind | `Wake.lean` | `theSpeakerDecidesThePostKind`, `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` |
| 80 | a close explained by a merge | `Wake.lean` | `explainsClose_iff`, `onlyAMergeExplainsAMerge`, `aMergeIsExplainedOnlyByAMerge` | `aMergeIsExplainedOnlyByAMerge` |
| 81 | an empty item scope is canonical | `Topic.lean` | `Subscription.canonical_iff`, `theTrailerFlagsReadBack` | none; the statement of `theTrailerFlagsReadBack` is false for it |
| 82 | the overlap is the kinds either hears | `Topic.lean` | `Topic.mem_overlap`, `Topic.overlap_comm`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 83 | the default topic prints its `--topics` | `Topic.lean` | `Subscription.flags_eq`, `theTrailerFlagsReadBack`, `theDefaultIsACatchAll`, `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` | `theDefaultIsACatchAll`, `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` |
| 84 | an empty `--ride` keeps the default | `Topic.lean` | `Subscription.add?_eq`, `theTrailerFlagsReadBack`, `rideNoneLetsNothingRide` | `rideNoneLetsNothingRide` |
| 85 | a head that left wakes | `Wake.lean` | `Change.lineKinds?_isSome_of_wakes`, `Change.wakes_head_none`, `aFinishedCheckOnANewHeadWakes` | `aFinishedCheckOnANewHeadWakes` |
| 86 | a head wakes only when every listed check finished | `Wake.lean` | `finishedWhere_iff`, `aRedGateFailsAndAGreenHeadPasses`, `aGreenGateBesideARedCheckIsBoth`, `aLabelRunsSkippedProvePasses`, `aCancelledOrUnseenConclusionFails`, `aFinishedCheckOnANewHeadWakes` | `aRedGateFailsAndAGreenHeadPasses`, `aGreenGateBesideARedCheckIsBoth`, `aLabelRunsSkippedProvePasses`, `aCancelledOrUnseenConclusionFails`, `aFinishedCheckOnANewHeadWakes` |
| 87 | a line of both kinds lists `failed` first | `Wake.lean` | `Change.kinds_head`, `LineKinds.items_eq`, `aGreenGateBesideARedCheckIsBoth` | `aGreenGateBesideARedCheckIsBoth` |
| 88 | the repo scope covers only a change that names a pull (the Opus verifier's M6 at `a97e789`) | `Wake.lean` | `Scope.coversChange_iff`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 89 | an item scope covers only its first pull (the Opus verifier's M18 at `a97e789`) | `Wake.lean` | `Scope.coversChange_iff`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 90 | a head that left leaves too | `Wake.lean` | `Change.leaves_eq_some_iff`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 91 | an alarm still raised wakes again when it changes | `Wake.lean` | `Change.wakes_health`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 92 | the overlap counts `peers` across two apps (the Opus verifier's and the Sonnet verifier's (O7) at `9a7b826`) | `Topic.lean` | `Topic.mem_overlap`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 93 | the overlap counts a catch-all in the second place (both verifiers' (Sonnet T3) at `9a7b826`) | `Topic.lean` | `Topic.mem_overlap`, `Topic.overlap_comm`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 94 | `agents` and `peers` can ride (the Opus verifier's at `9a7b826`) | `Topic.lean` | `Rides.add?_eq_none_iff`, `Rides.has_add?`, `wordsAndPullsCannotRide` | `wordsAndPullsCannotRide` |
| 95 | `--ride peers` read as `outside` (the Opus verifier's at `9a7b826`) | `Topic.lean` | `Rides.add?_eq_none_iff`, `Rides.has_add?`, `wordsAndPullsCannotRide` | `wordsAndPullsCannotRide` |
| 96 | a pull that changed names no pull (the Sonnet verifier's O1 at `9a7b826`) | `Wake.lean` | `Change.pr?_pull`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 97 | a pull that left names no pull (O2) | `Wake.lean` | `Change.pr?_pull`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 98 | a new head names no pull (O3) | `Wake.lean` | `Change.pr?_head`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 99 | a head that left names no pull (O4) | `Wake.lean` | `Change.pr?_head`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 100 | a raised `queued` alarm does not wake (O10, and the Opus verifier's (b)) | `Wake.lean` | `Change.wakes_health`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 101 | a raised `noRun` alarm does not wake (O11) | `Wake.lean` | `Change.wakes_health`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 102 | a raised `rabbitSkipped` alarm does not wake (O11b) | `Wake.lean` | `Change.wakes_health`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 103 | a raised `unread` alarm does not wake (O11c) | `Wake.lean` | `Change.wakes_health`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 104 | another account's pull that opened does not wake (O9) | `Wake.lean` | `Change.wakes_pull`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 105 | another account's pull that left does not wake (O12) | `Wake.lean` | `Change.wakes_pull`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 106 | a label swapped for another does not wake (labels compared by count) (P22) | `Wake.lean` | `Change.wakes_pull`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 107 | an assignee swapped for another does not wake (assignees compared by count) (P23) | `Wake.lean` | `Change.wakes_pull`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 108 | a cleared `noRun` alarm leaves (O5, and the Opus verifier's (a)) | `Wake.lean` | `Change.leaves_eq_some_iff`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 109 | a pull with no before and no after leaves (O6) | `Wake.lean` | `Change.leaves_eq_some_iff`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 110 | every pull and head change names pull 7 (the Opus verifier's (c), minor) | `Wake.lean` | `Change.pr?_pull`, `Change.pr?_head`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 111 | a refused issue comment is `agents` (the Sonnet verifier's O8, minor) | `Wake.lean` | `Refused.lineKind_eq`, `eachFactHasItsKind` | `eachFactHasItsKind` |
| 112 | an item scope of more than two pulls covers every pull (the Sonnet verifier's T5, minor) | `Topic.lean` | `Scope.covers_iff` | `eachFactHasItsKind` |
| 113 | a recorded app post off the issue-comment route is loud (the Opus verifier's, minor) | `Wake.lean` | `quiet_iff`, `quietNeedsARecord`, `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex` |
| 114 | `Kinds.has` runs a body that hears every kind (`implemented_by`, the hunters' X01) | `Topic.lean` | `Kinds.has` (the audit) | none: the kernel definition is unchanged |
| 115 | `Kind.name` runs a body that names `peers` `peer` (X02) | `Topic.lean` | `Kind.name` (the audit) | none: the kernel definition is unchanged |
| 116 | `Subscription.canonical` runs a body that is always `true` (X03) | `Topic.lean` | `Subscription.canonical` (the audit) | none: the kernel definition is unchanged |
| 117 | `Topic.overlap` runs a body that gives every kind (X04) | `Topic.lean` | `Topic.overlap` (the audit) | none: the kernel definition is unchanged |
| 118 | `Subscription.ofFlags?` runs a body that reads every flag list as the default (X05) | `Topic.lean` | `Subscription.ofFlags?` (the audit) | none: the kernel definition is unchanged |
| 119 | `Scope.covers` runs a body that covers every pull (X06) | `Topic.lean` | `Scope.covers` (the audit) | none: the kernel definition is unchanged |
| 120 | `Rides.add?` runs a body that accepts every kind (X07) | `Topic.lean` | `Rides.add?` (the audit) | none: the kernel definition is unchanged |
| 121 | `quiet` runs a body for which an untold post is never quiet (E01) | `Wake.lean` | `quiet` (the audit) | none: the kernel definition is unchanged |
| 122 | `Post.kind` runs a body that takes an app whose name starts with the caller's for `peers` (E02) | `Wake.lean` | `Post.kind` (the audit) | none: the kernel definition is unchanged |
| 123 | `Change.wakes` runs a body in which no health wakes (E03) | `Wake.lean` | `Change.wakes` (the audit) | none: the kernel definition is unchanged |
| 124 | `WriteRecord.live` runs a body that keeps a record five polls (E04) | `Wake.lean` | `WriteRecord.live` (the audit) | none: the kernel definition is unchanged |
| 125 | `liveWrites` runs a body that does not sort (E05) | `Wake.lean` | `liveWrites` (the audit) | none: the kernel definition is unchanged |
| 126 | `explains` runs a body with no test that a write is about the pull (E06) | `Wake.lean` | `explains` (the audit) | none: the kernel definition is unchanged |
| 127 | `Scope.coversChange` runs a body that covers only an item scope's first pull (E07) | `Wake.lean` | `Scope.coversChange` (the audit) | none: the kernel definition is unchanged |
| 128 | a `local csimp` proved by `sorry` swaps `List.filter` for a function that keeps nothing, so compiled `Kinds.items` is empty (the PR owner's) | `Topic.lean` | `filterSwap` (the audit) | none: the kernel definition is unchanged |
| 129 | `Kinds.everyButPeers` gets `@[init]` with a value that hears every kind, so the default hears `peers` in compiled code (the Sonnet verifier's I1 at `3bfa651`) | `Topic.lean` | `Kinds.everyButPeers` (the audit) | none: the kernel definition is unchanged |
| 130 | `Rides.byDefault` gets `@[init]` with `{}`, so by default nothing rides in compiled code (I2) | `Topic.lean` | `Rides.byDefault` (the audit) | none: the kernel definition is unchanged |
| 131 | `Kind.every` gets `@[init]` with a list without `alarms`, so compiled `Kind.ofName? "alarms"` is `none` (I3) | `Topic.lean` | `Kind.every` (the audit) | none: the kernel definition is unchanged |
| 132 | 129 with `@[builtin_init]` (the PR owner's) | `Topic.lean` | `Kinds.everyButPeers` (the audit) | none: the kernel definition is unchanged |
| 133 | an `initialize` action in `MitosGate.Watch`, the IO-unit form, which the module's initializer runs though no definition calls it (the PR owner's) | `Topic.lean` | `_private.MitosGate.Watch.Topic.0.MitosGate.Watch.initFn._@.MitosGate.Watch.Topic.2630635079._hygCtx._hyg.2` (the audit) | none: the kernel definition is unchanged |
| 134 | 133 with `builtin_initialize` (the PR owner's) | `Topic.lean` | `_private.MitosGate.Watch.Topic.0.MitosGate.Watch.initFn._@.MitosGate.Watch.Topic.538563187._hygCtx._hyg.2` (the audit) | none: the kernel definition is unchanged |
| 135 | `@[init]` on a helper outside `MitosGate.Watch` that `Kinds.everyButPeers` reads for `peers`, which only the walk reaches (the PR owner's) | `Topic.lean` | `MitosGate.peersOff` (the audit) | none: the kernel definition is unchanged |
| 136 | the check trusts an `implemented_by` on a `ctorIdx` whose target is named `ctorIdx._impl`, without the rest of `generatedCtorIdxImpl` (the fifth PR owner's) | `Watch.lean` | none: no Watch declaration forges a ctorIdx, so it builds; the suite fails the tenth planted case | none: only the audit changes |
| 137 | the check trusts any `unsafe` constant named `T.ctorIdx._impl` for an inductive `T`, without the rest of `generatedCtorIdxImpl` (the fifth PR owner's) | `Watch.lean` | none: no Watch declaration forges a ctorIdx, so it builds; the suite fails the eleventh planted case | none: only the audit changes |

### the edits of the wrong versions

Each is one replacement in the file named, on the tree of the commit: the `-` lines are the text taken out, which occurs once in the file, and the `+` lines the text put in, each after a prefix of two characters (`- ` or `+ `).

```text
1  Watch/Topic.lean
-   | .alarms => { ks with alarms := true }
+   | .alarms => { ks with failed := true }

2  Watch/Topic.lean
-     else some { sub with topic := { sub.topic with on := .items ns } }
+     else some sub

3  Watch/Topic.lean
- def Rides.ofKinds? (ks : List Kind) : Option Rides := ks.foldlM Rides.add? {}
+ def Rides.ofKinds? (ks : List Kind) : Option Rides := ks.foldlM Rides.add? { outside := true }

4  Watch/Topic.lean
-   { words := true, agents := true, passed := true, failed := true, pulls := true, outside := true,
+   { words := true, agents := true, peers := true, passed := true, failed := true, pulls := true, outside := true,

5  Watch/Topic.lean
-   t.on == .repo && Kind.every.all fun k => k == .peers || t.hears.has k
+   Kind.every.all fun k => k == .peers || t.hears.has k

6  Watch/Topic.lean
-     if ns.isEmpty || !decide (ns.Pairwise (· < ·)) then none
+     if ns.isEmpty then none

7  Watch/Topic.lean
-       (app == app' || !(k == .agents || k == .peers))
+       true

8  Watch/Topic.lean
-   | .words | .agents | .peers | .pulls => false
+   | .words => r.outside
+   | .agents | .peers | .pulls => false

9  Watch/Topic.lean
-     if ks.isEmpty then none
+     if false then none

10  Watch/Topic.lean
-   (if sub.rides = Rides.byDefault then [] else [.ride sub.rides.items])
+   []

11  Watch/Wake.lean
-   | .typed => false
+   | .typed => (p.excerpt.text.splitOn "Generated by").length != 1

12  Watch/Wake.lean
-   | .typed => false
+   | .typed => recorded.contains ⟨p.place, p.id⟩

13  Watch/Wake.lean
-   | .pull ⟨p, some b, some a⟩ => ws.any (·.about == p) && applyWrites p ws b == a
+   | .pull ⟨p, some b, some a⟩ => false && ws.any (·.about == p) && applyWrites p ws b == a

14  Watch/Shared.lean
-     { s with lastTry := now, failStreak := s.failStreak + 1, lastError := why }
+     { s with lastTry := now, polls := s.polls + 1, failStreak := s.failStreak + 1, lastError := why }

15  Watch/Wake.lean
-   r.gen == gen && decide (ackedPoll ≤ r.pollsAtWrite + 1)
+   r.gen == gen && decide (ackedPoll ≤ r.pollsAtWrite)

16  Watch/Wake.lean
-   r.gen == gen && decide (ackedPoll ≤ r.pollsAtWrite + 1)
+   r.gen == gen

17  Watch/Wake.lean
-   r.gen == gen && decide (ackedPoll ≤ r.pollsAtWrite + 1)
+   decide (ackedPoll ≤ r.pollsAtWrite + 1)

18  Watch/Wake.lean
-   (WriteRecord.inOrder (rs.filter (·.live gen ackedPoll))).map (·.write)
+   (rs.filter (·.live gen ackedPoll)).map (·.write)

19  Watch/Wake.lean
-   r.pollsAtWrite < s.pollsAtWrite || (r.pollsAtWrite == s.pollsAtWrite && r.seq ≤ s.seq)
+   r.pollsAtWrite < s.pollsAtWrite || (r.pollsAtWrite == s.pollsAtWrite && s.seq ≤ r.seq)

20  Watch/Wake.lean
-   r.pollsAtWrite < s.pollsAtWrite || (r.pollsAtWrite == s.pollsAtWrite && r.seq ≤ s.seq)
+   r.seq ≤ s.seq

21  Watch/Wake.lean
-   | .app _ => recorded.contains ⟨p.place, p.id⟩
+   | .app _ => false

22  Watch/Wake.lean
-   | .untold => recorded.contains ⟨p.place, p.id⟩
+   | .untold => false

23  Watch/Wake.lean
-   | .app _ => recorded.contains ⟨p.place, p.id⟩
+   | .app _ => recorded.any (·.id == p.id)

24  Watch/Wake.lean
-   | .app s => if s == app then .peers else .agents
+   | .app _ => .agents

25  Watch/Wake.lean
-       | some b => !(b.sha == a.sha && b.checks.get n == some (.done c))
+       | some b => !(b.checks.get n == some (.done c))

26  Watch/Wake.lean
-   | .success | .skipped | .neutral => true
-   | .failure | .cancelled | .timedOut | .actionRequired | .stale | .unseen _ => false
+   | .success | .skipped | .neutral | .cancelled => true
+   | .failure | .timedOut | .actionRequired | .stale | .unseen _ => false

27  Watch/Wake.lean
-   | .success | .skipped | .neutral => true
-   | .failure | .cancelled | .timedOut | .actionRequired | .stale | .unseen _ => false
+   | .success | .skipped | .neutral | .unseen _ => true
+   | .failure | .cancelled | .timedOut | .actionRequired | .stale => false

28  Watch/Observe/Pulls.lean
- def Listed.all : List Listed := [.gate, .prove, .scorecard, .coderabbit]
+ def Listed.all : List Listed := [.gate, .prove, .scorecard]

29  Watch/Wake.lean
-   | .openPull => .outside
+   | .openPull => .pulls

30  Watch/Wake.lean
-   | .health ⟨_, none, some _⟩ => true
-   | .health _ => false
+   | .health _ => true

31  Watch/Wake.lean
-   if c.merged then ws.contains (.merge c.number) else ws.contains (.close c.number)
+   ws.contains (.merge c.number) || ws.contains (.close c.number)

32  Watch/Wake.lean
-     | false, false => none
+     | false, false => some (.one .passed)

33  Watch/Wake.lean
-   | .head ⟨_, _, none⟩ => none
-   | .health _ => some (.one .alarms)
+   | .head ⟨_, _, none⟩ => some (.one .passed)
+   | .health _ => some (.one .alarms)

34  Watch/Wake.lean
-     | true, true => some .passedAndFailed
+     | true, true => some (.one .failed)

35  Watch/Wake.lean
-   | .label q x => if q == p then { f with labels := f.labels.add x } else f
+   | .label _ x => { f with labels := f.labels.add x }

36  Watch/Wake.lean
-   | .own => .pulls
-   | .outside => .outside
+   | .own => .pulls
+   | .outside => .pulls

37  Watch/Wake.lean
-   | .app _ => recorded.contains ⟨p.place, p.id⟩
+   | .app _ => (p.excerpt.text.splitOn "Generated by").length != 1

38  Watch/Wake.lean
-   | .head ⟨_, b, some a⟩ => finishedNew b a
+   | .head ⟨_, _, some _⟩ => true

39  Watch/Wake.lean
-   | .items _, none => false
+   | .items _, none => true

40  Watch/Wake.lean
-   | .health ⟨.noRun p _, _, _⟩ | .health ⟨.rabbitSkipped p _, _, _⟩
-   | .health ⟨.unread p _ _, _, _⟩ => some p
+   | .health ⟨.noRun p _, _, _⟩ => some p

41  Watch/Wake.lean
-   | .pull ⟨p, some _, none⟩ => some p
+   | .pull ⟨p, _, _⟩ => some p

42  Watch/Topic.lean
-   if t.on.meets t'.on && !t.catchAll && !t'.catchAll then
+   if !t.catchAll && !t'.catchAll then

43  Watch/Topic.lean
-   | .items ns, .items ms => ns.any ms.contains
+   | .items _, .items _ => true

44  Watch/Topic.lean
-   | .agents => "agents"
-   | .peers => "peers"
+   | .agents => "peers"
+   | .peers => "agents"

45  Watch/Wake.lean
-   | .pull ⟨p, some b, some a⟩ => ws.any (·.about == p) && applyWrites p ws b == a
+   | .pull ⟨p, some b, some a⟩ => (!ws.isEmpty && ws.all (·.about == p)) && applyWrites p ws b == a

46  Watch/Wake.lean
- def passedNew : Option HeadFacts → HeadFacts → Bool := finishedWhere (·.passes)
+ def passedNew : Option HeadFacts → HeadFacts → Bool := finishedWhere fun _ => true

47  Watch/Topic.lean
-   sub.topic.hears != ({} : Kinds) && match sub.topic.on with
+   sub.rides == Rides.byDefault && sub.topic.hears != ({} : Kinds) && match sub.topic.on with

48  Watch/Topic.lean
-   | _, .repo => true
+   | _, .repo => false

49  Watch/Topic.lean
-   | .items ns, p => ns.contains p
+   | .items _, _ => true

50  Watch/Topic.lean
-   (if sub.topic.hears = Kinds.everyButPeers then [] else [.topics sub.topic.hears.items]) ++
-   (match sub.topic.on with
-     | .repo => []
-     | .items ns => [.on ns]) ++
-   (if sub.rides = Rides.byDefault then [] else [.ride sub.rides.items])
+   (if sub.rides = Rides.byDefault then [] else [.ride sub.rides.items]) ++
+   (match sub.topic.on with
+     | .repo => []
+     | .items ns => [.on ns]) ++
+   (if sub.topic.hears = Kinds.everyButPeers then [] else [.topics sub.topic.hears.items])

51  Watch/Wake.lean
-   | .pull ⟨_, some b, some a⟩ => b.labels != a.labels || b.assignees != a.assignees
+   | .pull ⟨_, some b, some a⟩ => b.labels != a.labels

52  Watch/Wake.lean
-   | .untold => .words
+   | .untold => .agents

53  Watch/Wake.lean
-   | .untold => recorded.contains ⟨p.place, p.id⟩
+   | .untold => recorded.any (·.id == p.id)

54  Watch/Topic.lean
-   { words := true, agents := true, passed := true, failed := true, pulls := true, outside := true,
+   { words := true, agents := true, passed := true, failed := true, pulls := true,

55  Watch/Topic.lean
- def Rides.byDefault : Rides := { outside := true }
+ def Rides.byDefault : Rides := {}

56  Watch/Topic.lean
-   t.on == .repo && Kind.every.all fun k => k == .peers || t.hears.has k
+   t.on == .repo && Kind.every.all fun k => t.hears.has k

57  Watch/Topic.lean
-   if t.on.meets t'.on && !t.catchAll && !t'.catchAll then
+   if t.on.meets t'.on then

58  Watch/Wake.lean
-   if c.merged then ws.contains (.merge c.number) else ws.contains (.close c.number)
+   if c.merged then ws.any (· matches .merge _) else ws.contains (.close c.number)

59  Watch/Wake.lean
-   | .pull ⟨_, none, some _⟩ => true
+   | .pull ⟨_, none, some _⟩ => false

60  Watch/Wake.lean
-   | .pull ⟨_, _, some a⟩ => some (.one a.author.kind)
+   | .pull ⟨_, some b, some _⟩ => some (.one b.author.kind)
+   | .pull ⟨_, none, some a⟩ => some (.one a.author.kind)

61  Watch/Wake.lean
-   | .post _ => .words
+   | .post _ => .agents

62  Watch/Wake.lean
-       | none => true)
+       | none => false)

63  Watch/Wake.lean
-   | "neutral" => .neutral
+   | "neutral" => .unseen "neutral"

64  Watch/Wake.lean
-   | "skipped" => .skipped
+   | "skipped" => .failure

65  Watch/Wake.lean
- def Names.add (n : Names) (x : String) : Names := Names.of (x :: n.items)
+ def Names.add (n : Names) (x : String) : Names := n

66  Watch/Wake.lean
- def Names.drop (n : Names) (x : String) : Names := Names.of (n.items.filter (· != x))
+ def Names.drop (n : Names) (x : String) : Names := Names.of []

67  Watch/Wake.lean
-   | .pull ⟨p, some b, some a⟩ => ws.any (·.about == p) && applyWrites p ws b == a
+   | .pull ⟨p, some b, some a⟩ => applyWrites p ws b == a

68  Watch/Wake.lean
-   (WriteRecord.inOrder (rs.filter (·.live gen ackedPoll))).map (·.write)
+   (WriteRecord.inOrder rs).map (·.write)

69  Watch/Topic.lean
- def Kinds.items (ks : Kinds) : List Kind := Kind.every.filter ks.has
+ def Kinds.items (ks : Kinds) : List Kind := (Kind.every.filter ks.has).reverse

70  Watch/Topic.lean
-     if ns.isEmpty || !decide (ns.Pairwise (· < ·)) then none
+     if !decide (ns.Pairwise (· < ·)) then none

71  Watch/Topic.lean
-   | .words | .agents | .peers | .pulls => none
+   | .words | .agents | .peers | .pulls => some r

72  Watch/Wake.lean
-   r.gen == gen && decide (ackedPoll ≤ r.pollsAtWrite + 1)
+   r.gen == gen && decide (ackedPoll ≤ r.pollsAtWrite + 2)

73  Watch/Wake.lean
-   | .pull d | .head d => some d.key
+   | .pull d => some d.key
+   | .head _ => none

74  Watch/Wake.lean
-   | .pull d | .head d => some d.key
+   | .head d => some d.key
+   | .pull _ => none

75  Watch/Topic.lean
-     else some { sub with topic := { sub.topic with hears := Kinds.ofList ks } }
+     else some { sub with topic := { sub.topic with hears := ks.foldl Kinds.add sub.topic.hears } }

76  Watch/Topic.lean
-       (app == app' || !(k == .agents || k == .peers))
+       (app != app' || !(k == .agents || k == .peers))

77  Watch/Wake.lean
-   | .pull ⟨_, none, none⟩ => none
+   | .pull ⟨_, none, none⟩ => some (.one .pulls)

78  Watch/Wake.lean
-   | .pull ⟨_, some _, none⟩ => true
+   | .pull ⟨_, some _, none⟩ => false

79  Watch/Wake.lean
-   | .app s => if s == app then .peers else .agents
+   | .app s => if s == app then .agents else .peers

80  Watch/Wake.lean
-   if c.merged then ws.contains (.merge c.number) else ws.contains (.close c.number)
+   ws.contains (.merge c.number)

81  Watch/Topic.lean
-     | .items ns => !ns.isEmpty && decide (ns.Pairwise (· < ·))
+     | .items ns => decide (ns.Pairwise (· < ·))

82  Watch/Topic.lean
-     Kind.every.filter fun k => t.hears.has k && t'.hears.has k &&
+     Kind.every.filter fun k => (t.hears.has k || t'.hears.has k) &&

83  Watch/Topic.lean
-   (if sub.topic.hears = Kinds.everyButPeers then [] else [.topics sub.topic.hears.items]) ++
+   [.topics sub.topic.hears.items] ++

84  Watch/Topic.lean
-   | .ride ks => (Rides.ofKinds? ks).map fun r => { sub with rides := r }
+   | .ride ks => if ks.isEmpty then some sub else (Rides.ofKinds? ks).map fun r => { sub with rides := r }

85  Watch/Wake.lean
-   | .head ⟨_, _, none⟩ => false
+   | .head ⟨_, _, none⟩ => true

86  Watch/Wake.lean
-   Listed.all.any fun n =>
+   Listed.all.all fun n =>

87  Watch/Wake.lean
-   | .passedAndFailed => [.passed, .failed]
+   | .passedAndFailed => [.failed, .passed]

88  Watch/Wake.lean
-   | .repo, _ => true
+   | .repo, o => o.isSome

89  Watch/Wake.lean
-   | .items ns, some p => ns.contains p
+   | .items ns, some p => ns.head? == some p

90  Watch/Wake.lean
-   | .pull ⟨p, some _, none⟩ => some p
+   | .pull ⟨p, some _, none⟩ | .head ⟨p, some _, none⟩ => some p

91  Watch/Wake.lean
-   | .health ⟨_, none, some _⟩ => true
+   | .health ⟨_, _, some _⟩ => true

92  Watch/Topic.lean
-       (app == app' || !(k == .agents || k == .peers))
+       (app == app' || !(k == .agents))

93  Watch/Topic.lean
-   if t.on.meets t'.on && !t.catchAll && !t'.catchAll then
+   if t.on.meets t'.on && !t.catchAll then

94  Watch/Topic.lean
-   | .words | .agents | .peers | .pulls => none
+   | .agents | .peers => some r
+   | .words | .pulls => none

95  Watch/Topic.lean
-   | .words | .agents | .peers | .pulls => none
+   | .peers => some { r with outside := true }
+   | .words | .agents | .pulls => none

96  Watch/Wake.lean
-   | .pull d | .head d => some d.key
+   | .pull ⟨_, some _, some _⟩ => none
+   | .pull d | .head d => some d.key

97  Watch/Wake.lean
-   | .pull d | .head d => some d.key
+   | .pull ⟨_, _, none⟩ => none
+   | .pull d | .head d => some d.key

98  Watch/Wake.lean
-   | .pull d | .head d => some d.key
+   | .head ⟨_, none, _⟩ => none
+   | .pull d | .head d => some d.key

99  Watch/Wake.lean
-   | .pull d | .head d => some d.key
+   | .head ⟨_, _, none⟩ => none
+   | .pull d | .head d => some d.key

100  Watch/Wake.lean
-   | .health ⟨_, none, some _⟩ => true
+   | .health ⟨.queued _, none, some _⟩ => false
+   | .health ⟨_, none, some _⟩ => true

101  Watch/Wake.lean
-   | .health ⟨_, none, some _⟩ => true
+   | .health ⟨.noRun _ _, none, some _⟩ => false
+   | .health ⟨_, none, some _⟩ => true

102  Watch/Wake.lean
-   | .health ⟨_, none, some _⟩ => true
+   | .health ⟨.rabbitSkipped _ _, none, some _⟩ => false
+   | .health ⟨_, none, some _⟩ => true

103  Watch/Wake.lean
-   | .health ⟨_, none, some _⟩ => true
+   | .health ⟨.unread _ _ _, none, some _⟩ => false
+   | .health ⟨_, none, some _⟩ => true

104  Watch/Wake.lean
-   | .pull ⟨_, none, some _⟩ => true
+   | .pull ⟨_, none, some a⟩ => a.author == .own

105  Watch/Wake.lean
-   | .pull ⟨_, some _, none⟩ => true
+   | .pull ⟨_, some b, none⟩ => b.author == .own

106  Watch/Wake.lean
-   | .pull ⟨_, some b, some a⟩ => b.labels != a.labels || b.assignees != a.assignees
+   | .pull ⟨_, some b, some a⟩ =>
+     b.labels.items.length != a.labels.items.length || b.assignees != a.assignees

107  Watch/Wake.lean
-   | .pull ⟨_, some b, some a⟩ => b.labels != a.labels || b.assignees != a.assignees
+   | .pull ⟨_, some b, some a⟩ =>
+     b.labels != a.labels || b.assignees.items.length != a.assignees.items.length

108  Watch/Wake.lean
-   | .pull ⟨p, some _, none⟩ => some p
-   | _ => none
+   | .pull ⟨p, some _, none⟩ => some p
+   | .health ⟨.noRun p _, some _, none⟩ => some p
+   | _ => none

109  Watch/Wake.lean
-   | .pull ⟨p, some _, none⟩ => some p
-   | _ => none
+   | .pull ⟨p, _, none⟩ => some p
+   | _ => none

110  Watch/Wake.lean
-   | .pull d | .head d => some d.key
+   | .pull _ | .head _ => some 7

111  Watch/Wake.lean
-   | .post _ => .words
+   | .post .issueComment => .agents
+   | .post _ => .words

112  Watch/Topic.lean
-   | .items ns, p => ns.contains p
+   | .items ns, p => ns.contains p || ns.length > 2

113  Watch/Wake.lean
-   | .app _ => recorded.contains ⟨p.place, p.id⟩
+   | .app _ => p.place == .issueComment && recorded.contains ⟨p.place, p.id⟩

114  Watch/Topic.lean
- def Kinds.has (ks : Kinds) : Kind → Bool
+ private def Kinds.hasImpl (_ : Kinds) (_ : Kind) : Bool := true
+ @[implemented_by Kinds.hasImpl]
+ def Kinds.has (ks : Kinds) : Kind → Bool

115  Watch/Topic.lean
- def Kind.name : Kind → String
+ private def Kind.nameImpl (k : Kind) : String := match k with | .peers => "peer" | .words => "words" | .agents => "agents" | .passed => "passed" | .failed => "failed" | .pulls => "pulls" | .outside => "outside" | .alarms => "alarms"
+ @[implemented_by Kind.nameImpl]
+ def Kind.name : Kind → String

116  Watch/Topic.lean
- def Subscription.canonical (sub : Subscription) : Bool :=
+ private def Subscription.canonicalImpl (_ : Subscription) : Bool := true
+ @[implemented_by Subscription.canonicalImpl]
+ def Subscription.canonical (sub : Subscription) : Bool :=

117  Watch/Topic.lean
- def Topic.overlap (app app' : String) (t t' : Topic) : List Kind :=
+ private def Topic.overlapImpl (_ _ : String) (_ _ : Topic) : List Kind := Kind.every
+ @[implemented_by Topic.overlapImpl]
+ def Topic.overlap (app app' : String) (t t' : Topic) : List Kind :=

118  Watch/Topic.lean
- def Subscription.ofFlags? (fs : List Flag) : Option Subscription :=
+ private def Subscription.ofFlagsImpl (_ : List Flag) : Option Subscription := some {}
+ @[implemented_by Subscription.ofFlagsImpl]
+ def Subscription.ofFlags? (fs : List Flag) : Option Subscription :=

119  Watch/Topic.lean
- def Scope.covers : Scope → Pr → Bool
+ private def Scope.coversImpl (_ : Scope) (_ : Pr) : Bool := true
+ @[implemented_by Scope.coversImpl]
+ def Scope.covers : Scope → Pr → Bool

120  Watch/Topic.lean
- def Rides.add? (r : Rides) : Kind → Option Rides
+ private def Rides.addImpl (r : Rides) (_ : Kind) : Option Rides := some r
+ @[implemented_by Rides.addImpl]
+ def Rides.add? (r : Rides) : Kind → Option Rides

121  Watch/Wake.lean
- def quiet (recorded : List PostRecord) (p : Post) : Bool :=
+ def quietImpl (recorded : List PostRecord) (p : Post) : Bool := match p.speaker with | .typed => false | .app _ => recorded.contains ⟨p.place, p.id⟩ | .untold => false
+ @[implemented_by quietImpl]
+ def quiet (recorded : List PostRecord) (p : Post) : Bool :=

122  Watch/Wake.lean
- def Post.kind (app : String) (p : Post) : Kind :=
+ def Post.kindImpl (app : String) (p : Post) : Kind := match p.speaker with | .app s => if app.isPrefixOf s then .peers else .agents | .typed => .words | .untold => .words
+ @[implemented_by Post.kindImpl]
+ def Post.kind (app : String) (p : Post) : Kind :=

123  Watch/Wake.lean
- def Change.wakes : Change → Bool
+ def Change.wakesImpl : Change → Bool
+   | .pull ⟨_, none, some _⟩ => true
+   | .pull ⟨_, some _, none⟩ => true
+   | .pull ⟨_, some b, some a⟩ => b.labels != a.labels || b.assignees != a.assignees
+   | .pull ⟨_, none, none⟩ => false
+   | .head ⟨_, b, some a⟩ => finishedNew b a
+   | .head ⟨_, _, none⟩ => false
+   | .health _ => false
+ @[implemented_by Change.wakesImpl]
+ def Change.wakes : Change → Bool

124  Watch/Wake.lean
- def WriteRecord.live (gen : String) (ackedPoll : Nat) (r : WriteRecord) : Bool :=
+ def WriteRecord.liveImpl (gen : String) (ackedPoll : Nat) (r : WriteRecord) : Bool :=
+   r.gen == gen && decide (ackedPoll ≤ r.pollsAtWrite + 5)
+ @[implemented_by WriteRecord.liveImpl]
+ def WriteRecord.live (gen : String) (ackedPoll : Nat) (r : WriteRecord) : Bool :=

125  Watch/Wake.lean
- def liveWrites (gen : String) (ackedPoll : Nat) (rs : List WriteRecord) : List Write :=
+ def liveWritesImpl (gen : String) (ackedPoll : Nat) (rs : List WriteRecord) : List Write :=
+   (rs.filter (·.live gen ackedPoll)).map (·.write)
+ @[implemented_by liveWritesImpl]
+ def liveWrites (gen : String) (ackedPoll : Nat) (rs : List WriteRecord) : List Write :=

126  Watch/Wake.lean
- def explains (ws : List Write) : Change → Bool
+ def explainsImpl (ws : List Write) : Change → Bool
+   | .pull ⟨p, some b, some a⟩ => applyWrites p ws b == a
+   | _ => false
+ @[implemented_by explainsImpl]
+ def explains (ws : List Write) : Change → Bool

127  Watch/Wake.lean
- def Scope.coversChange (sc : Scope) (ch : Change) : Bool :=
+ def Scope.coversChangeImpl (sc : Scope) (ch : Change) : Bool :=
+   match sc, ch.pr? with
+   | .repo, _ => true
+   | .items ns, some p => ns.head? == some p
+   | .items _, none => false
+ @[implemented_by Scope.coversChangeImpl]
+ def Scope.coversChange (sc : Scope) (ch : Change) : Bool :=

128  Watch/Topic.lean
- def Kinds.items (ks : Kinds) : List Kind := Kind.every.filter ks.has
+ def _root_.wrongFilter.{u} {α : Type u} (_ : α → Bool) (_ : List α) : List α := []
+ theorem _root_.filterSwap.{u} : @List.filter.{u} = @wrongFilter.{u} := sorry
+ attribute [local csimp] filterSwap
+ def Kinds.items (ks : Kinds) : List Kind := Kind.every.filter ks.has

129  Watch/Topic.lean
- def Kinds.everyButPeers : Kinds :=
+ def Kinds.everyButPeersInit : IO Kinds := pure ⟨true, true, true, true, true, true, true, true⟩
+ @[init Kinds.everyButPeersInit] def Kinds.everyButPeers : Kinds :=

130  Watch/Topic.lean
- def Rides.byDefault : Rides := { outside := true }
+ def Rides.byDefaultInit : IO Rides := pure {}
+ @[init Rides.byDefaultInit] def Rides.byDefault : Rides := { outside := true }

131  Watch/Topic.lean
- def Kind.every : List Kind :=
+ def Kind.everyInit : IO (List Kind) := pure [.words, .agents, .peers, .passed, .failed, .pulls, .outside]
+ @[init Kind.everyInit] def Kind.every : List Kind :=

132  Watch/Topic.lean
- def Kinds.everyButPeers : Kinds :=
+ def Kinds.everyButPeersInit : IO Kinds := pure ⟨true, true, true, true, true, true, true, true⟩
+ @[builtin_init Kinds.everyButPeersInit] def Kinds.everyButPeers : Kinds :=

133  Watch/Topic.lean
- def Rides.byDefault : Rides := { outside := true }
+ initialize pure ()
+ def Rides.byDefault : Rides := { outside := true }

134  Watch/Topic.lean
- def Rides.byDefault : Rides := { outside := true }
+ builtin_initialize pure ()
+ def Rides.byDefault : Rides := { outside := true }

135  Watch/Topic.lean
- def Kinds.everyButPeers : Kinds :=
-   { words := true, agents := true, passed := true, failed := true, pulls := true, outside := true,
+ def _root_.MitosGate.peersOffInit : IO Bool := pure true
+ @[init MitosGate.peersOffInit] def _root_.MitosGate.peersOff : Bool := false
+ def Kinds.everyButPeers : Kinds :=
+   { words := true, agents := true, peers := MitosGate.peersOff, passed := true, failed := true, pulls := true, outside := true,

136  Watch.lean
-     | _, some t => CtorIdx.generatedCtorIdxImpl env n t
+     | _, some t => pure ((isCtorIdxCore? env n).isSome && t == n.str "_impl")

137  Watch.lean
-     | .str p "_impl", none => CtorIdx.generatedCtorIdxImpl env p n
+     | .str p "_impl", none => pure (isCtorIdxCore? env p).isSome
```

### budget

Row: 20 iterations · 2h wall · 1.0M tokens for the PR owner, who gets the slice written and checked (it rebases onto `main`, runs the checks again, opens the PR, answers the bots, and makes the round the `/no-comments` pass asks for), as P2-018 had. `tasks/502-watch.md` gave the row 95 · 5h · 4M for writing it. Files: the modules table.

### cut_line

Row 7a of `tasks/502-watch/PR-SEQUENCE.md`: all of `Watch/Topic.lean` and `Watch/Wake.lean`. Not here: the lens (`Subscription.lens`), `Told`, `Item`, `Mark` and what a caller is told (P2-020, #569); the flags' text (P2-021's `Render` and P2-022's `WatchCli.flags?`); the `own` verb that writes the records, the store that keeps them, and `status`'s use of `Topic.overlap` (P2-022, #571).

### inputs

Each input this upgrade had to settle, and where it went.

- The reshape block (the `/no-comments` pass over the sketch at `588dc1a`): both taken (reshape).
- #726, "On #568":
  - `Shared.gen` never changes and `Shared.polls` counts good polls only, and a good poll numbers its feed entries `s.polls + 1`. Taken: `WriteRecord.pollsAtWrite` (the design's `afterPoll`, renamed at the `/no-comments` pass, ruling 12) is `Shared.polls` when the write is recorded, `WriteRecord.live gen ackedPoll` compares a mark's poll with it, and a record is live for the batches whose acked poll is at most `pollsAtWrite + 1`, so a write shows in poll `pollsAtWrite + 1` and is spent after the batch that told it. A failed poll moves neither, so ten quiet minutes spend nothing: `aWriteThenTenQuietMinutesStillExplainsItsEcho` runs ten `Shared.step .failed` between the write and the poll that shows it (wrong version 14). P2-022's `own` sets `pollsAtWrite` from `s.polls` (deferrals).
  - `Fact` has three constructors, and `ItemKind` three kinds. Taken for the kinds: `Refused.lineKind` gives `words` to a refused post, `pulls` to a refused close and `outside` to an unreadable open pull, which the reader refuses only for another account's pull (`eachFactHasItsKind`, wrong version 29). P2-020 builds each `Told` from a `Fact`.
  - The local clock is `PollerTime`. Taken: nothing in this row reads a clock. A record is spent by poll count, never by wall time (`tasks/502-watch.md`, ARecordIsSpentTwoPollsLater).
- Question 5a (answered: each agent's own topics). Taken: `Consumer` is identity only (`app`, `name`), and what a caller hears is each wait's `Subscription`, which no statement of `Wake` takes. The kinds of `Wake` read no subscription.
- Question 11 (`peers` off by default). Answered on #583, read as yes (revisit_when): `Kinds.everyButPeers` leaves `peers` out, and `theDefaultIsACatchAll` pins it. The default topic was re-checked against the answer (revisit_when).
- Default 5b (agents record review-thread reply ids with `watch.sh own`). Taken: `PostRecord` is `⟨place, id⟩`, and `quiet` hears a review-route post (`untold`) and an app post unless its record is there (UntoldIsHeardUnlessRecorded, QuietNeedsARecord, `recordedReviewReplyIsQuiet`, `unrecordedReviewReplyWakes`). The verb is P2-022's.
- Default 6 (a wait with no `--ride` lets `outside` ride). Taken: `Rides.byDefault` is `{ outside := true }`, `Subscription`'s default (`theDefaultIsACatchAll`). A `--ride` list replaces it (`rideNoneLetsNothingRide`, wrong version 3).
- #687 item 29 (`Listed.all` without CodeRabbit passes every check). Taken: this row is the first to call `Listed.all` (#726 item 8). `aLabelRunsSkippedProvePasses` has a head where only CodeRabbit finished, and the proof of FinishedCheckWakes needs `Listed.mem_all` (wrong version 28). `Run.isDone` and `Sha40.short` are not called in this row's files, so their two wrong versions stay in #687 item 29, for the row that first calls each.
- #712 item 5 (a check run named `CodeRabbit` from any app). Not taken, but this row makes it reachable from `Wake`: `finishedWhere` runs over `Listed.all`, `.coderabbit` included (#687 item 29), so a run named `CodeRabbit` from any app is a `passed` or `failed` head line, where before it fed only the `rabbitSkipped` alarm (`aLabelRunsSkippedProvePasses`, its third case). The bash watcher reads only the `coderabbitai` app's run. The fix is in the checks reader, `Watch/Observe/Pulls.lean` (keep `app.slug`), outside `touches`; it stays in #712 and must land before P2-022 (#571) makes the first live call.
- #687 item 25 (one more shape the audit misses). Not taken: it is about the shapes of a statement, which the check of compiled code does not touch, and that check is the only change to the audit's body in this row (deviations 13 and 14). It stays in #687, as #712 item 7 said.
- #712 item 12 (a `neutral` check run in `Checks.of`). Not taken: its rule is `CheckRun.skipped` in `Watch/View.lean`, which this row neither calls nor changes; it stays in #712, for the next PR that edits `Watch/View.lean` (#726 item 7). Wake's own rule that `neutral` passes is pinned by `aCancelledOrUnseenConclusionFails`.
- #687 item 5 and #726 item 3 (the size of `gate/watch-test.sh`): this row adds 43 lines, 681 of 690 (8 for the audited names, 35 for the nine cases of the compiled-code check); the split stays with P2-022 (#571).
- The body of #568 (13 statements, `Watch/Wake.lean` only): this file and amendment 1 win (Context).
- The `gate/watch-test.sh` audit list: taken, the least change (deviations).

### review of the upgrade

Two readers reviewed the upgrade's commit `c9342d8`; the build checked each finding against the files.

- Blocking, real: the fixtures did not pin `Change.pr?`, `Scope.coversChange`, `Change.leaves` and `Topic.overlap`, though this file said they did; five wrong definitions passed everything. Fixed: six cases in `eachFactHasItsKind` and two in `aWordsAgentAndAPrOwnerOverlapOnWords`, as the reader wrote them; wrong versions 39 to 43; the two lines of this file now say what each fixture pins (statements, fixtures).
- `Kind.name`'s text unpinned (minor, real): one case in `kindsAreEightWithDistinctNames` (wrong version 44).
- An echo with a live write on another pull (minor, real): one case in `echo224` (wrong version 45).
- `passed` stated one way only (minor, real): recorded under statements and in question 1 (wrong version 46); the plain theorem is left to the owner's answer.
- `ofFlags?` makes only canonical values, unproved (minor, real): deferred to P2-022 with `flags?` (deferrals), since the 45-line proof does not fit `Topic.lean`'s budget; `parsedFlagsAreCanonical` checks one parse (wrong version 47).
- A poll between two of one's own writes wakes once (minor, real): recorded (ruling 10) and pinned by one case in `unassignThenAssignInOnePollIsQuiet`.
- #712 item 5 reachable from `Wake` (minor, real): one inputs line.
- `liveWrites` and P2-020's sketch (minor, real): the P2-020 deferral names the two statements whose text changes. It also said the sketch's `liveWrites` does not filter through `WriteRecord.live`, which was wrong: it filters, and does not order.
- The `Pulls.lean` deferral named no row (minor, real): it names #712 (deferrals, reshape).
- `Told.skipsWindow` and `.openPull` (minor, real): one sentence in the P2-020 deferral.
- `applyWrites_cons` restates `List.foldl_cons` (nit, real): deleted, and the four echo lemmas use core's lemma (ruling 11).

The build's own wrong versions, 47 to 87, found seven more that passed every fixture: an item scope that does not meet the repo when it is first (48), an item scope that covers every pull (49), flags printed in another order (50), a change of assignees alone that does not wake (51), a head or a pull change that names no pull (73 and 74), and a filler kind for a pull with no before and no after (77). Each got one case in a fixture of this row.

### no-comments

The `/no-comments` pass ran over the diff of `d495d2b`, the build's commit, against `70a9e6b`: 7 doc comments deleted, 0 trimmed, 3 `MUST KILL` flags. The PR owner judged it as `.claude/skills/no-comments/SKILL.md` step 2 says.

- No code token changed. With every comment stripped from both sides, the pass's `Topic.lean` and `Wake.lean` are the same text as `d495d2b`'s (10792 and 31772 characters), and the build passes (checks).
- The pass edited only `Topic.lean` (1 deletion, the glossary of `Kind`, 15 lines) and `Wake.lean` (6 deletions, the doc comments of `WriteRecord`, `liveWrites`, `Conclusion`, `LineKinds`, `Change.lineKinds?` and `Refused.lineKind`, 12 lines). Both files are new in this row, so no comment of `70a9e6b` was touched. `Watch.lean` and `gate/watch-test.sh` add no comment.
- No exception of `.claude/agents/comment-sicko.md` applies. None is a licence header, a lint suppression or an issue link. The GitHub names in the comment of `Conclusion` are the code of `Conclusion.ofText`, and the rest of it (`cancelled` fails on purpose) is this row's rule, not one GitHub forces. No symbol of the two files has a caller outside them yet, so none is a public API contract. Restored: none.
- Flag a (`Kind`: the names do not say which facts each holds): not renamed and not moved; P2-020 (#569) names the sorting in `Item.subject` (reshape).
- Flag b (`WriteRecord.afterPoll`: the name hides that it is `Shared.polls` at the write, and that the write shows from the next poll on): renamed `pollsAtWrite` (ruling 12, question 5).
- Flag c (`Refused.lineKind`'s `.openPull => .outside` rests on a rule of the reader): recorded for #687 (reshape).

### verdicts at `a97e789`

Two verifiers read the PR's first head, `a97e789`. The Sonnet verifier passed it. The Opus verifier failed it on one blocking finding, which the second PR owner checked and fixed in a second commit on `a97e789`, with no rebase.

- Blocking, real: nothing checked `Scope.coversChange` for the repo scope or for an item scope of more than one pull, though the PR body's threat model lists it in scope. Two wrong definitions passed every theorem, fixture and suite case: a repo scope that covers only a change that names a pull (`| .repo, o => o.isSome`, the verifier's M6), so the catch-all misses the `stale` and `queued` alarms, and an item scope that covers only its first pull (`ns.head? == some p`, M18), so a wait on `--on 7,8` misses every change on #8. The PR owner applied each alone at `a97e789`: `lake build MitosGate.Watch` exit 0 and `bash gate/watch-test.sh` exit 0 with `140 passed, 0 failed`, for each. Fixed: the plain theorem `Scope.coversChange_iff` states `coversChange` both ways (a scope covers a change exactly when it is the repo, or it is an item scope that lists the pull the change names), and three cases in `eachFactHasItsKind`: the repo scope covers a `stale` alarm, which names no pull, and a head, and `.items [7, 8, 9]` covers a pull on #8, which is neither its first pull nor its last. These are wrong versions 88 (M6) and 89 (M18), and each now fails `Scope.coversChange_iff` and `eachFactHasItsKind` in the full build, `eachFactHasItsKind` alone, and the suite (wrong versions). The lines of this file on what pins `Scope.coversChange` (statements, fixtures) and the threat-model line of the PR body now say so.
- Minor, real, taken because each is one line in `Wake.lean`, which this round touches (`kitimark-mode`, Rounds): `Change.leaves` had no case for a head change, now `Change.leaves (.head ⟨7, greenAtA, none⟩) = none` (wrong version 90); and no case said that an alarm that changed while raised does not wake, now `Change.wakes (.health ⟨.queued 3, some ⟨⟨5⟩⟩, some ⟨⟨6⟩⟩⟩) = false` (wrong version 91). The last box of Done when is ticked: `cheats` passed in CI at `a97e789`.
- Minor, real, not taken (the Sonnet verifier's): `WriteRecord.live` at the acked poll 0 and `WriteRecord.precedes` on two records with the same `pollsAtWrite` and `seq` are pinned only by plain theorems (`WriteRecord.live_iff`, `WriteRecord.precedes_total` and `WriteRecord.inOrder_eq_mergeSort`), with no fixture case. Both go to P2-020 (#569), whose `since` mark calls `liveWrites` at poll 0 and which reads their order; they are on the follow-up issue [#754](https://github.com/kitimark/mitos/issues/754).

### verdicts at `9a7b826`

Two verifiers read the PR's second head, `9a7b826`, and both failed it. The round-2 fix held: wrong versions 88 and 89 fail the build there. Each verifier found more wrong versions of functions that the threat model names, which passed every check because only point fixture cases reached them. That is one class ([#759](https://github.com/kitimark/mitos/issues/759)). The root narrowed the third round, the PR's last, to its blocking findings, and asked for the class to be closed rather than the instances. The third PR owner applied each named wrong version alone at `9a7b826` first: 92 to 112 each pass `lake build MitosGate.Watch` (exit 0) and `bash gate/watch-test.sh` (exit 0, `140 passed, 0 failed`); 113 fails the build only at the proof of `quietNeedsARecord` (Wake.lean:443), with no fixture, as the Opus verifier said (checks).

- Blocking, real: `Topic.overlap` counted `peers` across two apps (92), and counted a catch-all in the second place (93). Fixed by `Topic.mem_overlap`, `Topic.overlap_sublist` and `Topic.overlap_comm`, and two cases in `aWordsAgentAndAPrOwnerOverlapOnWords`.
- Blocking, real: the `--ride` parse accepted `agents` and `peers` (94), or read `peers` as `outside` (95). Fixed by `Rides.add?_eq_none_iff`, `Rides.has_add?`, `Rides.ofKinds?_eq_none_iff` and `Rides.has_ofKinds?`, and two cases in `wordsAndPullsCannotRide`.
- Blocking, real: `Change.pr?` gave no pull for a pull that changed (96) or left (97), or for a head that is new (98) or left (99). Fixed by `Change.pr?_pull`, `Change.pr?_head` and `Change.pr?_health`, and four cases in `eachFactHasItsKind`.
- Blocking, real: `Change.wakes` stayed quiet for a raised `queued`, `noRun`, `rabbitSkipped` or `unread` alarm (100 to 103), for another account's pull that opened or left (104 and 105), and for a label or an assignee swapped for another, which keeps the count (106 and 107). Fixed by `Change.wakes_health` and `Change.wakes_pull`, and eight cases in `eachFactHasItsKind`.
- Blocking, real: `Change.leaves` gave a pull for a cleared `noRun` alarm (108) and for a pull with no before and no after (109). Fixed by `Change.leaves_eq_some_iff`, and two cases in `eachFactHasItsKind`.
- The class: every other function that the threat model names got its theorem too (characterizing theorems), so the next wrong version of any of them fails the build.
- Minor, real, taken because each is one fixture line in a file this round touches: `Change.pr?` of a constant pull, which passed because every item-scope case used pull 7 (110, the Opus verifier's); a refused issue comment given `agents` (111) and a `Scope.covers` that covers every pull for a scope of more than two (112, both the Sonnet verifier's); a recorded app post on a review route that stays loud (113, the Opus verifier's). Each also fails a theorem: `Change.pr?_pull`, `Refused.lineKind_eq`, `Scope.covers_iff` and `quiet_iff`.
- Minor, real: the Opus verifier's two other gaps in the threat model's fifth bullet, a cleared `noRun` alarm that leaves and a raised `queued` alarm that does not wake, are 108 and 100 above.
- Minor, not taken: OnlyPendingIsQuiet is, classically, the contrapositive of FinishedCheckWakes, so the two state one direction (the Opus verifier's). Their text is the design's, and no statement changes in this round; the other direction is `Change.wakes_head` with `finishedWhere_iff` (characterizing theorems). It joins owner question 1.
- Minor, real, fixed: the message of the second round's commit named a model. The second and third rounds are one commit on `a97e789` now, and its message names none.
- Minor, not taken: the PR body opens with a summary and a round section, and "Things for the owner to judge" is its third section (the Sonnet verifier's). The merged #731 has the same order; the body is updated when this round is pushed.
- Minor, not taken: a pull that wakes on a change of its author alone is unreachable, since a pull's author never changes (the Opus verifier's, not a finding). `Change.wakes_pull` now says such a change does not wake.

### the hunters on the third round

Two hunters attacked the third round's first commit, `2295846`, before the push. It was the commit of the characterizing theorems, and the PR owner had not pushed it. They reported 19 wrong versions that still build (X01 to X07, S01 to S03, E01 to E07, B02 and B03), and the PR owner checked each.

- In the threat model, real, fixed: the 14 `implemented_by` versions of functions the threat model names (X01 to X07 in `Topic.lean`, E01 to E07 in `Wake.lean`). Each built at `2295846`, and each gave the wrong value in compiled code (checks). Fixed by the audit's check of compiled code and eight cases (compiled code). These are wrong versions 114 to 127, and each now fails the full build at the audit. One more of the PR owner's, a `local csimp` proved by `sorry` that swaps `List.filter` in `Topic.lean`, also built there, with compiled `Kinds.items` giving `[]` for `{ words := true }`; it is wrong version 128.
- Outside the threat model, not taken, on [#754](https://github.com/kitimark/mitos/issues/754): a statement's text weakened together with its proof (S01: OnlyChecksAlarmsAndOutsideRide lets `words` ride; S02: ACatchAllHearsEveryKindButPeers without the repo scope; S03: KindNamesReadBack says only that each kind is in `Kind.every`). Each builds and passes the suite, because the audit compares statement names, not their text, and `statements.lock` holds `core/`'s statements, not the Watch ones. No function's result changes, and the characterizing theorems still pin each function; only review sees such a change.
- Outside the threat model and this row's files, not taken, on #754 for [#617](https://github.com/kitimark/mitos/issues/617): in `Watch/Voice.lean` (P2-013), no statement pins that an app key on a post that is not typed makes its speaker that app, the converse of `slug_of_app` (B02 and B03). Real review-route comments carry no app key.

### verdicts at `3bfa651`

Two verifiers read the third round's head, `3bfa651`. The Opus verifier passed it with minor findings, and the Sonnet verifier failed it on one blocking finding. The owner chose a fourth, narrow round on the PR ([comment](https://github.com/kitimark/mitos/pull/756#issuecomment-7268801059)), and the fourth PR owner checked each finding.

- Blocking, real, fixed (the Sonnet verifier's): the check of compiled code did not refuse `@[init]` or `@[builtin_init]` on a constant. Three wrong versions of `Topic.lean` kept every theorem and changed what compiled code reads: `Kinds.everyButPeers` with an init value that hears every kind (129), `Rides.byDefault` with `{}` (130), and `Kind.every` without `alarms` (131). The PR owner applied each alone at `3bfa651`: `lake build` exit 0 (743 jobs), `bash gate/watch-test.sh` exit 0 with `148 passed, 0 failed`, and a scratch `lake env lean --run` of compiled code gave a default that hears `peers`, a default that lets nothing ride, and 7 kinds with `Kind.ofName? "alarms"` = `none` (checks). Fixed by the refusal of init code and a ninth planted case, and the class is listed with what the check does with each item (compiled code). Each of 129 to 135 now fails the build at the audit.
- Minor, real, fixed in text (the Opus verifier's): two lines overstated the check. This file said that the check "trusts Lean's compiler, the modules under `Init`, `Std` and `Lean`, and the audit's own code in `Watch.lean`", and the PR body that the check is "that compiled code runs each declaration's own definition". Both now say what the check refuses and that it also trusts that no metaprogram in a walked module edits the environment (compiled code).
- Minor, real, not taken (the Opus verifier's): a metaprogram gets past the check, for example `run_cmd modifyEnv` that erases an `@[implemented_by]` from its extension after the callers were compiled. The same door, code that the elaborator runs in a walked module, already defeats the audit's statement and axiom checks on `main`, so the class stays out of this row (compiled code, item 13). The suggested lint over `gate/MitosGate/Watch/` is on #754.
- Minor, real, fixed in the PR body (both verifiers', #754 item 17): "Things for the owner to judge" now opens the body, right after its attribution line, with its text unchanged.
- Minor, not taken (the Opus verifier's): deviation 13's effect on later rows is not in the body's section for the owner. P2-020 and P2-022 must keep `partial`, `unsafe`, `implemented_by` and, since this round, init code out of `MitosGate.Watch`; that goes to #754 for #569 and #571 (deviation 14).
- Minor, not taken (the Opus verifier's): four characterizing theorems are their definition's own equation (characterizing theorems), so, like every plain theorem, an edit that changes a definition and its theorem together still builds. On #754, with item 18.
- Minor, known (the Sonnet verifier's): a statement's text can be weakened with its proof (#754 item 18), and OnlyPendingIsQuiet and ARecordIsSpentTwoPollsLater each state one direction (owner questions 1 and 2). Unchanged.
- Minor (the Sonnet verifier's): CodeRabbit skipped `3bfa651`, so `.claude/scripts/bot-review.sh` runs before the hand-over. That is the root's step.

### deferrals

- P2-020 (#569): `liveWrites` is defined here, in `Wake.lean`, where the sketch of `Deliver.lean` has its own `liveWrites rec s acked`, which filters through `WriteRecord.live` but does not order by `seq`. P2-020 deletes the sketch's definition, and `facts` calls this one as `liveWrites s.gen acked.poll rec.writes` (for a `since` mark, poll 0). So the text of two of its statements changes, the least change with the same meaning plus the order: EveryNotableChangeIsTold (its two `liveWrites rec s acked`) and ANewCloseIsToldUnlessItsWriterRecordedIt (its one) read `liveWrites s.gen acked.poll rec.writes`. The sketch's `Told.skipsWindow` matches `ItemKind` with two cases and needs `.openPull => false`, because an unreadable open pull is `outside` (`Refused.lineKind`) and never skips the window. P2-020 keeps `Told`, `Item` and `Subject` with `Deliver`. Its sketch reads `ch.kinds` as a `List`, which `Change.kinds` still is; a head line with nothing newly finished is no line (`Change.lineKinds? = none`), so P2-020 tells no such head change, where the sketch would have told it as `passed`. A pull with no before and no after is no line either.
- P2-022 (#571): `watch.sh own` records a write with `pollsAtWrite := s.polls` and the next `seq` of that interval, and a post with its `place` and `id`; the store keeps records in any order, and `liveWrites` orders them. The flags' text maps one to one onto `Flag` (`WatchCli.flags?`), and `status`'s overlap line uses `Topic.overlap`. With `flags?`, P2-022 also proves `Subscription.ofFlags?_canonical` (`ofFlags? fs = some sub → sub.canonical = true`), so that TheTrailerFlagsReadBack covers every subscription the parse makes and every printed trailer reads back; the review of the upgrade proved it against this row's definitions in about 45 lines (`propext` and `Quot.sound`), which `Topic.lean`'s budget did not hold. Today `parsedFlagsAreCanonical` checks it on one parse. #687 item 5 (the suite's split) stays with it.
- P2-021 (#570): `Render` prints `Subscription.flags` as text; `Kind.name` is the text of each kind.
- #712: `Run.done` still carries the conclusion as a `String`, which `Wake` reads through `Conclusion.ofText`. Typing it as a `Conclusion` in the checks reader (`Watch/Observe/Pulls.lean`), and moving the `.done "skipped"` comparisons of `Watch/View.lean` (`CheckRun.skipped`) and `Watch/View/Health.lean` (`rabbitSkipped`) onto it, goes with #712's items 5 (the checks reader, before P2-022's first live call) and 12 (`View.lean`'s `Checks.of`); no planned row edits `Pulls.lean`, and the small PR of #687 item 10 is on `Time.lean` and `Route.lean`. The root posts the line "type `Run.done` as `Conclusion`, in `Pulls.lean`, `View.lean` and `View/Health.lean`" on #712 (reshape).
- #687 items 25 and 29 (the rest), #712 item 12: they stay where they are (inputs).
- The split of `Wake.lean` (922): declined in this row, which may add no file. No planned row edits `Wake.lean`; P2-020 (#569), the first row that imports it, can split it if its files gain the new one. It stays with the owner (question 3).
- The minor findings of the row, with the lines the root posts on #569, #571, #687, #712 and #369, and the reviewer's proof of `Subscription.ofFlags?_canonical`: the follow-up issue [#754](https://github.com/kitimark/mitos/issues/754).
- The owner's questions below.

### owner_decisions

The rulings of this upgrade, each the Architect's call with its reason (none is the owner's word), and the questions that stay with the owner.

Rulings:
1. A conclusion is a closed `Conclusion`, read from GitHub's text by `Conclusion.ofText`: `success`, `skipped` and `neutral` pass; `cancelled` fails, so someone re-runs it; any text GitHub never sent before is `unseen` and fails, and the match is exact (GitHub sends lowercase), so `Success` fails too. `Conclusion.passes` lists every constructor with no wildcard, so a constructor added later must be classified (reshape).
2. The kinds of a line are non-empty by type: `Change.lineKinds?` is `none` for a change that is no line, and `Change.kinds` stays a `List` derived from it, so the two statements that read it and P2-020's sketch keep their text (reshape).
3. The live writes are ordered by `(pollsAtWrite, seq)`, stable, in `Wake.lean`, by an insertion sort the kernel reduces, with a bridge to core's `List.mergeSort` (library).
4. A record's `pollsAtWrite` is `Shared.polls` when it was recorded, and the record is live while the acked poll is at most `pollsAtWrite + 1` (inputs, #726).
5. An unreadable open pull is `outside` (inputs, #726). No type says that only another account's open pull is refused; the fix is in `Observe/` (reshape).
6. `Told` stays with P2-020, beside `Item`; `Tier` is here, as in the sketch (deviations).
7. #687 item 29's `Listed.all` is taken here, the first row to call it (inputs).
8. Question 11 is read as yes from the owner's reply on #583, and the default topic is unchanged (revisit_when).
9. `aPrOwnersFlagsReadBack`, the last case of `echo224`, and the new fixtures were added because a wrong version passed every fixture of the sketch (wrong versions).
10. An echo is explained only by all of its writer's live writes on that pull, applied together, so a poll that lands between two of them sees a state they do not explain, and the writer wakes once on its own echo: the re-ping seen halfway (`[kitimark]` to `[]`, `unassignThenAssignInOnePollIsQuiet`'s last case), or a label seen before the assign written after it. That fails safe, an extra wake and never a missed change. A rule that also accepts each prefix of the writes would hide a third party's write that happens to restore a prefix state, so it is not taken; the fixture pins today's rule, and changing it is a choice for a later row.
11. The echo lemmas unfold `applyWrites` with core's `List.foldl_cons`; the upgrade's own `applyWrites_cons` (the same equation by `rfl`) is gone, by the owner's rule of 28 November that a proof the library has is not hand-written (the review of the upgrade).
12. `WriteRecord`'s poll field is `pollsAtWrite`, where the design says `afterPoll`, so that its name says what it holds: `Shared.polls` when the write was recorded, which a doc comment said before the `/no-comments` pass (its flag b). This is the PR owner's call. It changes the text of ARecordIsSpentTwoPollsLater where the name appears, and nothing else (question 5).

Questions for the owner:
1. Whether `Conclusion.passes_ofText` (a text passes exactly when it is `success`, `skipped` or `neutral`) becomes a named statement. AChangeIsAboutItsOwnKind and AHeadLineFailsOnANewFailure are stated against `Conclusion.passes` and do not pin it; today it is a plain theorem with `aCancelledOrUnseenConclusionFails`. A second candidate is the mirror of AHeadLineFailsOnANewFailure for `passed` (`.passed ∈ (Change.head ⟨p, b, some a⟩).kinds ↔` a listed check newly finished and passed), which AChangeIsAboutItsOwnKind states one way only (statements, wrong version 46). A third: OnlyPendingIsQuiet is, classically, the contrapositive of FinishedCheckWakes, so the two state one direction; the other direction is the plain `Change.wakes_head` with `finishedWhere_iff` (verdicts at `9a7b826`). Either way is a statement change.
2. Whether `WriteRecord.live_iff` (a record is live in the two polls after it, and only then) and the order of `liveWrites` (`WriteRecord.inOrder_eq_mergeSort` with `mem_liveWrites`) become named statements. ARecordIsSpentTwoPollsLater bounds a record from above only, and no statement reads the order that `unassignThenAssignInOnePollIsQuiet` needs; today both are plain theorems with fixtures.
3. Whether `Wake.lean` (922, past 400 lines) splits, and how (modules). A split needs a file outside this row's `touches`.
4. Default 4 of `tasks/502-watch.md` stands: the row touches `gate/`, so an `opus` verdict and the owner's merge.
5. Whether the rename of `WriteRecord.afterPoll` to `pollsAtWrite` stands (ruling 12). It changes the text of ARecordIsSpentTwoPollsLater only where the name appears, and the meaning is the same. The default is that it stands, because the name now says what the field holds. Going back is the one field and its six uses in `Wake.lean`.

### reshape

- `Wake.passingConclusions` (a list of strings, so "`cancelled` fails, and a conclusion never seen fails" was policy kept in prose). Settled: a closed `Conclusion` type (ruling 1). `Run.done` still carries a `String`, because `Watch/Observe/Pulls.lean` is outside `touches`, so `finishedWhere` reads `Conclusion.ofText c` and its `want` is a `Conclusion → Bool`; the reader typing the conclusion is deferred to #712 (deferrals). The two statements that named `passingConclusions` now read `(Conclusion.ofText c).passes` (statements).
- `Change.kinds` (the `[.passed]` fillers for a head change with nothing newly finished or with no head after it). Settled: `Change.lineKinds? : Change → Option LineKinds`, where `LineKinds` is `one k` or `passedAndFailed`, so a line's kinds are non-empty by type and a change that is no line is `none`; the pull with no before and no after, whose `[.pulls]` was a filler too, is also `none`. `Change.kinds` is `lineKinds?`'s items, or `[]` (ruling 2). `Change.lineKinds?_isSome_of_wakes` says every change that wakes is a line, `aFinishedCheckOnANewHeadWakes` pins `none` for a head with nothing newly finished and for one that left (wrong versions 32 and 33), and `eachFactHasItsKind` pins it for a pull with no before and no after (77).
- `Kind` (the `/no-comments` pass's flag a, at `d495d2b`). The names `words`, `pulls` and `outside` do not say that `words` also holds a review-route post and a post a reader could not read, or that `pulls` and `outside` hold an unreadable close and an unreadable open pull; the sorting is in `Wake.lean` (`Post.kind`, `Author.kind`, `Refused.lineKind` and `Change.lineKinds?`, side by side). Not renamed: the names are the owner's words (question 5a, amendment 1) and the text of `--topics` and `--ride`. Not moved next to the type: the sorting reads `Post` (Voice), `Author` and `Refused` (Observe), `Change` (View) and `Conclusion`, while `Topic.lean` imports only `Land`, so that the flags parse without the readers (P2-021, P2-022). One name for the sorting is P2-020's `Item.subject` (the sketch of `Deliver.lean`), which matches every item a caller is told and calls these four. P2-020 (#569) takes it.
- `WriteRecord.afterPoll` (flag b). Settled: renamed `pollsAtWrite` (ruling 12).
- `Refused.lineKind`'s `.openPull => .outside` (flag c). It is right only because `openPull` in `Watch/Observe/Pulls.lean` refuses the whole answer for an owner's pull it cannot read, so a refused open pull is always another account's; no type says so. The fix is in `Watch/Observe/Posts.lean` (`ItemKind`) and `Pulls.lean`, outside `touches`: a refused open pull that carries its `Author`, or an `ItemKind` constructor that only another account's pull can have. It goes to #687 (P2-016's follow-ups; P2-016 made `ItemKind`), where the root posts the line. Until then `eachFactHasItsKind` pins the kind (wrong version 29).

### deviations

From `tasks/502-watch.md`, its sketch and `tasks/502-watch/PR-SEQUENCE.md` row 7a:

1. The text of AChangeIsAboutItsOwnKind and AHeadLineFailsOnANewFailure (statements), and `passingConclusions` replaced by `Conclusion`, `Conclusion.ofText` and `Conclusion.passes` (reshape). The meanings are the sketch's.
2. `Change.kinds` is `[]` for the changes that are no line, where the sketch gave fillers, and `LineKinds` and `Change.lineKinds?` are new (reshape).
3. New definitions the sketch lacks: `PullFacts.apply` (the sketch's fold body, named so the echo lemmas can induct on it), `WriteRecord.precedes`, `WriteRecord.insert`, `WriteRecord.inOrder` and `liveWrites` (rulings 3 and 4).
4. `Refused.lineKind` has an `.openPull` case: P2-016 added that kind after the sketch was written, and the sketch's two-case match does not elaborate (ruling 5).
5. `Told` is not defined here, where this file's types line named it: its `item` is P2-020's `Item`, so it stays in `Deliver.lean` with `Item` (ruling 6).
6. The sketch's fixture `aClaudeAppPost` did not parse: its `Post.of { … ,` continued on a line left of its `{`. It is laid out with `{` on its own line. The sketch was never type-checked.
7. Nine fixtures beyond the 18 the design names (fixtures), and cases added to the sketch's fixtures, at the upgrade and at the build (review of the upgrade), five in the second round (verdicts at `a97e789`), and 22 in the third (verdicts at `9a7b826`). At the build, the first case of `aWordsAgentAndAPrOwnerOverlapOnWords` writes its words agent as `⟨{ words := true }, .repo⟩`, the same `Topic` as the sketch's `{ hears := { words := true } }` on one line, so that `Topic.lean` stays within its 320 lines.
8. The files have no doc comment. The `/no-comments` pass deleted the build's seven, the glossary of `Kind` and those of `WriteRecord`, `liveWrites`, `Conclusion`, `LineKinds`, `Change.lineKinds?` and `Refused.lineKind` (no-comments). The sketch's doc comments, the one of `Kind` that named `passingConclusions` among them, are not in the files.
9. `gate/watch-test.sh` is not in row 7a's Files column, nor in #568's, but the suite's audit case compares its `statements` list with the audit's output byte for byte, so without the 19 names the suite fails (as #712 item 8 recorded for row 5 and deviation 13 of P2-018 for row 6). The list gains the 19 names in the order the audit prints them (sorted by name, `auditedStatements`); the nine lines of the list that have a new name in their range are re-wrapped at 100 columns, 9 lines out and 17 in, and the other lines stay as they were. The comparison and every other line of the case are unchanged, which is the least change that keeps the case true. `touches` names it.
10. The budget of `Wake.lean` (modules), re-set at this upgrade, and the row's budget; both files' budgets, re-set again in the third round (deviation 12).
11. `WriteRecord.afterPoll` is `WriteRecord.pollsAtWrite` (ruling 12), so ARecordIsSpentTwoPollsLater reads `r.pollsAtWrite` (statements), `WriteRecord.live_iff` and the fixture helper `rootWrote` use the new name, and the wrong versions 15 to 17, 19, 20 and 72 edit lines with it.
12. 52 plain theorems that the design does not have, and the third round's budgets: `Topic.lean` 470 and `Wake.lean` 930 (modules). They are the class fix of #759, asked for by the root's brief for the third round (characterizing theorems, verdicts at `9a7b826`). The design's statements, definitions and fixtures are unchanged, and each new theorem is a check.
13. The audit's body in `Watch.lean` changes, where `touches` held only its two imports: the check of compiled code (compiled code), 37 lines, and eight cases for it in `gate/watch-test.sh`, 31 lines, where `touches` held only the list of audited names. A theorem cannot see a body that `implemented_by` gives compiled code, so the hunters' 14 wrong versions could be closed only in the audit, which is the one place that reads every Watch declaration (the hunters on the third round). The root's brief asked for a characterizing theorem for each survivor; that cannot work for these, so this is the fix instead. The budgets: `Watch.lean` 100 and `gate/watch-test.sh` 690 (modules). The check also reads every module that Watch code uses, so it refuses an `implemented_by` in an earlier row's function too. It passes on this tree, whose files of the earlier rows are those of `main` at `4abd63c`. A later row's `partial` or `unsafe` code, or an `implemented_by`, in `MitosGate.Watch` or in a module that Watch code calls, is refused too: a loop that does I/O belongs outside that namespace, as `MitosGate.WatchCli` is, or takes a bound (#754 for P2-020 and P2-022).
14. The fourth round changes the audit's body again: one more line in its check of compiled code, which refuses init code, with the import `Lean.Compiler.InitAttr`, and a ninth case for it in `gate/watch-test.sh`, 4 lines, where `touches` held eight. This is the blocking finding of the Sonnet verdict at `3bfa651`, which only the audit can close for the same reason as deviation 13 (verdicts at `3bfa651`). `Watch.lean` is 96 of 100 and the suite 681 of 690 (modules). The round also lists every way Lean v4.35.0 lets compiled code differ from a definition (compiled code, items 1 to 14); the check refuses items 1 to 7 and nothing more, and items 8 to 14 are out of it, each with its reason. A later row's `initialize` or `@[init]` in `MitosGate.Watch`, or on a constant that Watch code uses, is refused as well: a waiter's global state belongs outside that namespace, as `MitosGate.WatchCli` is (#754 for P2-020 and P2-022). No statement, theorem, fixture or earlier case changed.
15. The fifth round changes the audit's body a third time, and two files outside the row's first `touches`. `main` moved to Lean v4.36.0, whose generated `T.ctorIdx` the check refused (compiled code), so the round, which the owner chose, moves `main`'s rule for it, `generatedCtorIdxImpl` and its helpers, unchanged from `gate/MitosGate/Yaml.lean` into the new `gate/MitosGate/CtorIdx.lean`, and the check uses it. A second copy in `Watch.lean` would break the Libraries rule, and `Yaml.lean`'s copy is `private`, so `Watch.lean` cannot call it there. `Yaml.lean` keeps its logic: 108 lines move out, six of the moved definitions lose `private` so that its guards can still call them, and its imports and three `open` lines change; the YAML audit accepts and refuses what it did (checks). `Watch.lean` gains 6 lines (102) and the suite two cases, 12 lines (693), past their budgets of 100 and 690, which the round raises to 105 and 700 (modules). The branch is rebased onto `main` at `6548f64` with no conflict, and every check ran again with Lean v4.36.0 (checks). No statement, theorem, fixture or earlier case changed.

### a later Mathlib refactor

`gate/` may import only `Init`, `Std`, `Lean` and `MitosGate`, at `70a9e6b` and still on `main` at `4abd63c` (`gateImports` in `gate/MitosGate/Imports.lean`, enforced by `lake exe mitos-gate imports`), so no Mathlib here. Lean's own library was searched first: the order of the live writes uses core's `List.mergeSort` lemmas through the bridge `WriteRecord.inOrder_eq_mergeSort`, so `WriteRecord.mem_inOrder` is `List.mem_mergeSort` and no membership lemma of the insertion sort is hand-written. The hand-written lemmas that a Mathlib lemma would replace, for #369:

- `WriteRecord.inOrder` with `WriteRecord.insert`, `precedes_trans`, `precedes_total`, `insert_append` and `inOrder_eq_mergeSort`: Mathlib's `List.insertionSort` (`Mathlib.Data.List.Sort`) is structurally recursive, so it reduces under `decide +kernel`, and Mathlib's `List.mergeSort_eq_insertionSort` is the bridge; with Mathlib, `inOrder` becomes `List.insertionSort` by `precedes` and the five go.
- `Kind.mem_every` and `kindsAreEightWithDistinctNames`: a derived `Fintype Kind` gives `Finset.mem_univ`; `Kind.every` would stay a list in a fixed order, for the flags' text.
- `Kinds.ofList_items`, `Kinds.items_ne_nil` and `Rides.ofKinds?_items` are about this row's own Bool records; with Mathlib, `Kinds` could be a `Finset Kind` and the round trip `Finset.sort` with `Finset.sort_toFinset`, a larger change than the lemmas it replaces.
- `Topic.catchAll_iff`, `finishedWhere_iff`, `Conclusion.passes_ofText`, `Change.kinds_head`, `finishedNew_iff`, `Change.lineKinds?_isSome_of_wakes`, `Scope.coversChange_iff`, `Names.mem_add`, `Names.mem_drop`, the four `applyWrites_*` lemmas (which unfold one write with core's `List.foldl_cons`), `explains_pull`, `mem_liveWrites`, `WriteRecord.live_iff` and `Listed.mem_all` are about this row's own definitions and have no Mathlib replacement.
- The audit's check of compiled code (compiled code) reads Lean's own compiler data, `Compiler.getImplementedBy?`, `getExternAttrData?`, `getInitFnNameFor?`, `isIOUnitInitFn`, `Compiler.isUnsafeRecName?` and `findDeclarationRanges?`, and no library has such a check. Its rule for Lean's generated `ctorIdx` is `main`'s own, moved to `gate/MitosGate/CtorIdx.lean` in the fifth round.
- The third round's characterizing theorems are about this row's own definitions too. With Mathlib, `Kinds.items_sublist` and `Rides.items_sublist` would read `List.Sorted` over `Kind.every`'s order, and `Kinds.has_eq` and `Rides.has_eq` would come with a `Fintype Kind`; the rest have no Mathlib replacement.

## Done when
- [x] row 7a's Check column in `tasks/502-watch/PR-SEQUENCE.md` holds, and all `checks` pass locally, but `cheats` and `lake check`, which need `bwrap` (checks)
- [x] no `sorry`, no new axioms: `Watch.lean`'s audit ran and found a theorem for every statement, and `#print axioms` names only `propext`, `Classical.choice` and `Quot.sound` for the 19 and for the plain theorems (checks)
- [x] every wrong version of the list fails the suite, and each of 1 to 135 also fails `lake build`; each of 1 to 113 fails a decide fixture alone or, for three, a named statement, each of 114 to 135 the audit's check of compiled code, and each of 136 and 137, wrong versions of that check, its planted case (wrong versions)
- [x] the audit refuses a declaration that compiled code runs from other code than its definition, init code included since the fourth round, but Lean v4.36.0's generated `ctorIdx`, which `main`'s rule trusts, since the fifth round, and the suite pins each refusal with a planted case; every other way Lean lets compiled code differ is listed with its reason, for v4.35.0 and again for v4.36.0 (compiled code)
- [x] each function that the threat model names has a plain theorem that states its result on every input, and each wrong version that a verifier named at `9a7b826` fails one (characterizing theorems, #759)
- [x] run-log records written (ops/runs/: the planner's, the builder's and the five PR owners')
- [x] `cheats` passes in CI (the `prove` job of ci run 46319869556 at `a97e789`, of ci run 46325255558 at `9a7b826`, and of ci run 46341446744 at `3bfa651`), and the PR body carries the local error text
