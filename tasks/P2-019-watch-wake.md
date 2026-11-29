# tasks/P2-019-watch-wake.md

phase: 2 (Watch track, #502; milestone 6)
goal: What a caller asks to hear is a closed type whose typed flags read back (`Watch/Topic.lean`), and which facts wake a caller, and of which kind, is decided by identity (the app GitHub names, or an id the caller recorded), quiet posts and the echoes of its own writes, never by the footer; the 19 Topic and Wake statements are proved.
statement: none locked. Named and audited in `gate/MitosGate/Watch.lean`: the 4 statements of `Watch/Topic.lean` and the 15 of `Watch/Wake.lean`, TheTrailerFlagsReadBack (moderate) among them.
touches: gate/MitosGate/Watch/Topic.lean, gate/MitosGate/Watch/Wake.lean, gate/MitosGate/Watch.lean (two imports), gate/watch-test.sh (the list of audited names only), tasks/P2-019-watch-wake.md, ops/runs/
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
- The Architect's upgrade wrote the Lean of the slice on the real paths: every body, the 19 statements proved, 27 decide fixtures, and the 19 new names in the suite's audit list. It ran 38 wrong versions, each alone. The build (P2-019-builder-1) answered the two reviews of that commit (review of the upgrade), added cases to the fixtures for 49 more wrong versions (87 in all, each alone), and ran every check again, on `70a9e6b`. The PR owner (P2-019-pr-owner-1) judged the `/no-comments` pass and took what it accepted (no-comments), rebased the one commit onto `main` at `4abd63c` with no conflict, ran every check and the 87 wrong versions again there (checks, wrong versions), and opened the PR.

## Design
PR 7a's slice of `tasks/502-watch.md`; its row in `tasks/502-watch/PR-SEQUENCE.md` sets the files, the gate and the check.
depth: build. The slice type-checks with the repository's toolchain (Lean v4.35.0) on `main` at `4abd63c`: `lake build` passes with the files below. Every body is written. The 19 statements and the 27 decide fixtures are proved with no `sorry`, and the audit lists 77 names (58 of P2-013 to P2-018, 19 of this row).
revisit_when: settled. #731 (P2-018) merged on 29 November 2026 at 20:47 UTC; on `main` at `4abd63c`, onto which the PR owner rebased the commit with no conflict, every file under `gate/` is the file of `70a9e6b` but `gate/MitosGate/Lock.lean` and `gate/lock-package-test.sh` (#621), which this row neither reads nor changes, and `tasks/502-watch.md`, `tasks/502-watch/`, `docs/process.md` and `.claude/scripts/plan-tasks.test.sh` are the same; every check ran again there (checks). Question 11 (`peers` off by default): the owner answered the open questions of amendment 1 on #583 with "ok, follow your recommendation." ([comment](https://github.com/kitimark/mitos/pull/583#issuecomment-7239620197), 28 November 2026 13:00 UTC), and this upgrade reads it as yes to 11, the root's recommendation (`tasks/502-watch.md`, owner_decisions, still lists 11 as open). The default topic, re-checked against that answer: `Topic` hears `Kinds.everyButPeers` on `.repo`, and `Subscription` lets `Rides.byDefault` (`outside`) ride; `theDefaultIsACatchAll` pins all of it, `peers` off included. An issue comment the owner makes through the Claude app is `peers` for a Claude caller and wakes none that does not hear `peers`; the owner's review-route posts through it are `words`, because the review routes have no app key (`via` is absent, so the speaker is `untold`), as question 11 says. If the owner meant otherwise, the change is `Kinds.everyButPeers` and that fixture, nothing else. What this row reads from P2-013 to P2-018, for whoever changes one of these later: `Land.Pr`; `Epoch`, `Excerpt.of`, `Said`, `Post` (`place`, `id`, `speaker`, `excerpt`), `Post.of`, `Speaker` (`typed`, `app`, `untold`), `Place`, and the fixtures `codexCatchUp`, `ownerQuotesAFooter` and `agentReviewReply` (Voice); `ItemKind` (`post`, `close`, `openPull`), `Refused`, `ClosedPull` (`number`, `merged`), `Names` with `Names.of` and `Names.mem_of`, `Author`, `PullFacts` (`author`, `labels`, `assignees`), `Run` (`pending`, `done` with a `String`), `Checks.get`, `Listed` and `Listed.all`, `Fixed`, `Sha40` (Observe); `Delta`, `Change`, `HeadFacts`, `Health`, `Began`, `View.diff` and the fixtures `shaA`, `shaB`, `pull7`, `fixed7`, `read7` and `greenGate` (View); `Shared` (`gen`, `polls`, `failStreak`, `view`), `Shared.step`, `Poll` and the fixtures `s0`, `okStep` and `tNow` (Shared and Feed); and the audit of `Watch.lean`.
library: Lean core only. `gate/` may import only `Init`, `Std`, `Lean` and `MitosGate` (`gateImports` in `gate/MitosGate/Imports.lean`, the same on `main` at `4abd63c`), so Mathlib and Batteries are closed to every file of this row, and the row adds no library import: `Watch/Topic.lean` imports `MitosGate.Land` (for `Land.Pr`), `Watch/Wake.lean` imports `MitosGate.Watch.Shared` and `MitosGate.Watch.Topic`, and `Watch.lean` adds `MitosGate.Watch.Topic` and `MitosGate.Watch.Wake` to its imports. The core names the proofs use, all from `Init`, are listed under reuse; among them `List.mergeSort` (`Init.Data.List.Sort.Basic`) with `List.mergeSort_cons`, `List.pairwise_mergeSort` and `List.mem_mergeSort` (`Init.Data.List.Sort.Lemmas`). One own definition is kept where core has one: `WriteRecord.inOrder`, an insertion sort by `WriteRecord.precedes` (with `WriteRecord.insert`), because core's `List.mergeSort` is defined by well-founded recursion and does not reduce under `decide +kernel` (tried at the upgrade: the kernel's reduction gets stuck in `unassignThenAssignInOnePollIsQuiet`), core's `Array.insertionSort` has no lemma, and Mathlib's `List.insertionSort` is closed to `gate/`. Its bridge theorem is `WriteRecord.inOrder_eq_mergeSort` (`inOrder rs = rs.mergeSort WriteRecord.precedes`, with `precedes_trans`, `precedes_total` and `insert_append`), in `Wake.lean`, which may import core; `WriteRecord.mem_inOrder` is `List.mem_mergeSort` through it. No other own definition or lemma has a library match (a later Mathlib refactor, below). Refactor-first rows this row waits for: none.

### modules

| File | The one topic it owns | Lines as built | Budget for this row | Layout copies |
|---|---|---|---|---|
| `gate/MitosGate/Watch/Topic.lean` | what a caller asks to hear: kinds, scope, rides, the subscription, its typed flags and their read-back, the overlap hint | 305 (241 before `namespace Fixture`) | 320 | `Observe.lean`'s `Listed` (now in `Observe/Pulls.lean`) |
| `gate/MitosGate/Watch/Wake.lean` | identity, quiet posts, echoes of one's writes and their order, which changes wake, the kind of each fact (with the closed `Conclusion`), tiers | 768 (529 before `namespace Fixture`) | 780 | `Land` wake plus `Carry.lean` |
| `gate/MitosGate/Watch.lean` | imports of the pure modules and their audit (`MitosGate.WatchAudit`) | 57 | 60 | `Snapshot.lean` |
| `gate/watch-test.sh` | the suite; this row adds only its 19 audited names | 646 (638 before) | 660 | `gate/speech-test.sh` |

`tasks/502-watch.md` budgets `Topic.lean` at 320 and `Wake.lean` at 400, with the sketches at 220 and 242 before any proof. `Topic.lean` stays within its 320: 320 after the build's fixture cases, and 305 after the `/no-comments` pass took out its one doc comment. The proofs (about 300 lines with the plain theorems) and the 19 fixtures (about 220) put `Wake.lean` at 767 at the upgrade and 780 after the build's cases (768 after the `/no-comments` pass), so 780 is the Architect's new number (`tasks/502-watch.md`, modules: the Architect re-budgets each file at its upgrade). `Wake.lean` is past 400 lines, and `tasks/502-watch.md` plans no split for it. A split, for example the echoes (`Write`, `WriteRecord`, the order, `liveWrites`, `applyWrites`, `explains`, `explainsClose` and their lemmas, about 260 lines) into `Watch/Echo.lean`, or the fixtures into `Watch/Wake/Fixtures.lean`, needs a file outside `touches`, so it is an open question for the owner and not done here (owner_decisions). A file that passes its budget for this row is a deviation the PR body reports.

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
- `Topic.overlap`, `Scope.meets`, `Scope.covers`, `Refused.lineKind`, `Author.kind`, `Change.pr?`, `Scope.coversChange`, `Change.leaves` and the wake of a pull change are in no statement. `aWordsAgentAndAPrOwnerOverlapOnWords` pins `Topic.overlap` and `Scope.meets`: a catch-all overlaps nobody, two apps share no `agents`, item scopes meet only on a shared pull, and the repo meets an item scope on either side (wrong versions 5, 7, 42, 43, 48, 57, 76 and 82). `eachFactHasItsKind` pins `Refused.lineKind` and `Author.kind` (29, 36 and 61); `Change.pr?` for the three health kinds that name a pull and for one that names none (40); `Scope.coversChange` for a pull, a head and a health inside and outside an item scope (39, 73 and 74); `Scope.covers` (49); `Change.leaves` for a pull that left, one that opened and one that changed (41); the wake of a pull that opened or left (59 and 78) and of an alarm raised or cleared (30); and that a pull with no before and no after is no line (77). `unassignThenAssignInOnePollIsQuiet` pins that a change of assignees alone wakes (51). In P2-020's lens a wrong one decides who hears what: a PR owner waiting with `--on 512` would hear repo-wide alarms, or miss its own head's `unread` or `rabbitSkipped` alarm, or read an opened pull as one that left.

No statement looks false against the bodies, so none is marked suspect and no counterexample is written here.

### plain theorems

Not audited, named for what they say, all proved. In `Watch/Topic.lean`: `Kind.mem_every`, `Kinds.mem_items` and `Rides.mem_items` (what `items` holds, both ways, for P2-020's lens and P2-021's text), `Kinds.ofList_items`, `Kinds.items_ne_nil` and `Rides.ofKinds?_items` (the three steps of TheTrailerFlagsReadBack, each over every Bool case by `decide +kernel`: 256, 256 and 16 cases), and `Topic.catchAll_iff`. In `Watch/Wake.lean`: `Listed.mem_all` (every listed check is in `Listed.all`, CodeRabbit included: #687 item 29), `Conclusion.passes_ofText`, `finishedWhere_iff`, `Change.wakes_head` (`rfl`), `Change.kinds_head`, `finishedNew_iff` (a check newly finished either passed or failed), `Change.lineKinds?_isSome_of_wakes` (a change that wakes is a line), `Names.mem_add`, `Names.mem_drop`, `applyWrites_labels_added`, `applyWrites_assignees_added`, `applyWrites_labels_dropped`, `applyWrites_assignees_dropped`, `explains_pull`, `WriteRecord.precedes_trans`, `WriteRecord.precedes_total`, `WriteRecord.insert_append`, `WriteRecord.inOrder_eq_mergeSort` (the bridge to core's `List.mergeSort`), `WriteRecord.mem_inOrder`, `mem_liveWrites` and `WriteRecord.live_iff`. `tasks/502-watch.md` names NamesOfIgnoresOrderAndRepeats (P2-016's statement in `Observe/Pulls.lean`) as the echo statements' need; the echo proofs need only membership, which P2-016's `Names.mem_of` gives, so they do not use it.

### reuse

`tasks/502-watch.md` (reuse), as used: `Land.Pr`; the layouts of the `Land` wake, `Carry.lean` and `Observe/Pulls.lean`'s `Listed`; P2-013's `Post`, `Post.of`, `Speaker`, `Place` and Voice's fixtures; P2-016's `ItemKind`, `Refused`, `ClosedPull`, `Names.of` with `Names.mem_of`, `Author`, `PullFacts`, `Run`, `Checks.get`, `Listed.all`; P2-017's `Change`, `Delta`, `HeadFacts`, `Health`, `View.diff` and View's fixtures; P2-018's `Shared`, `Shared.step` and its fixtures `s0` and `okStep`; the audit of `Watch.lean`. From Lean's own library, with no Mathlib: `List.mergeSort`, `List.mergeSort_cons`, `List.pairwise_mergeSort`, `List.mem_mergeSort`, `List.pairwise_append`, `List.pairwise_cons`, `List.any_eq_true`, `List.all_eq_true`, `List.mem_filter`, `List.mem_cons`, `List.mem_cons_self`, `List.mem_cons_of_mem`, `List.cons_append`, `List.foldl_cons`, `List.foldlM`, `List.Pairwise` and its decidability, `Bool.and_eq_true`, `Bool.or_eq_true`, `Bool.not_eq_eq_eq_not`, `Bool.and_eq_false_iff`, `beq_iff_eq`, `beq_eq_false_iff_ne`, `bne_iff_ne`, `decide_eq_true_eq`, `decide_eq_false_iff_not`, `and_congr_right`, `and_assoc`, `Classical.byContradiction`, `omega` and `decide +kernel`.

### fixtures

Decide fixtures, all in `namespace Fixture`, all proved by `decide +kernel` and audited (27: 8 in `Topic.lean`, 19 in `Wake.lean`). The 18 that `tasks/502-watch.md` (fixtures) and row 7a's Check column name are among them, each with the cases the sketch had and more; 9 are new.

- `Watch/Topic.lean` (8):
  - `theDefaultIsACatchAll` (sketch): the default subscription is a catch-all, prints no flag, does not hear `peers` (question 11), lets `outside` ride and nothing else (default 6).
  - `wordsAndPullsCannotRide` (sketch): `--ride failed,words` and `--ride pulls` are refused.
  - `rideNoneLetsNothingRide` (new): `--ride` with no kind lets nothing ride, prints as `[.ride []]`, and `failed`, `outside` and `alarms` read back.
  - `aFailuresAgentsFlagsReadBack` (sketch): a topic of `failed` and `alarms` prints `[.topics [.failed, .alarms]]` and reads back.
  - `aPrOwnersFlagsReadBack` (new, for wrong version 2): a PR owner's `--on 512` prints `[.on [512]]` and reads back; a subscription with all three flags prints them as `topics`, `on`, `ride` (wrong version 50).
  - `parsedFlagsAreCanonical` (sketch): what `ofFlags?` makes is canonical; an empty `--topics`, an empty, unsorted or repeated `--on`, and `--ride pulls` are refused.
  - `aWordsAgentAndAPrOwnerOverlapOnWords` (sketch): a words agent and a PR owner overlap on `words`, with either one first; the root's catch-all overlaps nobody; across two apps, `agents` is no overlap; two PR owners on different pulls do not overlap, and on a shared pull they do.
  - `kindsAreEightWithDistinctNames` (new): eight kinds, distinct names, the name of each, and `Kind.ofName?` refuses `Words` and the empty text.
- `Watch/Wake.lean` (19):
  - `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex` (sketch): `peers` for a Claude caller and `agents` for Codex; quiet only with its own record, not with a record of another place or id.
  - `codexWakesTheRoot` and `rootCatchUpWakesCodex` (sketch, #501, #336): each catch-up is `agents` for the other app and wakes it; each is quiet for its own writer with its record.
  - `typedWordsWithAFooterAreNeverQuiet` (new): the owner's typed words that quote the footer are `words` and wake even with their id recorded.
  - `recordedReviewReplyIsQuiet` and `unrecordedReviewReplyWakes` (sketch, default 5b): a review-route reply is `words`, quiet with its record and loud without it or with a record of another place.
  - `aRedGateFailsAndAGreenHeadPasses` and `aGreenGateBesideARedCheckIsBoth` (sketch): a red gate is `failed`, a green one `passed`, and one head with a green gate and a red scorecard is one line of both (`LineKinds.passedAndFailed`).
  - `aLabelRunsSkippedProvePasses` (sketch): a label run's skipped `prove` is `passed`, and so is a skipped CodeRabbit check, also alone (#687 item 29).
  - `aCancelledOrUnseenConclusionFails` (new, reshape 1): `cancelled`, `startup_failure`, `timed_out`, `action_required`, `stale` and `Success` are `failed`; a `neutral` scorecard is `passed` (#712 item 12, in Wake's terms).
  - `aFinishedCheckOnANewHeadWakes` (sketch): a new sha with the same green gate wakes as `passed`; the same sha done the same does not, and is no line; nor is a pending check; a re-run at the same sha with another conclusion wakes; a head that left does not wake and is no line (reshape 2).
  - `eachFactHasItsKind` (new): an own pull is `pulls` and an outside one `outside`; a pull that leaves wakes and leaves, and one that opens or changes does not leave; a raised alarm wakes and a cleared one does not, both `alarms`; `noRun`, `rabbitSkipped` and `unread` name their pull, `stale` and `queued` none; a pull, a head and a `noRun` are in the item scope of their pull, a health that names no pull is in no item scope, and `Scope.covers` holds for the repo and for a listed pull only; a refused post is `words`, a refused close `pulls`, an unreadable open pull `outside`.
  - `echo224` (sketch): the root's recorded assign, label and merge on #224 are quiet for it and loud with no records; one more label is not explained, and neither are writes on another pull; a live write on another pull does not stop the echo from being explained.
  - `echo239` (sketch): the root's label `x,y` is quiet for it and loud for others; its labels `x` and `y` do not explain `x,y`; an unlabel of `y` from `x` and `y` explains `x` alone.
  - `unassignThenAssignInOnePollIsQuiet` (sketch): the re-ping's change of assignees alone wakes; its two records of one poll, listed assign first, are applied unassign first by `seq`, explain the change at the acked polls 4 and 5, do not explain it as listed, and are spent at 6; the re-ping seen halfway is not explained (ruling 10).
  - `writesOfTwoPollsKeepTheirOrder` (new): a later poll's write with a lower `seq` comes after an earlier poll's.
  - `aRecordIsLiveForTwoPolls` (new): a record of poll 4 is live for the acked polls 3 to 5, spent at 6, dead for another generation.
  - `aMergeIsExplainedOnlyByAMerge` (new): a merge only by its `.merge`, a close only by its `.close`, of the same pull.
  - `aWriteThenTenQuietMinutesStillExplainsItsEcho` (sketch, #726): a label written after a good poll, then ten failed polls a minute apart, then a good poll that shows the label: `polls` and the view did not move, `failStreak` is 10, the one change is the label, the record explains it and no record does not, and it is spent the poll after.

The fixtures compare kinds, flags, `Bool`s and `Write` lists, never an `Excerpt`. Only wrong versions 11 and 37 make the kernel evaluate `Excerpt.of` on a body, and their fixtures still fail within seconds. `maxHeartbeats` and `maxRecDepth` are at their defaults, and no fixture decides over a range but `tenFailedPolls`, a fold over `List.range 10`. Timings are under checks.

### checks

Run by the PR owner on a 4-CPU container that other agents share, one `lake` command at a time under the shared lock (`flock … timeout …`), on the tree of the row's one commit rebased onto `main` at `4abd63c`, after the last edit to a Lean file (Done when). The build ran the same checks on `70a9e6b`, with the same results but the line counts, the run-log counts and the build's job times (P2-019-builder-1).

| Command | Result |
|---|---|
| `timeout 1700 lake build` | exit 0, `Build completed successfully (743 jobs)`, 13 s for the first build after the rebase (it rebuilt `Lock.lean`, which `main` changed, and the row's files); the one warning, in `core/Mitos/Core/Graph.lean`, which `main` has. `Watch/Topic.lean` 2.2 s and `Watch/Wake.lean` 2.5 s in the build log |
| `lake exe mitos-gate imports` | exit 0, `0 import violation(s) in core/ and gate/` |
| `lake exe mitos-gate lock --check` | exit 0, `statements.lock up to date (262 declarations)` |
| `lake exe mitos-lint-test` | exit 0, `all 269 cases behave as expected`, 33 s |
| `bash gate/watch-test.sh` | exit 0, `140 passed, 0 failed`, 23 s; its audit case names 77 statements (`ok the audit finds a theorem for each of the 77 statements, and no other statement`) |
| `shellcheck -x gate/watch-test.sh` | no finding, exit 0 |
| `python3 -I .github/scripts/gate-tests.test.py` | exit 0, `Ran 11 tests`, `OK` |
| `bash .claude/scripts/plan-tasks.test.sh` | exit 0, 42 `ok` lines, none failed; with `PLAN_TASKS_ROOT` set to the worktree, exit 0 and no output, so the `library:` line is read as filled |
| `lake exe mitos-gate runlog --head ops/runs` | exit 0, `run log OK: 432 file(s), 491 record(s), one per (task, role, attempt)`, with the planner's, the builder's and the PR owner's records |
| the same with `--base` set to the merge base's `ops/runs`, as CI runs it | exit 0, `every day file matches the merge base and every record file is kept (429 file(s) compared)` |
| `git diff --name-status --no-renames origin/main...HEAD -- ops/runs ':!ops/runs/README.md'` | three lines, all `A` |
| the audit, through a scratch file that prints `auditedStatements` | exit 0, `count 77`, the 19 of this row among them |
| the audit on scratch copies of `Watch.lean` with `Topic.lean` and `Wake.lean` inlined | unchanged: exit 0; `theTrailerFlagsReadBack` proved by `sorry`: exit 1, `error: MitosGate.Watch.theTrailerFlagsReadBack depends on the axiom sorryAx`; the theorem `onlyAMergeExplainsAMerge` taken out: exit 1, `error: the statement MitosGate.Watch.OnlyAMergeExplainsAMerge has no theorem`. The copies were removed |
| `#print axioms` on the 19 theorems, in a scratch file that also checks each against its statement | exit 0; the axioms are under statements, each a subset of `propext`, `Classical.choice` and `Quot.sound` |
| the 19 statements of this file against the Lean source and the sketch | each word for word in `Topic.lean` or `Wake.lean`; 16 are the sketch's text, 3 differ as statements says |
| `native_decide`, `sorry`, `admit`, `axiom`, `set_option` in the row's Lean files | none |
| the 87 wrong versions, each alone, from the edits in this file (wrong versions) | full build: each of the 87 fails `lake build MitosGate.Watch` at the declarations of the table below; fixtures alone: the baseline builds, and 84 of the 87 fail the fixtures of the table, the other three a statement; the suite: each of the 87 exits 1. The declarations and fixtures match the table on all 87. 341 s, 287 s and 359 s. Each file's hash matched after the run, and `git status` was the same |
| `Subscription.ofFlags?_canonical`, the reviewer's proof for P2-022 (deferrals), in a scratch file | exit 0, axioms `propext` and `Quot.sound` |
| `lake exe mitos-gate cheats` | cannot pass here, exit 1, `cheat corpus: FAILURES`: 114 runs of 57 cases in 13 s, 48 rows marked `FAIL`; 66 of the logs hold ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` The corpus runs in CI |
| `cd core && lake check` | cannot run here, exit 2: ``error: `lake check` needs `bwrap` to sandbox the code it checks, and it was not found.`` The row changes no file under `core/` |
| `cd core && lake comparator --paranoid` | cannot run here, exit 2: ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` |
| `lake env lean` on each file, three runs, after the build | exit 0 each, no output: `Watch/Topic.lean` 2.47, 2.39 and 2.50 s; `Watch/Wake.lean` 3.32, 3.46 and 3.47 s; `Watch.lean` (the audit) 1.67, 1.56 and 1.73 s; wall clock under the lock |
| line counts against the budgets (modules) | `Topic.lean` 305 of 320, `Wake.lean` 768 of 780, `Watch.lean` 57 of 60, `gate/watch-test.sh` 646 of 660 |

### wrong versions

87 wrong versions, each made alone in the worktree and put back (each file's hash checked after the run): the upgrade's 38 (1 to 38), eight from the review of the upgrade (39 to 46) and the build's 41 (47 to 87). 85 are in the two files of the slice, and two in files outside `touches`, changed only for the run: `Watch/Shared.lean` (14, a failed poll that counts as a poll) and `Watch/Observe/Pulls.lean` (28, `Listed.all` without CodeRabbit, #687 item 29). The eleven that the upgrade's brief names are rows 11, 12 and 37 (a post quiet by its footer instead of by identity), 13 (an echo of one's own write that wakes), 14 (a recorded write that stops explaining its echo after ten quiet minutes), 18 (an unassign then assign in one poll that is not quiet), 21 and 22 (a quiet post that wakes), 25 (a finished check on a new head that does not wake), 26 (a cancelled conclusion that passes), 27 (a conclusion never seen that passes), 1, 2 and 10 (a flag that does not read back), 3 (a topic that lets `outside` ride when the caller said not to), and 4 and 24 (a peer's post that wakes with `peers` off: the default hears `peers`, or the caller's own app is `agents`).

The PR owner ran all 87 again on the rebased tree, with a runner that reads each edit from the block below, so each edit applies exactly once to the tree as it is: every result matches the table (checks).

- The full build: `flock … timeout 600 lake build MitosGate.Watch`, which builds the audit. Each of the 87 fails it. Lean stops at the first file that fails, so wrong version 14 names only `Shared.lean`'s declarations, and a wrong version in `Topic.lean` names no declaration of `Wake.lean`.
- The suite: `flock … timeout 900 bash gate/watch-test.sh`, with each wrong version in place. Each of the 87 exits 1 at its first case, `FAIL lake build mitos-gate`, since `mitos-gate` imports `MitosGate.Watch` through `WatchCli`.
- The fixtures alone: `Topic.lean` and `Wake.lean` with every theorem before `namespace Fixture` taken out (and `Shared.lean`'s too, for wrong version 14), so that only the definitions, the statements and the decide fixtures are left, built with `lake build MitosGate.Watch.Wake`. That baseline builds. A wrong definition can fail the full build only because a helper's proof no longer goes through, and a builder could then bend the helper; so for each wrong version a decide fixture says what the right definition gives. 84 of the 87 fail a fixture alone. The other three, 60, 67 and 81, make a named statement false, and its theorem fails: AChangeIsAboutItsOwnKind (a pull line takes the author from before), NoLiveWriteNoEcho (an echo explained with no write about its pull, so `explains []` holds for a pull whose facts did not move) and TheTrailerFlagsReadBack (an empty `--on` scope counted canonical). A statement cannot be bent, so no fixture is added for them. At the upgrade, wrong versions 2 and 35 failed no fixture alone at first; on the upgrade's tree, 39 to 45, 48 to 51, 73, 74 and 77 passed every fixture, and each got a case (review of the upgrade).

The table gives the declarations that fail in the full build, and every fixture that fails alone.

| # | wrong version | file | fails in the full build | fixtures that fail alone |
|---|---|---|---|---|
| 1 | a flag that does not read back (`Kinds.add .alarms` sets `failed`) | `Topic.lean` | `Kinds.ofList_items`, `aFailuresAgentsFlagsReadBack` | `aFailuresAgentsFlagsReadBack` |
| 2 | `--on` parsed and dropped | `Topic.lean` | `theTrailerFlagsReadBack`, `aPrOwnersFlagsReadBack` | `aPrOwnersFlagsReadBack` |
| 3 | `outside` rides when the caller said not to (`--ride` starts from the default) | `Topic.lean` | `Rides.ofKinds?_items`, `rideNoneLetsNothingRide` | `rideNoneLetsNothingRide` |
| 4 | the default topic hears `peers` | `Topic.lean` | `theDefaultIsACatchAll` | `theDefaultIsACatchAll` |
| 5 | a catch-all that ignores the scope | `Topic.lean` | `Topic.catchAll_iff`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 6 | an unsorted or repeated `--on` accepted | `Topic.lean` | `parsedFlagsAreCanonical` | `parsedFlagsAreCanonical` |
| 7 | the overlap counts `agents` across apps | `Topic.lean` | `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 8 | `words` can ride | `Topic.lean` | `Rides.ofKinds?_items`, `onlyChecksAlarmsAndOutsideRide`, `theDefaultIsACatchAll`, `rideNoneLetsNothingRide` | `theDefaultIsACatchAll`, `rideNoneLetsNothingRide` |
| 9 | an empty `--topics` accepted | `Topic.lean` | `parsedFlagsAreCanonical` | `parsedFlagsAreCanonical` |
| 10 | the flags leave out a changed ride | `Topic.lean` | `theTrailerFlagsReadBack`, `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` | `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` |
| 11 | a typed post with a footer is quiet (the footer, not identity) | `Wake.lean` | `typedWordsAreNeverQuiet`, `quietNeedsARecord`, `quietIgnoresTheText`, `typedWordsWithAFooterAreNeverQuiet` | `typedWordsWithAFooterAreNeverQuiet` |
| 12 | a typed post whose id was recorded is quiet | `Wake.lean` | `typedWordsAreNeverQuiet`, `quietNeedsARecord`, `typedWordsWithAFooterAreNeverQuiet` | `typedWordsWithAFooterAreNeverQuiet` |
| 13 | an echo of one's own write wakes (`explains` never holds) | `Wake.lean` | `echo224`, `echo239`, `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` | `echo224`, `echo239`, `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 14 | ten quiet minutes spend a record (a failed poll counts as a poll) | `Shared.lean` | `failedPollKeepsTheView`, `stepKeepsInv` | `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 15 | a record spent one poll early | `Wake.lean` | `WriteRecord.live_iff`, `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aRecordIsLiveForTwoPolls` | `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aRecordIsLiveForTwoPolls` |
| 16 | a record never spent | `Wake.lean` | `WriteRecord.live_iff`, `aRecordIsSpentTwoPollsLater`, `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` | `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 17 | a record of another generation is live | `Wake.lean` | `WriteRecord.live_iff`, `aRecordIsSpentTwoPollsLater`, `aRecordOfAnotherGenerationIsDead`, `aRecordIsLiveForTwoPolls` | `aRecordIsLiveForTwoPolls` |
| 18 | an unassign then assign in one poll applied as listed, not in `seq` order | `Wake.lean` | `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder` | `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder` |
| 19 | the writes of one poll in reverse `seq` order | `Wake.lean` | `unassignThenAssignInOnePollIsQuiet` | `unassignThenAssignInOnePollIsQuiet` |
| 20 | writes ordered by `seq` alone, across polls | `Wake.lean` | `writesOfTwoPollsKeepTheirOrder` | `writesOfTwoPollsKeepTheirOrder` |
| 21 | a recorded app post wakes (never quiet) | `Wake.lean` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` |
| 22 | a recorded review-route post wakes (`untold` never quiet) | `Wake.lean` | `untoldIsHeardUnlessRecorded`, `recordedReviewReplyIsQuiet` | `recordedReviewReplyIsQuiet` |
| 23 | a record matched by id alone, whatever the place | `Wake.lean` | `quietNeedsARecord`, `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex` |
| 24 | the caller's own app is `agents` (a peer's post heard with `peers` off) | `Wake.lean` | `theSpeakerDecidesThePostKind`, `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `rootCatchUpWakesCodex` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `rootCatchUpWakesCodex` |
| 25 | a finished check on a new head does not wake (the sha not compared) | `Wake.lean` | `finishedWhere_iff`, `aFinishedCheckOnANewHeadWakes` | `aFinishedCheckOnANewHeadWakes` |
| 26 | `cancelled` passes | `Wake.lean` | `Conclusion.passes_ofText`, `aCancelledOrUnseenConclusionFails` | `aCancelledOrUnseenConclusionFails` |
| 27 | a conclusion never seen passes | `Wake.lean` | `Conclusion.passes_ofText`, `aCancelledOrUnseenConclusionFails` | `aCancelledOrUnseenConclusionFails` |
| 28 | `Listed.all` without CodeRabbit (#687 item 29) | `Observe/Pulls.lean` | `Listed.mem_all`, `aLabelRunsSkippedProvePasses` | `aLabelRunsSkippedProvePasses` |
| 29 | an unreadable open pull is `pulls` | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 30 | a cleared alarm wakes | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 31 | a recorded close explains a merge | `Wake.lean` | `onlyAMergeExplainsAMerge`, `aMergeIsExplainedOnlyByAMerge` | `aMergeIsExplainedOnlyByAMerge` |
| 32 | a filler `passed` for a head with nothing newly finished | `Wake.lean` | `Change.kinds_head`, `aFinishedCheckOnANewHeadWakes` | `aFinishedCheckOnANewHeadWakes` |
| 33 | a filler `passed` for a head that left | `Wake.lean` | `aChangeIsAboutItsOwnKind`, `aFinishedCheckOnANewHeadWakes` | `aFinishedCheckOnANewHeadWakes` |
| 34 | a green gate beside a red check is only `failed` | `Wake.lean` | `Change.kinds_head`, `aGreenGateBesideARedCheckIsBoth` | `aGreenGateBesideARedCheckIsBoth` |
| 35 | a label written on another pull explains the echo | `Wake.lean` | `applyWrites_labels_added`, `echo224` | `echo224` |
| 36 | an outside pull's change is `pulls` | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 37 | an app post quiet by its footer, not by its record | `Wake.lean` | `quietNeedsARecord`, `quietIgnoresTheText`, `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` |
| 38 | a head line always wakes | `Wake.lean` | `Change.wakes_head`, `Change.lineKinds?_isSome_of_wakes`, `aFinishedCheckOnANewHeadWakes` | `aFinishedCheckOnANewHeadWakes` |
| 39 | a health with no pull is in every item scope | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 40 | only `noRun` names its pull (`rabbitSkipped` and `unread` give none) | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 41 | every pull change leaves | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 42 | the overlap ignores the scopes | `Topic.lean` | `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 43 | two item scopes always meet | `Topic.lean` | `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 44 | the names of `agents` and `peers` swapped | `Topic.lean` | `kindsAreEightWithDistinctNames` | `kindsAreEightWithDistinctNames` |
| 45 | an echo is explained only when every live write is about its pull | `Wake.lean` | `echo224` | `echo224` |
| 46 | every newly finished check is `passed` | `Wake.lean` | `finishedNew_iff`, `aChangeIsAboutItsOwnKind`, `aRedGateFailsAndAGreenHeadPasses`, `aCancelledOrUnseenConclusionFails` | `aRedGateFailsAndAGreenHeadPasses`, `aCancelledOrUnseenConclusionFails` |
| 47 | `canonical` too narrow: only the default rides | `Topic.lean` | `parsedFlagsAreCanonical` | `parsedFlagsAreCanonical` |
| 48 | an item scope never meets the repo when it is first | `Topic.lean` | `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 49 | an item scope covers every pull | `Topic.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 50 | the flags printed ride first | `Topic.lean` | `aPrOwnersFlagsReadBack` | `aPrOwnersFlagsReadBack` |
| 51 | a pull whose assignees alone changed does not wake | `Wake.lean` | `unassignThenAssignInOnePollIsQuiet` | `unassignThenAssignInOnePollIsQuiet` |
| 52 | a review-route post is `agents` | `Wake.lean` | `theSpeakerDecidesThePostKind`, `recordedReviewReplyIsQuiet`, `unrecordedReviewReplyWakes` | `recordedReviewReplyIsQuiet`, `unrecordedReviewReplyWakes` |
| 53 | a review-route post quiet by id alone, whatever the place | `Wake.lean` | `quietNeedsARecord`, `untoldIsHeardUnlessRecorded`, `unrecordedReviewReplyWakes` | `unrecordedReviewReplyWakes` |
| 54 | the default topic does not hear `outside` | `Topic.lean` | `theDefaultIsACatchAll`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `theDefaultIsACatchAll`, `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 55 | nothing rides by default | `Topic.lean` | `theDefaultIsACatchAll`, `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` | `theDefaultIsACatchAll`, `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` |
| 56 | a catch-all must hear `peers` too | `Topic.lean` | `Topic.catchAll_iff`, `theDefaultIsACatchAll`, `aWordsAgentAndAPrOwnerOverlapOnWords` | `theDefaultIsACatchAll`, `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 57 | the overlap counts a catch-all | `Topic.lean` | `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 58 | a merge explained by a merge of another pull | `Wake.lean` | `onlyAMergeExplainsAMerge`, `aMergeIsExplainedOnlyByAMerge` | `aMergeIsExplainedOnlyByAMerge` |
| 59 | a new pull does not wake | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 60 | a pull line takes the author before the change | `Wake.lean` | `aChangeIsAboutItsOwnKind` | none; the statement of `aChangeIsAboutItsOwnKind` is false for it |
| 61 | a refused post is `agents` | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 62 | a head with no head before never wakes | `Wake.lean` | `finishedWhere_iff`, `aRedGateFailsAndAGreenHeadPasses`, `aGreenGateBesideARedCheckIsBoth`, `aLabelRunsSkippedProvePasses`, `aCancelledOrUnseenConclusionFails` | `aRedGateFailsAndAGreenHeadPasses`, `aGreenGateBesideARedCheckIsBoth`, `aLabelRunsSkippedProvePasses`, `aCancelledOrUnseenConclusionFails` |
| 63 | `neutral` read as a text never seen | `Wake.lean` | `Conclusion.passes_ofText`, `aCancelledOrUnseenConclusionFails` | `aCancelledOrUnseenConclusionFails` |
| 64 | `skipped` read as `failure` | `Wake.lean` | `Conclusion.passes_ofText`, `aLabelRunsSkippedProvePasses` | `aLabelRunsSkippedProvePasses` |
| 65 | `Names.add` adds nothing | `Wake.lean` | `Names.mem_add`, `echo224`, `echo239`, `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` | `echo224`, `echo239`, `unassignThenAssignInOnePollIsQuiet`, `writesOfTwoPollsKeepTheirOrder`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 66 | `Names.drop` drops every name | `Wake.lean` | `Names.mem_drop`, `echo239` | `echo239` |
| 67 | an echo explained with no write about its pull | `Wake.lean` | `explains_pull`, `noLiveWriteNoEcho` | none; the statement of `noLiveWriteNoEcho` is false for it |
| 68 | `liveWrites` keeps the spent records | `Wake.lean` | `mem_liveWrites`, `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` | `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 69 | `Kinds.items` in reverse order | `Topic.lean` | `aFailuresAgentsFlagsReadBack` | `aFailuresAgentsFlagsReadBack` |
| 70 | an empty `--on` accepted | `Topic.lean` | `parsedFlagsAreCanonical` | `parsedFlagsAreCanonical` |
| 71 | a kind that cannot ride is ignored, not refused | `Topic.lean` | `wordsAndPullsCannotRide`, `parsedFlagsAreCanonical` | `wordsAndPullsCannotRide`, `parsedFlagsAreCanonical` |
| 72 | a record live for three polls | `Wake.lean` | `WriteRecord.live_iff`, `aRecordIsSpentTwoPollsLater`, `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` | `unassignThenAssignInOnePollIsQuiet`, `aRecordIsLiveForTwoPolls`, `aWriteThenTenQuietMinutesStillExplainsItsEcho` |
| 73 | a head change names no pull | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 74 | a pull change names no pull | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 75 | `--topics` adds to the default instead of replacing it | `Topic.lean` | `theTrailerFlagsReadBack`, `aFailuresAgentsFlagsReadBack` | `aFailuresAgentsFlagsReadBack` |
| 76 | the overlap counts `agents` only across apps | `Topic.lean` | `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 77 | a filler `pulls` for a pull with no before and no after | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 78 | a pull that left does not wake | `Wake.lean` | `eachFactHasItsKind` | `eachFactHasItsKind` |
| 79 | `peers` and `agents` swapped in the post kind | `Wake.lean` | `theSpeakerDecidesThePostKind`, `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` | `aClaudeAppPostIsPeersForClaudeAndAgentsForCodex`, `codexWakesTheRoot`, `rootCatchUpWakesCodex` |
| 80 | a close explained by a merge | `Wake.lean` | `onlyAMergeExplainsAMerge`, `aMergeIsExplainedOnlyByAMerge` | `aMergeIsExplainedOnlyByAMerge` |
| 81 | an empty item scope is canonical | `Topic.lean` | `theTrailerFlagsReadBack` | none; the statement of `theTrailerFlagsReadBack` is false for it |
| 82 | the overlap is the kinds either hears | `Topic.lean` | `aWordsAgentAndAPrOwnerOverlapOnWords` | `aWordsAgentAndAPrOwnerOverlapOnWords` |
| 83 | the default topic prints its `--topics` | `Topic.lean` | `theTrailerFlagsReadBack`, `theDefaultIsACatchAll`, `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` | `theDefaultIsACatchAll`, `rideNoneLetsNothingRide`, `aPrOwnersFlagsReadBack` |
| 84 | an empty `--ride` keeps the default | `Topic.lean` | `theTrailerFlagsReadBack`, `rideNoneLetsNothingRide` | `rideNoneLetsNothingRide` |
| 85 | a head that left wakes | `Wake.lean` | `Change.lineKinds?_isSome_of_wakes`, `aFinishedCheckOnANewHeadWakes` | `aFinishedCheckOnANewHeadWakes` |
| 86 | a head wakes only when every listed check finished | `Wake.lean` | `finishedWhere_iff`, `aRedGateFailsAndAGreenHeadPasses`, `aGreenGateBesideARedCheckIsBoth`, `aLabelRunsSkippedProvePasses`, `aCancelledOrUnseenConclusionFails`, `aFinishedCheckOnANewHeadWakes` | `aRedGateFailsAndAGreenHeadPasses`, `aGreenGateBesideARedCheckIsBoth`, `aLabelRunsSkippedProvePasses`, `aCancelledOrUnseenConclusionFails`, `aFinishedCheckOnANewHeadWakes` |
| 87 | a line of both kinds lists `failed` first | `Wake.lean` | `Change.kinds_head`, `aGreenGateBesideARedCheckIsBoth` | `aGreenGateBesideARedCheckIsBoth` |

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
- #687 item 25 (one more shape the audit misses). Not taken: it changes the audit's body in `Watch.lean`, and this row's `touches` hold only its imports. It stays in #687, as #712 item 7 said.
- #712 item 12 (a `neutral` check run in `Checks.of`). Not taken: its rule is `CheckRun.skipped` in `Watch/View.lean`, which this row neither calls nor changes; it stays in #712, for the next PR that edits `Watch/View.lean` (#726 item 7). Wake's own rule that `neutral` passes is pinned by `aCancelledOrUnseenConclusionFails`.
- #687 item 5 and #726 item 3 (the size of `gate/watch-test.sh`): this row adds 8 lines, 646 of 660; the split stays with P2-022 (#571).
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

### deferrals

- P2-020 (#569): `liveWrites` is defined here, in `Wake.lean`, where the sketch of `Deliver.lean` has its own `liveWrites rec s acked`, which filters through `WriteRecord.live` but does not order by `seq`. P2-020 deletes the sketch's definition, and `facts` calls this one as `liveWrites s.gen acked.poll rec.writes` (for a `since` mark, poll 0). So the text of two of its statements changes, the least change with the same meaning plus the order: EveryNotableChangeIsTold (its two `liveWrites rec s acked`) and ANewCloseIsToldUnlessItsWriterRecordedIt (its one) read `liveWrites s.gen acked.poll rec.writes`. The sketch's `Told.skipsWindow` matches `ItemKind` with two cases and needs `.openPull => false`, because an unreadable open pull is `outside` (`Refused.lineKind`) and never skips the window. P2-020 keeps `Told`, `Item` and `Subject` with `Deliver`. Its sketch reads `ch.kinds` as a `List`, which `Change.kinds` still is; a head line with nothing newly finished is no line (`Change.lineKinds? = none`), so P2-020 tells no such head change, where the sketch would have told it as `passed`. A pull with no before and no after is no line either.
- P2-022 (#571): `watch.sh own` records a write with `pollsAtWrite := s.polls` and the next `seq` of that interval, and a post with its `place` and `id`; the store keeps records in any order, and `liveWrites` orders them. The flags' text maps one to one onto `Flag` (`WatchCli.flags?`), and `status`'s overlap line uses `Topic.overlap`. With `flags?`, P2-022 also proves `Subscription.ofFlags?_canonical` (`ofFlags? fs = some sub → sub.canonical = true`), so that TheTrailerFlagsReadBack covers every subscription the parse makes and every printed trailer reads back; the review of the upgrade proved it against this row's definitions in about 45 lines (`propext` and `Quot.sound`), which `Topic.lean`'s budget did not hold. Today `parsedFlagsAreCanonical` checks it on one parse. #687 item 5 (the suite's split) stays with it.
- P2-021 (#570): `Render` prints `Subscription.flags` as text; `Kind.name` is the text of each kind.
- #712: `Run.done` still carries the conclusion as a `String`, which `Wake` reads through `Conclusion.ofText`. Typing it as a `Conclusion` in the checks reader (`Watch/Observe/Pulls.lean`), and moving the `.done "skipped"` comparisons of `Watch/View.lean` (`CheckRun.skipped`) and `Watch/View/Health.lean` (`rabbitSkipped`) onto it, goes with #712's items 5 (the checks reader, before P2-022's first live call) and 12 (`View.lean`'s `Checks.of`); no planned row edits `Pulls.lean`, and the small PR of #687 item 10 is on `Time.lean` and `Route.lean`. The root posts the line "type `Run.done` as `Conclusion`, in `Pulls.lean`, `View.lean` and `View/Health.lean`" on #712 (reshape).
- #687 items 25 and 29 (the rest), #712 item 12: they stay where they are (inputs).
- The split of `Wake.lean` (768): declined in this row, which may add no file. No planned row edits `Wake.lean`; P2-020 (#569), the first row that imports it, can split it if its files gain the new one. It stays with the owner (question 3).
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
1. Whether `Conclusion.passes_ofText` (a text passes exactly when it is `success`, `skipped` or `neutral`) becomes a named statement. AChangeIsAboutItsOwnKind and AHeadLineFailsOnANewFailure are stated against `Conclusion.passes` and do not pin it; today it is a plain theorem with `aCancelledOrUnseenConclusionFails`. A second candidate is the mirror of AHeadLineFailsOnANewFailure for `passed` (`.passed ∈ (Change.head ⟨p, b, some a⟩).kinds ↔` a listed check newly finished and passed), which AChangeIsAboutItsOwnKind states one way only (statements, wrong version 46). Either way is a statement change.
2. Whether `WriteRecord.live_iff` (a record is live in the two polls after it, and only then) and the order of `liveWrites` (`WriteRecord.inOrder_eq_mergeSort` with `mem_liveWrites`) become named statements. ARecordIsSpentTwoPollsLater bounds a record from above only, and no statement reads the order that `unassignThenAssignInOnePollIsQuiet` needs; today both are plain theorems with fixtures.
3. Whether `Wake.lean` (768, past 400 lines) splits, and how (modules). A split needs a file outside this row's `touches`.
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
7. Nine fixtures beyond the 18 the design names (fixtures), and cases added to the sketch's fixtures, at the upgrade and at the build (review of the upgrade). At the build, the first case of `aWordsAgentAndAPrOwnerOverlapOnWords` writes its words agent as `⟨{ words := true }, .repo⟩`, the same `Topic` as the sketch's `{ hears := { words := true } }` on one line, so that `Topic.lean` stays within its 320 lines.
8. The files have no doc comment. The `/no-comments` pass deleted the build's seven, the glossary of `Kind` and those of `WriteRecord`, `liveWrites`, `Conclusion`, `LineKinds`, `Change.lineKinds?` and `Refused.lineKind` (no-comments). The sketch's doc comments, the one of `Kind` that named `passingConclusions` among them, are not in the files.
9. `gate/watch-test.sh` is not in row 7a's Files column, nor in #568's, but the suite's audit case compares its `statements` list with the audit's output byte for byte, so without the 19 names the suite fails (as #712 item 8 recorded for row 5 and deviation 13 of P2-018 for row 6). The list gains the 19 names in the order the audit prints them (sorted by name, `auditedStatements`); the nine lines of the list that have a new name in their range are re-wrapped at 100 columns, 9 lines out and 17 in, and the other lines stay as they were. The comparison and every other line of the case are unchanged, which is the least change that keeps the case true. `touches` names it.
10. The budget of `Wake.lean` (modules), re-set at this upgrade, and the row's budget.
11. `WriteRecord.afterPoll` is `WriteRecord.pollsAtWrite` (ruling 12), so ARecordIsSpentTwoPollsLater reads `r.pollsAtWrite` (statements), `WriteRecord.live_iff` and the fixture helper `rootWrote` use the new name, and the wrong versions 15 to 17, 19, 20 and 72 edit lines with it.

### a later Mathlib refactor

`gate/` may import only `Init`, `Std`, `Lean` and `MitosGate`, at `70a9e6b` and still on `main` at `4abd63c` (`gateImports` in `gate/MitosGate/Imports.lean`, enforced by `lake exe mitos-gate imports`), so no Mathlib here. Lean's own library was searched first: the order of the live writes uses core's `List.mergeSort` lemmas through the bridge `WriteRecord.inOrder_eq_mergeSort`, so `WriteRecord.mem_inOrder` is `List.mem_mergeSort` and no membership lemma of the insertion sort is hand-written. The hand-written lemmas that a Mathlib lemma would replace, for #369:

- `WriteRecord.inOrder` with `WriteRecord.insert`, `precedes_trans`, `precedes_total`, `insert_append` and `inOrder_eq_mergeSort`: Mathlib's `List.insertionSort` (`Mathlib.Data.List.Sort`) is structurally recursive, so it reduces under `decide +kernel`, and Mathlib's `List.mergeSort_eq_insertionSort` is the bridge; with Mathlib, `inOrder` becomes `List.insertionSort` by `precedes` and the five go.
- `Kind.mem_every` and `kindsAreEightWithDistinctNames`: a derived `Fintype Kind` gives `Finset.mem_univ`; `Kind.every` would stay a list in a fixed order, for the flags' text.
- `Kinds.ofList_items`, `Kinds.items_ne_nil` and `Rides.ofKinds?_items` are about this row's own Bool records; with Mathlib, `Kinds` could be a `Finset Kind` and the round trip `Finset.sort` with `Finset.sort_toFinset`, a larger change than the lemmas it replaces.
- `Topic.catchAll_iff`, `finishedWhere_iff`, `Conclusion.passes_ofText`, `Change.kinds_head`, `finishedNew_iff`, `Change.lineKinds?_isSome_of_wakes`, `Names.mem_add`, `Names.mem_drop`, the four `applyWrites_*` lemmas (which unfold one write with core's `List.foldl_cons`), `explains_pull`, `mem_liveWrites`, `WriteRecord.live_iff` and `Listed.mem_all` are about this row's own definitions and have no Mathlib replacement.

## Done when
- [x] row 7a's Check column in `tasks/502-watch/PR-SEQUENCE.md` holds, and all `checks` pass locally, but `cheats` and `lake check`, which need `bwrap` (checks)
- [x] no `sorry`, no new axioms: `Watch.lean`'s audit ran and found a theorem for every statement, and `#print axioms` names only `propext`, `Classical.choice` and `Quot.sound` for the 19 (checks)
- [x] every wrong version fails `lake build` and the suite, and a decide fixture alone or, for three, a named statement (wrong versions)
- [x] run-log records written (ops/runs/: the planner's, the builder's and the PR owner's)
- [ ] `cheats` passes in CI, and the PR body carries the local error text
