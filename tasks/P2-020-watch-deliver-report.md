# tasks/P2-020-watch-deliver-report.md

phase: 2 (Watch track, #502; milestone 6)
goal: Each caller is told what changed since its acked mark through its own topic (the facts, which read no subscription and no app; the notes, which reach every caller; and the lens), and a batch counts only once its exact offer number is taken; the 25 statements on offers, acks, the facts, the notes and the lens are proved, the two EXPENSIVE ones by their proof plans.
statement: none locked. Named and audited in `gate/MitosGate/Watch.lean`: the 25 statements of `Watch/Deliver.lean` (statements), NoNewsStaysQuiet and EveryNotableChangeIsTold (both EXPENSIVE), TheCatchAllHearsEverything (the coverage statement), OwnerWordsWakeWhoeverHearsWords and AChangedTopicIsTold among them.
touches: gate/MitosGate/Watch/Deliver.lean (new: everything up to `waking`, plus `ConsumerState.last` and `Told.skipsWindow`, see deviations), gate/MitosGate/Watch.lean (the import, and two names in the audit's `predicates`), gate/watch-test.sh (the 25 names of the audit list), tasks/P2-020-watch-deliver-report.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, .github/, lakefile.toml, docs/process.md, `tasks/502-watch.md` and `tasks/502-watch/`, every existing gate/ module outside `touches` (`Watch/Wake.lean`, `Watch/Topic.lean`, `Watch/Shared.lean`, `Watch/Feed.lean`, `Watch/View.lean`, `Watch/KeyMap.lean`, `Watch/Voice.lean`, `Watch/Observe/`, `WatchCli.lean` and `CtorIdx.lean` among them: imported, never moved or edited), and every path outside `touches` (`tasks/502-watch.md`, must_not_touch)
checks: `lake build`, `lake exe mitos-gate imports`, `lake exe mitos-gate lock --check`, `lake exe mitos-lint-test`, `lake exe mitos-gate cheats` (locally since the row touches `gate/`; it needs `bwrap`), `bash gate/watch-test.sh`, `shellcheck -x gate/watch-test.sh`, `python3 -I .github/scripts/gate-tests.test.py`, `bash .claude/scripts/plan-tasks.test.sh`, `lake exe mitos-gate runlog --head ops/runs`; the Deliver decide fixtures; the results are under Design (checks)
budget: 20 iterations · 2h wall · 1.0M tokens (re-budgeted at the upgrade, see Design, budget; `tasks/502-watch.md` had 160 · 8h · 6.2M)
escalation: hint → automation → stronger model → pair → split → revisit statement (a statement that looks false gets its counterexample written here and goes to the owner)

## Context
- Plan row P2-020 in `plan/phase-2.md` (Watch track), issue [#569](https://github.com/kitimark/mitos/issues/569). It is PR 7b of `tasks/502-watch/PR-SEQUENCE.md` (Rows). Tracker [#502](https://github.com/kitimark/mitos/issues/502), milestone [Watch: one Lean waiter for GitHub (#502)](https://github.com/kitimark/mitos/milestone/6).
- Waited for: P2-019 ([#568](https://github.com/kitimark/mitos/issues/568)), whose PR [#756](https://github.com/kitimark/mitos/pull/756) merged on 30 November 2026 at 19:38 UTC as `f40e623`. The upgrade ran on that commit (revisit_when).
- Amendment 1 (`tasks/502-watch/AMENDMENT-1.md`, landed by PR 0b) changed this row: the report is `notes ++ lens (facts)`, the offer records the subscription as data only, and a changed topic is told once; 25 statements, was 17. The body of #569 still says 17 statements; this file, amendment 1 and row 7b of `PR-SEQUENCE.md` are right. The issue body is the root's to correct.
- Role: PR owner, hard (`opus`, `max` effort). The row touches `gate/`, so it is trust-critical: it also needs an `opus` verifier at `xhigh` or above, and the owner merges it.
- The design: `tasks/502-watch.md` (the Design block) and `tasks/502-watch/` (`DESIGN.md` with the owner's questions, `AMENDMENT-1.md`, `PR-SEQUENCE.md`, `HANDOVER.md`, `REVIEW-LOG.md` and `sketch/`). This file is the row's slice at build depth. Where it differs from those files, this file is right for this row, and Design (deviations) lists each difference.
- The Architect's upgrade (P2-020-planner-1) wrote the Lean of the slice on the real paths: every body, the 25 statements proved, 44 plain theorems, 31 decide fixtures, and the 25 new names in the suite's audit list. It ran 77 wrong versions, each alone, and an equivalent rewrite (wrong versions). The PR owner carries that commit: it rebases onto `main`, runs the checks again, opens the PR and answers the reviews.
- The builder (P2-020-builder-1) took the two pre-PR reviews of that commit (review of the upgrade): three fixtures and new cases in eleven more, 26 more wrong versions (78 to 103, every one caught by a fixture), the corrected threat model, and the checks run again on its commit. No definition, statement or plain theorem changed.
- A fresh builder (P2-020-builder-2) closed what two hunters found against that commit, `4fc199d` (the hunters on the upgrade): seven plain theorems, four fixtures and new cases in 17 more, two plain theorems restated, and 52 more wrong versions (104 to 155): the hunters' 37 survivors, and 15 more that a sweep of all 372 of the hunters' edits found with every characterizing theorem proved by `sorry`. Each is now caught by a decide fixture even then. No definition and no statement changed.

## Design
PR 7b's slice of `tasks/502-watch.md`; its row in `tasks/502-watch/PR-SEQUENCE.md` sets the files, the gate and the check.
depth: build. The slice type-checks with the repository's toolchain (Lean v4.36.0, the version `main` pins) on `main` at `f40e623`: `lake build` passes with the files below. Every body is written. The 25 statements, 51 plain theorems and 38 decide fixtures are proved with no `sorry`, and the audit lists 102 names (77 of P2-013 to P2-019, 25 of this row). The audit's check of compiled code, which P2-019 added, walks every new declaration and refuses none (threat_model).
revisit_when: settled. #756 (P2-019) merged on 30 November 2026 at 19:38 UTC; the upgrade ran on `main` at that merge, `f40e623`. The PR owner rebased it onto `main` at `4304921`, 36 commits later, with no conflict and the same patch (`git patch-id --verbatim`): none of those commits touches a `Watch` module, `Watch.lean`, `gate/watch-test.sh`, `gate/MitosGate/Imports.lean`, `tasks/502-watch.md` or `tasks/502-watch/`, and `docs/process.md` changed only its rules for a PR's local review. Every check ran again there (checks). Question 11 (`peers` off by default) is read as yes, as P2-019 read it (the owner's "ok, follow your recommendation." on #583, 28 November 2026). What this row reads from P2-013 to P2-019, for whoever changes one of these later: `Land.Pr`; `Epoch`, `PollerTime`, `Excerpt`, `Post` (`thread`, `speaker`), `Speaker`, `Place`, `Post.of` (Voice); `ClosedPull`, `Refused` (`kind`, `thread`), `ItemKind`, `Author`, `PullFacts` (Observe); `KeyMap.diff`, `KeyMap.Equiv`, `diffNamesEveryChange`, `diffNamesOnlyChanges` (KeyMap); `View`, `View.diff`, `View.Equiv`, `Change`, `Delta`, `HeadFacts`, `Checks`, `Health`, `Began` (View); `Fact`, `Entry`, `Feed`, `FeedMark`, `Feed.newFor`, `Feed.gap`, `Feed.floor` (Feed); `Shared` (`gen`, `polls`, `view`, `feed`, `failStreak`, `lastOk`, `lastError`), `Shared.Inv` (Shared); `Kind`, `Kinds.has`, `Kinds.everyButPeers`, `Rides.has`, `Rides.byDefault`, `Scope.covers`, `Topic`, `Topic.catchAll` with `Topic.catchAll_iff`, `Subscription`, `Consumer` (Topic); `PostRecord`, `WriteRecord`, `Write`, `liveWrites`, `quiet`, `explains`, `explainsClose`, `Change.wakes`, `Change.leaves` with `Change.leaves_eq_some_iff`, `Change.pr?`, `Change.kinds` with `Change.kinds_eq` and `Change.kinds_head`, `Change.lineKinds?_isSome_of_wakes`, `Post.kind`, `Author.kind`, `Refused.lineKind`, `Tier`, `Scope.coversChange` with `Scope.coversChange_iff`, the statements FinishedCheckWakes and TypedWordsAreNeverQuiet, and the fixtures `ownPull`, `outsidePullFacts`, `pullChange`, `rootWrote` and `aClaudeAppPost` (Wake); the fixtures `s0`, `tNow`, `ownerSaid`, `stillRefused`, `shaA`, `shaB` and `greenGate`; and the audit of `Watch.lean`.
reuse: the layouts of `LandAnswer` and `CheatsSlot` (`tasks/502-watch.md`, modules); P2-017's `diffNamesEveryChange` and `diffNamesOnlyChanges` (KeyMap); P2-019's `liveWrites`, `quiet`, `explains`, `explainsClose`, `Change.kinds_eq`, `Change.kinds_head`, `Change.leaves_eq_some_iff`, `Change.lineKinds?_isSome_of_wakes`, `Scope.coversChange_iff`, `Topic.catchAll_iff`, FinishedCheckWakes and TypedWordsAreNeverQuiet (Wake, Topic); the fixtures of Feed, Shared, View and Wake that revisit_when lists; and the audit of `Watch.lean`, whose `predicates` gain two names.
library: Lean core only. `gate/` may import only `Init`, `Std`, `Lean` and `MitosGate` (`gateImports` in `gate/MitosGate/Imports.lean`, the same on `main` at `4304921`), so Mathlib and Batteries are closed to every file of this row, and the row adds no library import: `Watch/Deliver.lean` imports `MitosGate.Watch.Wake` only, and `Watch.lean` adds `MitosGate.Watch.Deliver`. The definitions use core's `List.filter`, `List.filterMap`, `List.map`, `List.any`, `List.all`, `List.length`, `Option.or`, `Option.map`, `Option.getD` and `Option.all`. The proofs use these core lemmas, all from `Init`: `List.mem_append`, `List.mem_append_left`, `List.mem_append_right`, `List.mem_filter`, `List.mem_filterMap`, `List.mem_map`, `List.mem_ite_nil_left`, `List.mem_ite_nil_right`, `List.not_mem_nil`, `List.eq_nil_iff_forall_not_mem`, `List.exists_mem_of_ne_nil`, `List.any_eq_true`, `List.all_eq_true`, `List.any_nil`, `List.filter_cons`, `List.filter_nil`, `List.map_nil`, `List.append_nil`, `Option.ne_none_iff_exists'`, `forall₂_congr` and the `Bool` simp lemmas (`Bool.and_eq_true` and `Bool.not_eq_true'` among them); `ConsumerState.repeat_offer` and the fixture `anOfferIgnoredSixTimesWakesOnce` use core's `Nat.repeat`, and `everyNewsWakesTheWaiter` core's `List.replicate`. One own definition is kept where core has one: `hiddenBy` counts with `(fs.filter p).length`, which is core's `List.countP` by `List.countP_eq_length_filter`; the sketch writes it so, it reduces under `decide +kernel` either way, and `hiddenBy_eq` states it on every input (a cons step) the same way `List.countP_cons` would. No hand-written lemma restates a core lemma: every plain theorem is about this row's own definitions or the earlier rows' (a later Mathlib refactor). Refactor-first rows this row waits for: none.

### modules

| File | The one topic it owns | Lines as built | Budget for this row | Layout copies |
|---|---|---|---|---|
| `gate/MitosGate/Watch/Deliver.lean` | what each caller is told: marks, offers and acks, the facts, the notes, the lens and the report, `waking`, and what skips the window | 1511: 210 of definitions, 132 of statements, 625 of proofs and plain theorems, 544 of fixtures (`namespace Fixture` from line 968) | 1520 | `LandAnswer` and `CheatsSlot` (`tasks/502-watch.md`, modules) |
| `gate/MitosGate/Watch.lean` | imports of the pure modules and their audit | 104 (102 before the row: the import and one line of `predicates`) | 105 (P2-019's) | `Snapshot.lean` |
| `gate/watch-test.sh` | the suite; this row adds the 25 audited names | 699 (693 before the row) | 700 (P2-019's; P2-021 re-budgets it, deferrals) | `gate/speech-test.sh` |

`tasks/502-watch.md` budgets `Deliver.lean` at 960 for rows 7b and 7c together, and plans its split into `Deliver/Report.lean` (the facts, notes, lens and report, offer and ack, what is told) and `Deliver/Move.lean` (the cut, `Moment`, `nextMove`) when it passes 600 lines, "with row 7b or 7c", the Architect budgeting each half at that upgrade. This row is exactly the Report half, at 1511 of a new 1520: 342 lines of definitions and statements (the sketch's part was 270 with stubs), and 1169 of checks, the proofs, the 51 plain theorems that state each in-scope function on every input (#759), and the 38 fixtures. The hunters on the upgrade took it from 1337 to 1511 (174 lines of checks, no definition). Each one is a check, so a larger file is the right trade, as P2-019 recorded for `Wake.lean`. The split itself is not done here: `Deliver/Report.lean` is not in `touches`, so the file keeps its planned name, and row 7c (P2-021, #570), whose files name the split, moves it (deviation 7; owner_decisions). `Watch.lean` and the suite stay within the budgets P2-019 set.

### types

As built, in `Watch/Deliver.lean` (the bodies are in the file; the signatures below are exact):

```lean
structure Mark where gen : String; view : View; feed : FeedMark; toldDown : Bool  -- DecidableEq
Mark.poll       : Mark → Nat                              -- .after p => p, .since _ => 0
Mark.fresh      : (gen : String) → (since : Epoch) → Mark -- ⟨gen, {}, .since since, false⟩
Mark.fits       : Mark → Shared → Bool                    -- same gen, poll ≤ s.polls
Mark.base       : Mark → Shared → Mark                    -- new: a mark that does not fit reads as
                                                          --   Mark.fresh s.gen s.feed.floor
inductive Pending | nothing | offered (number : Nat) (mark : Mark) (repeats : Nat) (sub : Subscription)
structure ConsumerState where acked : Mark; under : Subscription; pending : Pending; offers : Nat
ConsumerState.fresh : (acked : Mark) → Subscription → (base : Nat) → ConsumerState
ConsumerState.last  : ConsumerState → Subscription        -- the pending offer's, else `under`
ConsumerState.ack   : ConsumerState → (seen : Option Nat) → ConsumerState   -- the exact number only
downAfter       : Nat := 5
Shared.mark     : Shared → Mark                           -- ⟨gen, view, .after polls, 5 ≤ failStreak⟩
Pending.repeats : Pending → Nat                           -- new: .offered _ _ r _ => r + 1, .nothing => 0
ConsumerState.offer : ConsumerState → Shared → Subscription → ConsumerState
inductive Note  | reset | gap | down (polls : Nat) (since : PollerTime) (why : Excerpt) | up
                | redelivering (number repeats : Nat) | newTopic (was now : Topic) (hidden : Nat)
inductive ToldItem | change (c : Change) | post (p : Post) | closed (c : ClosedPull)
                   | gone (pr : Pr) (author : Author) | refused (x : Refused) | note (n : Note)
structure Told where item : ToldItem; tier : Tier; wakes : Bool
Told.isNote     : Told → Bool
Note.told       : Note → (wakes : Bool) → Told            -- ⟨.note n, .owned, wakes⟩
structure Records where posts : List PostRecord; writes : List WriteRecord
newClose        : Shared → Mark → ClosedPull → Prop       -- a predicate (audit: predicates)
inductive Subject | caller | kinds (ks : List Kind)
ToldItem.subject : (app : String) → ToldItem → Subject    -- the one place that sorts items into kinds
Scope.coversItem : Scope → ToldItem → Bool
Subscription.tells Subscription.holds : Subscription → (app : String) → ToldItem → Bool
Subscription.lens : Subscription → (app : String) → List Told → List Told
hiddenBy        : (app : String) → (was now : Topic) → List Told → Nat
Author.tier     : Author → Tier                           -- new
Change.tier     : Change → Tier                           -- new: a pull's author (after, else before)
Entry.closed?   : Entry → Option ClosedPull               -- new
Entry.told      : List PostRecord → List Write → Entry → Option Told           -- new
Change.told     : List Write → (closes : List ClosedPull) → Change → Option Told -- new
facts           : Records → (acked : Mark) → Shared → List Told
notes           : (was now : Topic) → (hidden : Nat) → (acked : Mark) → Pending → Shared → List Told
report          : Consumer → Subscription → Records → (was : Topic) → (acked : Mark) → Pending
                  → Shared → List Told
Pending.wakeFrom : (was : Topic) → (acked : Mark) → Pending → Topic × Mark × Pending  -- new (reshape)
waking          : Consumer → Subscription → Records → Topic → Mark → Pending → Shared → Bool
Told.skipsWindow : Told → Bool
Shared.noNewsSince : Mark → Shared → Prop                 -- a predicate (audit: predicates)
```

How the bodies read, where the sketch had `panic!` or left a rule unnamed:
- `facts rec acked s`: with `m := acked.base s` and `ws := liveWrites s.gen m.poll rec.writes`, the view diff from `m.view` mapped by `Change.told ws closes` (the closes are the new entries' `Entry.closed?`), then the new entries `s.feed.newFor m.feed` mapped by `Entry.told rec.posts ws`. A change that stays (`leaves = none`) is told when it wakes and `explains ws` does not explain it, at `Change.tier`. A pull that left (`.pull ⟨p, some b, none⟩`) is told as `.gone p b.author` at `b.author.tier` only when no new close names `p`; otherwise the close tells it (OneItemPerClose). A post is told unless `quiet`, at tier `words`; a close unless `explainsClose ws`, at its author's tier; a refused item always, at tier `words`. Every fact wakes.
- `notes was now hidden acked pending s`, with `m := acked.base s`, in this order: `reset` when `acked` does not fit; `gap` when `s.feed.gap m.feed`; `down s.failStreak s.lastOk s.lastError` when `m.toldDown` is false and `downAfter ≤ s.failStreak`; `up` when `m.toldDown` is true and the streak is below `downAfter`; `redelivering n r` when `pending` is `.offered n _ r _`, waking only when `r = 0`; `newTopic was now hidden` when `was ≠ now`. Each at tier `owned`. A mark that does not fit has `toldDown` false on its base, so a reset tells `down` again when GitHub is still down.
- `waking` reads `pending.wakeFrom was acked`: a replay that was itself not taken (`.offered _ m (r + 1) t`) wakes only for what is new since that offer, under the topic it was made under, `(t.topic, m, .nothing)`; anything else is read as given.

### statements

The 25, word for word as built and audited, with the two predicates they use. Only EveryNotableChangeIsTold and ANewCloseIsToldUnlessItsWriterRecordedIt differ from the sketch: `liveWrites rec s acked` became `liveWrites s.gen acked.poll rec.writes` (#754 item 3; deviation 3).

```lean
def newClose (s : Shared) (acked : Mark) (cl : ClosedPull) : Prop :=
  ∃ e ∈ s.feed.newFor acked.feed, e.fact = .closed cl

def AckOnlyTakesTheOffer : Prop :=
  ∀ (c : ConsumerState) seen, (c.ack seen).acked = c.acked ∨
    ∃ n m r t, c.pending = .offered n m r t ∧ (c.ack seen).acked = m

def AckNeedsTheNumber : Prop :=
  ∀ (c : ConsumerState) n m r t, c.pending = .offered n m r t →
    (c.ack none) = c ∧ ∀ k, k ≠ n → c.ack (some k) = c

def AnUntakenOfferIsReplayed : Prop :=
  ∀ was now hidden acked n m t (s : Shared),
    ∃ u ∈ notes was now hidden acked (.offered n m 0 t) s, u.item = .note (.redelivering n 0) ∧
      u.wakes = true

def Shared.noNewsSince (m : Mark) (s : Shared) : Prop :=
  m.fits s = true ∧ m.view.Equiv s.view ∧
    (∃ p, m.feed = .after p ∧ ∀ e ∈ s.feed.entries, e.poll ≤ p) ∧
    s.feed.gap m.feed = false ∧ m.toldDown = decide (downAfter ≤ s.failStreak)

def NoNewsStaysQuiet : Prop :=
  ∀ c sub rec (s : Shared) (m : Mark), s.noNewsSince m →
    report c sub rec sub.topic m .nothing s = []

def AnAckedOfferHasNothingNew : Prop :=
  ∀ c sub rec (s : Shared), s.Inv → report c sub rec sub.topic s.mark .nothing s = []

def IgnoredTrailerReplaysOnce : Prop :=
  ∀ c (sub t : Subscription) rec was acked n m r (s : Shared), 1 ≤ r → t.topic = sub.topic →
    s.noNewsSince m → waking c sub rec was acked (.offered n m r t) s = false

def TypedWordsAreTold : Prop :=
  ∀ rec acked (s : Shared) (e : Entry) (p : Post), acked.fits s = true →
    e ∈ s.feed.newFor acked.feed → e.fact = .post p → p.speaker = .typed →
    ∃ t ∈ facts rec acked s, t.item = .post p ∧ t.tier = .words ∧ t.wakes = true

def ANonQuietPostIsTold : Prop :=
  ∀ rec acked (s : Shared) (e : Entry) (p : Post), acked.fits s = true →
    e ∈ s.feed.newFor acked.feed → e.fact = .post p → quiet rec.posts p = false →
    ∃ t ∈ facts rec acked s, t.item = .post p ∧ t.tier = .words ∧ t.wakes = true

def EveryNotableChangeIsTold : Prop :=
  ∀ rec acked (s : Shared) (ch : Change), acked.fits s = true →
    ch ∈ View.diff acked.view s.view → ch.wakes = true →
    explains (liveWrites s.gen acked.poll rec.writes) ch = false →
    (∀ cl, ch.leaves = some cl.number → newClose s acked cl →
      explainsClose (liveWrites s.gen acked.poll rec.writes) cl = false) →
    ∃ t ∈ facts rec acked s, t.wakes = true ∧
      (t.item = .change ch ∨
        (∃ cl, t.item = .closed cl ∧ ch.leaves = some cl.number ∧ newClose s acked cl) ∨
        (∃ p a, t.item = .gone p a ∧ ch.leaves = some p ∧ [a.kind] = ch.kinds))

def ANewCloseIsToldUnlessItsWriterRecordedIt : Prop :=
  ∀ rec acked (s : Shared) (cl : ClosedPull), acked.fits s = true →
    newClose s acked cl → explainsClose (liveWrites s.gen acked.poll rec.writes) cl = false →
    ∃ t ∈ facts rec acked s, t.item = .closed cl ∧ t.wakes = true

def OneItemPerClose : Prop :=
  ∀ rec acked (s : Shared) (cl : ClosedPull),
    (∃ t ∈ facts rec acked s, t.item = .closed cl) →
    (∀ a, ∀ t ∈ facts rec acked s, t.item ≠ .gone cl.number a) ∧
    ∀ d : Delta Pr PullFacts, d.key = cl.number → d.after = none →
      ∀ t ∈ facts rec acked s, t.item ≠ .change (.pull d)

def ARefusedItemIsTold : Prop :=
  ∀ rec acked (s : Shared) (e : Entry) (x : Refused) seen, acked.fits s = true →
    e ∈ s.feed.newFor acked.feed → e.fact = .refused x seen →
    ∃ t ∈ facts rec acked s, t.item = .refused x ∧ t.tier = .words ∧ t.wakes = true

def AFreshConsumerHearsFinishedChecks : Prop :=
  ∀ rec (s : Shared) since (p : Pr) (h : HeadFacts) n r,
    s.view.heads.get? p = some h → h.checks.get n = some (.done r) →
    ∃ t ∈ facts rec (Mark.fresh s.gen since) s, ∃ d, t.item = .change (.head d) ∧
      d.key = p ∧ t.wakes = true

def EveryFactWakes : Prop :=
  ∀ rec acked (s : Shared), ∀ t ∈ facts rec acked s, t.wakes = true ∧ t.isNote = false

def NotesAreNotes : Prop :=
  ∀ was now hidden acked pending (s : Shared), ∀ t ∈ notes was now hidden acked pending s,
    t.isNote = true

def GapIsNeverSilent : Prop :=
  ∀ was now hidden acked pending (s : Shared), acked.fits s = true →
    s.feed.gap acked.feed = true →
    ∃ t ∈ notes was now hidden acked pending s, t.item = .note .gap ∧ t.wakes = true

def ResetIsNeverSilent : Prop :=
  ∀ was now hidden acked pending (s : Shared), acked.fits s = false →
    ∃ t ∈ notes was now hidden acked pending s, t.item = .note .reset ∧ t.wakes = true

def AFailingGitHubIsTold : Prop :=
  ∀ was now hidden acked pending (s : Shared), acked.toldDown = false →
    downAfter ≤ s.failStreak →
    ∃ t ∈ notes was now hidden acked pending s, (∃ k e w, t.item = .note (.down k e w)) ∧
      t.wakes = true

def AChangedTopicIsTold : Prop :=
  ∀ (was now : Topic) hidden acked pending (s : Shared), was ≠ now →
    ∃ t ∈ notes was now hidden acked pending s, t.item = .note (.newTopic was now hidden) ∧
      t.wakes = true

def EveryNoteIsReported : Prop :=
  ∀ c (sub : Subscription) rec was acked pending (s : Shared),
    ∀ t ∈ notes was sub.topic (hiddenBy c.app was sub.topic (facts rec acked s)) acked pending s,
      t ∈ report c sub rec was acked pending s

def TheLensOnlyDropsOrHolds : Prop :=
  ∀ (sub : Subscription) app ts, ∀ u ∈ sub.lens app ts,
    ∃ t ∈ ts, sub.tells app t.item = true ∧
      u = { t with wakes := t.wakes && !sub.holds app t.item }

def WhatIsToldPassesTheLens : Prop :=
  ∀ (sub : Subscription) app (ts : List Told), ∀ t ∈ ts, sub.tells app t.item = true →
    { t with wakes := t.wakes && !sub.holds app t.item } ∈ sub.lens app ts

def ASubscriberHearsOnlyItsTopics : Prop :=
  ∀ (c : Consumer) (sub : Subscription) rec was acked pending (s : Shared),
    ∀ t ∈ report c sub rec was acked pending s, sub.tells c.app t.item = true

def TheCatchAllHearsEverything : Prop :=
  ∀ (c : Consumer) (sub : Subscription) rec was acked pending (s : Shared),
    sub.topic.catchAll = true →
    ∀ t ∈ facts rec acked s, t.item.subject c.app ≠ .kinds [.peers] →
      ∃ u ∈ report c sub rec was acked pending s, u.item = t.item ∧ u.tier = t.tier ∧
        u.wakes = (t.wakes && !sub.holds c.app t.item)

def OwnerWordsWakeWhoeverHearsWords : Prop :=
  ∀ (c : Consumer) (sub : Subscription) rec was acked pending (s : Shared) (e : Entry) (p : Post),
    acked.fits s = true → e ∈ s.feed.newFor acked.feed → e.fact = .post p →
    p.kind c.app = .words → quiet rec.posts p = false →
    sub.topic.hears.words = true → sub.topic.on.covers p.thread = true →
    ∃ t ∈ report c sub rec was acked pending s, t.item = .post p ∧ t.tier = .words ∧ t.wakes = true
```

Their proofs, in the file after the statements: the two EXPENSIVE ones by their plans. NoNewsStaysQuiet: under `noNewsSince` the base is the mark itself (`Mark.base_of_fits`), the view diff is empty (`View.diff_eq_nil_of_equiv`, from P2-017's `diffNamesOnlyChanges`), no entry is past the mark's poll, so `facts` is empty (`mem_facts`), and `mem_notes` leaves no note when the topic is the same and nothing is pending. EveryNotableChangeIsTold: P2-017's `diffNamesEveryChange` keeps the change in the diff from the base, and `Change.told_eq_some_iff` gives the three cases (told as itself; a left pull told as `gone`; or its new close told, by ANewCloseIsToldUnlessItsWriterRecordedIt). AnAckedOfferHasNothingNew is NoNewsStaysQuiet at `s.mark` under `Shared.Inv`; IgnoredTrailerReplaysOnce is NoNewsStaysQuiet through `Pending.wakeFrom`; AFreshConsumerHearsFinishedChecks uses P2-019's FinishedCheckWakes; TypedWordsAreTold uses TypedWordsAreNeverQuiet; TheCatchAllHearsEverything uses `Topic.catchAll_iff` and `facts_subject` (every fact's kinds are not `[]` and hold no `peers` but a post's).

### threat_model

In scope, each with the theorem that states its result on every input (#759): an equation or an iff for each case, so it fixes the function's value on every input. Each of the 155 wrong versions in the table of wrong versions changes one of these functions and fails at least one decide fixture, so the function's value changed at one input, and its characterizing theorem is then false, not only its proof. A decide fixture reads no theorem, so each also fails with every characterizing theorem proved by `sorry` (the hunters on the upgrade, the sweep). The one exception is the order of the notes, which no theorem states (out of scope): `mem_notes` and `notes_nodup` fix the notes up to their order, and `theNotesComeInOneOrder` pins the order (wrong versions 70 and 101 to 103).

| Function | Characterizing theorem |
|---|---|
| `Mark.poll` | `Mark.poll_eq` |
| `Mark.fresh` | `Mark.fresh_eq` (and `Mark.fresh_fits`) |
| `Mark.fits` | `Mark.fits_iff` |
| `Mark.base` | `Mark.base_of_fits` and `Mark.base_of_not_fits` (and `Mark.base_toldDown`) |
| `ConsumerState.fresh` | `ConsumerState.fresh_eq` |
| `ConsumerState.last` | `ConsumerState.last_eq` |
| `ConsumerState.ack` | `ConsumerState.ack_iff`, `ConsumerState.ack_of_nothing` (with nothing pending, an ack changes nothing) and `ConsumerState.ack_offers` (no ack moves the offer count) (with AckOnlyTakesTheOffer and AckNeedsTheNumber) |
| `Shared.mark` | `Shared.mark_eq` |
| `Pending.repeats` | `Pending.repeats_eq` (and `ConsumerState.repeat_offer`) |
| `ConsumerState.offer` | `ConsumerState.offer_eq`, `ConsumerState.offer_marks` (whatever was pending, an offer marks the state it is made at, under the subscription it is made with) and `ConsumerState.repeat_offer` (the k-th offer in a row with nothing taken counts k − 1 replays) |
| `Told.isNote` | `Told.isNote_iff` |
| `Note.told` | `Note.told_eq` |
| `ToldItem.subject` | `ToldItem.subject_eq` |
| `Scope.coversItem` | `Scope.coversItem_repo` and `Scope.coversItem_items` |
| `Subscription.tells` | `Subscription.tells_iff` |
| `Subscription.holds` | `Subscription.holds_iff` |
| `Subscription.lens` | `Subscription.lens_eq` and `mem_lens` (with TheLensOnlyDropsOrHolds and WhatIsToldPassesTheLens) |
| `hiddenBy` | `hiddenBy_eq` |
| `Author.tier` | `Author.tier_eq` |
| `Change.tier` | `Change.tier_eq` |
| `Entry.closed?` | `Entry.closed?_eq_some_iff` |
| `Entry.told` | `Entry.told_eq_some_iff` |
| `Change.told` | `Change.told_eq_some_iff` (with `Change.told_of_stays`) |
| `facts` | `mem_facts` (and `facts_eq`, its definition) |
| `notes` | `mem_notes` (which notes, each with its tier and wake, written out, not through `Note.told`) and `notes_nodup` (each once) |
| `report` | `mem_report` (an item is a note or a fact the topic tells, through the lens) and `report_eq` (its definition, `notes ++ lens`), with `aFactTheTopicTellsIsReported` (every fact the topic tells is reported, for every topic), EveryNoteIsReported, ASubscriberHearsOnlyItsTopics and TheCatchAllHearsEverything |
| `Pending.wakeFrom` | `Pending.wakeFrom_eq` |
| `waking` | `waking_nothing_iff` (with nothing pending, a wait wakes exactly when a reset, a gap, `down`, `up` or a new topic is told, or a fact passes the lens and does not ride) and `waking_eq` (a first replay wakes; a later one wakes as a wait from that offer's mark under its topic) |
| `Told.skipsWindow` | `Told.skipsWindow_iff` |

Out of scope, closed list, each with its reason:
- The callers of this row's functions: `cut`, `Moment.of`, `nextMove` and `finish` (P2-021, #570), and the store's codec of `ConsumerState`, `own`, `wait` and `status` (P2-022, #571). They are not written yet; their rows' threat models name them.
- Every function of P2-013 to P2-019 that revisit_when lists ("What this row reads from P2-013 to P2-019"), and no other. Their rows characterize them, and this row changes none. This row's fixtures still read three of them where an input asked (#726 items 14, 15 and 19; #754 items 14 and 15).
- The order and multiplicity of the notes, of `facts` and of `report`. `mem_notes`, `mem_facts` and `mem_lens` state which items there are, and `notes_nodup` that each note comes once; the order is the text of `notes`, `facts` and `report`, which `facts_eq` and `report_eq` restate and the exact-list fixtures pin, and which the cut and the lines read (P2-021). `theNotesComeInOneOrder` pins the order of every two notes that can meet, in three cases: reset, down, a replay and a new topic; gap, down, a replay and a new topic; gap, up, a replay and a new topic. Reset and gap cannot meet (a mark that does not fit reads from the feed's floor, which `Feed.gap` never calls a gap), nor reset and up (the base of a reset has told no `down`), nor down and up.
- `downAfter`, a constant of the design (5). AFailingGitHubIsTold is stated over it, and `aFailingGitHubIsToldOnceAndItsReturnOnce` pins 4 and 5.
- The text of a statement, with the two predicates the statements read, `newClose` and `Shared.noNewsSince` (both in the audit's `predicates`): the Watch statements have no lock, so a statement weakened together with its proof builds (#754 item 18, the owner's). The proof of AnAckedOfferHasNothingNew builds a `noNewsSince` for `s.mark` under `Shared.Inv`, so the hypothesis of NoNewsStaysQuiet and IgnoredTrailerReplaysOnce can hold. The hunters on the upgrade built twelve such weakenings, each with its proof unchanged: a wake conjunct made `t.wakes = t.wakes` (or `u.wakes = u.wakes`, or `c.ack (some k) = c.ack (some k)`) in AckNeedsTheNumber, EveryFactWakes, GapIsNeverSilent, ResetIsNeverSilent, AChangedTopicIsTold, EveryNotableChangeIsTold, AFreshConsumerHearsFinishedChecks, OwnerWordsWakeWhoeverHearsWords, TheCatchAllHearsEverything, ANewCloseIsToldUnlessItsWriterRecordedIt and AnUntakenOfferIsReplayed (the last found by the sweep), and `noNewsSince` with `View.Equiv` made `=`. They stay out of scope: each makes a statement say less and changes no function. What those statements say of `facts`, `notes`, `report`, `ConsumerState.ack` and `waking` is still fixed by the table's theorems (`Entry.told_eq_some_iff`, `Change.told_eq_some_iff`, `mem_facts`, `mem_notes`, `mem_lens`, `mem_report`, `ConsumerState.ack_iff`, `waking_nothing_iff`) and by the fixtures, so a weakened statement lets no wrong version of a function through; and a lock on the Watch statements is the owner's call (#754 item 18).
- A metaprogram in a Watch module that edits the environment or the compiler (#754 item 21, the owner's). This row adds none: no `run_cmd`, `#eval`, `elab`, `macro`, `initialize` or `set_option`.

Compiled code: the class of a declaration whose compiled code is not its definition is covered by the Watch audit in `gate/MitosGate/Watch.lean`, which walks every constant a `MitosGate.Watch` declaration uses and refuses `unsafe`, `implemented_by`, `extern`, the body of a `partial` definition, a hand-written `_unsafe_rec`, and `init`, `builtin_init`, `initialize` and `builtin_initialize` code; it also walks the code a `csimp` theorem swaps in and refuses such a theorem that rests on any axiom but `propext`, `Classical.choice` and `Quot.sound` (P2-019, compiled code; #754 items 20 and 22). A metaprogram that edits the environment is out of scope (item 6 above). This row adds none of these, `Watch.lean` imports `Deliver`, and the audit passed in the build (checks).

### plain theorems

51, all in `Deliver.lean` before `namespace Fixture`. The 44 that the threat model's table names, seven of them added by the hunters on the upgrade (`ConsumerState.ack_of_nothing`, `ConsumerState.ack_offers`, `ConsumerState.offer_marks`, `ConsumerState.repeat_offer`, `mem_report`, `aFactTheTopicTellsIsReported` and `waking_nothing_iff`), and these, which the statements' proofs use or which close a question:
- `View.diff_eq_nil_of_equiv` (for NoNewsStaysQuiet).
- `Change.peers_not_mem_kinds`, `Change.kinds_ne_nil_of_wakes`, `Author.kind_ne_peers`, `Refused.lineKind_ne_peers` and `facts_subject`: every fact has kinds, and only a post can be `peers` (for TheCatchAllHearsEverything).
- `aRefusedItemReachesWhoeverHearsItsKind`: a refused item in the feed reaches every caller whose topic hears its kind on its thread (a refused item with no thread is on every scope), at tier `words`, waking unless its kind rides. This is the plain theorem in place of a conjunct on OwnerWordsWakeWhoeverHearsWords (ruling 8).

None changes a definition. Each was checked against a wrong version (wrong versions). The statements' proofs that read `report` (EveryNoteIsReported, ASubscriberHearsOnlyItsTopics, TheCatchAllHearsEverything and OwnerWordsWakeWhoeverHearsWords) and `aRefusedItemReachesWhoeverHearsItsKind` go through `mem_report` and `aFactTheTopicTellsIsReported`, so those two are not only named by the table.

### fixtures

Decide fixtures, all in `namespace Fixture` of `Watch/Deliver.lean`, all proved by `decide +kernel` over closed terms (no `decide` over a range, so no bound to state; no `set_option`, so `maxHeartbeats` and `maxRecDepth` are the defaults), and audited (the audit asks for at least one). 38. The 13 that `tasks/502-watch.md` (fixtures) and row 7b's Check column name are among them; the other 25 answer an input, a wrong version, the review of the upgrade or the hunters on the upgrade.

- On the lens (the five of the sketch, unchanged): `aFailuresAgentHearsOnlyTheRedCheck`, `aRidingFailureIsToldAndDoesNotWake`, `anotherItemIsDropped`, `aGreenGateBesideARedCheckWakesTheRidingRoot`, `aNarrowedRootCountsWhatItHides`. `anOwnerComment` is built from Feed's `ownerSaid` with `Post.of`, as `tasks/502-watch.md` says.
- On `report` (named by the design): `aMissingSeenReplaysOnce` (an offer not taken is replayed once, waking; the second replay does not wake), `aStaleSeenIsIgnored` (a number that is not the pending offer acks nothing; the exact one takes it, and then nothing is new), `aGapSaysSo` (a mark behind the pruned poll hears one `gap`, at tier `owned`), `aMarkAheadOfTheStateResets` (a mark ahead, or of another generation: `reset`, then the facts from the floor), `aFreshPrOwnerHearsItsGreenGate` (`--on 7` hears pull 7 and its green gate, not pull 8; the tiers), `ownMergeReadInOnePollIsQuiet` (the root's recorded merge, with the pull and its close read in one poll, tells the root and Codex nothing; without the record, or with a `close` record for a merge, one `closed` item).
- On the topic (named by the design): `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses` (one `newTopic` note counting the red check the narrower topic hides; once that batch is taken, the old flags are told a `newTopic` note and not the red check).
- From the inputs: `aSinceMarkHearsAGapOnlyPastTheWindow` (#726 item 14: the edge `tNow - 86400` is no gap, one second earlier is, and no cursor is none), `aSinceMarkReadsRefusedItemsAndClosesByTheirTime` (#726 item 15), `aPullClosedTwiceIsToldTwice` (#726 item 19), `aSinceMarkSpendsNoRecord` (#754 item 14: at the acked poll 0 of a `since` mark every record of the generation is live), `twoRecordsWithOneKeyKeepTheirOrder` (#754 item 15: two records with one `(pollsAtWrite, seq)` keep their input order, and the order decides whether a label change is explained), `anUnreadablePostWakesWhoeverHearsWords` (ruling 8: the root, a riding root, a words agent and a PR owner on its thread are told and woken; a PR owner on another pull is not, unless the item has no thread; a failures agent never), `aRecordedAssignIsQuietInTheReport` (the echo at report level: a live record of the root's assign quiets it for every caller; a spent record or one of another generation does not), `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` (question 11 at report level).
- From the wrong versions: `anOutsidePullIsToldAtItsTierAndRides`, `aPullThatLeftIsToldOnceByItsKindAndTier`, `anUnreadableCloseIsPullsAndAnUnreadableOpenPullIsOutside`, `aStaleRunIsAnAlarmForTheCatchAll`, `aRidingKindHoldsOnlyWhatTheTopicHears`, `onlyNotesAreNotesAndEveryScopeCoversThem`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `whatSkipsTheWindow`, `aQuietChangeIsNotTold`.
- From the review of the upgrade: `theNotesComeInOneOrder` (the order of every two notes that can meet), `typedAndUntoldWordsWakeWhoeverHearsWords` (a typed and an untold post through `facts` and `report`, at tier `words`; a record quiets the untold one only), `aPullThatLeftWithNoNewCloseIsGone` (an owned pull with only an old close, and an outside pull, that left: told as `gone` with their authors; a PR owner on 7 hears only 7), and new cases in `aNarrowedRootCountsWhatItHides`, `aMarkAheadOfTheStateResets`, `ownMergeReadInOnePollIsQuiet`, `aWiderTopicIsToldOnce`, `anUnreadableCloseIsPullsAndAnUnreadableOpenPullIsOutside`, `aStaleRunIsAnAlarmForTheCatchAll`, `onlyNotesAreNotesAndEveryScopeCoversThem`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `whatSkipsTheWindow` and `aQuietChangeIsNotTold` (wrong versions 78 to 103).
- From the hunters on the upgrade (wrong versions 104 to 155): `aScopeCoversWhatNamesItsPulls` (an item scope covers every kind of item on its pulls and none on another pull; a PR owner on 7 hears the merge of 7), `everyNewsWakesTheWaiter` (a wait with nothing pending wakes on each of twelve kinds of news: a post, `down`, a red check, a gap, a reset, `up`, a new topic, a pull change, a pull gone, a close, a refused item and a health alarm; and not on no news), `anOfferIgnoredSixTimesWakesOnce` (six offers in a row with nothing taken: numbers 1 to 6, replays 0 to 5, only the first wakes), `aReplayMarksTheStateItIsMadeAt` (a replay made at a new state under new flags marks that state and records those flags; taking it leaves nothing new), and new cases in `aNarrowedRootCountsWhatItHides` (an outside item, a narrower scope and an item that does not wake are counted), `aStaleSeenIsIgnored` and `aWiderTopicIsToldOnce` (with nothing pending, an ack changes nothing; an offer numbered 0 is taken by its number, and `--seen 0` does not take offer 500001), `anOutsidePullIsToldAtItsTierAndRides` (a caller that hears only `outside` hears the outside pull), `aRidingKindHoldsOnlyWhatTheTopicHears` (an item with no kinds is held; an outside-tier item wakes when its own kind does not ride), `onlyNotesAreNotesAndEveryScopeCoversThem` (`Note.told` written out for every note and both wakes; a note's subject is the caller; the lens keeps every note), `aFailingGitHubIsToldOnceAndItsReturnOnce` (`up` wakes, at report level and in `waking`; a state that failed four times marks no `down`, so its own mark hears nothing), `whatSkipsTheWindow` (a close, a gone pull, a pull change, another app's post and every note do not skip the window), and, for the sweep (141 to 155), `aFailuresAgentHearsOnlyTheRedCheck` (an item read twice is told twice), `aGreenGateBesideARedCheckWakesTheRidingRoot` (the subject of a change with two kinds lists them in order), `aGapSaysSo` (a reset hears no `gap` from the old mark's feed), `aMarkAheadOfTheStateResets` (a mark of another generation at poll 0 hears a reset), `aSinceMarkSpendsNoRecord` (a mark ahead of the state reads its records from poll 0), `anUnreadablePostWakesWhoeverHearsWords` (a refused item read at time 0 is told), `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` (Codex counts the Claude app's post that a narrower topic hides, and wakes on it; the root does not), `aPullThatLeftIsToldOnceByItsKindAndTier` (a close keeps its author) and `aReplayUnderANewTopicIsReadUnderTheOffersTopic` (a second replay is read under its offer's topic, from its mark, with nothing pending).

The design's other `Deliver` fixtures are P2-021's: `copiedTrailerBlocks`, `copiedTrailerBlocksAcrossARereadPoll`, `ownerWordsSkipTheWindow`, `untoldWordsSkipTheWindow`, `anAgentAppPostWaitsForTheWindow`, `anOutsidePullRidesToTheDeadline`, `nothingToldEndsQuiet`, `aHealthyWaitAtTheDeadlineEndsQuiet` (row 7c's Check column). `whatSkipsTheWindow` tests only `Told.skipsWindow`, not the window.

### checks

Run by the fresh builder (P2-020-builder-2) on a container that other agents share, on the tree of its commit (`main` at `f40e623` plus this row), after the last edit to a Lean file, and again at the commit. Each `lake` command ran from the repository root as `PATH="$LEAN/bin:$PATH" flock "$LOCK" <command>`, where `$LEAN` is the unpacked release of Lean v4.36.0 (`lean-4.36.0-linux`, the version `lean-toolchain` pins; elan was not used) and `$LOCK` is the lock all agents share, so one heavy build ran at a time; `<command>` is the first column, with its `timeout`. The Architect's run on its own commit gave the same results, with 31 fixtures and 451 run-log files, and the first builder's on `4fc199d` with 34 fixtures and 452.

| Command | Result |
|---|---|
| `timeout 1500 lake build` | exit 0, `Build completed successfully (1401 jobs)`; `MitosGate.Watch.Deliver` built in 4.2 s and `MitosGate.Watch` (the audit) in 1.1 s; the only warnings are `core/Mitos/Core/Graph.lean`'s, which `main` has |
| `timeout 600 lake exe mitos-gate imports` | exit 0, `0 import violation(s) in core/ and gate/` |
| `timeout 600 lake exe mitos-gate lock --check` | exit 0, `statements.lock up to date (262 declarations)` |
| `timeout 900 lake exe mitos-lint-test` | exit 0, `all 269 cases behave as expected`, 14 s |
| `timeout 1500 bash gate/watch-test.sh` | exit 0, `151 passed, 0 failed`, 36 s; `ok the audit finds a theorem for each of the 102 statements, and no other statement` (77 of P2-013 to P2-019 and this row's 25) |
| `shellcheck -x gate/watch-test.sh` | exit 0, no finding (ShellCheck 0.11.0) |
| `python3 -I .github/scripts/gate-tests.test.py` | exit 0, `Ran 11 tests`, `OK` |
| `bash .claude/scripts/plan-tasks.test.sh` | exit 0, 42 `ok` lines, no failure |
| `timeout 600 lake exe mitos-gate runlog --head ops/runs` | exit 0, `run log OK: 453 file(s), 512 record(s), one per (task, role, attempt)` |
| `timeout 600 lake exe mitos-gate cheats` | cannot run here: exit 1, `cheat corpus: FAILURES`. Of 114 cases, 66 are `NO-JUDGMENT@2`, each log saying `` error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found. ``, and 48 are rejected before that gate (31 at gate 1, 13 at gate 6, 4 at gate 0); `bwrap` is not installed. CI's `prove` job runs it |
| `cd core && lake check`, `lake comparator --paranoid` | not run: the row touches nothing under `core/`, and both need `bwrap` |
| the audit on a scratch copy of `Watch.lean` with `Deliver.lean`'s text in place of its import | as written: exit 0. With `theorem aChangedTopicIsTold` deleted: exit 1, `error: the statement MitosGate.Watch.AChangedTopicIsTold has no theorem`. With `noNewsStaysQuiet` proved by `sorry`: exit 1, `error: MitosGate.Watch.anAckedOfferHasNothingNew depends on the axiom sorryAx`. The copies were removed |
| `#print axioms` on each of the 114 theorems of `Deliver.lean` (25 statements, 51 plain theorems, 38 fixtures) | exit 0: 100 use `[propext, Classical.choice, Quot.sound]`, 2 `[propext, Quot.sound]`, 5 `[propext]`, and 7 no axiom |
| `git diff --name-status --no-renames f40e623...HEAD -- ops/runs ':!ops/runs/README.md'` | three `A` lines, the planner's record and the two builders' |

Each fixture is checked in the build. `lake env lean gate/MitosGate/Watch/Deliver.lean` alone takes 4.2 to 4.5 s (four runs, each with the lock taken, so no other build ran beside it). The audit also checks the axioms: every constant of `MitosGate.Watch`, this row's 25 statements, 51 plain theorems and 38 fixtures among them, uses only `propext`, `Classical.choice` and `Quot.sound`. No `set_option`, so `maxHeartbeats` and `maxRecDepth` are the defaults; every `decide +kernel` is over closed terms, so no `decide` is over a range.

The PR owner (P2-020-pr-owner-1) ran them again the same way on `main` at `4304921` plus this row, after the rebase: `lake build` exit 0 (`Build completed successfully (1413 jobs)`; `MitosGate.Watch.Deliver` 4.5 s, `MitosGate.Watch` 1.1 s); imports `0 import violation(s)`; lock `262 declarations`; `mitos-lint-test` `all 269 cases behave as expected`; `bash gate/watch-test.sh` `151 passed, 0 failed` with the audit's 102 statements; shellcheck, `gate-tests.test.py` (11 tests) and `plan-tasks.test.sh` clean; `runlog --head ops/runs` and `runlog --base` with `main`'s `ops/runs`, as CI calls it, both OK; `#print axioms` on the 25 statements' theorems: 23 `[propext, Classical.choice, Quot.sound]`, 1 `[propext, Quot.sound]`, 1 `[propext]`. `cheats` gives the same 114 results as above (66 `NO-JUDGMENT@2`, 31 at gate 1, 13 at gate 6, 4 at gate 0), and `cd core && lake check` and `lake comparator --paranoid` each exit 2 with `` error: `lake check` needs `bwrap` to sandbox the code it checks, and it was not found. `` (or `lake comparator`). Nineteen wrong versions, each applied alone to a copy of `Deliver.lean` with `lake env lean`, fail there too, each at a decide fixture, both as written and with the 45 characterizing theorems proved by `sorry`: 9, 12, 21, 25, 29, 33, 41, 42, 43, 45, 48, 58 and 59 (the ones the brief named) and the hunters' E1, C1, C4, C5, C7 and C8.

### wrong versions

155 wrong versions: the Architect's 77 (1 to 77), at least one for each in-scope function and the ones the brief names, 26 from the review of the upgrade (78 to 103), and 52 from the hunters on the upgrade (that section): their 37 survivors (104 to 140), and 15 that the sweep found (141 to 155). For 1 to 103, the first builder applied each one alone to `gate/MitosGate/Watch/Deliver.lean` in the worktree, ran `lake build mitos-gate` and `bash gate/watch-test.sh` on it, and put the file back. Every one fails the build, so the suite fails at its first step (`FAIL lake build mitos-gate`, exit 1). The "Theorems" column lists the theorems that report an error (a theorem whose proof uses a failed one does not report again), and the "Fixtures" column the decide fixtures that fail with it, so each one also fails with the proofs taken out. Each fails at least one decide fixture, so its function's value changed at one input; that function's characterizing theorem (threat_model) fixes its value on every input, so it is false for the wrong version, not only its proof. The exception is the order of the notes (70 and 101 to 103): run again with `mem_notes` re-proved by `<;> simp only [or_comm, or_left_comm, or_assoc]` after its `simp` (its statement unchanged), each fails no theorem and only `theNotesComeInOneOrder` (with `aReplayUnderANewTopicIsReadUnderTheOffersTopic` for 70 and 103). The same 104 runs with `lake env lean` on a copy gave the same theorems and fixtures. At this commit, which restates `mem_notes` and `waking_eq` and adds seven plain theorems and four fixtures, the fresh builder ran 1 to 103 and the equivalent rewrite below again, and 104 to 155 for the first time, each alone with `lake env lean` on a copy of `Deliver.lean` under the shared lock: each fails, so the build of `MitosGate.Watch.Deliver` fails and the suite with it, at its first step. The Theorems and Fixtures columns of 1 to 155 are from that run, but for 70 and 101 to 103, which keep the first builder's run with `mem_notes` re-proved (at this commit `mem_notes` fails there too, only in its proof text, which lists the notes in their order). Against the first builder's columns, 46 rows of 1 to 103 gained a fixture, or a theorem added for the hunters, and in 61, 62, 69 and 72 `mem_report` or `mem_notes` takes the place of the statement proofs that now go through them. In 104 to 155 three characterizing theorems that the column names still hold and fail only in their proof text: `waking_eq`, whose case for nothing pending moved to `waking_nothing_iff` (109 to 112, 133 to 140, 153 and 155), `ConsumerState.ack_offers` in 124, and `ConsumerState.repeat_offer` in 131 and 132; each of those rows names a characterizing theorem that is false for it. Named by the brief: news not told (42, 45), quiet item told (41, 48), stale offer ack counts (9), replay re-offers what was taken (12), lens drops a riding item (33), catch-all misses a kind (21, 29), changed topic told twice or never (58, 59), unreadable post wakes nobody who hears words (25, 43).

| # | Function | Wrong version | Theorems | Fixtures |
|---|---|---|---|---|
| 1 | `Mark.poll` | a since mark reads as poll 1 | `Mark.poll_eq`, `Mark.fresh_fits` | `aSinceMarkSpendsNoRecord` |
| 2 | `Mark.fresh` | a fresh mark says it told GitHub was down | `Mark.base_toldDown`, `Mark.fresh_eq` | `aSinceMarkHearsAGapOnlyPastTheWindow`, `aMarkAheadOfTheStateResets`, `aFreshPrOwnerHearsItsGreenGate`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `theNotesComeInOneOrder`, `aGapSaysSo` |
| 3 | `Mark.fits` | a mark at the state's own poll does not fit | `Mark.fits_iff`, `Mark.fresh_fits`, `anAckedOfferHasNothingNew` | `aMissingSeenReplaysOnce`, `aStaleSeenIsIgnored`, `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `anOfferIgnoredSixTimesWakesOnce`, `aReplayMarksTheStateItIsMadeAt` |
| 4 | `Mark.fits` | another generation fits | `Mark.fits_iff`, `Mark.fresh_fits` | `aMarkAheadOfTheStateResets`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `theNotesComeInOneOrder`, `aGapSaysSo` |
| 5 | `Mark.base` | a reset reads from time 0, not from the floor | `Mark.base_of_not_fits` | `aMarkAheadOfTheStateResets`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `theNotesComeInOneOrder`, `aGapSaysSo` |
| 6 | `Mark.base` | a mark that does not fit is read as it is | `Mark.base_of_not_fits`, `Mark.base_toldDown` | `aMarkAheadOfTheStateResets`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `aGapSaysSo` |
| 7 | `ConsumerState.fresh` | a fresh state numbers its offers from 0 | `ConsumerState.fresh_eq` | `aMissingSeenReplaysOnce`, `aStaleSeenIsIgnored` |
| 8 | `ConsumerState.ack` | the ack is a no-op | `ackOnlyTakesTheOffer`, `ConsumerState.ack_iff`, `ConsumerState.ack_offers` | `aStaleSeenIsIgnored`, `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses`, `aReplayMarksTheStateItIsMadeAt` |
| 9 | `ConsumerState.ack` | stale offer ack counts: a later number takes the offer | `ackNeedsTheNumber`, `ConsumerState.ack_iff` | `aStaleSeenIsIgnored` |
| 10 | `ConsumerState.ack` | an ack with no number takes the offer | `ackNeedsTheNumber`, `ConsumerState.ack_iff` | `aMissingSeenReplaysOnce`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `anOfferIgnoredSixTimesWakesOnce`, `aReplayMarksTheStateItIsMadeAt` |
| 11 | `ConsumerState.ack` | the ack keeps the old topic | `ConsumerState.ack_iff` | `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses`, `aReplayMarksTheStateItIsMadeAt` |
| 12 | `ConsumerState.ack` | replay re-offers what was taken: the ack leaves the offer pending | `ConsumerState.ack_iff` | `aStaleSeenIsIgnored`, `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses` |
| 13 | `Shared.mark` | the offered mark never says GitHub was down | `anAckedOfferHasNothingNew`, `Shared.mark_eq` | `aFailingGitHubIsToldOnceAndItsReturnOnce` |
| 14 | `Shared.mark` | the offered mark is one poll behind | `anAckedOfferHasNothingNew`, `Shared.mark_eq` | `aRecordedAssignIsQuietInTheReport`, `aPullThatLeftWithNoNewCloseIsGone`, `aReplayMarksTheStateItIsMadeAt` |
| 15 | `Pending.repeats` | a replay never counts up | `Pending.repeats_eq`, `ConsumerState.repeat_offer` | `aMissingSeenReplaysOnce`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `anOfferIgnoredSixTimesWakesOnce`, `aReplayMarksTheStateItIsMadeAt` |
| 16 | `ConsumerState.offer` | the offer number does not move | `ConsumerState.offer_eq`, `ConsumerState.offer_marks`, `ConsumerState.repeat_offer` | `aMissingSeenReplaysOnce`, `aStaleSeenIsIgnored`, `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `anOfferIgnoredSixTimesWakesOnce`, `aReplayMarksTheStateItIsMadeAt` |
| 17 | `ConsumerState.offer` | the offer records the acked mark, not the state | `ConsumerState.offer_eq`, `ConsumerState.offer_marks`, `ConsumerState.repeat_offer` | `aMissingSeenReplaysOnce`, `aStaleSeenIsIgnored`, `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `anOfferIgnoredSixTimesWakesOnce`, `aReplayMarksTheStateItIsMadeAt` |
| 18 | `ConsumerState.offer` | the offer records the old subscription | `ConsumerState.offer_eq`, `ConsumerState.offer_marks`, `ConsumerState.repeat_offer` | `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `aReplayMarksTheStateItIsMadeAt` |
| 19 | `Told.isNote` | a refused item counts as a note | `Told.isNote_iff`, `everyFactWakes` | `onlyNotesAreNotesAndEveryScopeCoversThem` |
| 20 | `ConsumerState.last` | the last subscription ignores a pending offer | `ConsumerState.last_eq` | `aWiderTopicIsToldOnce`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `aReplayMarksTheStateItIsMadeAt` |
| 21 | `ToldItem.subject` | catch-all misses a kind: a close is always pulls | `ToldItem.subject_eq` | `aPullThatLeftIsToldOnceByItsKindAndTier` |
| 22 | `ToldItem.subject` | an unreadable item is always words | `ToldItem.subject_eq`, `aRefusedItemReachesWhoeverHearsItsKind` | `anUnreadableCloseIsPullsAndAnUnreadableOpenPullIsOutside` |
| 23 | `ToldItem.subject` | a gone pull is peers | `facts_subject`, `ToldItem.subject_eq` | `aPullThatLeftIsToldOnceByItsKindAndTier`, `aPullThatLeftWithNoNewCloseIsGone`, `everyNewsWakesTheWaiter` |
| 24 | `ToldItem.subject` | a post is sorted for no app | `facts_subject`, `ownerWordsWakeWhoeverHearsWords`, `ToldItem.subject_eq` | `aNarrowedRootCountsWhatItHides`, `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` |
| 25 | `Scope.coversItem` | unreadable post wakes nobody scoped: a thread-less item is covered by no scope | `Scope.coversItem_repo`, `Scope.coversItem_items`, `aRefusedItemReachesWhoeverHearsItsKind` | `anUnreadablePostWakesWhoeverHearsWords`, `aScopeCoversWhatNamesItsPulls` |
| 26 | `Scope.coversItem` | a close is covered by every scope | `Scope.coversItem_items` | `aPullThatLeftIsToldOnceByItsKindAndTier`, `aScopeCoversWhatNamesItsPulls` |
| 27 | `Scope.coversItem` | a note is covered by no scope | `Scope.coversItem_repo`, `Scope.coversItem_items` | `onlyNotesAreNotesAndEveryScopeCoversThem`, `aScopeCoversWhatNamesItsPulls` |
| 28 | `Subscription.tells` | the scope is not read | `Subscription.tells_iff` | `anotherItemIsDropped`, `aFreshPrOwnerHearsItsGreenGate`, `anUnreadablePostWakesWhoeverHearsWords`, `aPullThatLeftIsToldOnceByItsKindAndTier`, `aPullThatLeftWithNoNewCloseIsGone`, `aStaleRunIsAnAlarmForTheCatchAll`, `aNarrowedRootCountsWhatItHides` |
| 29 | `Subscription.tells` | catch-all misses a kind: alarms are never told | `theCatchAllHearsEverything`, `Subscription.tells_iff`, `aRefusedItemReachesWhoeverHearsItsKind` | `aStaleRunIsAnAlarmForTheCatchAll`, `everyNewsWakesTheWaiter` |
| 30 | `Subscription.tells` | an item is told only when the topic hears all its kinds | `theCatchAllHearsEverything`, `Subscription.tells_iff` | `aGreenGateBesideARedCheckWakesTheRidingRoot`, `aRidingKindHoldsOnlyWhatTheTopicHears` |
| 31 | `Subscription.holds` | an item rides when any of its kinds rides | `Subscription.holds_iff` | `aGreenGateBesideARedCheckWakesTheRidingRoot`, `aRidingKindHoldsOnlyWhatTheTopicHears` |
| 32 | `Subscription.holds` | a kind the topic does not hear holds the item | `Subscription.holds_iff` | `aRidingKindHoldsOnlyWhatTheTopicHears` |
| 33 | `Subscription.lens` | lens drops a riding item | `mem_lens`, `Subscription.lens_eq` | `aRidingFailureIsToldAndDoesNotWake`, `anOutsidePullIsToldAtItsTierAndRides`, `aPullThatLeftIsToldOnceByItsKindAndTier`, `aPullThatLeftWithNoNewCloseIsGone`, `anUnreadableCloseIsPullsAndAnUnreadableOpenPullIsOutside`, `aRidingKindHoldsOnlyWhatTheTopicHears` |
| 34 | `Subscription.lens` | the lens wakes a fact that did not wake | `mem_lens`, `Subscription.lens_eq` | `aRidingKindHoldsOnlyWhatTheTopicHears` |
| 35 | `hiddenBy` | the count is what the new topic adds | `hiddenBy_eq` | `aNarrowedRootCountsWhatItHides`, `aNarrowerTopicIsToldWhatItPasses`, `aRidingKindHoldsOnlyWhatTheTopicHears`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` |
| 36 | `hiddenBy` | the count is every fact the new topic does not tell | `hiddenBy_eq` | `aNarrowedRootCountsWhatItHides`, `aRidingKindHoldsOnlyWhatTheTopicHears` |
| 37 | `Author.tier` | an outside author is owned | `Author.tier_eq` | `aFreshPrOwnerHearsItsGreenGate`, `anOutsidePullIsToldAtItsTierAndRides`, `aPullThatLeftIsToldOnceByItsKindAndTier`, `aPullThatLeftWithNoNewCloseIsGone`, `aQuietChangeIsNotTold` |
| 38 | `Change.tier` | a pull change takes the tier of its old facts | `Change.tier_eq` | `aQuietChangeIsNotTold` |
| 39 | `Change.tier` | a head line is outside | `aFreshConsumerHearsFinishedChecks`, `Change.tier_eq` | `aFreshPrOwnerHearsItsGreenGate` |
| 40 | `Entry.closed?` | only a merge is a close | `Entry.closed?_eq_some_iff` | `aPullThatLeftIsToldOnceByItsKindAndTier` |
| 41 | `Entry.told` | quiet item told | `Entry.told_eq_some_iff` | `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot`, `typedAndUntoldWordsWakeWhoeverHearsWords` |
| 42 | `Entry.told` | news not told: an unrecorded close is dropped | `Entry.told_eq_some_iff` | `ownMergeReadInOnePollIsQuiet`, `aSinceMarkReadsRefusedItemsAndClosesByTheirTime`, `aPullClosedTwiceIsToldTwice`, `aSinceMarkSpendsNoRecord`, `aPullThatLeftIsToldOnceByItsKindAndTier`, `aScopeCoversWhatNamesItsPulls`, `everyNewsWakesTheWaiter` |
| 43 | `Entry.told` | unreadable post wakes nobody: a refused item is not told | `Entry.told_eq_some_iff` | `anUnreadablePostWakesWhoeverHearsWords`, `aSinceMarkReadsRefusedItemsAndClosesByTheirTime`, `anUnreadableCloseIsPullsAndAnUnreadableOpenPullIsOutside`, `everyNewsWakesTheWaiter` |
| 44 | `Entry.told` | a close is told at the owned tier | `Entry.told_eq_some_iff` | `aPullThatLeftIsToldOnceByItsKindAndTier` |
| 45 | `Change.told` | news not told: a pull that left with no close is dropped | `Change.told_eq_some_iff` | `aPullThatLeftIsToldOnceByItsKindAndTier`, `aPullThatLeftWithNoNewCloseIsGone`, `everyNewsWakesTheWaiter` |
| 46 | `Change.told` | a left pull is told as gone beside its close | `Change.told_eq_some_iff` | `ownMergeReadInOnePollIsQuiet`, `aPullThatLeftIsToldOnceByItsKindAndTier`, `aScopeCoversWhatNamesItsPulls` |
| 47 | `Change.told` | an echo is told | `Change.told_of_stays` | `aRecordedAssignIsQuietInTheReport`, `twoRecordsWithOneKeyKeepTheirOrder` |
| 48 | `Change.told` | a quiet change is told | `Change.told_of_stays` | `aQuietChangeIsNotTold` |
| 49 | `facts` | the view is read from the acked mark, not its base | `mem_facts`, `facts_eq` | `aMarkAheadOfTheStateResets` |
| 50 | `facts` | the closes are not passed to the changes | `mem_facts`, `facts_eq` | `ownMergeReadInOnePollIsQuiet`, `aPullThatLeftIsToldOnceByItsKindAndTier`, `aScopeCoversWhatNamesItsPulls` |
| 51 | `facts` | the records are read at the state's poll | `mem_facts`, `facts_eq` | `aRecordedAssignIsQuietInTheReport`, `aPullClosedTwiceIsToldTwice`, `aSinceMarkSpendsNoRecord` |
| 52 | `notes` | a reset does not wake | `mem_notes` | `aMarkAheadOfTheStateResets`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `everyNewsWakesTheWaiter` |
| 53 | `notes` | a gap is never told | `mem_notes`, `notes_nodup` | `aGapSaysSo`, `aSinceMarkHearsAGapOnlyPastTheWindow`, `theNotesComeInOneOrder`, `everyNewsWakesTheWaiter` |
| 54 | `notes` | down is told again and again | `mem_notes` | `aFailingGitHubIsToldOnceAndItsReturnOnce` |
| 55 | `notes` | up is never told | `mem_notes`, `notes_nodup` | `aFailingGitHubIsToldOnceAndItsReturnOnce`, `theNotesComeInOneOrder`, `everyNewsWakesTheWaiter` |
| 56 | `notes` | every replay wakes | `mem_notes` | `aMissingSeenReplaysOnce` |
| 57 | `notes` | an untaken offer is not replayed | `mem_notes` | `aMissingSeenReplaysOnce`, `theNotesComeInOneOrder`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `everyNewsWakesTheWaiter` |
| 58 | `notes` | changed topic told never | `mem_notes`, `notes_nodup` | `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses`, `theNotesComeInOneOrder`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `everyNewsWakesTheWaiter`, `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` |
| 59 | `notes` | changed topic told twice | `notes_nodup` | `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses`, `theNotesComeInOneOrder`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` |
| 60 | `notes` | the same topic is told as new | `mem_notes`, `notes_nodup` | `aMissingSeenReplaysOnce`, `aStaleSeenIsIgnored`, `aGapSaysSo`, `aSinceMarkHearsAGapOnlyPastTheWindow`, `aMarkAheadOfTheStateResets`, `aFreshPrOwnerHearsItsGreenGate`, `ownMergeReadInOnePollIsQuiet`, `aRecordedAssignIsQuietInTheReport`, `aWiderTopicIsToldOnce`, `anUnreadablePostWakesWhoeverHearsWords`, `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot`, `typedAndUntoldWordsWakeWhoeverHearsWords`, `anOutsidePullIsToldAtItsTierAndRides`, `aPullThatLeftIsToldOnceByItsKindAndTier`, `aPullThatLeftWithNoNewCloseIsGone`, `anUnreadableCloseIsPullsAndAnUnreadableOpenPullIsOutside`, `aStaleRunIsAnAlarmForTheCatchAll`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `aScopeCoversWhatNamesItsPulls`, `everyNewsWakesTheWaiter`, `anOfferIgnoredSixTimesWakesOnce`, `aReplayMarksTheStateItIsMadeAt` |
| 61 | `report` | the facts are told without the lens | `report_eq`, `mem_report` | `aFreshPrOwnerHearsItsGreenGate`, `aNarrowerTopicIsToldWhatItPasses`, `anUnreadablePostWakesWhoeverHearsWords`, `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot`, `anOutsidePullIsToldAtItsTierAndRides`, `aPullThatLeftIsToldOnceByItsKindAndTier`, `aPullThatLeftWithNoNewCloseIsGone`, `anUnreadableCloseIsPullsAndAnUnreadableOpenPullIsOutside`, `aStaleRunIsAnAlarmForTheCatchAll`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic` |
| 62 | `report` | the hidden count is always 0 | `report_eq`, `mem_report` | `aNarrowerTopicIsToldWhatItPasses`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` |
| 63 | `Pending.wakeFrom` | a replay is read under the old topic | `ignoredTrailerReplaysOnce`, `Pending.wakeFrom_eq`, `waking_eq` | `aReplayUnderANewTopicIsReadUnderTheOffersTopic` |
| 64 | `Pending.wakeFrom` | an untaken first offer is read from its mark | `Pending.wakeFrom_eq`, `waking_eq` | `aMissingSeenReplaysOnce`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `everyNewsWakesTheWaiter`, `anOfferIgnoredSixTimesWakesOnce` |
| 65 | `Pending.wakeFrom` | a replay is read from the acked mark | `ignoredTrailerReplaysOnce`, `Pending.wakeFrom_eq`, `waking_eq` | `aMissingSeenReplaysOnce`, `anOfferIgnoredSixTimesWakesOnce`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic` |
| 66 | `waking` | any told line wakes | `ignoredTrailerReplaysOnce`, `waking_eq`, `waking_nothing_iff` | `anOutsidePullIsToldAtItsTierAndRides` |
| 67 | `Told.skipsWindow` | an unreadable open pull skips the window | `Told.skipsWindow_iff` | `whatSkipsTheWindow` |
| 68 | `Told.skipsWindow` | an app's post skips the window | `Told.skipsWindow_iff` | `whatSkipsTheWindow` |
| 69 | `report` | the notes are dropped | `report_eq`, `mem_report` | `aMissingSeenReplaysOnce`, `aGapSaysSo`, `aMarkAheadOfTheStateResets`, `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `everyNewsWakesTheWaiter`, `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` |
| 70 | `notes` | the replay note comes after the new-topic note | none: the order is out of scope (`mem_notes` fails only in its proof text) | `theNotesComeInOneOrder`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic` |
| 71 | `Note.told` | a note is told at the words tier | `Note.told_eq`, `mem_notes`, `gapIsNeverSilent`, `resetIsNeverSilent`, `aFailingGitHubIsTold`, `aChangedTopicIsTold` | `aGapSaysSo`, `onlyNotesAreNotesAndEveryScopeCoversThem` |
| 72 | `Note.told` | a note never wakes | `gapIsNeverSilent`, `resetIsNeverSilent`, `aFailingGitHubIsTold`, `aChangedTopicIsTold`, `Note.told_eq`, `mem_notes` | `aMissingSeenReplaysOnce`, `aGapSaysSo`, `aSinceMarkHearsAGapOnlyPastTheWindow`, `aMarkAheadOfTheStateResets`, `aWiderTopicIsToldOnce`, `aNarrowerTopicIsToldWhatItPasses`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `onlyNotesAreNotesAndEveryScopeCoversThem`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `everyNewsWakesTheWaiter`, `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` |
| 73 | `Change.told` | an unexplained label change is dropped when any write names the pull | `Change.told_of_stays` | `twoRecordsWithOneKeyKeepTheirOrder` |
| 74 | `facts` | the posts are told before the changes | `mem_facts`, `facts_eq` | `aMarkAheadOfTheStateResets`, `aPullThatLeftIsToldOnceByItsKindAndTier` |
| 75 | `ConsumerState.ack` | an ack moves the offer count back | `ConsumerState.ack_iff`, `ConsumerState.ack_offers` | `aStaleSeenIsIgnored` |
| 76 | `Mark.fits` | a mark one poll ahead fits | `Mark.fits_iff` | `aMarkAheadOfTheStateResets` |
| 77 | `Told.skipsWindow` | a riding post skips the window | `Told.skipsWindow_iff` | `whatSkipsTheWindow` |
| 78 | `ConsumerState.fresh` | a fresh state ignores its subscription | `ConsumerState.fresh_eq` | `aWiderTopicIsToldOnce` |
| 79 | `ConsumerState.last` | a replayed offer reports the acked subscription | `ConsumerState.last_eq` | `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `aReplayMarksTheStateItIsMadeAt` |
| 80 | `Told.isNote` | a reset note is not a note | `Told.isNote_iff`, `notesAreNotes` | `onlyNotesAreNotesAndEveryScopeCoversThem` |
| 81 | `Told.isNote` | a gone pull is a note | `Told.isNote_iff`, `everyFactWakes` | `onlyNotesAreNotesAndEveryScopeCoversThem` |
| 82 | `Scope.coversItem` | a gone pull is covered by every scope | `Scope.coversItem_items` | `aPullThatLeftWithNoNewCloseIsGone`, `aScopeCoversWhatNamesItsPulls` |
| 83 | `hiddenBy` | the count reads no app | `hiddenBy_eq` | `aNarrowedRootCountsWhatItHides` |
| 84 | `Entry.told` | an unreadable open pull is told at the outside tier | `Entry.told_eq_some_iff` | `anUnreadableCloseIsPullsAndAnUnreadableOpenPullIsOutside` |
| 85 | `Entry.told` | a post is told at the owned tier | `Entry.told_eq_some_iff` | `typedAndUntoldWordsWakeWhoeverHearsWords` |
| 86 | `Entry.told` | typed words are dropped | `Entry.told_eq_some_iff` | `aMarkAheadOfTheStateResets`, `typedAndUntoldWordsWakeWhoeverHearsWords`, `everyNewsWakesTheWaiter` |
| 87 | `Change.told` | a gone pull always names an own author | `Change.told_eq_some_iff` | `aPullThatLeftWithNoNewCloseIsGone` |
| 88 | `facts` | the entries are read from the acked mark, not its base | `mem_facts`, `facts_eq` | `aMarkAheadOfTheStateResets` |
| 89 | `facts` | a gone pull is silenced by any close in the feed, new or old | `mem_facts`, `facts_eq` | `aPullThatLeftWithNoNewCloseIsGone` |
| 90 | `notes` | up is read from the acked mark, so a reset tells up | `mem_notes` | `aFailingGitHubIsToldOnceAndItsReturnOnce` |
| 91 | `notes` | down is told only at the fifth failure | `mem_notes` | `aFailingGitHubIsToldOnceAndItsReturnOnce` |
| 92 | `Told.skipsWindow` | an untold post waits the window | `Told.skipsWindow_iff` | `whatSkipsTheWindow` |
| 93 | `Mark.base` | a reset keeps the mark's own generation | `Mark.base_of_not_fits` | `aMarkAheadOfTheStateResets` |
| 94 | `ToldItem.subject` | a note has no kinds | `aSubscriberHearsOnlyItsTopics`, `ToldItem.subject_eq` | `onlyNotesAreNotesAndEveryScopeCoversThem` |
| 95 | `Scope.coversItem` | a change is covered by its pull number, 0 when it has none | `Scope.coversItem_items` | `aStaleRunIsAnAlarmForTheCatchAll` |
| 96 | `Subscription.tells` | notes are told only to a catch-all | `aSubscriberHearsOnlyItsTopics`, `Subscription.tells_iff` | `onlyNotesAreNotesAndEveryScopeCoversThem` |
| 97 | `Subscription.holds` | notes are held | `Subscription.holds_iff` | `onlyNotesAreNotesAndEveryScopeCoversThem` |
| 98 | `Change.tier` | a pull with no facts is outside | `Change.tier_eq` | `aQuietChangeIsNotTold` |
| 99 | `Entry.closed?` | a close loses its merged flag | `Entry.closed?_eq_some_iff` | `ownMergeReadInOnePollIsQuiet` |
| 100 | `Pending.wakeFrom` | a first offer is read under its own topic | `Pending.wakeFrom_eq`, `waking_eq` | `aReplayUnderANewTopicIsReadUnderTheOffersTopic` |
| 101 | `notes` | the replay note comes before the reset | none: the order is out of scope (`mem_notes` fails only in its proof text) | `theNotesComeInOneOrder` |
| 102 | `notes` | the down note comes before the gap note | none: the order is out of scope (`mem_notes` fails only in its proof text) | `theNotesComeInOneOrder` |
| 103 | `notes` | the new-topic note comes before the gap and the replay | none: the order is out of scope (`mem_notes` fails only in its proof text) | `theNotesComeInOneOrder`, `aReplayUnderANewTopicIsReadUnderTheOffersTopic` |
| 104 | `Note.told` | the `up` note never wakes (E1) | `mem_notes`, `Note.told_eq` | `onlyNotesAreNotesAndEveryScopeCoversThem`, `aFailingGitHubIsToldOnceAndItsReturnOnce`, `everyNewsWakesTheWaiter` |
| 105 | `Told.skipsWindow` | a close skips the window (E2) | `Told.skipsWindow_iff` | `whatSkipsTheWindow` |
| 106 | `hiddenBy` | outside items are not counted (E3) | `hiddenBy_eq` | `aNarrowedRootCountsWhatItHides` |
| 107 | `Scope.coversItem` | an item scope covers a close of pull 0, not of its own pull (E4) | `Scope.coversItem_items` | `aScopeCoversWhatNamesItsPulls` |
| 108 | `hiddenBy` | a change of scope hides nothing (E5) | `hiddenBy_eq` | `aNarrowedRootCountsWhatItHides` |
| 109 | `waking` | a post never wakes the waiter (C1) | `waking_eq`, `waking_nothing_iff` | `everyNewsWakesTheWaiter`, `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` |
| 110 | `waking` | `down` never wakes the waiter (C2) | `waking_eq`, `waking_nothing_iff` | `everyNewsWakesTheWaiter` |
| 111 | `waking` | a head change never wakes the waiter (C3) | `waking_eq`, `waking_nothing_iff` | `everyNewsWakesTheWaiter` |
| 112 | `waking` | a reset and a gap never wake the waiter (C3b) | `waking_eq`, `waking_nothing_iff` | `everyNewsWakesTheWaiter` |
| 113 | `Pending.repeats` | replays wrap at 4, so every fourth wakes (C4) | `Pending.repeats_eq`, `ConsumerState.repeat_offer` | `anOfferIgnoredSixTimesWakesOnce` |
| 114 | `Pending.repeats` | the replay count stops at 1 (C4b) | `Pending.repeats_eq`, `ConsumerState.repeat_offer` | `anOfferIgnoredSixTimesWakesOnce` |
| 115 | `ConsumerState.offer` | a replay keeps the old offer's mark (C5) | `ConsumerState.offer_eq`, `ConsumerState.offer_marks` | `aReplayMarksTheStateItIsMadeAt` |
| 116 | `ConsumerState.offer` | a replay keeps the old offer's subscription (C6) | `ConsumerState.offer_eq`, `ConsumerState.offer_marks` | `aReplayMarksTheStateItIsMadeAt` |
| 117 | `ConsumerState.ack` | an ack with no number and nothing pending resets the offer count (C7) | `ConsumerState.ack_iff`, `ConsumerState.ack_of_nothing`, `ConsumerState.ack_offers` | `aStaleSeenIsIgnored`, `aWiderTopicIsToldOnce` |
| 118 | `report` | a caller that is not a catch-all hears no outside fact (C8) | `mem_report`, `report_eq` | `anOutsidePullIsToldAtItsTierAndRides` |
| 119 | `Subscription.holds` | an item with no kinds is not held (hunter A's `f08`) | `Subscription.holds_iff` | `aRidingKindHoldsOnlyWhatTheTopicHears` |
| 120 | `hiddenBy` | only items that wake are counted (hunter A's `h06`) | `hiddenBy_eq` | `aNarrowedRootCountsWhatItHides` |
| 121 | `Told.skipsWindow` | another app's post skips the window (hunter A's `q10`) | `Told.skipsWindow_iff` | `whatSkipsTheWindow` |
| 122 | `ConsumerState.ack` | an offer numbered 0 is never taken (hunter B's `ack10`) | `ConsumerState.ack_iff` | `aStaleSeenIsIgnored` |
| 123 | `ConsumerState.ack` | a number with nothing pending moves the offer count (hunter B's `ack11`) | `ConsumerState.ack_iff`, `ConsumerState.ack_of_nothing`, `ConsumerState.ack_offers` | `aStaleSeenIsIgnored` |
| 124 | `ConsumerState.ack` | a number with nothing pending resets the subscription (hunter B's `ack13`) | `ConsumerState.ack_iff`, `ConsumerState.ack_of_nothing`, `ConsumerState.ack_offers` | `aWiderTopicIsToldOnce` |
| 125 | `Subscription.lens` | the lens drops notes (hunter B's `lens8`) | `mem_lens`, `Subscription.lens_eq` | `onlyNotesAreNotesAndEveryScopeCoversThem` |
| 126 | `Subscription.lens` | an outside-tier item wakes only when `outside` does not ride (hunter B's `lens12`) | `mem_lens`, `Subscription.lens_eq` | `aRidingKindHoldsOnlyWhatTheTopicHears` |
| 127 | `Pending.repeats` | the replay count stops at 2 (hunter B's `rep2`) | `Pending.repeats_eq`, `ConsumerState.repeat_offer` | `anOfferIgnoredSixTimesWakesOnce` |
| 128 | `Pending.repeats` | the second replay counts 3 (hunter B's `rep4`) | `Pending.repeats_eq`, `ConsumerState.repeat_offer` | `anOfferIgnoredSixTimesWakesOnce` |
| 129 | `Pending.repeats` | the replay count stops at 3 (hunter B's `rep5`) | `Pending.repeats_eq`, `ConsumerState.repeat_offer` | `anOfferIgnoredSixTimesWakesOnce` |
| 130 | `Pending.repeats` | a replay past the second keeps its count (hunter B's `rep7`) | `Pending.repeats_eq`, `ConsumerState.repeat_offer` | `anOfferIgnoredSixTimesWakesOnce` |
| 131 | `ConsumerState.offer` | a replay under new flags restarts its count (hunter B's `offer12`) | `ConsumerState.offer_eq`, `ConsumerState.repeat_offer` | `aReplayMarksTheStateItIsMadeAt` |
| 132 | `ConsumerState.offer` | a replay at a new state restarts its count (hunter B's `offer13`) | `ConsumerState.offer_eq`, `ConsumerState.repeat_offer` | `aReplayMarksTheStateItIsMadeAt` |
| 133 | `waking` | a gap never wakes the waiter (hunter B's `wk5`) | `waking_eq`, `waking_nothing_iff` | `everyNewsWakesTheWaiter` |
| 134 | `waking` | a reset never wakes the waiter (hunter B's `wk8`) | `waking_eq`, `waking_nothing_iff` | `everyNewsWakesTheWaiter` |
| 135 | `waking` | `up` never wakes the waiter (hunter B's `wk10`) | `waking_eq`, `waking_nothing_iff` | `aFailingGitHubIsToldOnceAndItsReturnOnce`, `everyNewsWakesTheWaiter` |
| 136 | `waking` | a pull change never wakes the waiter (hunter B's `wk14`) | `waking_eq`, `waking_nothing_iff` | `everyNewsWakesTheWaiter` |
| 137 | `waking` | a gone pull or a close never wakes the waiter (hunter B's `wk16`) | `waking_eq`, `waking_nothing_iff` | `everyNewsWakesTheWaiter` |
| 138 | `waking` | a refused item never wakes the waiter (hunter B's `wk17`) | `waking_eq`, `waking_nothing_iff` | `everyNewsWakesTheWaiter` |
| 139 | `waking` | a health alarm never wakes the waiter (hunter B's `wk18`) | `waking_eq`, `waking_nothing_iff` | `everyNewsWakesTheWaiter` |
| 140 | `waking` | a new topic never wakes the waiter (the fresh builder's) | `waking_eq`, `waking_nothing_iff` | `aReplayUnderANewTopicIsReadUnderTheOffersTopic`, `everyNewsWakesTheWaiter` |
| 141 | `ToldItem.subject` | a note's subject is the `alarms` kind, not the caller (hunter A's `c01`) | `aSubscriberHearsOnlyItsTopics`, `ToldItem.subject_eq` | `onlyNotesAreNotesAndEveryScopeCoversThem` |
| 142 | `ToldItem.subject` | a change's kinds come in reverse order (hunter A's `c10`) | `facts_subject`, `ToldItem.subject_eq` | `aGreenGateBesideARedCheckWakesTheRidingRoot` |
| 143 | `Subscription.lens` | an item read twice is told once, deduplicated before the wake (hunter A's `g09`) | `noNewsStaysQuiet`, `Subscription.lens_eq` | `aFailuresAgentHearsOnlyTheRedCheck` |
| 144 | `Entry.closed?` | every close is the root's own (hunter A's `k05`) | `Entry.closed?_eq_some_iff` | `aPullThatLeftIsToldOnceByItsKindAndTier` |
| 145 | `Entry.told` | a refused item read at time 0 is not told (hunter A's `l15`) | `Entry.told_eq_some_iff` | `anUnreadablePostWakesWhoeverHearsWords` |
| 146 | `facts` | a mark that does not fit reads its records from its own poll (hunter A's `o02`) | `mem_facts`, `facts_eq` | `aSinceMarkSpendsNoRecord` |
| 147 | `notes` | a reset hears a `gap` from the old mark's feed (hunter A's `p02`) | `mem_notes` | `aGapSaysSo` |
| 148 | `notes` | a state at poll 0 tells no reset (hunter A's `p18`) | `mem_notes` | `aMarkAheadOfTheStateResets` |
| 149 | `ConsumerState.ack` | `--seen 0` takes any offer (hunter B's `ack9`) | `ackNeedsTheNumber`, `ConsumerState.ack_iff` | `aStaleSeenIsIgnored` |
| 150 | `Shared.mark` | a state that failed once marks `down` (hunter B's `smark5`) | `anAckedOfferHasNothingNew`, `Shared.mark_eq` | `aFailingGitHubIsToldOnceAndItsReturnOnce` |
| 151 | `Subscription.lens` | an item read twice is told once, deduplicated after the wake (hunter B's `lens10`) | `noNewsStaysQuiet`, `Subscription.lens_eq` | `aFailuresAgentHearsOnlyTheRedCheck` |
| 152 | `report` | the hidden count reads every caller as the Claude app (hunter B's `rpt9`) | `mem_report`, `report_eq` | `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` |
| 153 | `Pending.wakeFrom` | a later replay leaves a replay pending (hunter B's `wf1`) | `ignoredTrailerReplaysOnce`, `Pending.wakeFrom_eq`, `waking_eq` | `aReplayUnderANewTopicIsReadUnderTheOffersTopic` |
| 154 | `Pending.wakeFrom` | a replay past the first is read under the caller's topic (hunter B's `wf6`) | `ignoredTrailerReplaysOnce`, `Pending.wakeFrom_eq`, `waking_eq` | `aReplayUnderANewTopicIsReadUnderTheOffersTopic` |
| 155 | `waking` | the wait reads every caller as the Claude app (hunter B's `wk6`) | `ignoredTrailerReplaysOnce`, `waking_eq`, `waking_nothing_iff` | `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` |

An equivalent rewrite, not a wrong version: `report` with the notes passed through the lens too (`sub.lens c.app (notes … ++ fs)`). The lens keeps every note as it is (a note's subject is `caller`: told, never held), so no result changes and no fixture fails; the build fails only because the proofs read the text: at this commit `mem_report` and `report_eq`, through which the statement proofs that read `report` go (at `4fc199d` it was `report_eq`, EveryNoteIsReported, ASubscriberHearsOnlyItsTopics, TheCatchAllHearsEverything, OwnerWordsWakeWhoeverHearsWords and `aRefusedItemReachesWhoeverHearsItsKind`).

### review of the upgrade

Two pre-PR reviewers read the Architect's commit. The builder checked each finding against the files; each is real.
1. Blocking: the reason for leaving the order of the notes out of scope was false (many pairs of notes can meet, and no fixture pinned them), and row 70 named `mem_notes`, which fails there only in its proof text. Fixed: `theNotesComeInOneOrder` pins every two notes that can meet; out-of-scope item 3 is rewritten; rows 70 and 101 to 103 (the reviewer's 25a, 25c and 25d), run again with `mem_notes` re-proved, fail no theorem and only that fixture (wrong versions).
2. Blocking: the threat model said every wrong version fails a decide fixture, and 15 of the reviewer's fail none. Fixed: cases for all 15 (rows 78 to 92), and for the 8 more of the reviewer's first batch that also failed none (`Mark.base`'s generation, a note's subject, `tells` and `holds` of a note, `coversItem` of a change with no pull, `Change.tier` of an empty pull, `Entry.closed?`'s merged flag, `Pending.wakeFrom` of a first offer: rows 93 to 100). The threat model now says what the table shows.
3. Minor: a reset never tells `up`. Taken: ruling 12, and a case in `aFailingGitHubIsToldOnceAndItsReturnOnce` (row 90).
4. Minor: `newClose` and `Shared.noNewsSince` were in neither list of the threat model. Taken: out-of-scope item 5. The plain theorem `Shared.noNewsSince_mark` (more than one line) goes to the follow-up issue.
5. Minor: eight characterizing theorems restate their definition. Taken: inputs (#754 item 23). Stating `Change.tier`'s pull case per delta shape changes a theorem by several lines and goes to the follow-up issue.
6. and 7. Minor: inputs with no line (#754 item 23, #687 items 5, 6 and 23, #712 item 11, #726 item 3). Taken: inputs.
8. Minor: the re-budget of the suite. Taken: deviation 6 and deferrals.
9. Minor: no lines for #570 and #571. Taken: deferrals.
10. Minor: the order and multiplicity of `facts` and `report`. Taken: out-of-scope item 3.
11. Minor: the out-of-scope list said "such as". Taken: items 2 and 5.
12. Minor: the wrong versions cannot be re-run from the repository, and the Theorems column mixed a false theorem with a broken proof. Partly taken: the wrong versions section now says which theorem is false for each row and why. A section with the old and new text of each of the 103 edits, in P2-019's format, goes to the follow-up issue.
13. Minor: no `reuse:` line. Taken.
14. Minor: the refused-item result at report level is a plain theorem that no audit lists. Default kept; owner_decisions says so, for the PR body's owner calls.

The builder also wrapped the lines of `Deliver.lean` past 100 columns (formatting only). No definition, statement or plain theorem changed.

### the hunters on the upgrade

Two hunters attacked the builder's commit `4fc199d` (local, not pushed) in P2-019's way: a wrong version changes one in-scope function and, where it must, deletes a characterizing theorem that no other declaration names or restates one that restates the function's body, and it leaves the text of every statement and every fixture as it is. A fresh builder (P2-020-builder-2) checked each survivor again at `4fc199d` with `lake env lean` on `Deliver.lean`: each one builds (exit 0; the hunters also ran `lake build` and the suite, `151 passed, 0 failed`), and each gives another value than the design's at an input that a decide case now names, so each is a wrong version, not an equal rewrite.

What the brief listed, all in the threat model and all taken:
- E1 to E5, a characterizing theorem deleted: the `up` note never wakes (`Note.told`, `Note.told_eq` deleted); a close skips the window (`Told.skipsWindow`); `hiddenBy` leaves out outside items, or ignores a change of scope; and an item scope covers a close of pull 0 and not of its own pull (`Scope.coversItem`). Nothing named those theorems, and no fixture reached those inputs.
- C1 to C3b, `waking` with `waking_eq` restated: a post, `down`, a head change, or a reset and a gap never wake the waiter. `waking_eq`'s case for nothing pending restated the body, `(report …).any (·.wakes)`.
- C4 and C4b, `Pending.repeats` with `Pending.repeats_eq` restated: replays wrap at 4, so an ignored trailer wakes again every fourth replay, or stop at 1.
- C5 and C6, `ConsumerState.offer` with `ConsumerState.offer_eq` restated: a replay keeps the old offer's mark, so taking it acks an older state and the next report tells the same post again; or it keeps the old offer's flags.
- C7, `ConsumerState.ack` with `ConsumerState.ack_iff` restated: an ack with no number and nothing pending resets the offer count, so a later offer reuses number 1 and an old `--seen 1` takes it.
- C8, `report` with `report_eq` and three proofs restated: a caller that is not a catch-all hears no outside fact.

The other survivors, also closed: hunter A's runs with every unnamed characterizing theorem deleted left ten, five of them E1 to E5, three that its report did not list (`Subscription.holds` of an item with no kinds, `hiddenBy` of an item that does not wake, `Told.skipsWindow` of another app's post), and two equal to the design on every input (`h05`: a note is never counted anyway; `p19`: a branch that is never taken); hunter B's screen, with every characterizing theorem proved by `sorry`, left 31: eight of them C1 to C7 again, 18 that give another value (`ConsumerState.ack`: an offer numbered 0 is never taken, a number with nothing pending moves the count or resets the subscription; `Subscription.lens`: notes dropped, an outside-tier item woken only when `outside` does not ride; `Pending.repeats` four more ways; `ConsumerState.offer`: a replay under new flags or at a new state restarts its count; `waking`: seven more kinds of news never wake), and five equal to the design on every input (`fits6`, `offer9`, `lens9` and `wk7`, and `offer14`, the same edit as `offer13`). The fresh builder added one (`waking`: a new topic never wakes).

How each of the 37 is closed (wrong versions 104 to 140):
- A decide case that the wrong version fails, so it fails with no theorem's help: `aScopeCoversWhatNamesItsPulls`, `everyNewsWakesTheWaiter`, `anOfferIgnoredSixTimesWakesOnce` and `aReplayMarksTheStateItIsMadeAt` (new), and new cases in eight fixtures (fixtures). The new cases compare with values written out, not with `Note.told`, which E1 changes on both sides.
- A characterizing theorem that is not the body again: `waking_nothing_iff` states when a wait with nothing pending wakes, in the terms of the notes and the lens, and `waking_eq` keeps only the two replay cases; `ConsumerState.offer_marks` and `ConsumerState.repeat_offer` state the offer by what it marks and how it counts over k offers in a row; `ConsumerState.ack_of_nothing` and `ConsumerState.ack_offers` state the ack with nothing pending and the offer count; `mem_report` and `aFactTheTopicTellsIsReported` state the report by membership, for every topic, and the four statement proofs that read `report` go through them; `mem_notes` writes each note out (tier and wake), so it no longer reads `Note.told`. No definition and no statement changed; two plain theorems changed their text (`mem_notes`, and `waking_eq`, whose case for nothing pending moved to `waking_nothing_iff`).
- Checked four ways at this commit, each with `lake env lean` on a copy of `Deliver.lean` under the shared lock: each of the 37 applied alone fails the build at a characterizing theorem and at least one fixture (the table); its definition edit alone, with every characterizing theorem proved by `sorry`, still fails a fixture; applied the hunters' way (the characterizing theorems added here deleted, the old ones restated or deleted as the hunter did), each fails a fixture; and the sweep below.

The sweep: all 372 of the hunters' edits (hunter A's 206, hunter B's 129, and the 37 survivors as hunted), each applied to a copy of `Deliver.lean` with the 44 characterizing theorems that the threat model's table names and `aRefusedItemReachesWhoeverHearsItsKind` proved by `sorry`, so that only the decide fixtures and the proofs of the statements and of the other plain theorems can fail; each run is `lake env lean` under the shared lock. Before the cases below, 50 failed no fixture: 15 that give another value than the design at some input (wrong versions 141 to 155; at `4fc199d` the hunters' runs caught each by a characterizing theorem or by a statement's proof, which reads the text of `report`, not its value, and `rpt9` passed once those proofs went through `mem_report`); 14 equal to the design on every input (hunter A's `h05`; `j08`, no change; `n17` and `n18`, as `explains` is false for a pull that left; `p17`, as the floor a reset reads from is never a gap; `p19`; `r07`, as `facts` holds no note; `A6`, `downAfter` as `2 + 3`; and hunter B's `fits6`, `offer9`, `lens9`, as a note is never held; `rpt5`, as the base of a base is the base; `rpt10`, the equivalent rewrite below the table; and `wk7`, as `up` always wakes); 20 that change the text of a statement or of `newClose` or `Shared.noNewsSince` (out-of-scope item 5; D3, D21, D22 and the six predicate edits fail a statement's proof); and `V0`, which only deletes the 25 plain theorems that nothing names and changes no function. New cases in twelve fixtures close the 15 (fixtures). At this commit: 331 fail a decide fixture, the 35 above fail none, and six could not be applied as written, because their hunted text restated a theorem that is a `sorry` here (C4 to C8); their definition edits alone, also with every characterizing theorem proved by `sorry`, each fail a decide fixture (the four ways above).

Out of scope, by the closed list (threat_model, out-of-scope item 5): D1, D2, D4 to D6, D9, D10, D13, D14 and D16 (a statement's wake conjunct made a tautology, its proof unchanged), D15 (the same in AnUntakenOfferIsReplayed, found by the sweep: it builds at this commit, whose proof of that statement names the note it finds) and O1 (`noNewsSince` with `=` for `View.Equiv`). They weaken a statement's text, which the owner keeps (#754 item 18), and change no function; item 5 now names them and says why no wrong function hides behind them.

### budget

Row: 20 iterations · 2h wall · 1.0M tokens for the PR owner, who gets the slice written and checked (it rebases onto `main`, runs the checks again, opens the PR, answers the bots, and makes the round the `/no-comments` pass asks for), as P2-019 had. `tasks/502-watch.md` gave the row 160 · 8h · 6.2M for writing it. Files: the modules table.

### cut_line

Row 7b of `tasks/502-watch/PR-SEQUENCE.md`: `Watch/Deliver.lean` up to `waking`, with `ConsumerState.last` and `Told.skipsWindow`. Not here: `Told.isWords`, `Told.isHead`, `Batch`, `cut`, `Moment`, `nextMove`, `finish`, their statements (CopiedTrailerNeverSpins, OfferMarksTheReportedState, TheOfferIgnoresTheSubscription among them), the split of the file, and the text of every line (P2-021, #570); the store, the records' writer and the IO shell (P2-022, #571).

### deferrals

- From `tasks/502-watch.md` (deferrals): the `pulls/N` read before `gone` is told, with P2-016 and P2-018. This row tells `gone` for a pull that left with no new close; whether GitHub was asked first is the poll's (P2-022).
- #726 item 2 (the head of a pull whose `pulls/N` read answers open is not read that poll): to P2-022 (#571). This row reads the view as the poll left it: the missing head is a head that left (`.head ⟨p, some h, none⟩`, which does not wake), and when it comes back its finished checks are new to a mark taken in between, so they wake again. Reading that head's routes in `pollOnce` fixes it at the source; this row words nothing for it.
- The words of each line (an edited post, a `gone` pull, a refused item of each kind, the gap): P2-021's `Render`. This row gives each its item: an edited post is a new `post` item (`anEditIsANewEntry`), a `gone` pull carries its author, a refused item its `Refused`.
- The planned split of `Deliver.lean`: to P2-021 (modules).
- `Wake.lean`'s split (#754 question 3): not here (ruling 9).
- The size of `gate/watch-test.sh` (#687 item 5, #712 item 11, #726 item 3): 699 of the 700 P2-019 set. P2-021 (#570) adds its 27 statements to the audit list, so it re-budgets the suite (to about 720) as a recorded deviation, as P2-017 to P2-020 did, and P2-022 (#571) splits it by topic (#726 item 3).
- Lines for #570 (P2-021): `ToldItem` replaces the sketch's `Item`, so `Render`'s `Item.line` and `Item.post` read `ToldItem`; `Told.skipsWindow`, with its `.openPull => false` case, is already in `Deliver.lean`, so row 7c states SkipsWindowIsTheWordsKind over it and adds the window fixtures; `Pending.wakeFrom` names the replay rule; the split of `Deliver.lean` (modules). The root posts them on #570.
- Lines for #571 (P2-022): `Note.down`'s time is a `PollerTime` (ruling 2); `ConsumerState.last` is written, for `status`; that a new consumer's state is made only with `ConsumerState.fresh` is the store's rule (reshape); #726 item 2 (above). The root posts them on #571.

### owner_decisions

- Default 6 (`Rides.byDefault`: `outside` rides) and question 10: unchanged; every fixture with `{}` uses them.
- Question 11 (`peers` off by default): read as yes (revisit_when); `aClaudeAppPostIsToldToCodexNotToTheClaudeRoot` pins it at report level.
- Open for the owner: whether OwnerWordsWakeWhoeverHearsWords gains a conjunct for a `refused` item, or `aRefusedItemReachesWhoeverHearsItsKind` becomes a 26th audited name (ruling 8). Until then that plain theorem and the fixtures `anUnreadablePostWakesWhoeverHearsWords` and `anUnreadableCloseIsPullsAndAnUnreadableOpenPullIsOutside` are the only checks that an unreadable owner post wakes a caller, and no audit lists a plain theorem. Either is a statement change.
- Open for the owner: the split of `Deliver.lean`. Default: P2-021 moves this file's content to `Deliver/Report.lean` unchanged and writes `Deliver/Move.lean`, both in its files (deviation 7).

### reshape

Both inputs from the `/no-comments` pass over the sketch at 588dc1a, settled:
- `ConsumerState.fresh` and a private constructor: not taken (ruling 6). The constructor stays public: P2-022's store must rebuild a saved state field by field, and P2-021's OfferMarksTheReportedState and `finish` update one with `{ cs with … }`, possibly from `Deliver/Move.lean` after the split; a private constructor refuses both outside this module. That a new consumer's state is made only with `ConsumerState.fresh` is the store's rule, for P2-022 to state.
- The replay rule of `waking`: taken. It is `Pending.wakeFrom` (ruling 7), with `Pending.wakeFrom_eq` and `waking_eq`.

### rulings

1. `Item` is `ToldItem`, and `Item.subject` is `ToldItem.subject`: `MitosGate.Watch.Item` already exists (Observe's), so the sketch's name does not build. No statement's text names the type.
2. `Note.down`'s `since` is a `PollerTime`, not an `Epoch`: it is `s.lastOk`, the poller's clock (#712: a health value is a `Began`; the last good poll is local time).
3. The sketch's own `liveWrites rec s acked` is deleted, and P2-019's `liveWrites gen ackedPoll rs` is used, in `facts` and in the text of EveryNotableChangeIsTold (twice) and ANewCloseIsToldUnlessItsWriterRecordedIt (once): the least change, the same meaning plus the order (#754 item 3).
4. `Told.skipsWindow` gets `| .close | .openPull => false`: an unreadable open pull is `outside`, so it never skips the window (#754 item 4). The function sits after `waking` in the sketch; the row takes it because the input names this row.
5. `ToldItem.subject` is the one place that sorts items into kinds; `tells`, `holds` and `hiddenBy` read it (#754 item 5), as the sketch had it.
6. The reshape's private constructor is not taken (reshape).
7. The replay rule is named `Pending.wakeFrom` (reshape).
8. OwnerWordsWakeWhoeverHearsWords keeps its text, and gains no conjunct for a `refused` item (the question of amendment 1, Context). A refused post already wakes every caller that hears `words` on its thread, through ARefusedItemIsTold, WhatIsToldPassesTheLens and `Rides.has` (`words` never rides). The plain theorem `aRefusedItemReachesWhoeverHearsItsKind` states it for every refused kind, and `anUnreadablePostWakesWhoeverHearsWords` and `anUnreadableCloseIsPullsAndAnUnreadableOpenPullIsOutside` pin it. Making it a statement is a statement change, so it is the owner's (owner_decisions).
9. No `Wake.lean` split in this row (#754 question 3): `Wake.lean` is outside `touches`, and it is within its budget (922 of 930). Default: a small PR of its own.
10. #687 item 25 (the audit misses an alias of `Prop` made irreducible later) stays with #687: it changes the audit's body, beyond this row's import.
11. Notes are told at tier `owned` (`Note.told`): the cut never cuts a note (NotesAreNeverCut, P2-021), so the tier only orders it among the lines.
12. A mark that does not fit reads as `Mark.fresh s.gen s.feed.floor` for both the facts and the notes (`Mark.base`): the facts since the floor, and `gap`, `down` and `up` against that base. So a reset is never silent about GitHub being down, and a reset never tells `up`, even when the reset mark had told `down`: a reset starts over from the current state (`DESIGN.md`'s reset line). This differs from the sketch's notes contract, which read `up` from `acked.toldDown`; `aFailingGitHubIsToldOnceAndItsReturnOnce` pins both sides (wrong version 90).
13. `Deliver.lean` stays one file past 600 lines (modules; deviation 7).
14. `newClose` and `Shared.noNewsSince` are named in the audit's `predicates`: each is a definition into `Prop` with arguments, which the audit refuses unless listed (as P2-017 listed `View.Equiv`). This edits `Watch.lean` beyond its import (deviation 5).
15. `ConsumerState.last` is kept from the sketch, with `ConsumerState.last_eq` and a fixture case: it sits before `waking`, and `WatchCli`'s `status` (P2-022) reads it.
16. `Change.told`, `Entry.told`, `Entry.closed?`, `Change.tier`, `Author.tier`, `Mark.base` and `Pending.repeats` are new helpers that name the rules of the sketch's stub contracts (`facts`, `notes`) and of `offer`. Each has its characterizing theorem.

### inputs

Each input for this row, and what the upgrade did with it:
- #754 item 3 (`liveWrites`): taken (ruling 3).
- #754 item 4 (`skipsWindow`'s `.openPull`): taken (ruling 4); `whatSkipsTheWindow`.
- #754 item 5 (one place that sorts facts into kinds): taken (ruling 5).
- #754 item 14 (`WriteRecord.live` at the acked poll 0): taken; `aSinceMarkSpendsNoRecord`.
- #754 item 15 (`precedes` on equal keys): taken; `twoRecordsWithOneKeyKeepTheirOrder`.
- #754 items 20 and 22 (the audit reads compiled code and refuses init code): taken; this row has no `partial`, `unsafe`, `implemented_by`, `extern` or init code, and the audit passes over it (threat_model).
- #754 item 21 (a metaprogram gets past the audit): out of scope (threat_model); this row adds none.
- #754 question 3 (`Wake.lean`'s split): not taken (ruling 9).
- #726 items 14, 15 and 19: taken; `aSinceMarkHearsAGapOnlyPastTheWindow`, `aSinceMarkReadsRefusedItemsAndClosesByTheirTime`, `aPullClosedTwiceIsToldTwice`.
- #726 item 2: deferred to P2-022 (deferrals).
- The inputs from P2-018 on #569 (refused items of three kinds; `gone`; the gap from `Feed.gap`; an edited post is a new entry; `Feed.floor` for `Mark.fresh`): taken in `ToldItem`, `Change.told`, `notes` and `Mark.base`; the words of each line are P2-021's (deferrals). Its last item, a narrower AReReadAddsNoPostOrClose, is the owner's call 4 on #726, not this row's.
- #712 (a health value is a `Began`): no health value is written in this row; `Note.down`'s time is the poller's (ruling 2).
- #687 item 25: not taken (ruling 10).
- #759 (a characterizing theorem for each in-scope function): taken (threat_model).
- The question of amendment 1 on OwnerWordsWakeWhoeverHearsWords: ruling 8.
- The reshape inputs: reshape.
- #754 item 23 (characterizing theorems that restate their definition): taken as a class. Eight of this row's restate their function's definition, because nothing simpler states it: `Mark.fresh_eq`, `ConsumerState.fresh_eq`, `Shared.mark_eq`, `ConsumerState.offer_eq`, `Note.told_eq`, `facts_eq`, `report_eq` and the pull case of `Change.tier_eq`. Each pins its function exactly (wrong versions 2, 7, 13, 14, 16 to 18, 38, 39, 49 to 51, 61, 62, 69, 71, 72, 74, 78, 88, 89, 98, 104, 115, 116, 118, 131, 132, 146, 150 and 152), and their meaning rests on the statements and the fixtures, which catch each of those wrong versions with no theorem's help (the hunters on the upgrade, the sweep); a lock for the Watch statements and theorems is #754 item 18, the owner's.
- #687 items 5 and 6, #712 item 11 and #726 item 3 (the size of the suite, and its row in `docs/process.md`): this row adds only the 25 names to the audit list (deviation 6). The re-budget and the split go to P2-021 and P2-022 (deferrals); `docs/process.md` is P2-027's (#576), outside this row's touches.
- #687 item 23 (four readers with no missing-key case in the suite): not taken. #712 item 4 sends it, with #687 items 24, 26 and 28, to the small PR on `Watch/Time.lean`, `Watch/Route.lean` and the suite, which has no row yet.
- The two pre-PR reviews of the upgrade: review of the upgrade.

### deviations

From `tasks/502-watch.md` and `tasks/502-watch/sketch/`, each with its reason:
1. `Item` is `ToldItem` (ruling 1).
2. `Note.down`'s `since` is a `PollerTime` (ruling 2).
3. The text of EveryNotableChangeIsTold and ANewCloseIsToldUnlessItsWriterRecordedIt reads P2-019's `liveWrites s.gen acked.poll rec.writes` (ruling 3). The other 23 statements are the sketch's text.
4. `Told.skipsWindow`, past `waking` in the sketch, is written here with its `.openPull` case (ruling 4).
5. `Watch.lean` changes beyond its imports: two names in the audit's `predicates` (ruling 14).
6. `gate/watch-test.sh` is not in row 7b's Files column, but the suite's audit case compares its `statements` list with the audit's output byte for byte, so without the 25 names the suite fails (as P2-019's deviation 9 recorded). The list gains the 25 names in the order the audit prints them; only the lines of the list that have a new name in their range are re-wrapped at 100 columns, 14 lines out and 20 in, and the other lines stay as they were. 699 lines, within the 700 P2-019 set, so no new budget in this row; P2-021's names do not fit, so it re-budgets the suite (deferrals).
7. `Deliver.lean` passes the planned 600 lines and the design's 960 in this row (1511: 1337 before the hunters on the upgrade) and is not split here, because `Deliver/Report.lean` is outside `touches` (modules). Its new budget is 1520, was 1340.
8. New helpers that the sketch does not have: `Mark.base`, `Pending.repeats`, `Author.tier`, `Change.tier`, `Entry.closed?`, `Entry.told`, `Change.told`, `Pending.wakeFrom` (rulings 7, 12 and 16). The sketch's `ConsumerState.offer` computed `repeats` inline; it now calls `Pending.repeats`, the same value.
9. The fixtures named by the design keep their names; 25 are new (fixtures). `anOwnerComment` is built from Feed's `ownerSaid` and `Post.of`, not a struct literal (the sketch's literal no longer builds: `Via` has no `none`).

### a later Mathlib refactor

`gate/` may import only `Init`, `Std`, `Lean` and `MitosGate`, so no Mathlib here (library). Lean's own library was searched first, and no plain theorem restates a core lemma. With Mathlib, these hand-written lemmas would go or shrink:
- `View.diff_eq_nil_of_equiv` (with its local lemma on `KeyMap.diff`): with `KeyMap` as Mathlib's `AList` or `Finmap`, two equivalent maps are equal (`Finmap.ext`), and the diff of a map with itself is P2-017's DiffSelf.
- `notes_nodup`: with the notes as a `Finset` (or a `List.Nodup` built by `List.nodup_append` and `List.nodup_singleton` over the six parts), each note once is by construction; the six-way case split goes.
- `hiddenBy_eq`: with `hiddenBy` as core's `List.countP`, it is `List.countP_cons` (core, not Mathlib; library says why the sketch's form stays).
- `mem_lens` and `Subscription.lens_eq`: core's `List.mem_map`, `List.mem_filter`, `List.filter_cons` and `List.map_cons` already prove them; with `List.filterMap` for the lens, Mathlib's `List.mem_filterMap` simp set states them directly.
- `mem_facts` and `facts_eq`: unfoldings of `facts` with core's `List.mem_append` and `List.mem_filterMap`; no Mathlib lemma replaces them.
- `Mark.base_toldDown`: Mathlib's `apply_ite`, then `Bool` simp lemmas.
- `ConsumerState.repeat_offer`: Mathlib's `f^[n]` and `Function.iterate_succ_apply'` in place of core's `Nat.repeat`; the induction stays.
- The other plain theorems (`ConsumerState.ack_iff`, `ConsumerState.ack_of_nothing`, `ConsumerState.ack_offers`, `ConsumerState.offer_marks`, `mem_report`, `aFactTheTopicTellsIsReported`, `waking_nothing_iff`, `Change.told_eq_some_iff`, `Entry.told_eq_some_iff`, `Subscription.tells_iff`, `Subscription.holds_iff`, `Scope.coversItem_items`, `Told.skipsWindow_iff`, `mem_notes` and the `_eq` theorems) are about this row's own definitions and have no Mathlib replacement.

## Done when
- [x] row 7b's Check column in `tasks/502-watch/PR-SEQUENCE.md` holds, and all `checks` pass locally, but `cheats` and `lake check`, which need `bwrap` (checks)
- [x] no `sorry`, no new axioms: `Watch.lean`'s audit ran and found a theorem for every statement, and every `MitosGate.Watch` constant uses only `propext`, `Classical.choice` and `Quot.sound` (checks)
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved, and each of the 155 wrong versions fails the build, the suite and a decide fixture, rows 104 to 155 also with every characterizing theorem proved by `sorry` (threat_model, wrong versions, the hunters on the upgrade)
- [x] run-log record written (ops/runs/: the planner's and the builder's)
- [ ] `cheats` passes in CI, and the PR body carries the local error text
