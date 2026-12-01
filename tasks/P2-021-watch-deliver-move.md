# tasks/P2-021-watch-deliver-move.md

phase: 2 (Watch track, #502; milestone 6)
goal: When a wait ends (the cut, the moment, `nextMove`, `finish`) and the text of every line it prints, the trailer's subscription flags included, are fixed, so a caller that copies the trailer keeps its topic and never spins, and a healthy wait never ends blind; the 28 statements are proved.
statement: none locked. Named and audited in `gate/MitosGate/Watch.lean`: the 24 statements of `Watch/Deliver/Move.lean` and the 4 of `Watch/Render.lean` (statements). Among them are CopiedTrailerNeverSpins, OfferMarksTheReportedState, TheOfferIgnoresTheSubscription, QuietCatchAllHidOnlyPeers, AHealthyWaitNeverEndsBlind and AnOwnedEndIsNeverCut (new, the deferral).
touches: gate/MitosGate/Watch/Deliver.lean (moved by `git mv` to gate/MitosGate/Watch/Deliver/Report.lean, with 6 fixtures added and nothing else changed), gate/MitosGate/Watch/Deliver/Move.lean (new), gate/MitosGate/Watch/Render.lean (new), gate/MitosGate/Watch.lean (the imports), gate/watch-test.sh (the 28 names of the audit list), tasks/P2-021-watch-deliver-move.md, tasks/P2-021-watch-deliver-move/ (`edits.json`, `run.py` and `report.py`, the functional scratch cases from #570, #813 item 7), ops/runs/
must_not_touch: gate/MitosGate/Util.lean, statements.lock, models.lock, core/, eval/cheats/, .github/, every existing gate/ module outside `touches` (imported, never moved or edited), and every path outside `touches` (`tasks/502-watch.md`, must_not_touch)
checks: `lake build`, `lake exe mitos-gate imports`, `lake exe mitos-gate lock --check`, `lake exe mitos-lint-test`, `lake exe mitos-gate cheats` (run locally because the row touches `gate/`; it needs `bwrap`), `bash gate/watch-test.sh`, `shellcheck -x gate/watch-test.sh`, `python3 -I .github/scripts/gate-tests.test.py`, `bash .claude/scripts/plan-tasks.test.sh`, `lake exe mitos-gate runlog --head ops/runs`, and the decide fixtures of `Deliver/Move.lean`, `Render.lean` and the 6 of `Deliver/Report.lean`. The design-time baseline and this branch’s verification are recorded separately below.
budget: 20 iterations · 2h wall · 1.0M tokens. It was re-budgeted at the upgrade (Design, budget). `tasks/502-watch.md` had 130 · 6h · 5M.
escalation: hint → automation → stronger model → pair → split → revisit statement (a statement that looks false gets its counterexample written here and goes to the owner)

## Context
- Plan row P2-021 in `plan/phase-2.md` (Watch track), issue [#570](https://github.com/kitimark/mitos/issues/570). It is PR 7c of `tasks/502-watch/PR-SEQUENCE.md` (Rows). Tracker [#502](https://github.com/kitimark/mitos/issues/502), milestone [Watch: one Lean waiter for GitHub (#502)](https://github.com/kitimark/mitos/milestone/6).
- Waits for: P2-020 ([#569](https://github.com/kitimark/mitos/issues/569)).
- Amendment 1 (`tasks/502-watch/AMENDMENT-1.md`, landed by PR 0b) changed this row: the trailer prints the subscription's flags, the offer ignores the subscription, and a quiet end acks nothing the subscription selects; 27 statements, was 24.
- Role: PR owner, hard (`opus`, `xhigh`). The row touches `gate/`, so it is trust-critical: it also needs an `opus` verifier at `xhigh` or above, and the owner merges it.
- The design: `tasks/502-watch.md` (the Design block) and `tasks/502-watch/` (`DESIGN.md` with the owner's questions, `PR-SEQUENCE.md`, `HANDOVER.md`, `REVIEW-LOG.md` and `sketch/`). The approved build-depth revision below defines this slice.
- This task implements the [approved handoff](https://github.com/kitimark/mitos/issues/570#issuecomment-7305299179) and the build-depth design in [part 1](https://github.com/kitimark/mitos/issues/570#issuecomment-7305292348) and [part 2](https://github.com/kitimark/mitos/issues/570#issuecomment-7305292814), which includes the design-time build loop and review. The statements and module budgets below use that revision. The older 27-statement plan predated the owned-end exception in `ChecksAreCutLast` and the 28th theorem, `AnOwnedEndIsNeverCut`.

## Design
This is PR 7c of `tasks/502-watch/PR-SEQUENCE.md`. The build-depth design below records the architect’s sketch, including its historical file sizes, measurements and deferred decisions. The branch-specific case inventory and reproduction commands are under Functional scratch checks.

depth: build. The slice type-checks with the repository's toolchain (Lean v4.36.0, the version `main` pins) on top of P2-020's head `1e56b31` (#814). `lake build` passes with the files below (1419 jobs), the audit in `gate/MitosGate/Watch.lean` ran in that build, and `bash gate/watch-test.sh` reports `151 passed, 0 failed` (checks). Every body is written. The 28 statements, 74 plain theorems and 70 decide fixtures of `Deliver/Move.lean` and `Render.lean`, and the 6 fixtures added to `Deliver/Report.lean`, are proved with no `sorry`. The audit lists 130 names: the 102 of P2-013 to P2-020 and the 28 of this row. The suite compares the list in `gate/watch-test.sh` with the audit byte for byte, and that list was checked against the audit's output. The sketch is in the design sketch comments on #570: `Deliver/Move.lean`, `Render.lean` and `Watch.lean` whole, and `Deliver/Report.lean` and `gate/watch-test.sh` as diffs, because the rest of each is `main`'s file byte for byte. The approved handoff records the design's build loop. The same files also build on `main` at `d259132`, where #814 landed: `lake build`, `bash gate/watch-test.sh` (`151 passed, 0 failed`) and the other `lake exe` checks pass there (checks).
revisit_when: #814 (P2-020, #569) merged on 2026-12-01 at 05:59 UTC as `d259132`. On `main` at `d259132`, `gate/MitosGate/Watch/Deliver.lean`, `gate/MitosGate/Watch.lean`, `gate/watch-test.sh`, `gate/MitosGate/Imports.lean` and the task files of P2-020 and P2-021 are byte for byte the ones at `1e56b31`, so the sketch's `Deliver/Report.lean` is `main`'s `Deliver.lean` plus the 6 fixtures. The PR owner runs `git mv gate/MitosGate/Watch/Deliver.lean gate/MitosGate/Watch/Deliver/Report.lean` on a branch from the latest `main`, so git follows the file, and then adds the 6 fixtures. In the import closure of `MitosGate.Watch`, two files differ between `1e56b31` and `d259132`: `Util.lean` lost `copyLeanTree`, an IO helper this row does not use, and `Snapshot/Fields.lean` gained `fromRun`. `git apply --index` of the sketch passes on `d259132`, and the build and the checks marked "on `d259132`" pass there. If `main` moves again before the PR opens, the PR owner checks the same files. Re-check `interval`, `window`, `pollBudget`, `stepSeconds` and `batchCap` after P2-026's A/B (#575, `tasks/502-watch.md`, revisit_when); `freshSlack` follows from them.
reuse: P2-020's `waking`, `Pending.wakeFrom`, `report`, `facts`, `notes`, `hiddenBy`, `ConsumerState.offer` and `ConsumerState.ack`, `Told.isNote`, `Told.skipsWindow` (written there, with its `.close | .openPull => false` case), `ToldItem.subject` and `Note` (`Deliver/Report.lean`); `Shared.mark`, `Shared.noNewsSince`, `downAfter` and the `Shared` fields `lastTry`, `lastOk` and `failStreak` (Shared); `PollerTime`, `Health`, `Began`, `HeadFacts`, `Checks` and `Checks.get` (View); `Listed.all`, `Listed.ofName?` and `Run` (Observe); `Excerpt`, `Post.edited`, `Speaker` and `Place` (Voice); `iso` (Time); `oneLine`, `oneLine_printable` and `printable` (Util); `Kinds.items`, `Kinds.mem_items`, `Subscription.flags`, `Kind.name` and `Topic.catchAll` (Topic). The fixtures `sAt`, `view7`, `offered1`, `redGate`, `pendingGate`, `root`, `codex`, `noRecords`, `ownerSays`, `anUntoldPost`, `aRedCheck`, `aGreenCheck`, `anOwnerComment`, `everyNote`, `wordsOnly`, `unreadable`, `merged7`, `outsideClose`, `rootWrote`, `ownPull`, `outsidePullFacts`, `aClaudeAppPost`, `okStep`, `fixed7`, `read7`, `s0`, `tNow`, `shaA`, `shaB`, `ownerSaid`, `red7`, `shown` and `stillRefused`. And the audit of `Watch.lean`, which gains no `predicates` entry (no statement of this row uses a new predicate with arguments).
library: Lean core only. `gate/` may import only `Init`, `Std`, `Lean` and `MitosGate` (`gateImports` in `gate/MitosGate/Imports.lean`, the same on `main` at `d259132` as at `1e56b31`), so Mathlib and Batteries are closed to all three files, and none is imported. `Deliver/Move.lean` imports `MitosGate.Watch.Deliver.Report` only, and `Render.lean` imports `MitosGate.Watch.Deliver.Move` only. The definitions use core's `List.flatMap`, `List.filter`, `List.take`, `List.any`, `List.isEmpty`, `List.getLast?`, `Option.getD`, `String.intercalate`, `String.join`, `String.take` (with `toString` of the slice it gives) and `Nat.repr` (as `toString`); one fixture builds a long list with `List.range`. The proofs use these core lemmas, all from `Init`: `List.mem_filter`, `List.mem_flatMap`, `List.mem_append`, `List.mem_append_left`, `List.mem_append_right`, `List.mem_cons`, `List.mem_singleton_self`, `List.mem_of_mem_take`, `List.eq_nil_iff_forall_not_mem`, `List.any_eq_true`, `List.filter_cons`, `List.flatMap_nil`, `List.flatMap_cons`, `List.flatMap_append`, `List.cons_append`, `List.append_nil`, `List.append_assoc`, `List.length_append`, `List.length_take`, `List.take_append`, `List.take_append_of_le_length`, `List.take_of_length_le`, `List.getLast?_append`, `List.prefix_append`, `List.suffix_append`, `List.cons_prefix_cons`, `String.toList_append`, `String.append_assoc`, `String.ofList_toList`, `Nat.toList_repr`, `Nat.isDigit_of_mem_toDigits`, `Nat.le_of_lt`, `Nat.lt_of_not_le`, `Nat.le_of_not_lt`, and the `Bool` simp lemmas (`Bool.and_eq_true` and `Bool.or_eq_true` among them). `Nat.toList_repr` and `Nat.isDigit_of_mem_toDigits` are the two that `Route.lean` already uses for the same job.

Own definitions kept where a library has one, each with its reason:
- `cuttable` is `[Rank.head, .owned, .outside].flatMap` over three stable filters, where core has `List.mergeSort` by rank. `mergeSort` is defined by well-founded recursion and does not reduce under `decide +kernel`, which every cut fixture needs. `cuttable_eq` and `mem_cuttable` state it on every input.
- `Line.plain` is `Util.oneLine` with its proof. `oneLine_append`, `oneLine_of_printable`, `printable_repr`, `oneLine_lit` and `oneLine_lead` are written in `Render.lean` (about 30 lines) because `Util.lean` is outside this row's `touches`, and Util has only `oneLine_printable` and the unescape lemmas. They belong in `Util.lean` and move there in a later row (deferrals).
- `PollerTime.stamp`, `Told.rank` and the `Moment` conditions have no library counterpart.
- The sketch's own `decimal` is deleted: `toString n` is `Nat.repr`.
- Statements about how a line starts and ends use `List.IsPrefix` (`<+:`) and `List.IsSuffix` (`<:+`) on `String.toList`. Lean 4.36 also supplies `String.startsWith_string_iff`, `String.endsWith_eq_endsWith_toSlice` and `String.Slice.endsWith_string_iff`. The approved statements use character lists, which let their proofs apply core's list prefix, suffix and append lemmas directly.

Refactor-first rows this row waits for: none (a later Mathlib refactor).

### modules

| File | The one topic it owns | Lines as sketched | Budget for this row | Layout copies |
|---|---|---|---|---|
| `gate/MitosGate/Watch/Deliver/Report.lean` | what each caller is told: marks, offers and acks, the facts, the notes, the lens, the report, `waking`, what skips the window (P2-020's file, moved unchanged, plus the 6 fixtures) | 1559 (1511 moved, 48 new: the 6 fixtures and the `failing` state they share) | 1565 | `Observe/Posts.lean` |
| `gate/MitosGate/Watch/Deliver/Move.lean` | what a wait does next: the cut of a batch, the offer that goes with it, `Moment`, `firstWakeAfter` and `nextMove` | 975: 119 of definitions, 120 of statements, 408 of proofs and plain theorems, 328 of fixtures (`namespace Fixture` from line 648) | 985 | `View/Health.lean` (a part that imports its sibling) |
| `gate/MitosGate/Watch/Render.lean` | the text of every line a wait prints and of the next command, flags included | 740: 32 of the import and the header's sample lines, 181 of definitions, 24 of statements, 278 of proofs and plain theorems, 225 of fixtures (`namespace Fixture` from line 516) | 750 | `Util.oneLine` |
| `gate/MitosGate/Watch.lean` | imports of the pure modules and their audit | 106 (104 before: the `Deliver` import becomes three, `Deliver.Report`, `Deliver.Move` and `Render`) | 110 | `Snapshot.lean` |
| `gate/watch-test.sh` | the suite; this row adds the 28 audited names | 712 (699 before: 13 lines of the list re-wrapped at 100 columns into 26) | 720 (deviation 4) | `gate/speech-test.sh` |

No `Deliver.lean` stays behind. The move is a rename in `git diff -M` (96 % similar, one hunk of 48 added lines at line 1509), so a reviewer reads only the 6 fixtures. `Watch.lean` was the only module that imported `MitosGate.Watch.Deliver`, and it now imports the three files. P2-022 imports `MitosGate.Watch.Deliver.Move` or `MitosGate.Watch.Render` (lines for #571). `Deliver/Move.lean` imports `Deliver/Report.lean` and `Render.lean` imports `Deliver/Move.lean`, so no part imports a later one. `tasks/502-watch.md` budgets `Deliver.lean` at 960 for rows 7b and 7c together and `Render.lean` at 240. P2-020 already passed the first (1511, deviation 7 there), so this row's budgets are each part's own (deviation 5).

### types

As built (the bodies are in the files; the signatures below are exact):

```lean
-- Deliver/Move.lean
Told.isWords Told.isHead Told.isEnd : Told → Bool  -- isEnd: a `closed` or `gone` item
inductive Rank | kept | head | owned | outside   -- DecidableEq, Repr
Told.rank        : Told → Rank   -- kept: words, a note, or an owned end; then a head; then owned; else outside
structure Batch where shown : List Told; more : Nat                -- DecidableEq
batchCap         : Nat := 30
cuttable         : List Told → List Told   -- the head, owned and outside lines, each rank in report order
cut              : (cap : Nat) → List Told → Batch
                   -- ⟨ts.filter (·.rank == .kept) ++ (cuttable ts).take cap, (cuttable ts).length - cap⟩
finish           : Consumer → Subscription → Records → (cap : Nat) → ConsumerState → Shared
                     → Batch × ConsumerState  -- (cut cap (report c sub rec cs.under.topic ...), cs.offer s sub)
interval window pollBudget stepSeconds : Nat     -- 60 60 90 2
stepMs           : Nat := 1000 * stepSeconds     -- what `.sleep` stands for
freshSlack       : Nat := (pollBudget - interval) + stepSeconds    -- 32
firstWakeAfter   : Option PollerTime → PollerTime → (waking : Bool) → Option PollerTime
structure Moment where private mk :: now started deadline lastTry lastOk failStreak : Nat
                       waking words told : Bool; firstWake : Nat; leaseBusy : Bool  -- DecidableEq, Repr
Moment.of        : (now started deadline : PollerTime) → Shared → List Told → (waking : Bool)
                     → (firstWake : Option PollerTime) → (leaseBusy : Bool) → Moment
Moment.minutes   : Moment → Nat                  -- (now - started) / 60, whole minutes
inductive Move | deliver | poll | sleep | quiet | blind   -- sleep has no argument: it sleeps stepMs
pollDue          : Moment → Bool
Moment.mustDeliver Moment.wantsPoll Moment.atEnd Moment.fresh : Moment → Bool
Moment.ending    : Moment → Move                 -- told: deliver; else fresh: quiet; else blind
nextMove         : Moment → Move

-- Render.lean
abbrev Line := Excerpt                           -- a string that is printable by its type
Line.plain       : String → Line                 -- ⟨oneLine s, oneLine_printable s⟩
instance : Append Line
kindsText        : List Kind → String
Scope.text Topic.text Flag.text Subscription.text : … → String
structure Invocation where consumer : Consumer; sub : Subscription; max : Option Nat
Invocation.next  : Invocation → (seen : Nat) → Line            -- the command, ending in ` --seen n`
Invocation.nextLine : Invocation → Nat → Line                  -- `watch: next: ` ++ the command
Place.word Author.suffix Listed.name Run.text Checks.text PullFacts.text sha7 HeadRoute.word
  PollerTime.stamp : … → String
Health.words Health.advice : Health → String
Health.line      : Health → Option Began → Line
Change.line Post.line Refused.line Note.line ToldItem.line : … → Line   -- ToldItem, not the sketch's Item
toolNoteLine     : String → Line                 -- the stale-tool note, in a batch or on stderr
Post.who Post.mark : Post → String
newlyHeard newlyHidden : (was now : Topic) → List Kind
batchLines       : Invocation → Batch → (offer : Nat) → (toolNote : Option String) → List Line
quietLine        : Invocation → (minutes offer : Nat) → Line
blindLine        : Invocation → (minutes offer : Nat) → (since : PollerTime) → Excerpt → Line
```

How the bodies read, where the sketch had `panic!`, a literal or an unnamed rule:
- `Told.rank` is the one classifier the cut reads. A line is `kept` when it is the owner's words (tier `words`), a note, or an owned end (`closed` or `gone` at tier `owned`, the deferral). Otherwise it is a `head` when it is a head line, whatever its tier, so an outside check ranks with the checks as the sketch's `cut` had it. Otherwise it is `owned` at tier `owned`, and `outside` for the rest. `cut cap ts` keeps every `kept` line in report order, then takes `cap` lines of `cuttable ts` (the heads, then the owned lines, then the outside lines, each rank in report order), and `more` counts the cuttable lines it did not take. So TheCutCountsEveryLine is arithmetic, not a policy (`length_cuttable`).
- `Moment.of` reads each field from its own source (`s.lastTry`, `s.lastOk`, `s.failStreak`). It takes `words` as `ts.any Told.skipsWindow` and `told` as `!ts.isEmpty`, so those two cannot disagree with the list, and `firstWake` defaults to `now`. The constructor is private, so a caller cannot write a `Moment` that the list and the state do not support. The statements still quantify over every `Moment` (`∀ m : Moment`), including ones `Moment.of` never builds, which is stronger.
- `firstWakeAfter fw now waking` is the window's rule for the loop. Once set, the first wake is kept; before it, a look that wakes sets it to `now`, and one that does not leaves it unset. The loop keeps its value between looks and passes it to `Moment.of` (lines for #571). `Moment.minutes` is the wait's length in whole minutes, which `quietLine` and `blindLine` print.
- `nextMove m`: deliver when the wait is woken and a word skips the window, or the window since the first wake has run, or the deadline came (`mustDeliver`). Else, when the wait is over (`atEnd`: one poll budget past the deadline, or at the deadline with no poll to start), the `ending`. Else poll when one is due and fits before the deadline, or is the wait's first (`wantsPoll`), and sleep in place of the poll when the lease is busy. Else sleep. `mustDeliver`, `wantsPoll`, `atEnd` and `fresh` are named conditions, each with an `iff` theorem, and the five `nextMove_*_iff` theorems read each move off them.
- `Moment.fresh m`: the earlier of now and the deadline is at most `interval + pollBudget + freshSlack` after the last good read, and the failure streak is below `downAfter`.
- `stepSeconds := 2` names the loop's step, and `stepMs := 1000 * stepSeconds` is what `.sleep` stands for (the sketch's `.sleep 2000`). `freshSlack := (pollBudget - interval) + stepSeconds` is 32, so the fresh bound `interval + pollBudget + freshSlack` is `2 * pollBudget + stepSeconds`, 182 (`freshBound_eq`, which needs `interval ≤ pollBudget`, `interval_le_pollBudget`). The derivation rests on three assumptions about the loop, which P2-022 states and tests (lines for #571):
  1. `lastOk` is the poller time that the look read when the last good poll started.
  2. A started poll ends within `pollBudget` seconds.
  3. Between a poll's end and the next look, the loop sleeps at most one step, and a look reads the clock less than a second after it starts.

  Take a healthy wait whose last good poll started at `L`. That poll ended by `L + 90`, and the next look read the clock at `L + 93` at the latest (one step of 2 s, a look under a second, and `L` itself read by a whole-second clock). A poll was due there, because `interval ≤ pollBudget`. So the wait ends without another poll only when no poll fits, that is `deadline < now + pollBudget`, and on a whole-second clock `deadline ≤ L + 93 + 89 = L + 182`. The earlier of now and the deadline is then at most `L + 182`, which is the fresh bound, so the wait ends quiet. The sketch's 10 was worked out for the steps alone. It was too small as soon as a poll ran longer than the interval: a healthy wait whose polls each took 80 s could end blind. `aSlowHealthyWaitPollsOnceMoreOrEndsQuiet` walks that wait: one more poll at `L + 93` when the deadline is `L + 183`, a sleep when it is `L + 182`, then a quiet end at `L + 182`, and a blind end one second later. `theFreshnessEdgeIs182SecondsAfterTheLastRead` pins the edge from both sides.
- `toolNoteLine t` is the one printer of the stale-tool note. `batchLines` prints it in a batch, and P2-022 prints it to stderr at a quiet or blind end (lines for #571), so the text has one source.
- `Line.plain` escapes with `oneLine`, once. Parts that are already `Line`s (`Post.excerpt`, `Note.down`'s `why`, `Refused.why`) are appended and never passed through `oneLine` again, because `oneLine` escapes the backslash of an escape.
- `Post.line`: `owner <place> <id> on #<thread>[ (edited)]: ` for a typed post; `agent <place> <id> (<slug>) on #<thread>[ (edited)]: ` for an app's; and `<place> <id> on #<thread>[ (edited)] (no app key: the owner or an unrecorded agent): [<state>: ]` for an untold one. The excerpt follows each. Only a typed post is ever called the owner.
- `Health.line h (some b)` is `<what> since <iso b.time>`, and `Health.line h none` is `<what> cleared`. `Health` carries the time the alarm was first seen (`Began.time`, GitHub's clock) and no age. `ToldItem.line` is a function of the item alone, so it cannot say "12 min after its push" as the sketch's header and `watch-github.sh` do (deviation 8).
- `Note.down`'s `since` is a `PollerTime` (P2-020, ruling 2). `PollerTime.stamp` prints it as the date it names, or `the first poll` for 0, which is `Shared.start`'s `lastOk`. That is the one place a poller time becomes text; it compares nothing.
- `Invocation.next` is one `Line.plain` of the whole command: `.claude/scripts/watch.sh wait --as <app>/<name>`, the subscription's flags in `Subscription.flags` order, ` --max <n>` when set, and ` --seen <n>`. `toString` of a `Nat` is `Nat.repr` (library).

### statements

The 28 audited names, word for word as in the files. 24 are in `Deliver/Move.lean`: WordsAreNeverCut, NotesAreNeverCut, AnOwnedEndIsNeverCut (new, the deferral), OutsideIsCutFirst, ChecksAreCutLast, TheCutCountsEveryLine, OfferMarksTheReportedState, TheOfferIgnoresTheSubscription, CopiedTrailerNeverSpins, SkipsWindowIsTheWordsKind, OnlyPossibleOwnerWordsSkipTheWindow, OwnerWordsAreNotHeld, WakeIsDelivered, CoalescingNeverPassesOneWindow, NeverEarlyEmpty, QuietEndAcksNothingUnshown, QuietCatchAllHidOnlyPeers, EndsWithinOneBudget, QuietOnlyAfterAFreshRead, BlindOnlyWithoutAFreshRead, AHealthyWaitNeverEndsBlind, TheFirstPollIsAlwaysTried, ABusyLeaseNeverPolls and NoPollPastTheBudget. 4 are in `Render.lean`: EveryLineIsOneLine, OwnerWordsNameTheirId, OnlyTypedWordsAreCalledTheOwners and TheLastLineIsTheNextCommand. Each is a `def X : Prop` with no argument, with a theorem of the lower-cased name. The audit refuses a `sorry` and any axiom but the three standard ones.

22 texts are the sketch's, compared with whitespace folded by a script over both files. AnOwnedEndIsNeverCut is new. Five differ (deviation 2). ChecksAreCutLast is weakened only as far as the deferral requires: it allows an owned end in a batch that cut a head, because an owned end is never cut. The other four change only how a line's text is read (`Line`, `<+:` and `<:+`):

```lean
def AnOwnedEndIsNeverCut : Prop :=
  ∀ cap ts, ∀ t ∈ ts, t.tier = .owned →
    ((∃ cl, t.item = .closed cl) ∨ ∃ p a, t.item = .gone p a) → t ∈ (cut cap ts).shown

def ChecksAreCutLast : Prop :=
  ∀ cap ts, (∃ t ∈ ts, t.isHead = true ∧ t ∉ (cut cap ts).shown) →
    ∀ u ∈ (cut cap ts).shown,
      (u.isWords || u.isNote || u.isHead || (u.isEnd && u.tier == .owned)) = true

def EveryLineIsOneLine : Prop :=
  (∀ i b offer note, ∀ l ∈ batchLines i b offer note, ∀ c ∈ l.text.toList,
      printable c = true ∨ c = '\\') ∧
  (∀ i minutes offer, ∀ c ∈ (quietLine i minutes offer).text.toList,
      printable c = true ∨ c = '\\') ∧
  (∀ i minutes offer since why, ∀ c ∈ (blindLine i minutes offer since why).text.toList,
      printable c = true ∨ c = '\\')

def OwnerWordsNameTheirId : Prop :=
  ∀ p : Post, p.speaker = .typed →
    ("owner " ++ p.place.word ++ " " ++ toString p.id ++ " on #" ++ toString p.thread).toList <+:
      (ToldItem.post p).line.text.toList

def OnlyTypedWordsAreCalledTheOwners : Prop :=
  ∀ p : Post, p.speaker ≠ .typed → ¬ "owner ".toList <+: (ToldItem.post p).line.text.toList

def TheLastLineIsTheNextCommand : Prop :=
  (∀ i b offer note, (batchLines i b offer note).getLast?.map (·.text) =
      some ("watch: next: " ++ (i.next offer).text)) ∧
  (∀ i minutes offer, ("; next: " ++ (i.next offer).text).toList <:+
      (quietLine i minutes offer).text.toList) ∧
  (∀ i minutes offer since why, ("; next: " ++ (i.next offer).text).toList <:+
      (blindLine i minutes offer since why).text.toList)
```

No statement is locked, so a weakened statement with its proof builds (#754 item 18, the owner's, unchanged).

### threat_model

In scope, each with the theorem that states its result on every input (#759): an equation or an iff for each case, so it fixes the function's value on every input. The named theorems quantify over all inputs. The fixtures check individual observations. The architect’s original evidence covers 227 proposed edits. This implementation’s scratch run covers the selected timing, ordering and presentation cases under Verification.

| Function | Characterizing theorem |
|---|---|
| `Told.isWords` | `Told.isWords_iff` |
| `Told.isHead` | `Told.isHead_iff` |
| `Told.isEnd` | `Told.isEnd_iff` |
| `Told.rank` | `Told.rank_eq_kept_iff`, `Told.rank_eq_head_iff`, `Told.rank_eq_owned_iff`, `Told.rank_eq_outside_iff` (with WordsAreNeverCut, NotesAreNeverCut and AnOwnedEndIsNeverCut) |
| `cuttable` | `cuttable_eq`, `mem_cuttable`, `length_cuttable` |
| `cut` | `cut_shown` (its text), `cut_more`, `mem_cut` (which lines are shown), with OutsideIsCutFirst, ChecksAreCutLast and TheCutCountsEveryLine |
| `finish` | `finish_eq`, with OfferMarksTheReportedState and TheOfferIgnoresTheSubscription |
| `firstWakeAfter` | `firstWakeAfter_eq` |
| `Moment.of` | `Moment.of_fields` (every field, from its source), with OnlyPossibleOwnerWordsSkipTheWindow and QuietEndAcksNothingUnshown |
| `Moment.minutes` | `Moment.minutes_eq` |
| `pollDue` | `pollDue_iff` |
| `Moment.mustDeliver` | `Moment.mustDeliver_iff` (with OwnerWordsAreNotHeld, WakeIsDelivered and CoalescingNeverPassesOneWindow) |
| `Moment.wantsPoll` | `Moment.wantsPoll_iff` |
| `Moment.atEnd` | `Moment.atEnd_iff` |
| `Moment.fresh` | `Moment.fresh_iff` (with QuietOnlyAfterAFreshRead, BlindOnlyWithoutAFreshRead and AHealthyWaitNeverEndsBlind) |
| `Moment.ending` | `Moment.ending_iff` |
| `nextMove` | `nextMove_deliver_iff`, `nextMove_quiet_iff`, `nextMove_blind_iff`, `nextMove_poll_iff`, `nextMove_sleep_iff`: one condition for each move, each an `iff` over the named conditions above |
| `stepMs`, `freshSlack` | `stepMs_eq`, `freshSlack_eq`, `freshBound_eq` and `interval_le_pollBudget` |
| `Line.plain`, `Append Line` | `Line.plain_text`, `Line.append_text`, `oneLine_append`, `oneLine_of_printable` |
| `toolNoteLine` | `toolNoteLine_eq` |
| `kindsText` | `kindsText_eq` (the empty list is `none`; a list is its names joined by commas) |
| `Scope.text`, `Topic.text`, `Flag.text`, `Subscription.text` | `Scope.text_eq`, `Topic.text_eq`, `Flag.text_eq`, `Subscription.text_eq` (the flags, in `Subscription.flags` order) |
| `Invocation.next`, `Invocation.nextLine` | `Invocation.next_eq`, `Invocation.nextLine_eq`, with TheLastLineIsTheNextCommand |
| `Place.word`, `Author.suffix`, `Run.text`, `HeadRoute.word` | `Place.word_eq`, `Author.suffix_eq`, `Run.text_eq`, `HeadRoute.word_eq` |
| `Listed.name` | `Listed.ofName?_name`, a round trip: the parser reads back every name the printer gives. It does not say that a check has only one accepted spelling; that is `Listed.ofName?`'s (P2-016) |
| `Checks.text`, `PullFacts.text`, `sha7`, `PollerTime.stamp` | `Checks.text_eq`, `PullFacts.text_eq`, `sha7_eq`, `PollerTime.stamp_eq` |
| `Health.words`, `Health.advice`, `Health.line` | `Health.words_eq`, `Health.advice_eq`, `Health.line_eq` |
| `Change.line`, `Refused.line`, `Note.line`, `ToldItem.line` | `Change.line_eq` (8 cases), `Refused.line_eq`, `Note.line_eq` (6 cases), `ToldItem.line_eq` (6 cases) |
| `Post.who`, `Post.mark`, `Post.line` | `Post.who_eq`, `Post.mark_eq`, `Post.line_eq` (a case for each speaker), with OwnerWordsNameTheirId and OnlyTypedWordsAreCalledTheOwners |
| `newlyHeard`, `newlyHidden` | `newlyHeard_iff`, `newlyHidden_iff` |
| `batchLines`, `quietLine`, `blindLine` | `batchLines_eq`, `quietLine_eq`, `blindLine_eq`, with EveryLineIsOneLine and TheLastLineIsTheNextCommand |

Out of scope, closed list, each with its reason:
- The callers of this row's functions: the `wait` loop, which reads the clock, takes the lease, keeps `firstWakeAfter`'s value, sleeps `stepMs` and calls `Moment.of`, `nextMove`, `finish` and `batchLines`; the store's codec of `ConsumerState`; and `own` and `status` (P2-022, #571). They are not written yet, and their row's threat model names them. `nextMove` says what a moment calls for. That the loop does it, and the three loop assumptions under `freshSlack` (types), are the shell's, tested by P2-022's fake-`gh` cases with a fixed clock and measured by P2-026's A/B.
- The inputs of a `Moment`: that `now`, `started`, `deadline` and `leaseBusy` are true. A wrong clock gives a wrong move. `PollerTime` and `Epoch` stay distinct types (P2-016), so GitHub's clock cannot enter a `Moment`. The poller's own clock is the shell's reading (#571).
- The values of `interval`, `window`, `pollBudget`, `stepSeconds` and `batchCap` (60, 60, 90, 2 and 30). They are constants of the design, which a theorem could only restate. `theStepAndItsSlackAreNamed` pins them with `stepMs`, `freshSlack` and `downAfter`, the boundary fixtures pin what they do, and P2-026's A/B re-checks them (revisit_when).
- The wording of a line beyond what the four Render statements and the 26 Render fixtures pin. `Change.line_eq` and its siblings restate their function (#754 item 23, the class P2-020's `Note.told_eq` is in). One exact-text fixture for each constructor of `ToldItem`, `Note`, `Health` and `Refused`, for each of `Post`'s three speakers, for an edited post of each kind, and for a head change with a before, pins it.
- That a printed `next` command can be run when a consumer name holds a character `oneLine` escapes, or shell syntax. Such a name prints escaped, as one line, and the command is not the one meant. Refusing such a name is the `--as` parser's: P2-022's `consumer?` restricts `--as` to a safe alphabet (lines for #571). `oneLine_injective` (Util) already says that two names do not print alike.
- That `minutes` in `quietLine` and `blindLine` is the wait's length and that `offer` is the offer's number: the shell passes `m.minutes` and `cs'.offers` (#571).
- The order of `shown`: `cut_shown` states it (the kept lines in report order, then the cuttable lines, each rank in report order). No statement says that the printed order matches the report's, because the cut moves the cuttable lines after the kept ones by design (`theCutFillsHeadsThenOwnedThenOutside`, `neverCutLinesComeFirstInReportOrderThenTheRanked`).
- The text of a statement, as in P2-020 (#754 item 18, the owner's). The Watch statements have no lock, so a statement weakened together with its proof builds. EveryLineIsOneLine is the extreme case: it holds by the type of a line, so its proof is a few lines. What it says is kept by `Excerpt`'s proof field, which `Line.plain` and `Append Line` discharge. A lock on the Watch statements, or an audit list of the characterizing theorems (#813 item 8), is the owner's call.
- A metaprogram in a Watch module that edits the environment or the compiler (#754 item 21, the owner's). This row adds none: no `run_cmd`, `#eval`, `elab`, `macro`, `initialize` or `set_option` (checked with `grep`).

Compiled code: the class of a declaration whose compiled code is not its definition is covered by the Watch audit in `gate/MitosGate/Watch.lean`. The audit walks every constant a `MitosGate.Watch` declaration uses. It refuses `unsafe`, `implemented_by`, `extern`, the body of a `partial` definition, a hand-written `_unsafe_rec`, and `init`, `builtin_init`, `initialize` and `builtin_initialize` code. It also walks the code that a `csimp` theorem swaps in, and refuses such a theorem that rests on any axiom but `propext`, `Classical.choice` and `Quot.sound` (P2-019, compiled code; #754 items 20 and 22). `Init`, `Std` and `Lean` are trusted, which covers core's `Nat.repr`, `String.intercalate`, `String.join`, `String.take` and `String.ofList`, whose compiled code Render runs. A metaprogram that edits the environment is out of scope (above). This row adds none of these: `grep` of `Deliver/Move.lean` and `Render.lean` finds no `partial`, `unsafe`, `implemented_by`, `extern`, `csimp`, `init` or `initialize`. `Watch.lean` imports the three files, and the audit passed in the build and in the suite (checks).

### plain theorems

74, all before `namespace Fixture`: 33 in `Deliver/Move.lean` and 41 in `Render.lean`. Most are the characterizing theorems the threat_model table names. These others are used by the statements' proofs or close a question:
- `Change.words_not_mem_kinds` (no change is of kind `words`, for SkipsWindowIsTheWordsKind).
- `interval_le_pollBudget` and `freshBound_eq` (the derivation of `freshSlack`, types).
- In `Render.lean`: `printable_repr` (every digit of a number is printable), `printable_word` and `printable_who` (the lead of a post line is printable), and `oneLine_lit` and `oneLine_lead` (`oneLine` leaves a printable literal as it is), which the proofs of OwnerWordsNameTheirId, OnlyTypedWordsAreCalledTheOwners and TheLastLineIsTheNextCommand read.

The architect describes the original mutation checks in [design part 2](https://github.com/kitimark/mitos/issues/570#issuecomment-7305292814). The implementation’s selected checks and their method are documented under Functional scratch checks.

### fixtures

Decide fixtures, all in `namespace Fixture` of their file, all proved by `decide +kernel` over closed terms (no `decide` over a range, no `set_option`, so `maxHeartbeats` and `maxRecDepth` are the defaults). For #759, the architect recorded a separate proof-neutralization experiment. This branch keeps every characterizing proof and checks a concrete kernel decision for each of its selected cases. The Watch audit does not ask for them file by file; it asks only that the tree has at least one `MitosGate.Watch.Fixture` theorem.

`Deliver/Report.lean`, 6 new, for #813 item 12 (each catches a wrong version that, before, failed only a characterizing theorem): `aDownNoteNamesTheLastGoodReadNotTheLastTry` (`lastTry` and `lastOk` differ), `anUpIsToldAtEveryStreakBelowTheLimit` (streaks 0, 1, 4 and 5), `aStaleMarkReadsTheRecordsOfTheCurrentGeneration`, `aGapIsToldAndWakesWhileDown`, `aPullThatTurnsOutsideIsToldAtTheTierOfWhatItBecame` and `aHiddenFactReadTwiceIsCountedTwice`. They share one new state, `failing`.

`Deliver/Move.lean`, 44. They are built through `report`, `waking` and `Moment.of` where the input is a state, and through the literal `lit` where the input is a moment. `waitAt` reads the report and the wake under `cs.under.topic`, as `finish` does:
- the window: `ownerWordsSkipTheWindow`, `untoldWordsSkipTheWindow`, `anAgentAppPostWaitsForTheWindow` (59 and 60 seconds), `aWindowThatEndsAtTheDeadlineDelivers`, `aWakeAtTheDeadlineIsDeliveredBeforeTheFirstPoll`, `aWindowStartsAtTheFirstWakeAndALaterWakeKeepsIt` (`firstWakeAfter` over four looks, and the window from the first wake, not the later one);
- the trailer: `copiedTrailerBlocks`, `copiedTrailerBlocksAcrossARereadPoll` (two real `okStep` polls of the same data, the second `tNow + 60` later);
- the end: `anOutsidePullRidesToTheDeadline`, `aClaudeAppPostEndsQuietForTheRootAndWakesCodex`, `nothingToldEndsQuiet`, `aToldItemAtTheEndIsDelivered`, `aHealthyWaitAtTheDeadlineEndsQuiet`, `theFreshnessEdgeIs182SecondsAfterTheLastRead` (1557 blind, 1558 quiet), `aSlowHealthyWaitPollsOnceMoreOrEndsQuiet` (types), `aFailingGitHubEndsBlindNotQuiet` (streaks 4 and 5), `aRidingBatchIsDeliveredWhileGitHubFails` (a riding line is delivered at the deadline while GitHub fails, and the same wait with nothing told ends blind), `aWaitPastItsBudgetEndsEvenWithTheFirstPollUntried`, `aWakeWinsOverTheEnd`, `aWaitCountsTheWholeMinutesSinceItStarted` (27, 26, 28 and 0 minutes);
- the poll: `theFirstPollIsTriedEvenOnAZeroLengthWait`, `aFirstPollThatFailedIsNotTriedAgainPastTheFit`, `aBusyLeaseSleepsAndAWokenWaitDeliversAnyway`, `aPollIsDueAfterOneIntervalAndAfterTheClockGoesBack`, `aDuePollThatDoesNotFitIsNotStarted`, `aMomentReadsEachFieldFromItsOwnSource`, `aMomentSaysWordsOnlyWhenSomeLineSkipsTheWindow` (no line, a word after a check, two checks), `aPollJustTriedAtTheStartIsTheFirstPoll` (a poll tried at the start second is not the first poll), `theStepAndItsSlackAreNamed` (2, 2000, 32, 182 and `downAfter` 5);
- the cut: `theCutFillsHeadsThenOwnedThenOutside`, `neverCutLinesComeFirstInReportOrderThenTheRanked` (the kept lines in report order, then the ranked ones, at two caps), `aCheckOnOwnedOrOutsideRanksFirstByKindNotByTier`, `anAlarmRanksWithItsTierNotWithTheChecks` (a health alarm is not a head line), `wordsNotesAndOwnedEndsSurviveACutOfZero`, `anOutsideCloseIsCutLikeAnyOutsideLine`, `anUnreadableCloseIsCutLikeAnyOwnedLine` (a `refused` item is not an end; production tells it at tier `words`, so WordsAreNeverCut keeps it, and the fixture pins `Told.isEnd` on a literal at tier `owned`), `aFullBatchOfOutsideLinesStillShowsTheWords`, `aRankKeepsReportOrderInsideEachRank` (two lines of each rank cut at 1, in both orders for the heads), `aRidingCheckIsStillAHeadAndAQuietWordIsStillWords`, `everyOwnedEndSurvivesACutOfZero` (an unmerged own close and an owned `gone` of an outside pull);
- the offer: `finishCutsTheReportAndOffersTheState`, `finishCarriesTheRedeliveryOfAnUntakenOffer` (an untaken offer's replay note is shown and the next offer is numbered past it), `finishReadsTheTopicTheStateWasUnder`, `theOfferIsTheSameUnderAnyFlags`.

`Render.lean`, 26: the four of the sketch (`theDefaultPrintsNoFlag`, `aFailuresAgentsFlags`, `aRidingRootsFlags`, `aPrOwnersFlags`) and `everyFlagComesInTheOrderTheParserReadsThem` (two canonical subscriptions; `--topics none` is a spelling the parser refuses, so it is not printed), `theTrailerNamesItsFlagsAndTheOffer`, `aBatchEndsWithTheCommand`, `theMoreLineCountsTheLinesNotShown` (one shown line and 4 more), `theToolNoteNamesTheStaleHeadAndTheBuild`, `aQuietEndAndABlindEndEachNameTheNextCommand`, `everyPullLineSaysWhoseItIs`, `anOpenedOutsidePullAndARelabelledOwnPullSaySoWhoseTheyAre`, `aChangeWithNothingToReadStillHasALine` (a pull or a head with no facts, a head that left, an alarm that began and one that cleared), `everyHeadLineListsTheChecksThatExist`, `aHeadThatHadChecksPrintsTheChecksAndTheShaItHasNow`, `everyKindOfPostSaysWhoSpoke`, `everyKindOfPostSaysWhenItWasEdited` (an edited owner comment and an edited review with no app key), `everyKindOfUnreadableItemSaysWhatToRead`, `anUnreadablePostNamesItsPlaceAndAnOwnGoneNamesNoAuthor`, `everyNoteHasItsLine`, `aNarrowedTopicNamesWhatItHidesAndAWidenedOneWhatItHears`, `aTopicNamesItsKindsAndItsScope`, `everyAlarmSaysSinceWhenAndAClearedOneSaysCleared`, `aHostileValueIsEscapedNotPrinted` (a newline in a slug, an ESC in a body and a newline in a consumer name each print as `\u{...}` and never break the line), `anOwnerCommentNamesItsIdAndAnAgentNeverIsCalledTheOwner` and `anUnreadHeadNamesTheRouteItCouldNotRead` (the line of an unread alarm for each of the three head routes).

The kernel check of a fixture is quadratic in the longest literal it prints (`oneLine` over a string literal). So no fixture line is longer than 135 characters, and the newTopic line is built from four short `Line.plain` parts: a 300-character literal cost 16 s. `Render.lean` checks in about 30 s of CPU, 90 % of it in the fixtures (checks).

The design's fixtures (`tasks/502-watch.md`, fixtures; row 7c's Check column) all keep their names: the window fixtures `ownerWordsSkipTheWindow`, `untoldWordsSkipTheWindow` and `anAgentAppPostWaitsForTheWindow`; `copiedTrailerBlocks` and `copiedTrailerBlocksAcrossARereadPoll`; the ride-along and healthy-end fixtures `anOutsidePullRidesToTheDeadline`, `nothingToldEndsQuiet` and `aHealthyWaitAtTheDeadlineEndsQuiet`; and the four Render fixtures.

### Design-time checks

Each command ran from the worktree root (P2-020's head `1e56b31` plus this row's files) with the Lean v4.36.0 release first on `PATH` (elan was not used), as `flock <the shared lock> timeout 1500 <command>`, one heavy build at a time. The rows that start "On `d259132`" ran again after the same files were applied on `main` at `d259132`, where #814 landed.

| Command | Result |
|---|---|
| `lake env lean gate/MitosGate/Watch/Deliver/Report.lean` | exit 0, 0 errors, 0 warnings (4.1 s) |
| `lake env lean gate/MitosGate/Watch/Deliver/Move.lean` | exit 0, 0 errors, 0 warnings (2.8 s) |
| `lake env lean gate/MitosGate/Watch/Render.lean` | exit 0, 0 errors, 0 warnings (33.8 s; about 90 % of it is the 26 fixtures) |
| `lake build MitosGate.Watch` | exit 0, `Build completed successfully (71 jobs)`; `MitosGate.Watch.Deliver.Report` 3.5 s, `MitosGate.Watch.Deliver.Move` 2.4 s, `MitosGate.Watch.Render` 33 s, `MitosGate.Watch` (the audit) 1.1 s |
| `lake build` | exit 0, `Build completed successfully (1419 jobs)`; the only warnings are `core/Mitos/Core/Graph.lean`'s, which `main` has |
| `bash gate/watch-test.sh` | exit 0, `151 passed, 0 failed`, among them `ok   the audit finds a theorem for each of the 130 statements, and no other statement` and every planted refusal of the audit |
| `lake exe mitos-gate imports` | exit 0, `0 import violation(s) in core/ and gate/` |
| `lake exe mitos-gate lock --check` | exit 0, `statements.lock up to date (262 declarations)` |
| `lake exe mitos-lint-test` | exit 0, `all 269 cases behave as expected` |
| `shellcheck -x gate/watch-test.sh` | exit 0, no finding |
| `python3 -I .github/scripts/gate-tests.test.py` | exit 0, `Ran 11 tests`, `OK` |
| `bash .claude/scripts/plan-tasks.test.sh` | exit 0, 51 `ok` lines, no failure |
| `#print axioms` on every theorem of `Deliver/Move.lean` and `Render.lean` and the 6 new fixtures of `Deliver/Report.lean` | exit 0, no `sorryAx`. Of the 178 theorems of this row (28 statements, 74 plain theorems, 70 fixtures of `Deliver/Move.lean` and `Render.lean`, and the 6 new fixtures of `Deliver/Report.lean`), 114 use `[propext, Classical.choice, Quot.sound]`, 3 `[propext, Quot.sound]`, 33 `[propext]` and 28 no axiom. The 28 statements: 19, 3, 6 and 0 |
| `grep` of `Deliver/Move.lean` and `Render.lean` for `sorry`, `admit`, `set_option`, `run_cmd`, `#eval`, `elab`, `macro`, `initialize`, `partial`, `unsafe`, `implemented_by`, `extern`, `csimp`, `native_decide` and `axiom` | no match |
| `git diff --cached -M --stat 1e56b31` | `Deliver.lean => Deliver/Report.lean` as a rename (96 %), one hunk of 48 added lines, none removed or changed |
| `lake exe mitos-gate cheats` | not run: `bwrap` is not installed here (`which bwrap` finds nothing), as P2-020's run found. CI's `prove` job runs it, and the PR body carries the local error text |
| `cd core && lake check`, `lake comparator --paranoid` | not run: the row touches nothing under `core/`, and both need `bwrap` |
| On `d259132`: `git apply --index` of the sketch, then `git diff --cached -M --stat d259132` | exit 0; the rename with 48 lines added, `Deliver/Move.lean` (975) and `Render.lean` (740) new, `Watch.lean` and `gate/watch-test.sh` changed: 5 files, 1792 insertions, 14 deletions |
| On `d259132`: `lake build MitosGate.Watch` | exit 0, `Build completed successfully (71 jobs)`. `Util.lean` differs there, so the Watch modules were rebuilt (269 s); `MitosGate.Watch.Render` 44 s |
| On `d259132`: `lake build` | exit 0, `Build completed successfully (1419 jobs)` |
| On `d259132`: `bash gate/watch-test.sh` | exit 0, `151 passed, 0 failed`, among them `ok   the audit finds a theorem for each of the 130 statements, and no other statement` |
| On `d259132`: `lake exe mitos-gate imports`, `lake exe mitos-gate lock --check`, `lake exe mitos-lint-test`, `shellcheck -x gate/watch-test.sh` | exit 0 each: `0 import violation(s) in core/ and gate/`, `statements.lock up to date (262 declarations)`, `all 269 cases behave as expected`, no finding |
| On `d259132`: `lake exe mitos-gate runlog --head ops/runs` | exit 0, `run log OK: 500 file(s), 559 record(s), one per (task, role, attempt)` |
| `lake exe mitos-gate runlog --head ops/runs` | exit 0, `run log OK: 476 file(s), 535 record(s), one per (task, role, attempt)`; the design adds no run-log file, and the PR owner writes one and runs it again |

### budget

The architect budgeted 20 iterations, two hours and one million tokens for implementation. The module size budgets are listed above. This trust-critical change goes to the owner for review and landing.

### cut_line

Row 7c of `tasks/502-watch/PR-SEQUENCE.md`, with the 28th statement. It covers the rest of the Deliver module (`Deliver/Move.lean`: `Told.isWords`, `Told.isHead`, `Told.isEnd`, `Rank`, `Told.rank`, `Batch`, `cuttable`, `cut`, `finish`, the constants, `firstWakeAfter`, `Moment`, `Moment.minutes`, `nextMove`, and their statements, CopiedTrailerNeverSpins, OfferMarksTheReportedState and TheOfferIgnoresTheSubscription among them); the move of P2-020's file to `Deliver/Report.lean` with 6 fixtures; the text of every line and of the next command (`Render.lean`); and the suite's list. Not here: the `wait` loop, the clock, the lease, the codec, `own`, `status`, the flags' parser and the exit codes (P2-022, #571); the shim (P2-023, #572); the differential replay (P2-024, #573).

### deferrals

- From `tasks/502-watch.md` (deferrals): an owned close or `gone` ranks with the notes in `cut`, never cut, with a statement that says so. Taken: it is one disjunct of `Told.rank`'s `kept` case. AnOwnedEndIsNeverCut is the statement (the 28th). `wordsNotesAndOwnedEndsSurviveACutOfZero` and `anOutsideCloseIsCutLikeAnyOutsideLine` pin it and its edge: an outside close is cut like any outside line. It is not folded into NotesAreNeverCut, whose meaning is "a note is never cut", because a closed pull is not a note.
- #813 item 1 (the split of `Deliver.lean`): taken (modules). Item 2 (`ToldItem` for `Item`, `Told.skipsWindow` already written, `Pending.wakeFrom` the replay rule): taken. `Render` reads `ToldItem` and `Post`, SkipsWindowIsTheWordsKind is over `Told.skipsWindow`, and CopiedTrailerNeverSpins reads `waking` after the ack. Item 7 is covered for the functional scratch cases described below. Item 12 (six wrong versions that fail only a characterizing theorem): taken, as the 6 fixtures in `Deliver/Report.lean` (fixtures).
- #813 items 5 (`Shared.noNewsSince_mark`) and 6 (`Change.tier_eq` per delta shape) are not taken here. Both fit "the next PR that edits the file, after P2-021's move". This row moves the file with its content unchanged, so the move stays a pure rename, and adds only the 6 fixtures item 12 asks of it. Both go to the next PR that edits `Deliver/Report.lean`: P2-022 if it does, else a follow-up.
- The `watch-test.sh` re-budget (#687 item 5, #712 item 11, #726 item 3): 712 of 720 (deviation 4). The split of the suite by topic stays P2-022's (#571).
- `Util.lean` gets `oneLine_append`, `oneLine_of_printable`, `printable_repr`, `oneLine_lit` and `oneLine_lead` in a later row whose task file touches `gate/MitosGate/Util.lean`. Until then they sit in `Render.lean` as plain theorems (library). Not a defect.
- Lines for #571 (P2-022). The root posts them on #571.
  - `Moment.of` is the only way to build a `Moment`, and it takes `PollerTime`s.
  - The loop keeps `firstWake : Option PollerTime` between looks, starts it at `none`, updates it with `firstWakeAfter fw now waking` at each look, and passes it to `Moment.of`.
  - `Move.sleep` has no argument: the loop sleeps `stepMs` milliseconds.
  - The three loop assumptions under `freshSlack` (types): `Shared.step` records as `lastOk` the poller time that the poll's look read; a started poll ends within `pollBudget` (NoPollPastTheBudget says only that none starts past it); after a poll the loop looks again at once or after one step, and a look takes under a second. P2-022's fake-`gh` cases with a fixed clock test them, among them a poll that uses its whole budget.
  - At each look the loop reads the wake and the report under the topic the state was under, as `finish` does: `let w := waking c sub rec cs.under.topic cs.acked cs.pending s` and `let ts := report c sub rec cs.under.topic cs.acked cs.pending s`. With `sub.topic` in their place, a wait whose subscription changed would decide its move on one report and print another ([design review, item 8](https://github.com/kitimark/mitos/issues/570#issuecomment-7305292814)).
  - At an end the loop calls `finish`, saves `cs'`, and prints `batchLines`, `quietLine` or `blindLine` with `m.minutes` and `cs'.offers`. The tool note goes to stderr at a quiet or blind end (`tasks/502-watch.md`), printed as `toolNoteLine t`; in a batch, `batchLines` prints it.
  - `consumer?` restricts `--as` to a safe alphabet, so a name that `oneLine` would change, or that holds shell syntax, is refused: the trailer is a command the caller runs. The argv of `Invocation.next` must parse back to the same `Invocation`. TheTrailerFlagsReadBack covers the flags; the name, `--max` and `--seen` are the parser's.
  - `PollerTime.stamp` is how `down`'s time prints.
  - The store imports `MitosGate.Watch.Deliver.Move` (or `MitosGate.Watch.Render`) in place of `MitosGate.Watch.Deliver`, which no longer exists.
- Lines for #573 (P2-024, the differential replay). The root posts them on #573. `watch-diff.intended` needs these differences between the Lean watcher's lines and `watch-github.sh`'s, each with its reason:
  - The health lines read `since <iso>` (the time the alarm was first seen) in place of `N min after its push` and `queued for N min`.
  - `unlisted=N` after a head's checks is not printed: `Checks` keeps the four listed checks only.
  - `pr #N head abc1234 checks none` is printed for a head with no listed check.
  - A `refused` item and every `watch:` note are lines that the bash watcher has no counterpart of.
- From #813 item 13 (P2-020's last Done-when box): the PR that lands P2-020 ticks it. It is not this file's.

### owner_decisions

No decision of the owner's is open in this row. Each call the Architect took is below, as a default with its reason. Two rules leave something to the owner for the PR that builds this design. First, the paths `gate/` and `gate/watch-test.sh` are trust infrastructure (`.claude/skills/kitimark-mode/SKILL.md`, What stays with the user, second bullet), so the PR needs an `opus` verifier at `xhigh` or above and the owner merges it, which is where the owner reads deviations 2 to 10. Second, a lock for the Watch statements (#754 item 18), or an audit list of the characterizing theorems (#813 item 8), stays the owner's, as in P2-020.
- Default 2a (a wait that exits on the first event) and default 6 (`outside` rides to the deadline): unchanged. `Rides.byDefault` has `outside`, every fixture with `{}` uses it, and `anOutsidePullRidesToTheDeadline` pins the end (told at the deadline, not woken).
- Taken as defaults, each with its reason:
  - AnOwnedEndIsNeverCut as a 28th statement (deferrals).
  - The health lines' `since` wording (deviation 8): a function of the item alone cannot say an age.
  - `Line` for the type of a printed line, so the one-line property is the type's, and EveryLineIsOneLine cannot be broken by a new line function that forgets `oneLine` ([approved rationale](https://github.com/kitimark/mitos/issues/570#issuecomment-7305292348)).
  - `Told.rank` ranks a head line by kind, not by tier, as the sketch's `cut` did and ChecksAreCutLast says.
  - `freshSlack = 32`, derived (types), not 33 (deviation 11).
  - `toolNoteLine` as the one printer of the stale-tool note ([design review, item 12](https://github.com/kitimark/mitos/issues/570#issuecomment-7305292814)).
  - No `Deliver.lean` aggregator (modules).
- Carried from P2-020 unchanged and still the owner's: whether OwnerWordsWakeWhoeverHearsWords gains a conjunct for a `refused` item (ruling 8 there).

### reshape

Both inputs of the `/no-comments` pass over the sketch at 588dc1a, settled:
- `Deliver.cut` and the owned close or `gone`: taken, as the deferral says. `Told.rank` keeps an owned end with the words and the notes, AnOwnedEndIsNeverCut says so, and two fixtures pin it and its edge.
- `freshSlack` and the `.sleep 2000` literal: taken. `stepSeconds` is the one named step, `stepMs` is `1000 * stepSeconds`, `Move.sleep` has no argument, and `freshSlack` is derived from the cadence, the budget and the step under three stated loop assumptions (types). A boundary fixture on each side pins the 182 s edge, and `aSlowHealthyWaitPollsOnceMoreOrEndsQuiet` walks the slowest healthy wait. A changed `stepSeconds` or `pollBudget` fails fixtures (the architect’s design-time checks).

### rulings

1. The cut has one classifier, `Told.rank : Told → Rank`, with an `iff` for each of its four values. The cut statements, `cuttable` and `cut` read it, so the deferral is one disjunct in one function. B's `neverCut` and numeric rank, and the sketch's two Bool filters, are not kept ([approved rationale](https://github.com/kitimark/mitos/issues/570#issuecomment-7305292348)).
2. `Moment`'s clock fields are `Nat` seconds of the poller's clock, behind a private constructor, and `Moment.of` takes `PollerTime`s. So 22 of the sketch's statement texts stay word for word, and nothing compares the poller's clock with GitHub's (#712).
3. The window's rule is the pure function `firstWakeAfter`, not a new `Wait` type. The loop keeps one `Option PollerTime`, which it already must pass to `Moment.of`.
4. The minutes a quiet or blind end prints are `Moment.minutes`, not a new `Ending` type: `batchLines`, `quietLine` and `blindLine` stay the three printers the shell matches on `nextMove`'s value.
5. `freshSlack` is `(pollBudget - interval) + stepSeconds`, 32 (types). A one-second margin (33) is not added: on a whole-second clock the strict "no poll fits" test absorbs the look's second, so 32 is exact under the three loop assumptions.
6. OnlyTypedWordsAreCalledTheOwners stays over `Post` (the sketch's text). It is not widened to every `ToldItem`: that would change the statement, and the exact-text fixtures pin each constructor's lead, none of which starts with `owner `.
7. The 28th statement is AnOwnedEndIsNeverCut, separate from NotesAreNeverCut (deferrals).

### inputs

Each input for this row, and what the upgrade did with it:
- `tasks/502-watch.md` (deferrals), the owned close or `gone`: taken (deferrals).
- The reshape inputs: reshape.
- #813 items 1, 2 and 12: taken. Item 7 is covered for the selected cases. Items 5 and 6: deferred (deferrals). Item 8: the owner's (owner_decisions). Item 13: not this file's.
- Amendment 1 (the trailer prints the subscription's flags; the offer ignores the subscription; a quiet end acks nothing the subscription selects): taken in `Invocation.next`, TheOfferIgnoresTheSubscription and QuietCatchAllHidOnlyPeers.
- #759 (a characterizing theorem for each in-scope function): taken (threat_model).
- #754 item 23 (characterizing theorems that restate their definition): taken as a class, as P2-020 did. These restate their function, because nothing simpler states it: `finish_eq`, `cut_shown`, `cut_more`, `Moment.minutes_eq`, `freshSlack_eq`, `stepMs_eq`, `Topic.text_eq`, `Post.who_eq`, `Subscription.text_eq`, `Invocation.next_eq` and the `Change.line_eq`, `Note.line_eq`, `ToldItem.line_eq`, `Health.line_eq`, `Refused.line_eq`, `batchLines_eq`, `quietLine_eq` and `blindLine_eq` families. Each also has fixtures that catch its wrong versions with no theorem's help (the architect’s design-time checks).
- #712 (a health value is a `Began`; the poller's clock is local): `Moment` reads only the poller's clock, and `Health.line` prints `Began.time` as `since <iso>`.
- #754 items 20 and 22 (the audit reads compiled code): this row adds no such code (threat_model).
- #754 item 21 (a metaprogram gets past the audit): out of scope (threat_model); this row adds none.

### deviations

From `tasks/502-watch.md` and the sketch under `tasks/502-watch/sketch/`:
1. `Deliver.lean` is split now, as planned, and no `Deliver.lean` stays (modules). `Watch.lean` imports `Deliver.Report`, `Deliver.Move` and `Render`.
2. Statement texts that differ from the sketch's (statements). ChecksAreCutLast is weakened only as far as the deferral requires: it gains the disjunct `(u.isEnd && u.tier == .owned)`, because an owned end is never cut (the deferral). EveryLineIsOneLine and TheLastLineIsTheNextCommand read `l.text` of a `Line` and compare `getLast?.map (·.text)`. OwnerWordsNameTheirId and OnlyTypedWordsAreCalledTheOwners say `<+:` (a prefix of the line's characters) where the sketch said `startsWith`, and TheLastLineIsTheNextCommand says `<:+` where it said `endsWith`, matching the character-list form chosen in the approved build-depth statements (library). OnlyTypedWordsAreCalledTheOwners says `¬ "owner ".toList <+: …`.
3. The 28th statement, AnOwnedEndIsNeverCut (deferrals). The plan row and the task file say 27.
4. `gate/watch-test.sh` is 712 lines, over the 700 P2-019 set. The 28 names do not fit. A re-wrap of the whole list would give about 703, at the cost of re-wrapping every line of it; this row re-wraps only the 13 lines that have a new name in their range, as P2-020 did. New budget 720, as P2-020's deviation 6 said P2-021 would set.
5. Budgets: `Deliver/Report.lean` 1565 (P2-020's 1520 plus the 6 fixtures), `Deliver/Move.lean` 985 (975 lines), `Render.lean` 750 (740 lines). The plan's 960 for both Deliver rows and 240 for Render were for a sketch with `panic!` for the item lines, no characterizing theorems and 4 Render fixtures; the real bodies, the characterizing theorems and the fixtures need the rest.
6. `Moment`'s clock fields are `Nat` seconds of the poller's clock, not `Epoch` (the sketch's `Epoch` does not match `Shared`'s `PollerTime` `lastTry` and `lastOk`, so it does not build), and its constructor is private. `Moment.of` takes `PollerTime`s.
7. `Move.sleep` has no argument (reshape). New names the sketch does not have: `Told.isEnd`, `Rank`, `cuttable`, `stepSeconds`, `stepMs`, `firstWakeAfter`, `Moment.minutes` and `toolNoteLine`, each with its characterizing theorem.
8. The health lines print `since <iso>` (types). The sketch's header and `watch-github.sh` print an age. The lines for #573 list it (deferrals).
9. Printed lines are `Line`s (`Excerpt`, a string printable by its type), not `String`s. `Item.line` is `ToldItem.line` (P2-020, ruling 1) and `Item.post` is `ToldItem.post`. The sketch's `decimal` is deleted. `Invocation.next` returns a `Line`, and `batchLines`, `quietLine` and `blindLine` return `List Line` and `Line`. `blindLine` takes `since : PollerTime` (the sketch's `Epoch`).
10. `Refused.line` for a close with no thread reads `a close (<id>)`, and `watch: pr #N could not be read` is the line of an unreadable open pull. The sketch listed neither.
11. `freshSlack` is 32, where the sketch had 10, so a wait ends quiet up to 182 s after its last good read, where the sketch said 160 s. 32 is `(pollBudget - interval) + stepSeconds`, derived under three loop assumptions (types): the sketch's 10 covered the steps after the last poll, but not a poll that runs longer than the interval, so a healthy wait whose polls each took 80 s could end blind. `theFreshnessEdgeIs182SecondsAfterTheLastRead` and `aSlowHealthyWaitPollsOnceMoreOrEndsQuiet` pin it.

### a later Mathlib refactor

`gate/` may import only `Init`, `Std`, `Lean` and `MitosGate`, so no Mathlib here (library). With Mathlib or Batteries, these hand-written pieces would go or shrink:
- `cuttable` and `cuttable_eq`: `List.mergeSort` by `Told.rank` with a `LinearOrder Rank`, and `List.mergeSort_perm` for `mem_cuttable` and `length_cuttable`, once a kernel-reducible sort exists for the fixtures.
- `length_cuttable`: core's `List.length_filter_add_length_filter_not`, or `List.countP` lemmas, over a `List.partition`.
- `oneLine_append` and `oneLine_of_printable`: `List.flatMap_append` and `List.flatMap_singleton'`-style lemmas over `String.toList`, in `Util.lean`.
- `Moment`'s `omega` proofs would stay.

### Functional scratch checks

The published test data retains the architect’s case IDs for 129 selected changes to clocks, ordering and presentation. The other 98 entries of the 227-case design corpus are outside this run. The working copy retains each declaration and proof before the fixture namespace, its fixture helpers, and one original `decide +kernel` witness per case. The runner edits a temporary copy and runs Lean under a shared build lock with a timeout. A case counts only if the original witness fails and the kernel proves its negation using the standard axioms. It discards the copy. Normal module builds check all fixtures together.

With Lean 4.36.0 on `PATH`, build `MitosGate.Watch` first. Set `WT` to the checkout, `WORK` to an existing scratch directory and `LOCK` to the shared build lock path. From the case directory run `python3 -I run.py edits.json > "$WORK/cases.jsonl"` and `python3 -I report.py edits.json "$WORK/cases.jsonl"`. Use `ONLY` with comma-separated original IDs for a subset. The reporter requires a matching result for every ID in the given manifest.

### Verification

The implementation was tested on `fc9750a` plus the changes in this PR. The build completed 1,419 jobs. Watch passed 151 tests with zero failures and exactly 130 audited names. The axiom census covered all 178 row theorems. The functional check printed `edits 129 results 129 missing [] uncaught []`. An unchanged timing control was reported as uncaught, as expected.

Imports found zero violations, the lock matched 262 declarations, and lint passed 269 cases. The core checker and all six paranoid comparator kernels accepted. Both example plugins passed acceptance and regenerated their committed records byte for byte. The run log gained one file and one record (515/574 at base, 516/575 here). The PR carries the remaining check counts and the limits of the local corpus run.

## Done when

- [x] The 24 Move and four Render statement texts match the approved build-depth sketch. The Watch audit found exactly 130 statements and a theorem for each.
- [x] The 74 plain theorems, 70 Move/Render fixtures and six new Report fixtures pass. Every in-scope function has its characterizing theorem. The audit and the census of all 178 row theorems found only the three permitted axioms.
- [x] Every one of the 129 selected cases fails its original fixture and has a kernel-proved negation. The reporter must show zero missing and zero uncaught.
- [ ] The original 227-case design target catches every proposed change, including the architect’s proof-neutralization experiment. This PR carries the selected 129 timing, ordering and presentation cases with their characterizing proofs intact. The PR reports the measured outcome for this subset.
- [ ] All handoff checks pass locally, including the full cheat corpus. Local verification includes the two modes of the existing type-error control. The full mixed corpus is outside the requested local run.
- [x] One builder record is included under `ops/runs/`, and the run-log check passed.
- [ ] Hosted CI passes the full cheat corpus. This item is pending at local verification. The owner reviews and lands the PR.
