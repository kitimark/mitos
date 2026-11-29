# tasks/P2-018-watch-feed.md

phase: 2 (Watch track, #502; milestone 6)
goal: The feed keeps posts, closes and refused items keyed by GitHub's time and numbered by poll, and one poll's step updates the clone's one shared observation; the 24 Feed and Shared statements are proved.
statement: none locked. Named and audited in `gate/MitosGate/Watch.lean`: the 11 statements of `Watch/Feed.lean` and the 13 of `Watch/Shared.lean`.
touches: gate/MitosGate/Watch/Feed.lean, gate/MitosGate/Watch/Shared.lean, gate/MitosGate/WatchCli.lean (the test-only `replay` arm and its usage text only), gate/MitosGate/Watch.lean (two imports, and three names in `predicates`), gate/watch-test.sh (the list of audited names, the replay cases, and history-84 in the privacy case), gate/watch-fixtures/history-84/, tasks/P2-018-watch-feed.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, .github/, lakefile.toml, docs/process.md, `tasks/502-watch.md` and `tasks/502-watch/`, every existing gate/ module outside `touches` (`Watch/Time.lean`, `Watch/Route.lean`, `Watch/Voice.lean`, `Watch/KeyMap.lean`, `Watch/Observe.lean` and its two halves, `Watch/Gh.lean`, `Watch/View.lean` and `Watch/View/Health.lean` among them: imported, never moved or edited), and every path outside `touches` (`tasks/502-watch.md`, must_not_touch)
checks: `lake build`, `lake exe mitos-gate imports`, `lake exe mitos-gate lock --check`, `lake exe mitos-lint-test`, `lake exe mitos-gate cheats` (locally since the row touches `gate/`; it needs `bwrap`), `bash gate/watch-test.sh` (the three history-84 replays among its cases), `shellcheck -x gate/watch-test.sh`, `python3 -I .github/scripts/gate-tests.test.py`, `bash .claude/scripts/plan-tasks.test.sh`, `lake exe mitos-gate runlog --head ops/runs`; the results are under Design (checks)
budget: 20 iterations · 2h wall · 1.0M tokens (re-budgeted at the upgrade, see Design, budget; `tasks/502-watch.md` had 110 · 6h · 4.5M)
escalation: hint → automation → stronger model → pair → split → revisit statement (a statement that looks false gets its counterexample written here and goes to the owner)

## Context
- Plan row P2-018 in `plan/phase-2.md` (Watch track), issue [#567](https://github.com/kitimark/mitos/issues/567). It is PR 6 of `tasks/502-watch/PR-SEQUENCE.md` (Rows). Tracker [#502](https://github.com/kitimark/mitos/issues/502), milestone [Watch: one Lean waiter for GitHub (#502)](https://github.com/kitimark/mitos/milestone/6).
- Waited for: P2-017 ([#566](https://github.com/kitimark/mitos/issues/566)), which merged as PR #713 on 29 November 2026. The upgrade ran on that PR's head `2467be0` (revisit_when).
- Role: PR owner, hard (`opus`, `xhigh`). The row touches `gate/`, so it is trust-critical: it also needs an `opus` verifier at `xhigh` or above, and the owner merges it.
- The design: `tasks/502-watch.md` (the Design block) and `tasks/502-watch/` (`DESIGN.md` with the owner's questions, `PR-SEQUENCE.md`, `HANDOVER.md`, `REVIEW-LOG.md` and `sketch/`). This file is the row's slice at build depth. Where it differs from those files, this file is right for this row, and Design (deviations) lists each difference.
- The Architect's upgrade wrote the Lean of the slice on the real paths: every body, the 24 statements proved, 19 decide fixtures, the test-only `watch replay` arm, the `history-84` poll sequences with their expected output, and the 24 new names in the suite's audit list. The build then checked the slice against the two reviews of the upgrade, closed the gaps they and its own wrong versions found (review), ran every check, and left the row as one commit on `2467be0`. The PR owner judged the `/no-comments` pass, rebased the commit onto `main` at `c452243` with no conflict, ran every check again there (checks), and opened the PR.

## Design
PR 6's slice of `tasks/502-watch.md`; its row in `tasks/502-watch/PR-SEQUENCE.md` sets the files, the gate and the check.
depth: build. The slice type-checks with the repository's toolchain (Lean v4.35.0) on `main` at `c452243`, as it did on `2467be0` at the build: `lake build` passes with the files below. Every body is written. The 24 statements and the 21 decide fixtures are proved with no `sorry`, and the audit ran in the build and lists 58 names (34 of P2-013, P2-016 and P2-017, 24 of this row).
revisit_when: settled. #713 (P2-017, #566) merged on 29 November 2026 at 10:28 UTC with head `6076a98`, the updater's rebase of `2467be0`, which this upgrade was built on. On `main` at `abc53db`, `gate/watch-test.sh`, `Watch.lean`, `WatchCli.lean`, `KeyMap.lean`, `Route.lean`, `View.lean` and `View/Health.lean` are byte for byte the files of `2467be0` (read over REST), and on `main` at `c452243` they still are; the rebase applied with no conflict, and the PR owner ran every check again on the rebased tree (checks). What this row reads from P2-016 and P2-017, for whoever changes one of these later: `Epoch.seconds`, `Excerpt.of`, `Author`, `Said` (`place`, `id`, `login`, `updated`, `state`, `body`), `Post.of`, `counts`, `Place`, `ItemKind`, `Refused`, `Reading`, `ClosedPull`, `OpenPull`, `PullNow`, `CiRun`, `HeadRead`, `Fixed`, `OwnedHead`, `Sha40`, `Route` with `Route.argv` and `Route.turn`, `Plan.clock`, `Plan.fixed`, `Plan.perHead`, `Plan.heads`, `pollCallsBounded`, `Plan.runsInTurnOrder`, `PollerTime`, `HeadAge` with `missesOf`, `SecondLook`, `HeadRoute.all` and `HeadRoute.mem_all`, `HeadRead.ok?` and `HeadRead.alone`, `Rules`, `View` with `View.of`, `View.WF` and `ofIsWF`, `PullFacts.author`, `Began.time`, `Health`, `Plan.due`, `KeyMap.ofList`, `KeyMap.get?_ofList`, `KeyMap.get?_map_self`, the readers of `Observe` and `Gh.frame` (for the replay), the audit's `predicates`, and the `statements` list of `gate/watch-test.sh`. The fixtures build `Fixed`, `OpenPull`, `ClosedPull`, `HeadRead`, `Said`, `Refused` and `CiRun` with the anonymous constructor or with `{ … with }`, and reuse P2-017's `Fixture.shaA`, `shaB`, `pull7`, `outsidePull`, `fixed7`, `read7`, `unread7`, `age7` and `greenGate`, P2-016's `Fixture.repo` and P2-013's `Fixture.emptyReview`.
library: Lean core only. `gate/` may import only `Init`, `Std`, `Lean` and `MitosGate` (`gateImports` in `gate/MitosGate/Imports.lean`, the same on `main` at `c452243`), so Mathlib and Batteries are closed to every file of this row, and the row adds no library import: `Watch/Feed.lean` imports `MitosGate.Watch.Voice` and `MitosGate.Watch.Observe`, `Watch/Shared.lean` imports `MitosGate.Watch.View.Health` and `MitosGate.Watch.Feed`, `Watch.lean` adds `MitosGate.Watch.Feed` and `MitosGate.Watch.Shared` to its imports (with `Lean.Meta.Basic`, which it had), and `WatchCli.lean` keeps `MitosGate.Watch` and `MitosGate.Watch.Gh`. The core names the proofs use, all from `Init`, are listed under reuse; among them `List.foldl_max` with `List.max?_le_iff`, `List.find?_filter`, and the `@[ext]` attribute, which replaced three hand-written lemmas at the build (review 6 and 8). Own definitions and lemmas kept where a library has a near match: `Feed.fresh` with `fresh_mem`, `fresh_nodup`, `fresh_covers` and `fresh_nil` is core's `List.eraseDupsBy` on the key after a filter on the seen keys, then a map to entries; it stays one recursion with a seed because core states only `eraseDupsBy_nil` and `eraseDupsBy_cons` for a relation, with no membership and no `Nodup` lemma, and the dedup lemmas of Batteries and Mathlib, which have both (such as `List.pairwise_pwFilter`, `List.nodup_dedup` and `List.mem_dedup`), are closed to `gate/`. `foldl_max_le` and `find?_of_filter_eq` are each one step of core lemmas that core does not state as one; Mathlib may (a later Mathlib refactor, below). No bridge theorem: no file of this row may import Mathlib. Refactor-first rows this row waits for: none; the lemmas above wait for #369 and for a row that opens `gate/` to Mathlib.

### modules

| File | The one topic it owns | Lines as built | Budget for this row | Layout copies |
|---|---|---|---|---|
| `gate/MitosGate/Watch/Feed.lean` | posts, closes and refused items keyed by GitHub time, poll-numbered, pruned; the cursor and the floor | 502 (415 before `namespace Fixture`) | 520 | `Carry.lean` |
| `gate/MitosGate/Watch/Shared.lean` | the clone's one observation, its decidable invariant, one poll's plan and step, head ages | 602 (424 before `namespace Fixture`) | 620 | `Snapshot/Obs.lean` |
| `gate/MitosGate/WatchCli.lean` | the CLI; this row adds only the test-only `replay` arm (`keyText`, `routeName`, `healthText`, `replayAnswer`, `replayStep`, `replay`) and its usage text | 397 (276 before; 399 before the `/no-comments` pass deleted one doc comment) | 500 for the whole file through PR 8, as `tasks/502-watch.md` has it | `SpeechCli.lean` |
| `gate/MitosGate/Watch.lean` | imports of the pure modules and their audit (`MitosGate.WatchAudit`) | 55 | 60 | `Snapshot.lean` |
| `gate/watch-test.sh` | the suite; this row adds its audited names, the replay cases and history-84 to the privacy case | 638 (607 before) | 660 | `gate/speech-test.sh` |
| `gate/watch-fixtures/history-84/` | the runs and heads of #84 as poll sequences for `watch replay` | 3 sequences, 21 poll folders, 85 files | | `gate/watch-fixtures/posts-336/` |

`tasks/502-watch.md` budgets `Feed.lean` and `Shared.lean` at 360 each. The proofs and the fixtures put them at 502 and 602 after the build (500 and 601 at the upgrade), so the budgets above are the Architect's new numbers (`tasks/502-watch.md`, modules: the Architect re-budgets each file at its upgrade). `Shared.lean` also owns one more thing than the sketch: the plan of one poll (`Shared.plan`, `Shared.gone`, `Fixed.withPulls`), which the inputs of #567 ask this row to write (inputs). Both files are past 400 lines, and `tasks/502-watch.md` plans no split for either. A split, for example the plan and the pull reads into `Watch/Shared/Plan.lean`, or the fixtures of both files into `Watch/Feed/Fixtures.lean` and `Watch/Shared/Fixtures.lean` as `Snapshot/Fixtures.lean` does, needs files outside `touches`, so it is an open question for the owner and not done here (owner_decisions). `WatchCli.lean` is at 397 of the 500 that `tasks/502-watch.md` gives it through PR 8, and PR 8 adds `wait`, `own`, `status` and `flags?`: P2-022 re-budgets it at its upgrade. A file that passes its budget for this row is a deviation the PR body reports.

### types

As they type-check. `Pr` is `Land.Pr`. Everything not defined here is P2-013's, P2-016's or P2-017's, unchanged.

```
-- Watch/Feed.lean
@[irreducible] def overlap : Nat := 3600
@[irreducible] def keep : Nat := 86400
@[irreducible] def slack : Nat := 60
inductive EntryKey            -- DecidableEq, Repr
  | post (place : Place) (id : Nat) (updated : Epoch)
  | close (pr : Pr) (closedAt : Epoch)
  | refused (kind : ItemKind) (id : Nat)      -- no time: see reshape
inductive Fact                -- DecidableEq
  | post (p : Post) | closed (c : ClosedPull) | refused (x : Refused) (seen : Epoch)
Fact.key : Fact → EntryKey
Fact.time : Fact → Epoch      -- p.updated, c.closedAt, seen
Fact.isRefused : Fact → Bool
structure Entry where fact : Fact; poll : Nat                                     -- DecidableEq
@[ext] structure Feed where entries : List Entry := []; cursor : Option Epoch := none; prunedPoll : Nat := 0
Feed.WF : Feed → Prop                         -- (f.entries.map (·.fact.key)).Nodup, decidable
Feed.start : Feed                             -- {}
Feed.floor : Feed → Epoch                     -- none: 0; some c: c - keep (for PR 7b's `Mark.fresh`)
Feed.sinceAt (serverNow : Epoch) (f : Feed) : Epoch
  -- none: serverNow - keep; some c: min c serverNow - overlap
Feed.nextCursor (serverNow : Epoch) (f : Feed) : Epoch
  -- none: serverNow; some c: max c serverNow if c ≤ serverNow + slack, else serverNow
Feed.lostWindow (serverNow : Epoch) (f : Feed) : Bool
  -- sinceAt < nextCursor - keep: the read covered time that the window drops
inWindow (cursor t : Epoch) : Bool            -- cursor - keep ≤ t
Feed.fresh (n : Nat) : List EntryKey → List Fact → List Entry
  -- the facts whose key is not seen, the first of each key, each ⟨x, n⟩
Feed.add (n : Nat) (serverNow : Epoch) (facts : List Fact) (f : Feed) : Feed
  -- cursor := nextCursor; kept := the entries in the window; entries := kept ++ fresh n (keys of kept)
  --   (the facts in the window); prunedPoll := the max poll of the entries pruned, and n on a lost window
inductive FeedMark | since (t : Epoch) | after (poll : Nat)                       -- DecidableEq, Repr
Feed.newFor : FeedMark → Feed → List Entry    -- since t: t ≤ time; after p: p < poll
Feed.gap : FeedMark → Feed → Bool             -- since t: t < cursor - keep; after p: p < prunedPoll
Feed.PollsBelow (k : Nat) (f : Feed) : Prop   -- every entry's poll ≤ k, and prunedPoll ≤ k; decidable

-- Watch/Shared.lean
structure Shared where                        -- DecidableEq
  repo owner gen : String; polls : Nat; view : View; feed : Feed; main : String
  ages : KeyMap (Pr × String) HeadAge; lastTry lastOk : PollerTime; failStreak : Nat; lastError : Excerpt
Shared.start (repo owner gen : String) : Shared
Shared.Inv : Shared → Prop                    -- feed.PollsBelow polls ∧ feed.WF ∧ view.WF, decidable
Shared.checked? : Shared → Option {s : Shared // s.Inv}
inductive Poll (owner : String)
  | ok (now : PollerTime) (fixed : Fixed) (reads : List (HeadRead owner))
  | failed (now : PollerTime) (why : Excerpt)
Shared.gone (s : Shared) (fixed : Fixed) : List Pr
  -- the owner's pulls the view shows that this poll neither lists nor read a close of
Shared.plan (r : Rules) (owner : String) (s : Shared) (now : PollerTime) (serverNow : Epoch) (fixed : Fixed) :
    List (Route owner)
  -- Plan.clock :: Plan.fixed (s.feed.sinceAt serverNow) ++ Plan.perHead (Plan.heads owner fixed)
  --   (Plan.due r now s.ages fixed.runs) ++ (s.gone fixed).map .pull
Fixed.withPulls (fixed : Fixed) (answers : List PullNow) : Fixed
  -- an open answer joins pulls, a closed answer joins closed
Shared.reviewsOf (reads : List (HeadRead owner)) : List (Reading Said)          -- an error read is ⟨[], []⟩
Shared.facts (owner : String) (fixed : Fixed) (reads : List (HeadRead owner)) : List Fact
  -- the owner's posts that count (fixed.posts and the reviews read), as Post.of;
  --   every close read; every refused item (fixed.refused and the reviews read), seen at fixed.serverNow
Shared.headKeys (owner : String) (fixed : Fixed) : List (Pr × String)
  -- (pr, sha) of Plan.heads owner fixed, less the pulls this poll closed
Shared.readAt (reads : List (HeadRead owner)) (k : Pr × String) : Option (HeadRead owner)
HeadAge.next (now : PollerTime) (fixed : Fixed) (prev : Option HeadAge) (read : Option (HeadRead owner))
    (sha : String) : HeadAge
  -- firstSeen kept (now for a new head); look: runFound if the runs page has the sha, else the
  --   answer of a successful look, else the old look; misses per route: 0, +1, or kept
Shared.nextAges (now : PollerTime) (prev : KeyMap (Pr × String) HeadAge) (fixed : Fixed)
    (reads : List (HeadRead owner)) : KeyMap (Pr × String) HeadAge
  -- KeyMap.ofList over headKeys: the heads this poll lists, and no other
Shared.step (r : Rules) (owner : String) (s : Shared) : Poll owner → Shared
  -- failed: lastTry, failStreak + 1, lastError; nothing else moves
  -- ok: polls + 1, view := View.of r now s.view fixed reads ages, feed := s.feed.add (polls + 1)
  --   fixed.serverNow (facts …), main, ages := nextAges …, lastTry = lastOk := now, failStreak := 0

-- WatchCli.lean (test-only)
replay : TestArgs → IO UInt32               -- `watch replay --owner <login> <dir>`
replayStep (owner : String) (dirs : List System.FilePath) (label : String) (s : Shared) :
    IO (Shared × List String)
replayAnswer (dirs) (fails : List String) (name : String) (reader : String → Except String α) :
    IO (Except String α)
```

### statements

Word for word as they type-check, each `def Name : Prop` with `theorem name : Name` beside it. All 24 are proved, with no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound` (the audit). The meaning of each is the sketch's. The text changed only where the types of P2-013, P2-016 and P2-017 make the sketch's text fail to elaborate, by the least change:

- `Epoch` has no arithmetic outside `Watch/Time.lean` (P2-013), so `now - keep`, `c ≤ now + slack` and `x.time` comparisons go through `.seconds` (ARereadFactKeepsItsPoll, AddKeepsTheWindow, CursorNeverGoesBack, CursorNeverPassesGitHubNow, ANewFeedAsksForADay, ANewFactIsAfterEveryOlderMark), with `(now : Epoch)` or `(c' : Epoch)` named where nothing else fixes the type.
- `HeadRead.reviews` holds a `Reading Said` (P2-016), so OnlyTheOwnersPostsAreKept reads `q ∈ rs.items` where the sketch had `q ∈ rs`.
- `prev` gets its type, `(prev : KeyMap (Pr × String) HeadAge)`, in MissesCountFailedReads, NoRunFoundNeedsASuccessfulLook, AFailedLookMovesNothing and ARunOnThePageIsFound, and `fixed` gets `(fixed : Fixed)` in AReReadAddsNoPostOrClose, because `prev.get?` and `{ fixed with … }` do not elaborate on an unknown type.
- In every Shared statement, `now` is a `PollerTime` by inference (P2-017's local clock), where the sketch made it an `Epoch`; the text is the same.

```
-- Watch/Feed.lean
def AddKeepsEachKeyOnce : Prop :=
  ∀ (f : Feed) n now facts, f.WF → (f.add n now facts).WF

def ARereadFactKeepsItsPoll : Prop :=
  ∀ (f : Feed) n (now : Epoch) facts (e : Entry), e ∈ f.entries →
    (f.nextCursor now).seconds - keep ≤ e.fact.time.seconds → e ∈ (f.add n now facts).entries

def AddKeepsTheWindow : Prop :=
  ∀ (f : Feed) n (now : Epoch) facts, ∀ e ∈ (f.add n now facts).entries,
    (f.nextCursor now).seconds - keep ≤ e.fact.time.seconds

def CursorNeverGoesBack : Prop :=
  ∀ (f : Feed) n (now : Epoch) facts (c : Epoch), f.cursor = some c →
    c.seconds ≤ now.seconds + slack → ∃ c', (f.add n now facts).cursor = some c' ∧ c ≤ c'

def CursorNeverPassesGitHubNow : Prop :=
  ∀ (f : Feed) n (now : Epoch) facts (c' : Epoch), (f.add n now facts).cursor = some c' →
    c'.seconds ≤ now.seconds + slack

def ANewFeedAsksForADay : Prop :=
  ∀ now : Epoch, Feed.start.sinceAt now = ⟨now.seconds - keep⟩

def AfterIsOnlyNewer : Prop :=
  ∀ (f : Feed) (p : Nat), ∀ e ∈ f.newFor (.after p), p < e.poll

def ANewFactIsAfterEveryOlderMark : Prop :=
  ∀ (f : Feed) n (now : Epoch) facts (x : Fact) (p : Nat), x ∈ facts →
    x.key ∉ f.entries.map (·.fact.key) → (f.nextCursor now).seconds - keep ≤ x.time.seconds →
    p < n → ∃ e ∈ (f.add n now facts).newFor (.after p), e.fact.key = x.key

def TheSameFactsTwiceAddNothing : Prop :=
  ∀ (f : Feed) n m now facts, f.WF → (f.add n now facts).add m now facts = f.add n now facts

def AnUnpolledDayIsAGap : Prop :=
  ∀ (f : Feed) n now facts p, f.lostWindow now = true → p < n →
    (f.add n now facts).gap (.after p) = true

def AddKeepsPollsBelow : Prop :=
  ∀ (f : Feed) n now facts k, f.PollsBelow k → k ≤ n → (f.add n now facts).PollsBelow n

-- Watch/Shared.lean
def StartHasInv : Prop := ∀ repo owner gen, (Shared.start repo owner gen).Inv

def FailedPollKeepsTheView : Prop :=
  ∀ (r : Rules) owner (s : Shared) now why,
    let t := s.step r owner (.failed now why)
    t.view = s.view ∧ t.feed = s.feed ∧ t.polls = s.polls ∧ t.gen = s.gen

def FailuresCount : Prop :=
  ∀ (r : Rules) owner (s : Shared) (p : Poll owner),
    (s.step r owner p).failStreak = match p with
      | .failed .. => s.failStreak + 1
      | .ok .. => 0

def PollsCountSuccesses : Prop :=
  ∀ (r : Rules) owner (s : Shared) now fixed reads,
    (s.step r owner (.ok now fixed reads)).polls = s.polls + 1

def StepKeepsTheGeneration : Prop :=
  ∀ (r : Rules) owner (s : Shared) (p : Poll owner), (s.step r owner p).gen = s.gen

def StepKeepsInv : Prop :=
  ∀ (r : Rules) owner (s : Shared) (p : Poll owner), s.Inv → (s.step r owner p).Inv

def TheFeedIgnoresTheLocalClock : Prop :=
  ∀ (r : Rules) owner (s : Shared) now now' fixed reads,
    (s.step r owner (.ok now fixed reads)).feed = (s.step r owner (.ok now' fixed reads)).feed

def OnlyTheOwnersPostsAreKept : Prop :=
  ∀ (r : Rules) owner (s : Shared) now fixed (reads : List (HeadRead owner)) (e : Entry) p,
    e ∈ (s.step r owner (.ok now fixed reads)).feed.entries → e ∉ s.feed.entries →
    e.fact = .post p →
    ∃ q, (q ∈ fixed.posts ∨ ∃ h ∈ reads, ∃ rs, h.reviews = .ok rs ∧ q ∈ rs.items) ∧
      q.login = owner ∧ counts q = true ∧ Post.of q = p

def MissesCountFailedReads : Prop :=
  ∀ {owner : String} now (prev : KeyMap (Pr × String) HeadAge) fixed
    (reads : List (HeadRead owner)) (h : HeadRead owner) (route : HeadRoute),
    h ∈ reads → HeadRead.alone fixed reads h →
    let key := (h.head.pr, h.head.sha.text)
    let before := ((prev.get? key).map (·.missesOf route)).getD 0
    ∃ a, (Shared.nextAges now prev fixed reads).get? key = some a ∧
      a.missesOf route = match h.ok? route with
        | some true => 0
        | some false => before + 1
        | none => before

def NoRunFoundNeedsASuccessfulLook : Prop :=
  ∀ {owner : String} now (prev : KeyMap (Pr × String) HeadAge) fixed
    (reads : List (HeadRead owner)) (pr : Pr) (sha : String) a,
    (Shared.nextAges now prev fixed reads).get? (pr, sha) = some a → a.look = .noRunFound →
    (prev.get? (pr, sha)).map (·.look) = some .noRunFound ∨
      ∃ h ∈ reads, h.head.pr = pr ∧ h.head.sha.text = sha ∧
        ∃ runs, h.look = some (.ok runs) ∧ runs.any (·.sha == sha) = false

def AFailedLookMovesNothing : Prop :=
  ∀ {owner : String} now (prev : KeyMap (Pr × String) HeadAge) fixed
    (reads : List (HeadRead owner)) (h : HeadRead owner) a,
    h ∈ reads → HeadRead.alone fixed reads h → h.ok? .look ≠ some true →
    fixed.runs.any (·.sha == h.head.sha.text) = false →
    prev.get? (h.head.pr, h.head.sha.text) = some a →
    ((Shared.nextAges now prev fixed reads).get? (h.head.pr, h.head.sha.text)).map (·.look) =
      some a.look

def ARunOnThePageIsFound : Prop :=
  ∀ {owner : String} now (prev : KeyMap (Pr × String) HeadAge) fixed
    (reads : List (HeadRead owner)) (pr : Pr) (sha : String) a,
    (Shared.nextAges now prev fixed reads).get? (pr, sha) = some a →
    fixed.runs.any (·.sha == sha) = true → a.look = .runFound

def AReReadAddsNoPostOrClose : Prop :=
  ∀ (r : Rules) owner (s : Shared) now now' (fixed : Fixed) (reads : List (HeadRead owner))
    (t' : Epoch),
    s.Inv → fixed.serverNow ≤ t' →
    let t := s.step r owner (.ok now fixed reads)
    ∀ e ∈ (t.step r owner (.ok now' { fixed with serverNow := t' } reads)).feed.newFor
        (.after t.polls),
      ∃ x seen, e.fact = .refused x seen
```

What each statement leaves open, and what closes it (the statement alone allows the wrong definition; the fixture or the plain theorem named rules it out, and a wrong version in the table below shows it):

- AddKeepsEachKeyOnce, ARereadFactKeepsItsPoll, AddKeepsTheWindow and AfterIsOnlyNewer all hold for an `add` that adds nothing new, or a `newFor` that is empty. ANewFactIsAfterEveryOlderMark rules both out for an after-mark, and `sixtyClosesInAGapAreAllKept`, `anEditIsANewEntry` and `aDayWithNoPollIsAGap` for a cap or a drop in a gap (wrong versions 1 and 2). No statement reads `newFor (.since t)` or `gap (.since t)`: `aLateListedPostLandsAfterAnOlderMark` and `aDayWithNoPollIsAGap` pin both branches (wrong version 13). No statement reads `Feed.floor`, which P2-020's `Mark.fresh` uses: `theFloorIsADayBeforeTheCursor` pins it (wrong version 14).
- AnUnpolledDayIsAGap is conditional on `lostWindow`, so a `lostWindow` that is always false makes it hold with nothing to prove (wrong version 6: the build then fails only in `theSameFactsTwiceAddNothing`'s and `addKeepsPollsBelow`'s proofs, and in the fixture). A `lostWindow` that is always true also satisfies it, and tells a gap every poll (wrong version 7). `aDayWithNoPollIsAGap` (30 hours: a gap; one hour: none) and `aRefusedItemIsToldOnceADay` (polls every twelve hours: no gap) rule out both.
- ANewFeedAsksForADay, TheFeedIgnoresTheLocalClock, FailedPollKeepsTheView and PollsCountSuccesses are proved by `rfl`. They are not empty: each pins one field of a definition (a first poll's `since`, the feed's freedom from `now`, what a failed poll keeps, the poll count). What a failed poll records (`lastTry`, `lastError`) is in no statement: `aFailedPollRecordsTheTryAndWhy` (wrong version 17).
- OnlyTheOwnersPostsAreKept and AReReadAddsNoPostOrClose hold for `Shared.facts = []`. The plain theorem `Shared.mem_facts` states what `facts` holds, both ways, and `anEmptyCommentedReviewIsNotAPost`, `theFeedTakesTheOwnersPostsClosesAndRefusedItems` and `aPullThatLeftWithNoCloseIsReadOnce` show that a post, a close and a refused item of each source reach the feed (wrong versions 15 and 19).
- No statement names `HeadAge.firstSeen`, so a `nextAges` that set it to `now` each poll would pass all 24 (and no `noRun` could ever be raised). `Shared.nextAges_firstSeen` (plain) and `aHeadKeepsTheTimeItWasFirstSeen` close it (wrong version 12), and `push`'s `expected.txt` holds the `noRun` line at 09:56 that such a `nextAges` could not raise.
- The four `nextAges` statements speak of the keys `nextAges` returns, so a `nextAges` that also kept the ages of heads that left would pass them. `Shared.nextAges_get?` and `Shared.nextAges_key` (plain) and `aHeadThatLeftIsForgotten` close it (wrong version 16). MissesCountFailedReads and AFailedLookMovesNothing rule out a `nextAges` that drops a head that is still listed.
- `Shared.plan` is in no statement. Its length and turn order are plain theorems (`Shared.plan_length`, `Shared.plan_inTurnOrder`); what it holds is pinned by `theFirstPollAsksADayBackOnGitHubsClock`, `thePlanReadsEachHeadOnceAndLooksOnlyWhereDue` and `aPullThatLeftWithNoCloseIsReadOnce` (wrong versions 4, 18, 20 to 25 and 37), and by the replay's per-head and `pull` reads.
- No statement reads what a prune does to `prunedPoll` when no window was lost: AddKeepsPollsBelow bounds it only from above, AnUnpolledDayIsAGap reads only the lost-window branch, and the second `add` of TheSameFactsTwiceAddNothing prunes nothing. Raising it to the poll of each entry pruned is the only gap signal for a mark older than that entry while the clone kept polling. `aPrunedEntryIsAGapToAnOlderMark` pins it (wrong version 27).
- AReReadAddsNoPostOrClose allows any refused item as a new entry of the second poll, which is wider than its gloss in `tasks/502-watch.md` ("only a refused item pruned a day after it was told comes back"). For `Feed.add` the narrow exception follows from ARereadFactKeepsItsPoll and AddKeepsEachKeyOnce, but a `Shared.step` that drops its refused entries before the `add` satisfies all 24 statements. `aRefusedItemListedAgainIsNotToldAgain` pins the step (wrong version 28).
- No statement reads `Fixed.withPulls`, the `main` of a good poll, or which ages `View.of` reads: `aPullThatLeftWithNoCloseIsReadOnce` (its open answer), `aFailedPollRecordsTheTryAndWhy` (its `main`) and the `push` replay (the `noRun` at 09:56) pin them (wrong versions 29 to 31). `Shared.mem_facts` states every close read, outside ones too, and `theFeedTakesTheOwnersPostsClosesAndRefusedItems` has an outside close (wrong version 33).

No statement looks false against the bodies, so none is marked suspect and no counterexample is written here.

### plain theorems

Not audited, named for what they say, all proved. In `Watch/Feed.lean`: `Fact.time_of_key` (two facts with one key that is not a refused key have one time), `fresh_mem`, `fresh_nodup`, `fresh_covers`, `fresh_nil` (what `Feed.fresh` keeps, that its keys are distinct, that it keeps every fact whose key is not seen, and that it adds nothing when every key is seen), `foldl_max_le` (from core's `List.foldl_max` and `List.max?_le_iff`), `Feed.mem_add`, `Feed.add_entries`, `Feed.add_prunedPoll`, `Feed.add_prunedPoll_of` (an `add` that prunes nothing on a window that is not lost keeps `prunedPoll`), `Feed.add_cursor`, `Feed.nextCursor_bounds` (`now ≤ nextCursor ≤ now + slack`), `Feed.nextCursor_some`, `Feed.nextCursor_of_cursor`, and `Feed.reread_adds_only_refused` (the Feed half of AReReadAddsNoPostOrClose). In `Watch/Shared.lean`: `Shared.plan_length` (`≤ 6 + 3 · heads + the view's pulls`), `Shared.plan_inTurnOrder`, `Shared.nextAges_get?`, `find?_of_filter_eq` (from core's `List.find?_filter`), `Shared.alone_key` (a read that is `HeadRead.alone` is a head key, and `readAt` finds it), `HeadAge.missesOf_next`, `Shared.nextAges_firstSeen`, `Shared.nextAges_key`, `Shared.mem_facts`, and `Shared.facts_again` (the facts of a later `Date` are the same, but for the refused items' `seen`). The two extensionality lemmas are core's, not written here: `@[ext]` on `Feed` makes `Feed.ext`, and `attribute [ext] Sha40` in `Shared.lean` makes `Sha40.ext` for P2-016's structure.

### reuse

`tasks/502-watch.md` (reuse), as used: `Land.Pr`; P2-013's `Epoch`, `Excerpt`, `Said`, `Post.of`, `counts`, `Place`; P2-016's `ItemKind`, `Refused`, `Reading`, `ClosedPull`, `OpenPull`, `PullNow`, `CiRun`, `HeadRead`, `Fixed`, `OwnedHead`, `Sha40`, `Route`, `Plan.*`, `pollCallsBounded`, `Plan.runsInTurnOrder`, the readers and `Gh.frame`; P2-017's `PollerTime`, `HeadAge`, `SecondLook`, `HeadRoute`, `HeadRead.ok?`, `HeadRead.alone`, `Rules`, `View.of`, `ofIsWF`, `Plan.due`, `KeyMap.ofList` with `get?_ofList` and `get?_map_self`; the layouts of `Carry.lean` and `Snapshot/Obs.lean`; the audit of `Watch.lean`; the `testOnly` guard and `parseTest` of `WatchCli.lean`; `MitosGate.trim` and `oneLine` of `Util.lean`. From Lean's own library, with no Mathlib: `List.Nodup.sublist`, `List.Sublist.map`, `List.filter_sublist`, `List.nodup_append`, `List.nodup_cons`, `List.mem_filter`, `List.mem_map`, `List.mem_append`, `List.mem_flatMap`, `List.mem_filterMap`, `List.mem_eraseDups`, `List.filter_eq_self`, `List.filter_eq_nil_iff`, `List.find?_filter`, `List.foldl_max`, `List.max?_le_iff`, `List.find?_some`, `List.mem_of_find?_eq_some`, `List.length_filter_le`, `List.pairwise_append`, `List.pairwise_of_forall`, `List.Pairwise.imp_of_mem`, `Option.bind_eq_some_iff`, `Nat.le_max_left`, `Nat.le_max_right`, `Nat.max_le`, `Nat.sub_le_sub_right`, `dite_eq_left_of_eq_true`, `ite_eq_left_of_eq_true`, the `@[ext]` attribute, and `omega`.

### fixtures

Decide fixtures, all in `namespace Fixture`, all proved by `decide +kernel` and audited (21: the upgrade's 19 and two of the build, `aPrunedEntryIsAGapToAnOlderMark` and `aRefusedItemListedAgainIsNotToldAgain`; the build also added cases to three of the 19, below). The 7 that row 6's Check column names are among them; `theFirstPollAsksADayBackOnGitHubsClock` is in `Shared.lean`, not `Feed.lean` (deviations).

- `Watch/Feed.lean` (9):
  - `anEditIsANewEntry`: an edit (a later `updated_at`) is a second entry, at the later poll.
  - `sixtyClosesInAGapAreAllKept`: 60 closes listed in one poll after two hours are 60 entries, each key once, all after the older mark; the bash watcher's 50-cap lost the 51st. The 60 is `List.range 60`, the one bound over a range in this row.
  - `aLateListedPostLandsAfterAnOlderMark`: a post GitHub lists one poll late, with a time before the cursor, is after the mark of the poll before; a since-mark at the cursor does not see it, and a since-mark at its own time does.
  - `aDayWithNoPollIsAGap`: 30 hours with no poll: the post in between, 28 hours old, is dropped, the post an hour old is kept with the new poll, and the after-mark and the since-mark of before the gap both hear a gap; the new poll's own mark does not, nor does an hour with no poll, nor a first poll.
  - `aPrunedEntryIsAGapToAnOlderMark`: a post told at poll 1 and pruned at poll 3, with polls twelve hours apart and no window lost: `prunedPoll` is 1, so the mark of before poll 1 hears a gap and the mark of poll 1 does not (review 1).
  - `aRefusedItemPrunedAndRelistedIsAddedOnce`: round 3's counterexample (in the sketch): a refused item whose entry was pruned is added once, at the poll that lists it again, and the same facts listed twice more add nothing and move neither the cursor nor `prunedPoll`.
  - `aRefusedItemIsToldOnceADay`: a refused item listed at every poll, twelve hours apart, is one entry from the first poll until it is pruned, then one entry again (listed twice in that poll), with no gap.
  - `theCursorHoldsOnlyWithinSlack`: a cursor 30 s ahead of GitHub's clock holds, one 61 s ahead resets to GitHub's clock, one behind moves up, and a feed with a cursor asks from the cursor less the overlap.
  - `theFloorIsADayBeforeTheCursor`: the floor is the cursor less a day, and 0 for a new feed.
- `Watch/Shared.lean` (12):
  - `theFirstPollAsksADayBackOnGitHubsClock`: the whole plan of a first poll whose local clock is two hours behind GitHub's: `main`, `runs`, `openPulls`, the three `Since` routes once each at GitHub's time less a day, then `checks` and `reviews` of the one head (#687 item 29: `Plan.fixed` with a route twice or at time 0); the next poll asks from the cursor less the overlap.
  - `thePlanReadsEachHeadOnceAndLooksOnlyWhereDue`: two owned heads and an outside pull: `checks` and `reviews` once per owned head, `runsAt` only for the head that is due, none for a pull whose age is at another sha (#712 item 13), and nothing for the outside pull (#687 item 29: `Plan.perHead` without `reviews`, with `checks` twice, or with `due` inverted).
  - `aPullThatLeftWithNoCloseIsReadOnce`: an owned pull that leaves the open list with no close gets one `pulls/N` read at the end of the plan, and an outside pull none; with a close read, or still listed, none; the closed answer reaches the feed as a close and the view drops the pull, and the next poll reads it no more; an open answer keeps the pull in the view, and the next poll whose open list leaves it out reads it again (review 3).
  - `anEmptyCommentedReviewIsNotAPost`: of an empty `COMMENTED` review, one with words, one `APPROVED` and one of another login, the feed holds the owner's two that count, beside the owner's issue comment.
  - `theFeedTakesTheOwnersPostsClosesAndRefusedItems`: the owner's issue comment (not another login's), a close of the owner's pull and one of an outside pull, an unreadable open pull (`openPull` kind, from `fixed.refused`) and a refused review (from the reviews reader), in that order (#567 comment 1, #687 item 2).
  - `aRefusedItemListedAgainIsNotToldAgain`: the poll after the one above lists the same items a minute later, and adds no entry, refused items included (review 2).
  - `aFailedLookLeavesTheSecondLook`: a look that failed or was not made leaves `notAsked` and `noRunFound` as they were; a successful look with no run at the sha, or a run at another sha, is `noRunFound`, one with the run is `runFound`; a run on the runs page is `runFound` with no look, and a `runFound` head whose run left the page stays found.
  - `aHeadKeepsTheTimeItWasFirstSeen`: across a good read, a failed read and a failed poll.
  - `aHeadThatLeftIsForgotten`: off the open list, closed, or listed now as another login's pull.
  - `aShaSharingSevenCharactersIsANewHead`: a new head whose sha shares its first 7 characters with the old one starts a new age at the new poll's time, and its failed checks read shows no checks of the old sha (#712 item 14).
  - `aFailedPollRecordsTheTryAndWhy`: a good poll records `main`, and after a failed poll `lastTry`, `lastOk`, `failStreak`, `lastError`, the ages and `main`, and the streak back at 0 after the next good one (review 4).
  - `checkedRefusesARepeatedKeyOrAPollAhead`: `Shared.checked?` takes the start and refuses a feed with a key twice, an entry of a poll not yet made, or a `prunedPoll` ahead of the polls.

The fixtures compare feed keys and poll numbers, routes as `Route.argv` lists, and ages by field, never an `Excerpt` or a whole `Feed` with a `Post` in it, so the kernel never evaluates `Excerpt.of` on a body. `maxHeartbeats` and `maxRecDepth` are at their defaults. `keep`, `overlap` and `slack` are `@[irreducible]`: with them reducible, `whnf` on a term such as `x - 86400` with `x` a variable unfolds `Nat.sub` one step at a time and hits the elaborator's and the kernel's recursion limits; the proofs unfold them by `simp only [overlap, keep, slack]` before `omega`, and `decide +kernel` sees through them. Timings are under checks.

### history-84

`gate/watch-fixtures/history-84/` holds the runs and heads of #84 on 9 November 2026, with some synthetic facts added, as three poll sequences, one folder per poll, which `MITOS_WATCH_TEST=1 mitos-gate watch replay --owner kitimark <sequence>` folds through `Shared.step` (WatchCli, Usage). Each sequence has an `expected.txt` with the replay's output. A poll folder holds `now` (the local clock), `main.raw` (with its `Date` header, framed as the captured `routes/main.raw` is: a status line that ends in a bare LF, then CRLF headers) and the answers of the routes the poll reads; a file missing from a folder is the newest earlier folder's, and a `fail` file names the routes that get no answer that poll. The replay reads the six fixed files (`main`, `runs`, `openPulls` and the three `Since` routes) at every poll, whatever the plan asks, and then walks the rest of `Shared.plan`: the per-head files only for the heads the plan reads, `runsAt-84.json` only when `Plan.due` asks for it, and `pull-<n>.json` only for a pull of `Shared.gone`. It prints the plan's `since` but does not check the `Since` files against it; `theFirstPollAsksADayBackOnGitHubsClock` pins `Plan.fixed`. The data: heads `3bdfdc1` (08:32), `cea3370` (09:06), `e7d9347` (09:20), `00e437d` (09:28) and `3c6e3bb` (pushed before 09:46), and their `ci` runs `42586698295` (created 08:32:34, started 09:45:08, done 10:26:10), `42590851579` (09:06:38, done 09:38:28), `42592607751` (09:20:04, done 09:58:40), `42593639834` (09:28:05, done 10:08:19) and `42597881928` (10:02:06, done 10:42:31). Real, read over REST: the run ids, their heads and their times. Synthetic: `3c6e3bb` first seen at 09:46, so that its run is missing for 16 minutes; the owner's comment (id 7001 at 09:06:50); the close of #84 at 10:44 (it merged at 17:48:18 with head `116f510`); `main` (`ffff…`); and the `past-the-page` and `no-run` sequences.

- `push` (13 polls, 08:33 to 10:45, the local clock an hour behind GitHub's): the first poll asks from a day back on GitHub's clock (`2026-11-08T08:33:00Z`, not 07:33); the first run is `queued` from 08:43 and `stale` from 09:07 while the heads move on; each later run is `stale` once its head is replaced and clears when it completes; the head `3c6e3bb` is first seen at 09:46, is not due at 09:55, gets the second look at 09:56, which finds no run, and only then raises `noRun 84 3c6e3bb…`; the run appears on the page at 10:03 and the `noRun` clears; at 10:31 the run has left the runs page and no `noRun` comes back; the owner's comment at 09:06:50 is told once at 09:07 and not again when the next poll lists it; at 10:45 the pull has left the open list with no close, the plan reads `pulls/84`, and its merge is told as a close.
- `past-the-page` (3 polls): the head's run is never on the runs page, the second look at 09:56 finds it (`look … found`), and no `noRun` follows and no second look is asked again.
- `no-run` (5 polls, one clock): the second look at 09:56 gets no answer (`look … failed`), which raises nothing and leaves the look to be asked again; at 09:57 it finds no run and `noRun` begins; at 09:58 `main` gets no answer and the poll fails; at 09:59 the `noRun` still begins at 09:57.

What it proves, through the suite: each sequence's output is its `expected.txt` byte for byte; in every sequence each `health noRun <pr> <sha>` line follows a `look <pr> <sha> none` line (an awk check over the output, not only the comparison); `watch replay` is refused without `MITOS_WATCH_TEST=1`; and the files name no session, token, machine path or email (the routes privacy case now reads `history-84/` too). This is row 6's Check column: every `noRun` follows a second look, every head that met the condition has one (`push` and `no-run` at 09:56, `past-the-page` at 09:56), and a head whose late run then scrolled off the runs page raises none (`push` at 10:31). The replay's per-head and `pull` reads follow the plan, so it shows those parts of each poll's plan as the real poller will read them. Of the 37 wrong versions, one builds and only the replay catches it (wrong version 31); every other one fails the build first (wrong versions).

### checks

Run by the build on a 4-CPU container that other agents share, one `lake` command at a time under the shared lock (`flock … timeout …`), on the built tree on `2467be0`; the build ran `lake build` and the suite once more on the one commit. The upgrade's run of the same checks gave the same results, with 19 fixtures and 26 wrong versions.

| Command | Result |
|---|---|
| `timeout 1500 lake build` | exit 0, `Build completed successfully (733 jobs)`; one warning, in `core/Mitos/Core/Graph.lean`, which `main` has. `Watch/Feed.lean` 2.4 s and `Watch/Shared.lean` 5.6 s in the build log |
| `lake exe mitos-gate imports` | exit 0, `0 import violation(s) in core/ and gate/` |
| `lake exe mitos-gate lock --check` | exit 0, `statements.lock up to date (257 declarations)` |
| `lake exe mitos-lint-test` | exit 0, `all 269 cases behave as expected`, 17 s |
| `bash gate/watch-test.sh` | exit 0, `140 passed, 0 failed` (133 before the row), 24 s; its audit case names 58 statements |
| `shellcheck -x gate/watch-test.sh` | no finding, exit 0 |
| `python3 -I .github/scripts/gate-tests.test.py` | exit 0, `Ran 11 tests`, `OK` |
| `bash .claude/scripts/plan-tasks.test.sh` | exit 0, 20 `ok` lines, none failed |
| `lake exe mitos-gate runlog --head ops/runs` | exit 0, `run log OK: 402 file(s), 461 record(s), one per (task, role, attempt)` |
| the three replays, `MITOS_WATCH_TEST=1 .lake/build/bin/mitos-gate watch replay --owner kitimark gate/watch-fixtures/history-84/<sequence>` | exit 0 each, nothing on standard error, the output of `expected.txt` byte for byte (38, 4 and 9 lines) |
| the audit, through a scratch file that prints `auditedStatements` | exit 0, 58 names, the 24 of this row among them |
| the audit against planted text, in scratch files | a statement with no theorem: exit 1, `the statement MitosGate.Watch.PlantedClaim has no theorem`; a theorem by `sorry`: exit 1, `MitosGate.Watch.plantedClaim depends on the axiom sorryAx` |
| the audit in the build, with `aNewFeedAsksForADay` made `sorry` and then deleted in `Feed.lean` (put back, hash checked) | `lake build MitosGate.Watch` exit 1 each: `gate/MitosGate/Watch.lean:55:0: MitosGate.Watch.aNewFeedAsksForADay depends on the axiom sorryAx`, then `… the statement MitosGate.Watch.ANewFeedAsksForADay has no theorem` |
| `#print axioms` on the 24 theorems, in a scratch file that also checks each against its statement | exit 0; each of the 24 `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `native_decide`, `sorry`, `admit`, `axiom`, `set_option` in the row's Lean files | none |
| the 37 wrong versions, each alone | 36 fail `lake build`; 31 builds and fails the suite's `push` and `no-run` replays; each but 31 fails a decide fixture alone (wrong versions) |
| `lake exe mitos-gate cheats` | cannot pass here, exit 1, `cheat corpus: FAILURES` (114 runs of 57 cases in 13 s, 48 rows marked `FAIL`): `bwrap` is not installed. Every comparator-only run reads `NO-JUDGMENT@2`, and 66 of the 114 logs hold ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` The corpus runs in CI |
| `cd core && lake check` | cannot run here, exit 2: ``error: `lake check` needs `bwrap` to sandbox the code it checks, and it was not found.`` The row changes no file under `core/` |
| `lake env lean` on each file, three runs, after the build | exit 0 each, no output: `Watch/Feed.lean` 2.9, 2.6 and 2.9 s; `Watch/Shared.lean` 5.3, 5.5 and 5.3 s; `Watch.lean` (the audit) 1.7, 1.7 and 1.7 s; `WatchCli.lean` 1.9, 2.2 and 2.2 s; wall clock under the lock, load average about 1 |
| line counts against the budgets (modules) | `Feed.lean` 502 of 520, `Shared.lean` 602 of 620, `WatchCli.lean` 399 of 500, `Watch.lean` 55 of 60, `gate/watch-test.sh` 638 of 660 |

The PR owner ran every check again on the one commit rebased onto `main`, with the `/no-comments` pass's deletion in it, one `lake` command at a time under the shared lock. The table is the run on `main` at `e49e025`. `main` then moved to `c452243` (ML-C0a: the `library:` line, which this file gained, and its check in `plan-tasks.test.sh`), which changes no Lean file; on that tree the PR owner ran `lake build`, the suite, the run-log check and `plan-tasks.test.sh` again, with the same results (the numbers are in the PR body):

| Command | Result |
|---|---|
| `timeout 3000 lake build` | exit 0, `Build completed successfully (739 jobs)`, 422 s for the first build after the rebase; the same one warning in `core/Mitos/Core/Graph.lean`. `Watch/Feed.lean` 1.0 s and `Watch/Shared.lean` 4.6 s in the build log |
| `lake exe mitos-gate imports` | exit 0, `0 import violation(s) in core/ and gate/` |
| `lake exe mitos-gate lock --check` | exit 0, `statements.lock up to date (262 declarations)`, `main`'s count |
| `lake exe mitos-lint-test` | exit 0, `all 269 cases behave as expected`, 24 s |
| `bash gate/watch-test.sh` | exit 0, `140 passed, 0 failed`, 22 s; its audit case names 58 statements |
| `shellcheck -x gate/watch-test.sh` | no finding, exit 0 |
| `python3 -I .github/scripts/gate-tests.test.py` | exit 0, `Ran 11 tests`, `OK` |
| `bash .claude/scripts/plan-tasks.test.sh` | exit 0, 20 `ok` lines, none failed |
| `lake exe mitos-gate runlog --head ops/runs`, and with `--base` set to the merge base's `ops/runs`, as CI runs it | exit 0 each (numbers in the PR body) |
| the three replays | exit 0 each, nothing on standard error, `expected.txt` byte for byte (38, 4 and 9 lines) |
| the audit, through a scratch file that prints `auditedStatements` | exit 0, 58 names, the 24 of this row among them |
| `#print axioms` on the 24 theorems, each checked against its statement | exit 0; each of the 24 `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| the 24 statements of this file against the Lean source | each word for word in `Feed.lean` or `Shared.lean` |
| `native_decide`, `sorry`, `admit`, `axiom`, `set_option` in the row's Lean files | none |
| the 37 wrong versions, each alone, by the build's `wrong.py` | full build: 36 fail `lake build` at exactly the declarations of the table below, and 31 builds and fails the `push` and `no-run` replays (`138 passed, 2 failed`), in 251 s; fixtures alone: the baseline builds, 36 fail exactly the fixtures of the table, and 31 builds, in 211 s. Each file's hash matched after each pass, `git status` was clean, and the rebuild passed |
| `lake exe mitos-gate cheats` | cannot pass here, exit 1, `cheat corpus: FAILURES`: 114 runs of 57 cases in 13 s, 48 rows marked `FAIL`; 66 of the 114 logs hold ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` |
| `cd core && lake check` | cannot run here, exit 2: ``error: `lake check` needs `bwrap` to sandbox the code it checks, and it was not found.`` |
| line counts | `Feed.lean` 502 of 520, `Shared.lean` 602 of 620, `WatchCli.lean` 397 of 500, `Watch.lean` 55 of 60, `gate/watch-test.sh` 638 of 660 |

### wrong versions

37 wrong versions, each made alone in the worktree and put back (each file's hash checked at the end of each run): 30 in the two files of the slice (rows 1 to 19 and 27 to 37), and 7 in `Watch/Route.lean` (rows 20 to 24), `Watch/View/Health.lean` (25) and `Watch/View.lean` (26), changed only for the run, for the inputs of #687 item 29 and #712 items 13 and 14. The upgrade wrote rows 1 to 26; the build added 27 to 30 from the review and 31 to 37 of its own, and ran all 37 again on the built tree, by a script that applies the edits below (`wrong.py` in the build's scratch folder). The eight that the upgrade's brief names are rows 1 and 2 (a feed that drops entries past a page or in a gap), 3 (a mark that skips a post GitHub lists late), 4 (a first poll that asks from the local clock), 6 (a day with no poll not treated as a gap), 8 (a refused item pruned and relisted added twice), 10 (an empty commented review counted as a post), 11 (a failed look that clears the second look) and 12 (`nextAges` that forgets `firstSeen`).

- The full build: `flock … timeout 900 lake build`, and `bash gate/watch-test.sh` when it passes. 36 of the 37 fail the build. The suite starts with the build (`FAIL lake build mitos-gate`), so it ran only on wrong version 31, which builds and which the suite fails (`138 passed, 2 failed`: the `push` and `no-run` replays).
- The fixtures alone: the five files with every theorem before `namespace Fixture` taken out (`Watch/Route.lean` keeps its proofs, which `Observe/Pulls.lean` uses), so that only the definitions, the statements and the decide fixtures are left, built with `lake build MitosGate.Watch.Shared`. That baseline builds. A wrong definition can fail the full build only because a helper's proof no longer goes through, and a builder could then bend the helper; so for each wrong version but 31 a decide fixture says what the right definition gives. In the upgrade, row 2 failed no fixture at first, and the kept post an hour old went into `aDayWithNoPollIsAGap` for it; in the build, rows 27 to 30 and 33 did the same for the fixtures named in review.

The table gives the declarations that fail in the full build (Lean stops at the first file that fails, so a wrong version in `Feed.lean` names nothing of `Shared.lean`), and every fixture that fails alone.

| # | wrong version | file | fails in the full build | fixtures that fail alone |
|---|---|---|---|---|
| 1 | a feed that drops entries past a page (50) | `Feed.lean` | `Feed.mem_add`, `Feed.add_entries`, `addKeepsEachKeyOnce`, `sixtyClosesInAGapAreAllKept` | `sixtyClosesInAGapAreAllKept` |
| 2 | a feed that drops new entries in a gap | `Feed.lean` | `Feed.mem_add`, `Feed.add_entries`, `addKeepsEachKeyOnce`, `aDayWithNoPollIsAGap` | `aDayWithNoPollIsAGap` |
| 3 | a mark that skips a post GitHub lists late (only facts after the old cursor) | `Feed.lean` | `Feed.mem_add`, `Feed.add_entries`, `aLateListedPostLandsAfterAnOlderMark` | `aLateListedPostLandsAfterAnOlderMark` |
| 4 | a first poll that asks from the local clock (Shared.plan) | `Shared.lean` | `Shared.plan_length`, `theFirstPollAsksADayBackOnGitHubsClock` | `theFirstPollAsksADayBackOnGitHubsClock` |
| 5 | a new feed that asks from now, not a day back | `Feed.lean` | `aNewFeedAsksForADay` | `theFirstPollAsksADayBackOnGitHubsClock` |
| 6 | a day with no poll not treated as a gap | `Feed.lean` | `theSameFactsTwiceAddNothing`, `addKeepsPollsBelow`, `aDayWithNoPollIsAGap` | `aDayWithNoPollIsAGap` |
| 7 | every poll treated as a gap | `Feed.lean` | `theSameFactsTwiceAddNothing`, `addKeepsPollsBelow`, `aDayWithNoPollIsAGap`, `aPrunedEntryIsAGapToAnOlderMark`, `aRefusedItemPrunedAndRelistedIsAddedOnce`, `aRefusedItemIsToldOnceADay` | `aDayWithNoPollIsAGap`, `aPrunedEntryIsAGapToAnOlderMark`, `aRefusedItemPrunedAndRelistedIsAddedOnce`, `aRefusedItemIsToldOnceADay` |
| 8 | a refused item pruned and relisted added twice (no dedupe within a poll) | `Feed.lean` | `fresh_mem`, `fresh_nodup`, `fresh_covers`, `aRefusedItemIsToldOnceADay` | `aRefusedItemIsToldOnceADay` |
| 9 | a pruned refused item never told again (dedupe against every entry) | `Feed.lean` | `Feed.mem_add`, `Feed.add_entries`, `addKeepsEachKeyOnce`, `aRefusedItemPrunedAndRelistedIsAddedOnce`, `aRefusedItemIsToldOnceADay` | `aRefusedItemPrunedAndRelistedIsAddedOnce`, `aRefusedItemIsToldOnceADay` |
| 10 | an empty commented review counted as a post | `Shared.lean` | `Shared.mem_facts`, `anEmptyCommentedReviewIsNotAPost` | `anEmptyCommentedReviewIsNotAPost` |
| 11 | a failed look that clears the second look | `Shared.lean` | `noRunFoundNeedsASuccessfulLook`, `aFailedLookMovesNothing`, `aFailedLookLeavesTheSecondLook` | `aFailedLookLeavesTheSecondLook` |
| 12 | nextAges that forgets firstSeen | `Shared.lean` | `Shared.nextAges_firstSeen`, `aHeadKeepsTheTimeItWasFirstSeen` | `aHeadKeepsTheTimeItWasFirstSeen` |
| 13 | a since mark that leaves out a fact at the mark's own time | `Feed.lean` | `aLateListedPostLandsAfterAnOlderMark` | `aLateListedPostLandsAfterAnOlderMark` |
| 14 | a floor an hour before the cursor, not a day | `Feed.lean` | `theFloorIsADayBeforeTheCursor` | `theFloorIsADayBeforeTheCursor` |
| 15 | Shared.facts drops every fact | `Shared.lean` | `Shared.mem_facts`, `aPullThatLeftWithNoCloseIsReadOnce`, `anEmptyCommentedReviewIsNotAPost`, `theFeedTakesTheOwnersPostsClosesAndRefusedItems` | `aPullThatLeftWithNoCloseIsReadOnce`, `anEmptyCommentedReviewIsNotAPost`, `theFeedTakesTheOwnersPostsClosesAndRefusedItems` |
| 16 | nextAges that keeps the ages of heads that left | `Shared.lean` | `Shared.nextAges_get?`, `aHeadThatLeftIsForgotten`, `aShaSharingSevenCharactersIsANewHead` | `aHeadThatLeftIsForgotten`, `aShaSharingSevenCharactersIsANewHead` |
| 17 | a failed poll that does not record when it tried | `Shared.lean` | `aFailedPollRecordsTheTryAndWhy` | `aFailedPollRecordsTheTryAndWhy` |
| 18 | gone that also reads outside pulls | `Shared.lean` | `aPullThatLeftWithNoCloseIsReadOnce` | `aPullThatLeftWithNoCloseIsReadOnce` |
| 19 | the reviews reader's refused items left out of the feed | `Shared.lean` | `Shared.mem_facts`, `theFeedTakesTheOwnersPostsClosesAndRefusedItems` | `theFeedTakesTheOwnersPostsClosesAndRefusedItems` |
| 20 | Plan.perHead without .reviews h | `Route.lean` | `theFirstPollAsksADayBackOnGitHubsClock`, `thePlanReadsEachHeadOnceAndLooksOnlyWhereDue` | `theFirstPollAsksADayBackOnGitHubsClock`, `thePlanReadsEachHeadOnceAndLooksOnlyWhereDue` |
| 21 | Plan.perHead with .checks h twice | `Route.lean` | `theFirstPollAsksADayBackOnGitHubsClock`, `thePlanReadsEachHeadOnceAndLooksOnlyWhereDue` | `theFirstPollAsksADayBackOnGitHubsClock`, `thePlanReadsEachHeadOnceAndLooksOnlyWhereDue` |
| 22 | Plan.fixed with issueCommentsSince twice | `Route.lean` | `theFirstPollAsksADayBackOnGitHubsClock` | `theFirstPollAsksADayBackOnGitHubsClock` |
| 23 | Plan.fixed with closedIssuesSince at time 0 | `Route.lean` | `theFirstPollAsksADayBackOnGitHubsClock` | `theFirstPollAsksADayBackOnGitHubsClock` |
| 24 | Plan.perHead with due inverted | `Route.lean` | `aSuspectedHeadGetsTheSecondLook` (View/Health.lean) | `theFirstPollAsksADayBackOnGitHubsClock`, `thePlanReadsEachHeadOnceAndLooksOnlyWhereDue` |
| 25 | Plan.due reads the age of the pull at any sha (#712 item 13) | `View/Health.lean` | `Plan.due_iff` (View/Health.lean) | `thePlanReadsEachHeadOnceAndLooksOnlyWhereDue` |
| 26 | the view keeps a head's checks when the first 7 characters of the sha match (#712 item 14) | `View.lean` | `HeadFacts.kept_sha` (View.lean), `HeadFacts.kept_of_ne` (View.lean) | `aShaSharingSevenCharactersIsANewHead` |
| 27 | a prune does not raise prunedPoll | `Feed.lean` | `Feed.add_prunedPoll`, `addKeepsPollsBelow`, `aPrunedEntryIsAGapToAnOlderMark` | `aPrunedEntryIsAGapToAnOlderMark` |
| 28 | a step that forgets its refused entries | `Shared.lean` | `stepKeepsInv`, `onlyTheOwnersPostsAreKept`, `aReReadAddsNoPostOrClose`, `aRefusedItemListedAgainIsNotToldAgain` | `aRefusedItemListedAgainIsNotToldAgain` |
| 29 | withPulls drops an open answer | `Shared.lean` | `aPullThatLeftWithNoCloseIsReadOnce` | `aPullThatLeftWithNoCloseIsReadOnce` |
| 30 | a good poll keeps the old main | `Shared.lean` | `aFailedPollRecordsTheTryAndWhy` | `aFailedPollRecordsTheTryAndWhy` |
| 31 | the view reads the ages of the poll before | `Shared.lean` | none, it builds; the suite fails `history-84 push`, `history-84 no-run` (138 passed, 2 failed) | none, it builds |
| 32 | lostWindow with <= (every first poll a gap) | `Feed.lean` | `theSameFactsTwiceAddNothing`, `aDayWithNoPollIsAGap` | `aDayWithNoPollIsAGap` |
| 33 | outside closes left out of the feed | `Shared.lean` | `Shared.mem_facts`, `theFeedTakesTheOwnersPostsClosesAndRefusedItems` | `theFeedTakesTheOwnersPostsClosesAndRefusedItems` |
| 34 | the feed numbers a poll with the old count | `Shared.lean` | `stepKeepsInv`, `aReReadAddsNoPostOrClose`, `aPullThatLeftWithNoCloseIsReadOnce`, `anEmptyCommentedReviewIsNotAPost`, `theFeedTakesTheOwnersPostsClosesAndRefusedItems` | `aPullThatLeftWithNoCloseIsReadOnce`, `anEmptyCommentedReviewIsNotAPost`, `theFeedTakesTheOwnersPostsClosesAndRefusedItems` |
| 35 | fresh not seeded with the kept keys | `Feed.lean` | `Feed.mem_add`, `Feed.add_entries`, `addKeepsEachKeyOnce`, `aLateListedPostLandsAfterAnOlderMark`, `aRefusedItemPrunedAndRelistedIsAddedOnce`, `aRefusedItemIsToldOnceADay` | `aLateListedPostLandsAfterAnOlderMark`, `aRefusedItemPrunedAndRelistedIsAddedOnce`, `aRefusedItemIsToldOnceADay` |
| 36 | a successful look is noRunFound even with the run | `Shared.lean` | `noRunFoundNeedsASuccessfulLook`, `aFailedLookLeavesTheSecondLook` | `aFailedLookLeavesTheSecondLook` |
| 37 | gone ignores the closes read | `Shared.lean` | `aPullThatLeftWithNoCloseIsReadOnce` | `aPullThatLeftWithNoCloseIsReadOnce` |

### the edits of the wrong versions

Each is one replacement in the file named, on the tree of the commit: the `-` lines are the text taken out, which occurs once in the file, and the `+` lines the text put in, each after a prefix of two characters (`- ` or `+ `). `FRESH` is the line `      kept ++ Feed.fresh n (kept.map (·.fact.key)) (facts.filter fun x => inWindow cursor x.time)` of `Feed.add`.

```text
1  Watch/Feed.lean
- FRESH
+       kept ++ (Feed.fresh n (kept.map (·.fact.key)) (facts.filter fun x => inWindow cursor x.time)).take 50

2  Watch/Feed.lean
- FRESH
+       kept ++ if f.lostWindow serverNow then [] else Feed.fresh n (kept.map (·.fact.key)) (facts.filter fun x => inWindow cursor x.time)

3  Watch/Feed.lean
- FRESH
+       kept ++ Feed.fresh n (kept.map (·.fact.key)) (facts.filter fun x => inWindow cursor x.time && f.cursor.all (·.seconds ≤ x.time.seconds))

4  Watch/Shared.lean
- Plan.clock owner :: Plan.fixed owner (s.feed.sinceAt serverNow) ++
+ Plan.clock owner :: Plan.fixed owner (s.feed.sinceAt ⟨now.seconds⟩) ++

5  Watch/Feed.lean
-   | none => ⟨serverNow.seconds - keep⟩
+   | none => serverNow

6  Watch/Feed.lean
-   decide ((f.sinceAt serverNow).seconds < (f.nextCursor serverNow).seconds - keep)
+   false && decide ((f.sinceAt serverNow).seconds < (f.nextCursor serverNow).seconds - keep)

7  Watch/Feed.lean
-   decide ((f.sinceAt serverNow).seconds < (f.nextCursor serverNow).seconds - keep)
+   true || decide ((f.sinceAt serverNow).seconds < (f.nextCursor serverNow).seconds - keep)

8  Watch/Feed.lean
- if seen.contains x.key then Feed.fresh n seen xs else ⟨x, n⟩ :: Feed.fresh n (x.key :: seen) xs
+ if seen.contains x.key then Feed.fresh n seen xs else ⟨x, n⟩ :: Feed.fresh n seen xs

9  Watch/Feed.lean
- FRESH
+       kept ++ Feed.fresh n (f.entries.map (·.fact.key)) (facts.filter fun x => inWindow cursor x.time)

10  Watch/Shared.lean
- p.login == owner && counts p
+ p.login == owner

11  Watch/Shared.lean
-         | _ => base.look
+         | some (.error _) => .notAsked
+         | _ => base.look

12  Watch/Shared.lean
-   { firstSeen := base.firstSeen
+   { firstSeen := now

13  Watch/Feed.lean
-   | .since t => f.entries.filter fun e => t ≤ e.fact.time
+   | .since t => f.entries.filter fun e => t < e.fact.time

14  Watch/Feed.lean
-   | some c => ⟨c.seconds - keep⟩
+   | some c => ⟨c.seconds - overlap⟩

15  Watch/Shared.lean
- (reads : List (HeadRead owner)) : List Fact :=
-   let reviews := Shared.reviewsOf reads
+ (reads : List (HeadRead owner)) : List Fact := if true then [] else
+   let reviews := Shared.reviewsOf reads

16  Watch/Shared.lean
-     (k, HeadAge.next now fixed (prev.get? k) (Shared.readAt reads k) k.2))
+     (k, HeadAge.next now fixed (prev.get? k) (Shared.readAt reads k) k.2)) ++
+     prev.filter fun kv => !(Shared.headKeys owner fixed).contains kv.1

17  Watch/Shared.lean
- { s with lastTry := now, failStreak := s.failStreak + 1, lastError := why }
+ { s with failStreak := s.failStreak + 1, lastError := why }

18  Watch/Shared.lean
- p.author == .own && fixed.pulls.all
+ fixed.pulls.all

19  Watch/Shared.lean
- (fixed.refused ++ reviews.flatMap (·.refused)).map
+ fixed.refused.map

20  Watch/Route.lean
- heads.flatMap fun h => [.checks h, .reviews h] ++
+ heads.flatMap fun h => [.checks h] ++

21  Watch/Route.lean
- heads.flatMap fun h => [.checks h, .reviews h] ++
+ heads.flatMap fun h => [.checks h, .checks h] ++

22  Watch/Route.lean
-     .reviewCommentsSince since]
+     .issueCommentsSince since]

23  Watch/Route.lean
- [.runs, .openPulls, .closedIssuesSince since,
+ [.runs, .openPulls, .closedIssuesSince ⟨0⟩,

24  Watch/Route.lean
- (if due h then [.runsAt h] else [])
+ (if !due h then [.runsAt h] else [])

25  Watch/View/Health.lean
-   match ages.get? (h.pr, h.sha.text) with
-   | some a => a.look == .notAsked
+   match (ages.find? (·.1.1 == h.pr)).map (·.2) with
+   | some a => a.look == .notAsked

26  Watch/View.lean
-   | some f => if f.sha = sha then f else ⟨sha, {}⟩
+   | some f => if f.sha.toList.take 7 = sha.toList.take 7 then f else ⟨sha, {}⟩

27  Watch/Feed.lean
-     prunedPoll := if f.lostWindow serverNow then max n pruned else pruned }
+     prunedPoll := if f.lostWindow serverNow then max n f.prunedPoll else f.prunedPoll }

28  Watch/Shared.lean
-       feed := s.feed.add (s.polls + 1) fixed.serverNow (Shared.facts owner fixed reads)
+       feed := { s.feed with entries := s.feed.entries.filter fun e => !e.fact.isRefused }.add (s.polls + 1) fixed.serverNow (Shared.facts owner fixed reads)

29  Watch/Shared.lean
-     pulls := fixed.pulls ++ answers.filterMap fun | .open p => some p | .closed _ => none
+     pulls := fixed.pulls

30  Watch/Shared.lean
-       main := fixed.main
+       main := s.main

31  Watch/Shared.lean
-       view := View.of r now s.view fixed reads ages
+       view := View.of r now s.view fixed reads s.ages

32  Watch/Feed.lean
-   decide ((f.sinceAt serverNow).seconds < (f.nextCursor serverNow).seconds - keep)
+   decide ((f.sinceAt serverNow).seconds ≤ (f.nextCursor serverNow).seconds - keep)

33  Watch/Shared.lean
-     fixed.closed.map .closed ++
+     (fixed.closed.filter (·.author == .own)).map .closed ++

34  Watch/Shared.lean
-       feed := s.feed.add (s.polls + 1) fixed.serverNow
+       feed := s.feed.add s.polls fixed.serverNow

35  Watch/Feed.lean
- FRESH
+       kept ++ Feed.fresh n [] (facts.filter fun x => inWindow cursor x.time)

36  Watch/Shared.lean
-         | some (.ok runs) => if runs.any (·.sha == sha) then .runFound else .noRunFound
+         | some (.ok _) => .noRunFound

37  Watch/Shared.lean
-     fixed.closed.all (·.number != n)).map (·.1)
+     true).map (·.1)
```

### budget

Row: 20 iterations · 2h wall · 1.0M tokens for the PR owner, who gets the slice written and checked (it rebases, runs the checks again, opens the PR, answers the bots, and makes the round the `/no-comments` pass asks for). `tasks/502-watch.md` gave the row 110 · 6h · 4.5M for writing it. Files: the modules table.

### cut_line

Row 6 of `tasks/502-watch/PR-SEQUENCE.md`, with the pull read's pure half (inputs): the feed, the shared step, the plan of one poll, `nextAges`, the test-only `replay` and `history-84`. Not here: `pollOnce` and every `gh` call (P2-022), what a consumer is told (P2-020 words the refused items, `gone`, the gap line and `(edited)`), the state files and `Shared.checked?`'s use on load (P2-022's `Store.lean`).

### inputs

Each input this upgrade had to settle, and where it went.

- #567, comment 1 (from P2-016, #688):
  - `PollCallsBounded` counts no `pull` read (also #687 items 1 and 22). Taken. `Shared.plan` plans one `pulls/N` read for each pull of `Shared.gone`: an owned pull that the previous view shows and that this poll neither lists nor read a close of. It comes last, in `Route.turn` 5. Its bound is the plain theorem `Shared.plan_length`, `≤ 6 + 3 · heads + the view's pulls`, beside `Shared.plan_inTurnOrder`. `PollCallsBounded` is not restated: it still holds of the first three parts of the plan, which it names. Whether the bound over `Shared.plan` becomes a named statement, and whether `OutsidePullsAreNeverRead` is restated over it (#687 item 22), is the owner's (owner_decisions, question 1). `Fixed.withPulls` folds the answers into `fixed` before the step, so no statement and no type of the step changed; a failed `pull` read folds nothing, and the pull leaves the view, which P2-020 tells as `gone`.
  - Whether a pull of another login gets the `pull` read. Ruling: no. Only owned pulls get it, as only owned heads get per-head reads (`OutsidePullsAreNeverRead`), so a flood of outside pulls costs no REST beyond the shared routes; an outside pull's close is read by the issues route, and one that leaves with no close is told as `gone` with no read. `aPullThatLeftWithNoCloseIsReadOnce` pins it (wrong version 18).
  - Refused items of three kinds reach the feed. Taken. `Shared.facts` puts every item of `fixed.refused` (all three kinds) and every refused item of the reviews reader into the feed, at `fixed.serverNow`. `theFeedTakesTheOwnersPostsClosesAndRefusedItems` (wrong version 19). P2-020 words them.
- #567, comment 2, and #687 item 29 (nothing pins what the plan of one poll contains). Taken for the plan: `theFirstPollAsksADayBackOnGitHubsClock` pins all of `Plan.fixed` and `thePlanReadsEachHeadOnceAndLooksOnlyWhereDue` all of `Plan.perHead`; the five wrong versions of #687 item 29 in `Route.lean` each fail them (wrong versions 20 to 24). `Run.isDone` and `Listed.all` (`Watch/Observe/Pulls.lean`) and `Sha40.short` (`Watch/Route.lean`) are not called in this row's files, so their three wrong versions stay in #687 item 29, for the row that first calls each (#567 comment 2 and comment 3).
- #567, comment 3 (from P2-017, #713):
  - The local clock is `PollerTime`. Taken: `Poll`'s `now`, `Shared.lastTry`, `Shared.lastOk`, `HeadAge.next` and `Shared.nextAges` take a `PollerTime`, and `HeadAge.firstSeen` is set from it (deviations). Nothing here needs order or arithmetic on it.
  - A health value is a `Began`. Taken: nothing in this row writes a health value; the replay prints `Began.time`.
  - `Shared.step` passes the reads in the plan's order. Taken: `Shared.step` passes the reads it is given to `View.of` unchanged, and the replay builds them by walking `Shared.plan`, whose per-head part is `Plan.perHead (Plan.heads owner fixed)` in the open list's order. P2-022's `pollOnce` must build them the same way (deferrals). No statement pins the order; it matters only for a pull listed twice with two heads, which `View.of` resolves by its first shown read (P2-017).
  - `View.of` reads only `firstSeen`, `look` and `misses`, and an age of a head the poll no longer lists raises nothing. Taken: `Shared.nextAges` sets all three, keys the ages by the heads the poll lists and drops the rest (`aHeadThatLeftIsForgotten`, `Shared.nextAges_key`).
  - #712 items 12 to 14, "take them if this row edits those files". This row edits neither View file. Items 13 and 14 are taken anyway, as cases of this row's own fixtures, because each is a fact about this row's plan and ages as much as about the view: `Plan.due` at another sha is a case of `thePlanReadsEachHeadOnceAndLooksOnlyWhereDue` (wrong version 25), and two shas with the same first 7 characters are `aShaSharingSevenCharactersIsANewHead` (wrong version 26). Item 12, a `neutral` scorecard run, is a rule of `Checks.of` alone, which this row neither calls nor changes; it stays in #712 for the next PR that edits `Watch/View.lean`.
- #687 item 5 (the size of `gate/watch-test.sh`). A new budget: 660 for this row (modules). The suite is 638 lines. A split by topic needs a second `gate/*-test.sh` file (CI runs every one by glob, `.github/scripts/gate-tests.py`), outside `touches`; P2-022, which adds the fault cases, is the row to split it, for example into `watch-test.sh` (the readers, the audit) and `watch-replay-test.sh` (`history-84`, and later the store and fault cases). Named in deferrals.
- #687 item 6 (the `docs/process.md` row for `gate/watch-test.sh`, P2-027, #576). Not this row's file (`must_not_touch`). After this row the suite also runs the `replay` arm's refusal without `MITOS_WATCH_TEST=1`, the three `history-84` replays against `expected.txt`, and the check that each `noRun` follows a second look; the row P2-027 rewrites should name them too (deferrals).
- The reshape input (`EntryKey.refused` has no time): see reshape.
- `tasks/502-watch.md` (deferrals) gives this row two lines: the reviews reader's refused items join the feed (taken, above), and the `pulls/N` read before `gone` (its pure half taken, above; the call and `gone`'s words are P2-022's and P2-020's).

### deferrals

- P2-022 (#571): `pollOnce` reads the clock (`main`, whose `Date` is `serverNow`), then the routes of `Plan.fixed` at `s.feed.sinceAt serverNow`, and only then, with that `Fixed`, takes the rest of `Shared.plan` (the per-head routes, then the `pull` reads), because `Shared.plan` needs `fixed.runs`, `fixed.pulls` and `fixed.closed`. It builds the per-head reads in the plan's order, folds the `pull` answers with `Fixed.withPulls`, checks that a `pull` answer's number is the one asked (as the replay does), and calls `Shared.step`; a failed fixed route fails the poll, a failed per-head or `pull` read does not. A `pull` read that answers open keeps the pull in the view, but no per-head read was planned for it, so its head is not shown that poll and consumers see a head change; `pollOnce` reads that head's routes too, or P2-020 words it (review 3). P2-022 also splits `gate/watch-test.sh` (#687 item 5) and re-budgets `WatchCli.lean`. Whether `Shared.plan` splits into its fixed half and its per-head half, so that the replay and `pollOnce` read the fixed routes from the plan, is P2-022's call (review 5).
- P2-020 (#569): the words of a refused item (three kinds), of a pull that is `gone` (owned with a failed `pull` read, or outside), of the gap line from `Feed.gap`, and of an edited post (`anEditIsANewEntry`: an edit is a new entry). `Feed.floor` is defined here for its `Mark.fresh`, and pinned by `theFloorIsADayBeforeTheCursor`.
- #712 item 12 stays in #712.
- P2-027 (#576), through #687 item 6: the `docs/process.md` row for `gate/watch-test.sh` should also name the `replay` arm and the `history-84` replays (inputs).
- The split of `Shared.lean` (602 lines) and `Feed.lean` (502): declined in this row, which may add no file. It stays with the owner (question 2); the row that next edits `Shared.lean`, P2-022 (#571), makes the split the owner picks, for example the plan and the `pull` reads into `Watch/Shared/Plan.lean`.
- The owner's questions below.

### owner_decisions

The rulings of this upgrade, each the Architect's call with its reason (none is the owner's word), and the questions that stay with the owner.

Rulings:
1. The refused key keeps no time (reshape).
2. A `pull` read goes only to an owned pull that left with no close: once when it answers closed or fails, and again at each poll whose open list leaves it out when it answers open (inputs, review 3).
3. The feed's `facts` are taken at `fixed.serverNow` for a refused item, GitHub's clock, like every other fact time; the feed never reads the local clock (TheFeedIgnoresTheLocalClock).
4. `Shared.lastTry` and `lastOk` are `PollerTime`: they say when this machine tried, which is the local clock's job, and P2-022's health line compares them with the local clock.
5. `Shared.plan` is a pure function in `Shared.lean`, where the sketch had the plan only inside the IO shell: the fixtures of #687 item 29 need a pure plan, and the replay and P2-022's `pollOnce` take its per-head and `pull` part from it. Its fixed part needs only `serverNow`, which a poll has before it reads any fixed route, but `Shared.plan` takes the whole `Fixed`, so neither caller takes the fixed routes from it yet (deferrals, review 5).
6. #712 items 13 and 14 are taken as this row's fixtures; item 12 is not (inputs).

Questions for the owner:
1. Whether the bound of the whole plan, `Shared.plan_length` (`6 + 3 · heads + the view's pulls`), becomes a named statement beside `PollCallsBounded`, or `PollCallsBounded` is restated over `Shared.plan`. Either is a statement change. Today the bound is a plain theorem. The same holds for `OutsidePullsAreNeverRead`, which speaks of `Plan.perHead` only: every `.pull n` of `Shared.plan` names an owned pull of the previous view, pinned today by `aPullThatLeftWithNoCloseIsReadOnce` alone (#687 item 22, review 7).
2. Whether `Feed.lean` (502) and `Shared.lean` (602), both past 400 lines, split, and how (modules). A split needs files outside this row's `touches`.
3. Whether `Shared.nextAges_firstSeen` becomes a named statement: no `noRun` can be raised without it, and today it is a plain theorem with a fixture, as #712 (owner's call 5) asks for two plain theorems of P2-017 (review 7).
4. Whether AReReadAddsNoPostOrClose narrows to its gloss in `tasks/502-watch.md` (only a refused item pruned a day after it was told comes back). That is a statement change. Today the text is the sketch's, and `aRefusedItemListedAgainIsNotToldAgain` pins the step (review 2).
5. Default 4 of `tasks/502-watch.md` stands: the row touches `gate/`, so an `opus` verdict and the owner's merge.

### reshape

- `EntryKey.refused` (`Feed.lean`) has no time. Settled: it stays without one. A refused item has no time of its own on GitHub (its time field is what failed to read, or the item has none, as an unreadable open pull), so the only time a key could carry is the poll's own `Date`, and every poll would then add the item again: one line a minute for as long as GitHub lists it. With no time in the key, `Feed.add` dedupes against the entries it keeps, so the item is told once while it stays in the window, and once more each day after its entry is pruned. For `Feed.add`, that second telling is the only exception: it follows from ARereadFactKeepsItsPoll and AddKeepsEachKeyOnce, and `aRefusedItemIsToldOnceADay` shows it. AReReadAddsNoPostOrClose itself allows any refused item as new, so `aRefusedItemListedAgainIsNotToldAgain` pins the step (review 2). Deduping against every entry ever held instead would never tell it again (wrong version 9), and deduping only against the kept entries but not within one poll would tell it twice when two routes list it (wrong version 8).

### review

Two reviewers read the upgrade's commit (`2a1c702`) before the build. One of their fourteen findings is blocking. The build checked each against the files, ran each wrong version a reviewer named on that tree (scratch evaluations, kept outside the repository), and then made it a wrong version of this file. What the build did with each:

1. Blocking: nothing pinned the rule that a prune raises `prunedPoll` to the poll of the entry pruned, the only gap signal for a mark older than that entry while no window is lost. Real: on the upgrade's tree, `Feed.add` with `prunedPoll := if f.lostWindow serverNow then max n f.prunedPoll else f.prunedPoll` passes every fixture, and three polls twelve hours apart give `(entries [], prunedPoll 0, gap (.after 0) = false)` where `Feed.add` gives `([], 1, true)`, so a consumer would lose the owner's words with no gap line. Fixed: `aPrunedEntryIsAGapToAnOlderMark` (wrong version 27, which also fails the proofs of `Feed.add_prunedPoll` and `addKeepsPollsBelow` in the full build), and a line under statements (what each statement leaves open).
2. A `Shared.step` that drops its refused entries before the `add` satisfies all 24 statements, and the reshape line overclaimed what AReReadAddsNoPostOrClose states. Real: on the upgrade's tree that step tells both refused items again at the next poll, a minute later. Fixed: `aRefusedItemListedAgainIsNotToldAgain` (wrong version 28), and the reshape line and a line under statements now say that the narrow exception holds for `Feed.add` and that the statement allows any refused item. A narrower statement is the owner's (owner question 4, follow-up list).
3. `Fixed.withPulls`'s open branch was pinned by nothing, and an open answer hides the pull's head for that poll. Real: on the upgrade's tree, the pull stays in the view and keeps its age, its head is not shown, and the next poll whose open list leaves it out reads it again. Fixed: the open answer is a case of `aPullThatLeftWithNoCloseIsReadOnce` (wrong version 29), which pins the pull staying in the view and the second read and does not pin the missing head; ruling 2 says "once" only for a closed or failed answer; the missing head is P2-022's or P2-020's (deferrals).
4. A good poll's `main := fixed.main` was pinned by nothing (`fixed7`'s `main` is `""`). Real. Fixed: `aFailedPollRecordsTheTryAndWhy` reads a good poll with `main := shaA.text` (wrong version 30).
5. The replay reads the six fixed files whatever the plan asks, and prints `since` without checking it, so the task file overclaimed. Real. Fixed in this file: history-84 and ruling 5 say which reads follow the plan. Splitting `Shared.plan` into a fixed half over `serverNow` and a per-head half is P2-022's call (deferrals, follow-up list).
6. and 8. `Feed.ext'` and `Sha40.ext'` repeat what `@[ext]` makes, `foldl_max_le` and `find?_of_filter_eq` were proved by hand where core has `List.foldl_max`, `List.max?_le_iff` and `List.find?_filter`, and the task file gave Mathlib, and the files of `Sha40`, as the reason. Real. Fixed: `@[ext] structure Feed`, `attribute [ext] Sha40` in `Shared.lean`, both lemmas proved from the core lemmas, and a later Mathlib refactor corrected.
7. The pull read is in no audited statement, wrong version 18 passes all 24, and `Shared.nextAges_firstSeen` is a plain theorem. Real. Owner questions 1 and 3 now ask about both, citing #687 item 22. A plain theorem `Shared.gone_own` is more than one line and is on the follow-up list.
9. The P2-022 deferral said `pollOnce` reads the routes of `Shared.plan` in its order, which cannot hold for the fixed routes. Real. Fixed in deferrals: the clock, then `Plan.fixed` at `s.feed.sinceAt serverNow`, then the rest of the plan.
10. Three inputs had no named taker: the three wrong versions of #687 item 29 for `Run.isDone`, `Sha40.short` and `Listed.all` (wrongly credited to #712), #687 item 22, and #687 item 6. Real. Fixed in inputs and deferrals.
11. The `docs/process.md` row for `gate/watch-test.sh` does not name the replay cases, and the file is `must_not_touch`. Real. Recorded in inputs and deferrals for #687 item 6 (P2-027, #576).
12. The three names in `predicates` were not under deviations. Real. Deviation 12.
13. history-84 is partly synthetic, and its `main.raw` status lines ended in CRLF where the captured `routes/main.raw` ends in a bare LF. Real. history-84 now says which facts are real (read over REST) and which are not, and the 21 `main.raw` files start with `HTTP/1.1 200 OK` and a bare LF, as the capture does; the replays give the same output.
14. `Shared.lean` owns two topics at 601 lines, and the split was left open. Real. Declined for this row, which may add no file; owner question 2 and P2-022 carry it (deferrals).

The build ran eleven more wrong versions of its own (27 to 37 in the table below; 27 to 30 are the ones above). For one of them, 33 (the closes of outside pulls left out of the feed), every close in the upgrade's fixtures is of an owned pull, so only the plain theorem `Shared.mem_facts` stood against it; `theFeedTakesTheOwnersPostsClosesAndRefusedItems` now has an outside close. Wrong version 31 (the view reads the ages of the poll before) builds and fails only the `push` and `no-run` replays.

The follow-up list, which the PR owner filed as [#726](https://github.com/kitimark/mitos/issues/726): a statement for the pull read and for `firstSeen` (7, owner questions 1 and 3), with the plain theorem `Shared.gone_own`; a narrower AReReadAddsNoPostOrClose (2, owner question 4); the head of a pull whose read answers open (3, P2-022 or P2-020); `Shared.plan` in two halves (5, P2-022); the split of `Shared.lean` and `Feed.lean` (14, owner question 2); the `docs/process.md` row (11, #687 item 6); and a decide fixture for wrong version 31, which today only the replay catches.

### deviations

From `tasks/502-watch.md`, its sketch and `tasks/502-watch/PR-SEQUENCE.md` row 6:

1. The statements' text: `.seconds`, `rs.items` and the type ascriptions (statements). The meanings are the sketch's.
2. `Poll`'s `now`, `Shared.lastTry`, `Shared.lastOk`, `HeadAge.next` and `Shared.nextAges` take a `PollerTime`, where the sketch has `Epoch` (#567 comment 3).
3. `Feed.fresh` is a recursive function over the facts with the seen keys, where the sketch folds with `foldl`; `Feed.add` splits the entries with two `filter`s, where the sketch uses `partition`. The same result; the recursion carries the induction the proofs need.
4. `keep`, `overlap` and `slack` are `@[irreducible]` (fixtures).
5. New definitions the sketch lacks: `Fact.isRefused`, `inWindow`, `Feed.PollsBelow`'s instance, `Shared.gone`, `Shared.plan`, `Fixed.withPulls`, `Shared.reviewsOf`, `Shared.headKeys`, `Shared.readAt` and `HeadAge.next` (the sketch's `nextAges` body, split so each part has a lemma).
6. The `pull` read is planned here (inputs), which row 6 does not name; `Shared.plan` and the replay read `pull-<n>.json`.
7. `theFirstPollAsksADayBackOnGitHubsClock` is in `Shared.lean`, where row 6 and `tasks/502-watch.md` (fixtures) list it under `Feed`: only `Shared.plan` sees both clocks, and the Feed half is ANewFeedAsksForADay.
8. Fourteen fixtures beyond the seven the row names (two of them the build's, review 1 and 2), and the `history-84` sequences `past-the-page` and `no-run` beside `push`.
9. The replay prints `ok since`, `look`, `new` and `failed` lines as well as the health keys that `tasks/502-watch.md` names, so that a test can tie each `noRun` to its look and see the feed and a failed poll.
10. `gate/watch-test.sh`'s routes privacy case reads `history-84/` too, and its name says so.
11. The budgets of `Feed.lean`, `Shared.lean` and `gate/watch-test.sh` (modules), re-set at this upgrade.
12. `Watch.lean` names three predicates in `MitosGate.WatchAudit.predicates` (`Feed.WF`, `Feed.PollsBelow`, `Shared.Inv`), where row 6 and #567 name only its imports: the audit refuses a definition into `Prop` that takes arguments and is not listed there.
13. The audit list of `gate/watch-test.sh` gains the 24 names in the order the audit prints them (sorted by name, `auditedStatements`), because the case compares the list with that output byte for byte. Six of the list's nine lines have a new name in their range and are re-wrapped, 6 lines out and 12 in; the three with none stay as they were (the build cut the upgrade's 8 out and 14 in to this). The comparison and every other line of the case are unchanged; that is the least change that keeps the case true.
14. The `library:` line under Design is the PR owner's, not the Architect's: ML-C0a (`86afb49`) landed on `main` while this row waited, and `plan-tasks.test.sh` now fails an edited task file that touches a Lean file and has none. It records what the row already does (Lean core only; the own lemmas and why), and changes no file of the slice.

### a later Mathlib refactor

`gate/` may import only `Init`, `Std`, `Lean` and `MitosGate`, at `2467be0` and still on `main` at `c452243` (`gateImports` in `gate/MitosGate/Imports.lean`, enforced by `lake exe mitos-gate imports`), so no Mathlib here. Lean's own library was searched first, and the build replaced three hand-written lemmas of the upgrade with it: `Feed.ext'` and `Sha40.ext'` are now the lemmas `@[ext]` makes (`Feed.ext`, and `Sha40.ext` from `attribute [ext] Sha40`, which works outside the structure's file), `foldl_max_le` is proved from core's `List.foldl_max` and `List.max?_le_iff`, and `find?_of_filter_eq` from core's `List.find?_filter`. The hand-written lemmas that a Mathlib lemma would replace, for #369:

- `Feed.fresh` with `fresh_mem`, `fresh_nodup`, `fresh_covers` and `fresh_nil`: keeping the first fact of each key not yet seen is a dedup by key; with Mathlib, `List.dedupKeys`-style lemmas or `List.Nodup.map_on` with `List.nodup_dedup` and `List.mem_dedup` over the keys replace the four.
- `foldl_max_le`: Mathlib's `List.foldl_max_le`-style bound, or `List.maximum` with `List.le_maximum_of_mem`, states it in one step; core has only the two lemmas it is built from.
- `find?_of_filter_eq`: Mathlib's `List.find?_eq_some_iff_append` with `List.filter_eq_cons_iff` gives it; core gives it in three steps through `List.find?_filter`.
- `Feed.nextCursor_bounds` and the `omega` steps over `keep`: `Nat.sub_le_sub_right` and `max` lemmas that core already has; nothing more to replace.
- `Fact.time_of_key`, `Shared.alone_key`, `Shared.mem_facts` and the `nextAges` lemmas are about this row's own definitions and have no Mathlib replacement.

## Done when
- [x] row 6's Check column in `tasks/502-watch/PR-SEQUENCE.md` holds, and all `checks` pass locally, but `cheats` and `lake check`, which need `bwrap` (checks)
- [x] no `sorry`, no new axioms: `Watch.lean`'s audit ran and found a theorem for every statement, and `#print axioms` names only `propext`, `Classical.choice` and `Quot.sound` for the 24 (checks)
- [x] every wrong version fails a decide fixture, or the replay for 31 (wrong versions), and every review finding is answered (review)
- [x] run-log records written (ops/runs/: the planner's, the builder's and the PR owner's)
- [ ] `cheats` passes in CI, and the PR body carries the local error text
