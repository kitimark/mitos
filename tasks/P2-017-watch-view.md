# tasks/P2-017-watch-view.md

phase: 2 (Watch track, #502; milestone 6)
goal: The level view of open pulls and the owner's heads, with their checks and the `ci` health alarms, is one function `View.of`, and its 19 KeyMap and View statements are proved, the alarms both ways.
statement: none locked. Named and audited in `gate/MitosGate/Watch.lean`: the 6 statements of `Watch/KeyMap.lean`, the 7 of `Watch/View.lean` and the 6 of `Watch/View/Health.lean`.
touches: gate/MitosGate/Watch/KeyMap.lean, gate/MitosGate/Watch/View.lean, gate/MitosGate/Watch/View/Health.lean (the split of `View.lean` past 400 lines, as planned), gate/MitosGate/Watch.lean (three imports, and five names in `predicates`), gate/watch-test.sh (the list of audited names only), tasks/P2-017-watch-view.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, .github/, lakefile.toml, docs/process.md, `tasks/502-watch.md` and `tasks/502-watch/`, every existing gate/ module outside `touches` (`Watch/Time.lean`, `Watch/Route.lean`, `Watch/Voice.lean`, `Watch/Observe.lean` and its two halves, `Watch/Gh.lean` and `WatchCli.lean` among them: imported, never moved or edited), and every path outside `touches` (`tasks/502-watch.md`, must_not_touch)
checks: `lake build`, `lake exe mitos-gate imports`, `lake exe mitos-gate lock --check`, `lake exe mitos-lint-test`, `lake exe mitos-gate cheats` (locally since the row touches `gate/`; it needs `bwrap`), `bash gate/watch-test.sh`, `shellcheck -x gate/watch-test.sh`, `python3 -I .github/scripts/gate-tests.test.py`, `bash .claude/scripts/plan-tasks.test.sh`, `lake exe mitos-gate runlog --head ops/runs`; the results are under Design (checks)
budget: 15 iterations · 1.5h wall · 0.8M tokens (re-budgeted at the upgrade, see Design, budget; `tasks/502-watch.md` had 100 · 5h · 4M)
escalation: hint → automation → stronger model → pair → split → revisit statement (a statement that looks false gets its counterexample written here and goes to the owner)

## Context
- Plan row P2-017 in `plan/phase-2.md` (Watch track), issue [#566](https://github.com/kitimark/mitos/issues/566). It is PR 5 of `tasks/502-watch/PR-SEQUENCE.md` (Rows). Tracker [#502](https://github.com/kitimark/mitos/issues/502), milestone [Watch: one Lean waiter for GitHub (#502)](https://github.com/kitimark/mitos/milestone/6).
- Waited for: P2-016 ([#565](https://github.com/kitimark/mitos/issues/565)), which merged as PR #688 on 29 November 2026 (`f900fc0` on `main`). The upgrade and the build ran on that PR's head `4741f80`. `main` has the same content, and the PR owner rebased the row onto it with no conflict (revisit_when).
- Role: PR owner, hard (`opus`, `xhigh`). The row touches `gate/`, so it is trust-critical: it also needs an `opus` verifier at `xhigh` or above, and the owner merges it.
- The design: `tasks/502-watch.md` (the Design block) and `tasks/502-watch/` (`DESIGN.md` with the owner's questions, `PR-SEQUENCE.md`, `HANDOVER.md`, `REVIEW-LOG.md` and `sketch/`). This file is the row's slice at build depth. Where it differs from those files, this file is right for this row, and Design (deviations) lists each difference.
- The Architect's upgrade wrote the Lean of the slice on the real paths: every body, the 19 statements proved, 24 decide fixtures, and the 19 new names in the suite's audit list. Two readers then read that commit, and the build took their ten findings (Design, review): the three blocking ones are closed with fixtures and two plain theorems. The slice now has 29 decide fixtures, and the build ran 92 wrong versions against it. The PR owner then took the `/no-comments` pass over the row's diff (Design, no-comments): 21 doc comments went, and its two flags are fixed with a rename (`LocalTime` is now `PollerTime`) and one small definition (`Checks.preferNotSkipped`). After #688 merged it rebased the row onto `main`, ran every check again on that tree, and ran 97 wrong versions: the 92, and 5 for the new definition. The PR body opens with the things the owner judges (owner_decisions).

## Design
PR 5's slice of `tasks/502-watch.md`; its row in `tasks/502-watch/PR-SEQUENCE.md` sets the files, the gate and the check.
depth: build. The slice type-checks with the repository's toolchain (Lean v4.35.0) on `main` at `f900fc0`: `lake build` passes (729 jobs) with the files below. Every body is written. The 19 statements and the 29 decide fixtures are proved with no `sorry`, and the audit ran in the build and lists 34 names (15 of P2-013 and P2-016, 19 of this row).
revisit_when: settled. #688 (P2-016, #565) merged on 29 November 2026 with the content of `4741f80`, the head this row was built on. The PR owner rebased the row onto `main` at `f900fc0` with no conflict and ran every check again there (checks). What this row reads from P2-016, for whoever changes one of these later: `Epoch.seconds`, `Excerpt.of`, `Author`, `Names.items`, `OpenPull` (`number`, `login : Option String`, `author`, `labels`, `assignees`, `head`), `ClosedPull.number`, `CiRun` (`id`, `sha`, `status`, `created`), `Run`, `Listed`, `CheckRun` (`id`, `name`, `run`), `HeadRead` (`head`, `checks`, `reviews`, `look`), `Fixed` (`serverNow`, `runs`, `pulls`, `closed`, `main`), `OwnedHead` (`pr`, `sha`), `Sha40.text`, `Route.runsAt`, `Plan.perHead`, the audit's `predicates`, and the `statements` list of `gate/watch-test.sh`. The fixtures build `Fixed`, `OpenPull`, `ClosedPull`, `HeadRead`, `CheckRun` and `CiRun` with the anonymous constructor, so a field added to one of them fails the build here and nowhere silently.

### modules

| File | The one topic it owns | Lines as built | Budget for this row | Layout copies |
|---|---|---|---|---|
| `gate/MitosGate/Watch/KeyMap.lean` | a keyed map as an association list, and the delta between two | 273 | 320 | `DecideList.lean` |
| `gate/MitosGate/Watch/View.lean` | the level view: its types, the checks of a head (`Checks.of`), the rule that raises each alarm, `View.of`, and the 7 statements on its pulls, its heads and a re-read | 612 | 640 | `Snapshot/Fields.lean` |
| `gate/MitosGate/Watch/View/Health.lean` | the second look (`Plan.due`) and the alarms as statements: what raises each one, both ways, and when a health key began | 385 | 400 | `Snapshot/Fields.lean`, as `View.lean` |
| `gate/MitosGate/Watch.lean` | imports of the pure modules and their audit (`MitosGate.WatchAudit`) | 52 | 60 | `Snapshot.lean` |
| `gate/watch-test.sh` | the suite; this row changes only its list of audited names | 607 | 620 | `gate/speech-test.sh` |

`tasks/502-watch.md` budgets `KeyMap` at 200 and `View` at 560 for the whole file. The proofs put `KeyMap` at 291 and the two `View` halves at 947 together at the upgrade, so the budgets above are the Architect's new numbers (`tasks/502-watch.md`, modules: the Architect re-budgets each file at its upgrade), with one change by the build: `View.lean` goes from 620 to 640. The build added 57 lines to it and 21 to `View/Health.lean`, all of them fixtures and two plain theorems for the readers' findings and for the wrong versions no fixture caught (review, wrong versions). The two halves were 1025 lines together at the build. `KeyMap.lean` went from 291 to 279: `get?` is now Lean's own `List.lookup`, and three proofs became a few lines over its lemmas (a later Mathlib refactor). The `/no-comments` pass then deleted 37 comment lines (6 in `KeyMap.lean`, 27 in `View.lean`, 4 in `View/Health.lean`), and `Checks.preferNotSkipped` added 3 lines to `View.lean` (no-comments). So the table has 273, 612 and 385, and the two halves are 997 lines together. `View.lean` split along the planned line, with one difference (deviations): `ciHealth` and the rule of each alarm stay in `View.lean`, because `View.of` calls them and a module cannot import the module that imports it. `View.lean` is still past 400 lines after that split. A second split, for example the checks of a head or the head rules into their own file, needs a file outside `touches`, so it is an open question for the owner and not done here. A file that passes its budget for this row is a deviation the PR body reports.

### types

As they type-check. `Pr` is `Land.Pr`. `Epoch`, `Names`, `OpenPull`, `ClosedPull`, `CiRun`, `Run`, `Listed`, `CheckRun`, `HeadRead`, `Fixed`, `OwnedHead` and `Plan.perHead` are P2-013's and P2-016's, unchanged.

```
-- Watch/KeyMap.lean
abbrev KeyMap (α β : Type) := List (α × β)
structure Delta (α β : Type) where key : α; before : Option β; after : Option β     -- DecidableEq, Repr
KeyMap.get?   [DecidableEq α] : KeyMap α β → α → Option β
  -- m.lookup k, Lean's own List.lookup: the first entry of a key is the one read
KeyMap.keys   : KeyMap α β → List α                                -- m.map Prod.fst
KeyMap.WF     : KeyMap α β → Prop                                  -- m.keys.Nodup, decidable
KeyMap.Equiv  [DecidableEq α] : KeyMap α β → KeyMap α β → Prop     -- ∀ k, m.get? k = n.get? k
KeyMap.set    [DecidableEq α] : KeyMap α β → α → β → KeyMap α β    -- (k, v) :: m.filter fun p => p.1 != k
KeyMap.erase  [DecidableEq α] : KeyMap α β → α → KeyMap α β        -- m.filter fun p => p.1 != k
KeyMap.ofList [DecidableEq α] : List (α × β) → KeyMap α β
  -- l.foldr (fun p m => m.set p.1 p.2) []: each key once, with its first entry
KeyMap.diff   [DecidableEq α] [DecidableEq β] : KeyMap α β → KeyMap α β → List (Delta α β)
  -- over m.keys ++ (the keys of n that m lacks): ⟨k, m.get? k, n.get? k⟩ for each k the two read differently
theorem KeyMap.get?_set    : (m.set k v).get? k' = if k' = k then some v else m.get? k'
theorem KeyMap.get?_erase  : (m.erase k).get? k' = if k' = k then none else m.get? k'
theorem KeyMap.erase_WF    : m.WF → (m.erase k).WF
theorem KeyMap.set_WF      : m.WF → (m.set k v).WF
theorem KeyMap.ofList_WF   : (KeyMap.ofList l).WF
theorem KeyMap.get?_ofList : (KeyMap.ofList l).get? k = KeyMap.get? l k
theorem KeyMap.get?_map_self : KeyMap.get? (l.map fun a => (a, g a)) k = if k ∈ l then some (g k) else none
theorem KeyMap.get?_iff_mem  : m.WF → (m.get? k = some v ↔ (k, v) ∈ m)
theorem KeyMap.diff_names_iff : (∃ d ∈ KeyMap.diff m n, d.key = k) ↔ m.get? k ≠ n.get? k
  -- also get?_nil, get?_cons, get?_eq_none_iff, get?_isSome_iff, mem_of_get?, get?_of_mem, get?_filter_ne, keys_filter_ne, Equiv.refl

-- Watch/View.lean
structure PollerTime where seconds : Nat           -- the clock of the machine that polls; not an Epoch. DecidableEq, Repr
structure PullFacts where author : Author; labels : Names; assignees : Names
PullFacts.ofOpen : OpenPull → PullFacts            -- ⟨p.author, p.labels, p.assignees⟩
structure Checks where gate prove scorecard coderabbit : Option Run := none
Checks.get : Checks → Listed → Option Run
structure HeadFacts where sha : String; checks : Checks
inductive HeadRoute | checks | reviews | look;  HeadRoute.all : List HeadRoute
inductive Health
  | noRun (pr : Pr) (sha : String) | queued (run : Nat) | stale (run : Nat)
  | rabbitSkipped (pr : Pr) (sha : String) | unread (pr : Pr) (sha : String) (route : HeadRoute)
structure Began where time : Epoch                 -- when a health condition began, on GitHub's clock
structure View where
  pulls : KeyMap Pr PullFacts := []; heads : KeyMap Pr HeadFacts := []; health : KeyMap Health Began := []
View.WF    : View → Prop                           -- the three maps are WF; decidable
View.Equiv : View → View → Prop                    -- the three maps are Equiv
inductive Change | pull (d : Delta Pr PullFacts) | head (d : Delta Pr HeadFacts) | health (d : Delta Health Began)
View.diff  : View → View → List Change             -- the pull deltas, then the head deltas, then the health deltas
inductive SecondLook | notAsked | noRunFound | runFound
structure HeadAge where firstSeen : PollerTime; look : SecondLook := .notAsked; misses : KeyMap HeadRoute Nat := []
HeadAge.missesOf : HeadAge → HeadRoute → Nat       -- (a.misses.get? r).getD 0
HeadRead.ok? : HeadRead owner → HeadRoute → Option Bool
  -- checks and reviews: whether that read answered; look: none when the poll made no second look
structure Rules where ciMinutes : Nat := 10; unreadAfter : Nat := 5
suspectsNoRun : Rules → (now : PollerTime) → List CiRun → (sha : String) → HeadAge → Bool
  -- decide (age.firstSeen.seconds + 60 * r.ciMinutes ≤ now.seconds) && !runs.any (·.sha == sha)
Checks.newest : List CheckRun → Option CheckRun    -- the run with the largest id; of two with one id, the later in the list
CheckRun.skipped : CheckRun → Bool                 -- c.run == .done "skipped"
Checks.preferNotSkipped : List CheckRun → List CheckRun   -- the runs that did not skip; every run when all of them skipped
Checks.runOf : List CheckRun → Listed → Option Run
  -- the newest run of that name; for scorecard, the newest of Checks.preferNotSkipped of them
Checks.of  : List CheckRun → Checks                -- runOf for each of the four names
theorem Checks.get_of : (Checks.of runs).get n = Checks.runOf runs n
queuedStates : List String                         -- ["queued", "waiting", "pending", "requested"]
noRunAlarms  : Rules → PollerTime → List CiRun → KeyMap (Pr × String) HeadAge → List Health
queuedAlarms : Rules → Fixed → List Health
staleAlarms  : Fixed → List Health
ciHealth     : Rules → (now : PollerTime) → Fixed → KeyMap (Pr × String) HeadAge → List Health
  -- noRunAlarms r now fixed.runs ages ++ queuedAlarms r fixed ++ staleAlarms fixed
rabbitAlarm  : (owner : String) → Pr → (sha : String) → (assignees : Names) → Checks → Option Health
unreadAlarms : Rules → HeadAge → Pr → (sha : String) → List Health
headAlarms   : (owner : String) → Rules → KeyMap (Pr × String) HeadAge → KeyMap Pr PullFacts → Pr → HeadFacts → List Health
View.showsAlarm : KeyMap Pr HeadFacts → Health → Bool      -- a noRun only for a head the view shows; every other key
View.alarmsOf   : (owner : String) → Rules → PollerTime → Fixed → KeyMap (Pr × String) HeadAge
                  → KeyMap Pr PullFacts → KeyMap Pr HeadFacts → List Health
View.pullsOf    : Fixed → KeyMap Pr PullFacts
HeadRead.shown  : Fixed → HeadRead owner → Bool
HeadFacts.kept  : KeyMap Pr HeadFacts → Pr → (sha : String) → HeadFacts
HeadRead.facts  : KeyMap Pr HeadFacts → HeadRead owner → HeadFacts
View.headsOf    : KeyMap Pr HeadFacts → Fixed → List (HeadRead owner) → KeyMap Pr HeadFacts
View.of : {owner : String} → Rules → (now : PollerTime) → (prev : View) → Fixed → List (HeadRead owner)
          → KeyMap (Pr × String) HeadAge → View
View.readOf     : Fixed → List (HeadRead owner) → Pr → Option (HeadRead owner)   -- the first shown read that names the pull
HeadRead.alone  : Fixed → List (HeadRead owner) → HeadRead owner → Prop          -- under statements
theorem View.pullsOf_get?, View.headsOf_get?, View.readOf_some, View.readOf_alone, HeadFacts.kept_sha,
        HeadFacts.kept_of_get?, HeadRead.facts_sha, View.of_pulls, View.of_heads, View.headsOf_again
theorem HeadFacts.kept_of_ne :
  (∀ f, prev.get? pr = some f → f.sha ≠ sha) → HeadFacts.kept prev pr sha = ⟨sha, {}⟩
theorem View.of_new_unread_head_has_no_checks :
  HeadRead.alone fixed reads h → h.checks = .error why →
    (∀ f, prev.heads.get? h.head.pr = some f → f.sha ≠ h.head.sha.text) →
    (View.of r now prev fixed reads ages).heads.get? h.head.pr = some ⟨h.head.sha.text, {}⟩
theorem View.of_head_is_listed :
  (View.of r now prev fixed reads ages).heads.get? n = some f →
    ∃ p ∈ fixed.pulls, p.number = n ∧ p.login = some owner ∧ p.head = f.sha
theorem View.of_shows_each_read_head :
  HeadRead.alone fixed reads h →
    ∃ f, (View.of r now prev fixed reads ages).heads.get? h.head.pr = some f ∧ f.sha = h.head.sha.text
theorem View.of_health_get? :
  (View.of r now prev fixed reads ages).health.get? k =
    if k ∈ View.alarmsOf owner r now fixed ages (View.pullsOf fixed) (View.headsOf prev.heads fixed reads) then
      some ((prev.health.get? k).getD ⟨fixed.serverNow⟩)
    else none

-- Watch/View/Health.lean
Plan.due : {owner : String} → Rules → (now : PollerTime) → KeyMap (Pr × String) HeadAge → List CiRun → OwnedHead owner → Bool
theorem Plan.due_iff :
  Plan.due r now ages runs h = true ↔
    ∃ a, ages.get? (h.pr, h.sha.text) = some a ∧ a.look = .notAsked ∧ suspectsNoRun r now runs h.sha.text a = true
theorem mem_noRunAlarms, mem_queuedAlarms, mem_staleAlarms, mem_ciHealth, HeadRoute.mem_all, mem_headAlarms, View.mem_alarmsOf
theorem View.of_health_isSome :
  ((View.of r now prev fixed reads ages).health.get? k).isSome ↔
    k ∈ View.alarmsOf owner r now fixed ages (View.pullsOf fixed) (View.headsOf prev.heads fixed reads)
theorem View.of_health_start :
  (View.of r now prev fixed reads ages).health.get? k = some b → b = (prev.health.get? k).getD ⟨fixed.serverNow⟩

-- Watch.lean, namespace MitosGate.WatchAudit
predicates : List Name
  -- [SafeSegment, KeyMap.WF, KeyMap.Equiv, View.WF, View.Equiv, HeadRead.alone], each under MitosGate.Watch
```

What `View.of r now prev fixed reads ages` shows, as written:

- Pulls. Every open pull the poll read, each with the facts of its first listing, less every pull that a close of the same poll names. The map is `KeyMap.ofList` of them, so each number is there once.
- Heads. A read is shown (`HeadRead.shown`) when some open listing has the read's pull number, the login `some owner` and the read's sha, and no close of the poll names that pull. The head of a pull is its first shown read. When that read's checks answered, the head is `⟨sha, Checks.of runs⟩`. When they did not, the head is the one `prev` holds for that pull if it is at the same sha, and `⟨sha, no checks⟩` otherwise (`HeadFacts.kept`). So the checks of a head come only from its own reads: from this poll's read, or from an earlier read of the same pull at the same sha. UnreadHeadKeepsItsFacts is the first half, and the plain theorem `View.of_new_unread_head_has_no_checks` is the second.
- Health keys. The alarms of the poll, each key once:
  - `noRun pr sha`: `ages` holds `(pr, sha)` with `look = .noRunFound`, `suspectsNoRun` is true of it (the head has waited `60 * ciMinutes` seconds on the local clock, and the runs page holds no run at that sha), and the view shows the head of `pr` at `sha`.
  - `queued id`: a run of the page whose status is one of `queuedStates` and whose `created + 60 * ciMinutes ≤ fixed.serverNow`, both on GitHub's clock.
  - `stale id`: a run of the page that is not `completed`, whose sha is not `main`'s and is the head of no open pull the poll read.
  - `rabbitSkipped pr sha`: the view shows pull `pr` with the owner among its assignees, and its head at `sha` with the CodeRabbit check `done "skipped"`.
  - `unread pr sha route`: the view shows the head of `pr` at `sha`, and `ages` holds `(pr, sha)` with at least `unreadAfter` misses of `route`.
- Health values. A key that `prev` holds keeps the `Began` it has there. A key that `prev` does not hold begins at `fixed.serverNow`. A key that is no alarm of this poll is not in the view.

`Checks.of`: for `gate`, `prove` and `CodeRabbit`, the run with the largest id among the runs of that name. For `scorecard-comment`, the same among its runs that did not skip, when there is one, and among all of them otherwise. A run whose name is not listed (`name = none`) decides nothing.

### statements

Word for word as they type-check, each `def Name : Prop` with `theorem name : Name` beside it. All 19 are proved. Two differ from `tasks/502-watch.md` and the sketch in their text: HeadsAreOpenOwnedPulls (`p.login = some owner`) and QueuedIsMeasuredOnGitHubsClock (`.seconds` twice). The predicate `HeadRead.alone`, which two statements use, has the same `some owner` change. In every statement `now` is a `PollerTime` by inference, where the sketch made it an `Epoch`; the text is the same.

```
-- Watch/KeyMap.lean
def DiffNamesEveryChange : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m n : KeyMap α β) (k : α),
    m.get? k ≠ n.get? k →
    ∃ d ∈ KeyMap.diff m n, d.key = k ∧ d.before = m.get? k ∧ d.after = n.get? k

def DiffNamesOnlyChanges : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m n : KeyMap α β) (d : Delta α β),
    d ∈ KeyMap.diff m n →
    d.before = m.get? d.key ∧ d.after = n.get? d.key ∧ d.before ≠ d.after

def DiffSelf : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m : KeyMap α β), KeyMap.diff m m = []

def DiffOnePerKey : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m n : KeyMap α β),
    m.WF → n.WF → ((KeyMap.diff m n).map (·.key)).Nodup

def DiffSeesOnlyLookups : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m m' n n' : KeyMap α β) (k : α),
    m.Equiv m' → n.Equiv n' →
    ((∃ d ∈ KeyMap.diff m n, d.key = k) ↔ (∃ d ∈ KeyMap.diff m' n', d.key = k))

def SetKeepsWF : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m : KeyMap α β) (k : α) (v : β),
    m.WF → (m.set k v).WF

-- Watch/View.lean
def HeadRead.alone {owner : String} (fixed : Fixed) (reads : List (HeadRead owner))
    (h : HeadRead owner) : Prop :=
  (∃ p ∈ fixed.pulls, p.number = h.head.pr ∧ p.login = some owner ∧ p.head = h.head.sha.text) ∧
    fixed.closed.all (·.number != h.head.pr) = true ∧
    reads.filter (fun x => x.head.pr == h.head.pr) = [h]

def OfIsWF : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages,
    (View.of r now prev fixed reads ages).WF

def HeadsAreOpenOwnedPulls : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (n : Pr),
    ((View.of r now prev fixed reads ages).heads.get? n).isSome →
    (∃ p ∈ fixed.pulls, p.number = n ∧ p.login = some owner) ∧
      fixed.closed.all (·.number != n) = true

def PullsAreTheOpenPullsRead : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (n : Pr),
    (View.of r now prev fixed reads ages).pulls.get? n =
      if fixed.closed.any (·.number == n) then none
      else (fixed.pulls.find? (·.number == n)).map PullFacts.ofOpen

def PrevReachesOnlyUnreadHeadsAndStarts : Prop :=
  ∀ {owner : String} (r : Rules) now prev prev' fixed (reads : List (HeadRead owner)) ages,
    (∀ h ∈ reads, ∃ cs, h.checks = .ok cs) → prev.health.Equiv prev'.health →
    (View.of r now prev fixed reads ages).Equiv (View.of r now prev' fixed reads ages)

def UnreadHeadKeepsItsFacts : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages
    (h : HeadRead owner) (why : Excerpt) (f : HeadFacts),
    h ∈ reads → HeadRead.alone fixed reads h → h.checks = .error why →
    prev.heads.get? h.head.pr = some f → f.sha = h.head.sha.text →
    (View.of r now prev fixed reads ages).heads.get? h.head.pr = some f

def ReadHeadShowsItsChecks : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages
    (h : HeadRead owner) (cs : List CheckRun),
    h ∈ reads → HeadRead.alone fixed reads h → h.checks = .ok cs →
    (View.of r now prev fixed reads ages).heads.get? h.head.pr =
      some ⟨h.head.sha.text, Checks.of cs⟩

def AReReadMovesOnlyHealth : Prop :=
  ∀ {owner : String} (r : Rules) now now' prev fixed (t : Epoch) (reads : List (HeadRead owner))
    ages ages',
    let v := View.of r now prev fixed reads ages
    let v' := View.of r now' v { fixed with serverNow := t } reads ages'
    v.pulls.Equiv v'.pulls ∧ v.heads.Equiv v'.heads ∧
      ∀ k b, v.health.get? k = some b → (v'.health.get? k).isSome → v'.health.get? k = some b

-- Watch/View/Health.lean
def ASuspectedHeadGetsTheSecondLook : Prop :=
  ∀ {owner : String} (r : Rules) now ages runs (heads : List (OwnedHead owner)) h, h ∈ heads →
    Plan.due r now ages runs h = true → .runsAt h ∈ Plan.perHead heads (Plan.due r now ages runs)

def NoRunNeedsTheSecondLook : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (pr : Pr)
    (sha : String),
    let v := View.of r now prev fixed reads ages
    (v.health.get? (.noRun pr sha)).isSome ↔
      ∃ h, v.heads.get? pr = some h ∧ h.sha = sha ∧
        ∃ age, ages.get? (pr, sha) = some age ∧ age.look = .noRunFound ∧
          suspectsNoRun r now fixed.runs sha age = true

def RabbitAlarmNeedsTheOwnerAssigned : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (pr : Pr)
    (sha : String),
    let v := View.of r now prev fixed reads ages
    (v.health.get? (.rabbitSkipped pr sha)).isSome ↔
      ∃ f h, v.pulls.get? pr = some f ∧ owner ∈ f.assignees.items ∧ v.heads.get? pr = some h ∧
        h.sha = sha ∧ h.checks.coderabbit = some (.done "skipped")

def StaleNeedsAnUnfinishedRunOffEveryHead : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (id : Nat),
    ((View.of r now prev fixed reads ages).health.get? (.stale id)).isSome ↔
      ∃ x ∈ fixed.runs, x.id = id ∧ x.status ≠ "completed" ∧ x.sha ≠ fixed.main ∧
        ∀ p ∈ fixed.pulls, p.head ≠ x.sha

def QueuedIsMeasuredOnGitHubsClock : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (id : Nat),
    ((View.of r now prev fixed reads ages).health.get? (.queued id)).isSome ↔
      ∃ x ∈ fixed.runs, x.id = id ∧ x.status ∈ queuedStates ∧
        x.created.seconds + 60 * r.ciMinutes ≤ fixed.serverNow.seconds

def AFailingHeadReadIsTold : Prop :=
  ∀ {owner : String} (r : Rules) now prev fixed (reads : List (HeadRead owner)) ages (pr : Pr)
    (sha : String) (route : HeadRoute),
    let v := View.of r now prev fixed reads ages
    (v.health.get? (.unread pr sha route)).isSome ↔
      ∃ h, v.heads.get? pr = some h ∧ h.sha = sha ∧
        ∃ age, ages.get? (pr, sha) = some age ∧ r.unreadAfter ≤ age.missesOf route
```

Each one checked against the written bodies. None is marked EXPENSIVE in `tasks/502-watch.md`, and none took a kernel check over a range: every proof is a few lines over the plain theorems above.

- DiffNamesEveryChange, DiffNamesOnlyChanges, DiffSelf: proved, text unchanged. Together the first two say the diff is exactly the keys the two maps read differently, each with both readings (`KeyMap.diff_names_iff` is that as one theorem). They hold for maps that are not `WF` too, because `get?` reads the first entry.
- DiffOnePerKey: proved, text unchanged. It needs `WF` of both maps, as the design says: for `m = [(1, 1), (1, 2)]` and `n = []` the diff names key 1 twice.
- DiffSeesOnlyLookups: proved, text unchanged, from `KeyMap.diff_names_iff`. It speaks of which keys the diff names, not of their order: two maps with the same lookups and another order of entries give the same deltas in another order.
- SetKeepsWF: proved, text unchanged. Alone it is weak: a `set` that returns `[]`, or `[(k, v)]`, satisfies it. The plain theorems `KeyMap.get?_set`, `KeyMap.get?_erase` and `KeyMap.erase_WF` say what `set` and `erase` do to every lookup, and the fixtures `aSetKeyReplacesEveryOlderEntry` and `anErasedKeyIsGone` pin both.
- OfIsWF: proved, text unchanged. Each of the three maps is a `KeyMap.ofList`. An empty view satisfies it; the other statements say what the view holds.
- HeadsAreOpenOwnedPulls: proved. Its text changed in one place, `p.login = some owner` for `p.login = owner`, because `OpenPull.login` is an `Option String` since P2-016 (a pull whose `user` is null has no login, so no owner owns it). It goes one way only, and it says nothing of the sha. The plain theorem `View.of_head_is_listed` adds the sha: a shown head is at the sha of an open listing of the owner's login. The other way is `View.of_shows_each_read_head`: every head read `alone` is shown at its sha, whether or not its checks answered.
- PullsAreTheOpenPullsRead: proved, text unchanged. It is an equation for every number, so it fixes every lookup of the pulls map: a view that drops a pull or keeps a closed one fails it.
- PrevReachesOnlyUnreadHeadsAndStarts: proved, text unchanged. With every checks read successful, `prev.heads` reaches nothing, and `prev.health` reaches only the starts. A `View.of` that ignores `prev` satisfies it; UnreadHeadKeepsItsFacts and `View.of_health_start` say where `prev` must reach.
- UnreadHeadKeepsItsFacts, ReadHeadShowsItsChecks: proved, text unchanged but for `HeadRead.alone`. Neither is vacuous: `HeadRead.alone` holds of the fixture `read7` (`aHeadShowsTheChecksOfItsFirstRead` and `anUnreadHeadKeepsItsChecksAtTheSameSha` are both statements run on it). They are stated for a read that is `alone`. A pull that `reads` names twice is covered by `View.headsOf_get?` (the first shown read decides) and by `aHeadShowsTheChecksOfItsFirstRead`. Neither statement says what a head shows when its checks read failed and `prev` holds the pull at another sha, or does not hold it. A `View.of` that gave such a head the checks of another pull passed all 19 statements and every fixture of the upgrade (review 1). The plain theorem `View.of_new_unread_head_has_no_checks` now says such a head shows no checks, and `aHeadsChecksComeOnlyFromItsOwnReads` pins it with a second pull in `prev`.
- AReReadMovesOnlyHealth: proved, text unchanged. `t` is the later `Date`, an `Epoch`; `now'` and `ages'` are free. Its third part says a key in both views keeps its start. A `View.of` that gave every key one fixed start would satisfy that part, so `View.of_health_start` says what the start is, and `aHealthKeyKeepsItsStartAndAClearedOneGoes` and `aReReadAnHourLaterChangesNoPullOrHead` pin it. The second part needs `View.headsOf_again`: a head whose checks did not answer is kept from the first view, where it already is.
- ASuspectedHeadGetsTheSecondLook: proved, text unchanged. It is true of every `due` function, and it holds with nothing to say when `due` is never true. The plain theorem `Plan.due_iff` says when a head is due, and `aSuspectedHeadIsDueOnce` pins the five cases. It does pin `Plan.perHead`: with `due` inverted there, or with no `.runsAt`, its proof fails (tried for the run only, wrong versions).
- NoRunNeedsTheSecondLook: proved both ways, text unchanged. The right side asks that the view shows the head, so `View.of` drops a `noRun` of a head it does not show (deviations). `suspectsNoRun` is a definition the statement names, so a wrong `suspectsNoRun` would still satisfy it: `aNoRunAlarmNeedsTheSecondLookToFindNothing` pins the minute bound (699 against 700 seconds) and the run on the page, at that sha and not at another. Both sides read the head from the view. So a `View.of` that left out a head whose checks read never answered would satisfy this statement and raise nothing for that head. Its companion is the plain theorem `View.of_shows_each_read_head`: every read that is `alone` is shown at its sha (review 6).
- RabbitAlarmNeedsTheOwnerAssigned: proved both ways, text unchanged. Both sides are read from the view, so a pull closed in the same poll raises nothing.
- StaleNeedsAnUnfinishedRunOffEveryHead: proved both ways, text unchanged. The heads are those of every open pull read, the owner's or not.
- QueuedIsMeasuredOnGitHubsClock: proved both ways. Its text changed in one place: `x.created.seconds + 60 * r.ciMinutes ≤ fixed.serverNow.seconds`, because `Epoch` is a structure since P2-013: it has `<` and `≤` and no `+`, so the sum is over `.seconds` and the statement compares two numbers. `now`, the local clock, is on neither side, and `aFastLocalClockQueuesNothing` pins that. `queuedStates` is a definition the statement names; `theFourWaitingStatesQueue` pins its four states.
- AFailingHeadReadIsTold: proved both ways, text unchanged. Like NoRunNeedsTheSecondLook, it reads the head from the view on both sides, so `View.of_shows_each_read_head` is its companion: without it, a view with no head for a read whose checks never answered would also show no `unread … checks` alarm for it (review 6). `aReviewsReadFailingFivePollsIsUnread` pins that the misses are those of the head's own sha.

No statement is suspect, and none is weaker than in `tasks/502-watch.md`. HeadsAreOpenOwnedPulls is stronger for the empty owner and the same for every other, as P2-016's two were.

Nothing in this row has a statement for `View.diff`, `HeadRead.ok?` or `Checks.get`. Each has a fixture: `theDiffNamesAPullAHeadAndAHealthChange`, `aReadSaysWhichRoutesAnswered`, and `aCheckIsReadByItsName` beside the plain theorem `Checks.get_of`.

Nine definitions are named by a statement that does not say what they compute, so a wrong version of one passes all 19 statements and only a fixture can catch it: `PullFacts.ofOpen` (PullsAreTheOpenPullsRead is stated through it), `Checks.of` with `Checks.runOf`, `Checks.preferNotSkipped`, `Checks.newest` and `CheckRun.skipped` (ReadHeadShowsItsChecks is stated through `Checks.of`), `suspectsNoRun`, `queuedStates`, and `HeadFacts.kept` away from the same sha. Their fixtures: `aPullIsShownWithItsAuthorLabelsAndAssignees` (an outside author, a label and an assignee, each in its own field; review 2), `scorecardPrefersARunThatDidNotSkip` (the preference is for `scorecard-comment` only; review 3) with `newestRunDecidesTheCheck`, `aSuspectedHeadIsDueOnce` with `aNoRunAlarmNeedsTheSecondLookToFindNothing`, `theFourWaitingStatesQueue`, and `aHeadsChecksComeOnlyFromItsOwnReads` (review 1).

### reuse

`tasks/502-watch.md` (reuse), as used: `Land.Pr`; P2-016's `Names`, `OpenPull`, `ClosedPull`, `CiRun`, `Run`, `Listed`, `CheckRun`, `HeadRead`, `Fixed`, `OwnedHead`, `Sha40`, `Route.runsAt` and `Plan.perHead`; P2-013's `Epoch`, `Author`, `Excerpt`; the layout of `Snapshot/Fields.lean`; the audit pattern of `Snapshot.lean`. `DecideList.sortStrings` is not called here: `Names` already is its sorted list. One thing is copied, not reused: `Checks.newest` repeats the body of `Snapshot.newest` (`Snapshot/Fields.lean`) line for line, over `CheckRun` where that one is over `Snapshot.Check`. `Snapshot*.lean` is outside `touches`, so the function could not be made general there (deferrals). From Lean's own library, with no Mathlib: `List.lookup` with `List.lookup_cons`, `List.lookup_eq_none_iff` and `List.lookup_eq_some_iff`, `List.mem_map`, `bne_iff_ne`, `List.mem_filterMap`, `List.mem_flatMap`, `List.mem_filter`, `List.mem_append`, `List.nodup_append`, `List.nodup_cons`, `List.Nodup.sublist`, `List.filter_sublist`, `List.find?_singleton`, `List.find?_some`, `List.mem_of_find?_eq_some`, `List.contains_iff_mem`, `List.map_congr_left`, `List.filter_cons_of_pos`, `List.filter_cons_of_neg`, `List.filterMap_cons_some`, `List.filterMap_cons_none`, `Option.ite_none_right_eq_some`, `Option.isSome_iff_ne_none`, `Option.isSome_iff_exists`, `Option.isSome_map`, `Option.map_eq_some_iff`, `Option.any_eq_true`, `Option.mem_toList`.

### fixtures

Decide fixtures, all in `namespace Fixture`, all proved and audited (29). 24 are the upgrade's. The build added 5, and new cases to 9 of the 24, for the readers' findings and for the wrong versions that no fixture caught (review, wrong versions). The 7 that `tasks/502-watch.md` names are among them.

- `Watch/KeyMap.lean` (5, by `decide`): `theFirstListingOfAKeyIsRead`, `aSetKeyReplacesEveryOlderEntry`, `anErasedKeyIsGone`, `ofListKeepsTheFirstEntryOfEachKey`, `diffNamesAChangeAnArrivalAndALeaving` (the exact deltas, in order).
- `Watch/View.lean` (13, by `decide +kernel`):
  - `scorecardPrefersARunThatDidNotSkip`: among the scorecard runs that did not skip, the newest decides, a failed or a pending one too; `gate`, `prove` and CodeRabbit take their newest run even if it skipped.
  - `newestRunDecidesTheCheck`: by id, not by place in the list; an unlisted name decides nothing.
  - `aCheckIsReadByItsName` (`Checks.get`). Added by the build.
  - `aPullClosedBetweenTwoReadsLeavesTheView`: the whole view is empty, no pull and no head, whether the close merged or not.
  - `aPullIsShownWithItsFirstListing`.
  - `aPullIsShownWithItsAuthorLabelsAndAssignees`. Added by the build (review 2).
  - `aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead`: the whole view on the open list that owner_decisions 5 speaks of. Added by the build.
  - `aHeadShowsTheChecksOfItsFirstRead`.
  - `anUnreadHeadKeepsItsChecksAtTheSameSha`: and starts with none at another sha, or with no `prev`.
  - `aHeadsChecksComeOnlyFromItsOwnReads`: not from another pull that `prev` holds, not from `prev` by sha, and not from `prev` once its own read answered. Added by the build (review 1).
  - `aReadOfAnotherShaOrLoginIsNoHead`.
  - `aReadSaysWhichRoutesAnswered` (`HeadRead.ok?`, a failed second look among its cases).
  - `theDiffNamesAPullAHeadAndAHealthChange` (`View.diff`).
  - Two `#guard_msgs` examples beside them: a `PollerTime` is not an `Epoch`, and `suspectsNoRun r fixed.serverNow …` does not type-check.
- `Watch/View/Health.lean` (11, by `decide +kernel`):
  - `aSuspectedHeadIsDueOnce`: not before the bound, not with a run on the page, not with no age, and not again after either answer of the look.
  - `rabbitSkippedOnlyWhileAssigned`: not for another assignee, and not for a CodeRabbit run that passed or is pending.
  - `aReviewsReadFailingFivePollsIsUnread`: 5 misses, not 4, and not the misses of another sha.
  - `theFourWaitingStatesQueue`.
  - `aFastLocalClockQueuesNothing`: the local clock at 999999 queues nothing; GitHub's clock one second later does.
  - `aNoRunAlarmNeedsTheSecondLookToFindNothing`: a run at the head's sha clears the suspicion, and a run at another sha does not.
  - `aNoRunAlarmNeedsItsHeadInTheView`: at that sha.
  - `aRunOffEveryHeadIsStale`: and not a completed run, a run on `main`, a run on the owner's open head, or a run on the head of a pull of another login.
  - `aHealthKeyKeepsItsStartAndAClearedOneGoes`.
  - `aNewHealthKeyBesideAHeldOneBeginsNow`: the held key keeps its start, and each new key begins at `fixed.serverNow`, one for each of the three routes. Added by the build (review 4).
  - `aReReadAnHourLaterChangesNoPullOrHead`: the diff of a re-read an hour later is one new health key, begun at the later `Date`.

Every fixture is a closed term on one or two pull requests (numbers 7 and 8) or at most three map entries. None is a `decide` over a range. `maxHeartbeats` and `maxRecDepth` are at their defaults. The three files elaborate in 1.5 to 1.9 s, 3.5 to 4.2 s and 2.0 to 2.3 s (`lake env lean <file>`, three runs each, on the pushed tree, 4 CPUs that other agents share), and `Watch.lean` with the audit in 1.9 to 2.1 s. The build measured 1.4 to 1.7 s, 2.8 to 3.0 s, 1.9 to 2.1 s and 1.4 to 1.7 s.

### checks

Run by the PR owner on a 4-CPU container, one `lake` command at a time under the shared lock, on the tree it pushes: the row's one commit on `main` at `f900fc0`. The upgrade and the build ran the same commands on #688's head `4741f80`, with the same results but for the numbers that `main` and the later rounds changed (the lock's count, the cheat corpus, the run-log count, the wrong versions).

| Command | Result |
|---|---|
| `timeout 1700 lake build` | exit 0, `Build completed successfully (729 jobs)`; 797 s for the first build after the rebase, which built much of `core/` and `gate/` again, and 2 s on a built tree; one warning, in `core/Mitos/Core/Graph.lean`, which `main` has |
| `lake exe mitos-gate imports` | exit 0, `0 import violation(s) in core/ and gate/` |
| `lake exe mitos-gate lock --check` | exit 0, `statements.lock up to date (257 declarations)`; it was 248 at the build, before `main` moved |
| `lake exe mitos-lint-test` | exit 0, `all 269 cases behave as expected`, 18 s |
| `bash gate/watch-test.sh` | exit 0, `133 passed, 0 failed`, 25 to 28 s; its audit case names 34 statements |
| `shellcheck -x gate/watch-test.sh` | no finding, exit 0 |
| `python3 -I .github/scripts/gate-tests.test.py` | exit 0, `Ran 11 tests`, `OK` |
| `bash .claude/scripts/plan-tasks.test.sh` | exit 0, 20 cases `ok` |
| `lake exe mitos-gate runlog --head ops/runs` | exit 0, `run log OK: 400 file(s), 459 record(s), one per (task, role, attempt)`, with the three records of this row |
| the same with `--base` set to the merge base's `ops/runs`, as CI runs it | exit 0, `every day file matches the merge base and every record file is kept (397 file(s) compared)` |
| `git diff --name-status --no-renames origin/main...HEAD -- ops/runs ':!ops/runs/README.md'` | three lines, all `A` |
| the audit, through a scratch file that prints `auditedStatements` | 34 names, the 19 of this row among them |
| the audit against a `sorry` and a missing theorem, each made alone in the worktree and put back | `sorry` as the proof of `setKeepsWF`, of `pullsAreTheOpenPullsRead` and of `aFailingHeadReadIsTold`, one at a time: `lake build MitosGate.Watch` exits 1 with `<theorem> depends on the axiom sorryAx`, from `Watch.lean`. The theorem `aFailingHeadReadIsTold` deleted: exit 1 with `the statement MitosGate.Watch.AFailingHeadReadIsTold has no theorem`. The suite exits 1 on each (`FAIL lake build mitos-gate`) |
| `#print axioms` on each of the 19 theorems, on three plain theorems and on three fixtures | `propext`, `Classical.choice`, `Quot.sound` only, on all 25; none on `scorecardPrefersARunThatDidNotSkip` |
| the build and the suite against 97 wrong versions | each one fails `lake build MitosGate.Watch` and the suite, and each of the 95 in the slice fails a decide fixture alone (wrong versions) |
| `lake exe mitos-gate cheats` | cannot pass here, exit 1, `cheat corpus: FAILURES`: `bwrap` is not installed. Of its 114 runs of 57 cases, 48 are rejected before the sandbox (4 at gate 0, 31 at gate 1, 13 at gate 6), and the 66 that reach it give `NO-JUDGMENT@2`. Each of those 66 logs holds ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` The corpus runs in CI |
| `cd core && lake check` | cannot run here, exit 2: ``error: `lake check` needs `bwrap` to sandbox the code it checks, and it was not found.`` The row changes no file under `core/` |
| `cd core && lake comparator --paranoid` | cannot run here, exit 2: ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` |

`gate/watch-test.sh` gets no new case. Its audit case lists every statement by name and refuses any other, so the 19 names join that list; the cases that plant a bad declaration already cover the shapes this row adds (a `Prop`-valued definition with arguments must be in `predicates`). The build and the PR owner added no statement, so the suite is as the upgrade wrote it.

### wrong versions

97 wrong versions, each made alone in the worktree and put back: 95 in the three files of the slice and 2 in `Watch/Route.lean`, changed only for the run. 54 are the upgrade's, 5 are the ones the two reviewers named, 33 are the build's, and 5 are the PR owner's, for `Checks.preferNotSkipped` and the changed `Checks.runOf` (rows 93 to 97). The build ran its 92 twice on its tree. The PR owner ran all 97 twice again on the tree it pushes, the row's commit on `main` at `f900fc0`, with the edits this file holds (the edits of the wrong versions).

- The full build: `timeout 600 lake build MitosGate.Watch`, then `bash gate/watch-test.sh`. All 97 fail the build, and the suite exits 1 on each (`FAIL lake build mitos-gate`), because `mitos-gate` imports `Watch.lean`.
- The fixtures alone: copies of the three files with every theorem outside `namespace Fixture` taken out, so that only the definitions and the 29 decide fixtures are left, built with `lake build MitosGate.Watch.View.Health`. That baseline builds, and each of the 95 fails a fixture. A wrong definition can fail the full build only because a helper's proof no longer goes through, and a builder could then bend the helper. So for each of the 95, a decide fixture says what the right definition gives.

On the upgrade's tree, a local commit that the row's commit replaces, 20 of the 38 that were new at the build passed every fixture: the reviewers' 5 (rows 55 to 59) and 15 of the build's (rows 60, 62, 64 to 66, 69, 70, 72, 82, 85, 86, 88 to 90 and 92). Seven of the 20 passed its whole build with no other line changed (rows 56 to 58, 62, 64, 65 and 89), and row 55 did with one tactic line changed. Each of those eight is in a definition that a statement names and does not constrain, or that no statement reads, so only a fixture can catch it. The fixtures the build added catch all 20.

The table gives the declaration that fails first in the full build, and every fixture that fails alone. Lean stops at the first file that fails, so the second column names no statement of `View/Health.lean` for a wrong version that `View.lean` already catches.

| # | Wrong version | File | From | Fails first in the full build | Fixtures that fail alone |
|---|---|---|---|---|---|
| 1 | set loses the other keys | `KeyMap.lean` | the upgrade | `get?_set` | `aSetKeyReplacesEveryOlderEntry`, `ofListKeepsTheFirstEntryOfEachKey` |
| 2 | set keeps an older entry of the key | `KeyMap.lean` | the upgrade | `get?_set` | `aSetKeyReplacesEveryOlderEntry`, `ofListKeepsTheFirstEntryOfEachKey` |
| 3 | erase keeps the key and drops the others | `KeyMap.lean` | the upgrade | `get?_erase` | `anErasedKeyIsGone` |
| 4 | get? reads the last entry | `KeyMap.lean` | the upgrade | `get?_cons` | `theFirstListingOfAKeyIsRead` |
| 5 | ofList keeps the last entry | `KeyMap.lean` | the upgrade | `ofList_WF` | `ofListKeepsTheFirstEntryOfEachKey` |
| 6 | diff sees no arrival | `KeyMap.lean` | the upgrade | `diffNamesEveryChange` | `diffNamesAChangeAnArrivalAndALeaving` |
| 7 | diff names an unchanged key | `KeyMap.lean` | the upgrade | `diffNamesOnlyChanges` | `diffNamesAChangeAnArrivalAndALeaving` |
| 8 | the view keeps a closed pull | `View.lean` | the upgrade | `View.pullsOf_get?` | `aPullClosedBetweenTwoReadsLeavesTheView` |
| 9 | the view drops a pull | `View.lean` | the upgrade | `View.pullsOf_get?` | `aPullIsShownWithItsFirstListing`, `aPullIsShownWithItsAuthorLabelsAndAssignees`, `aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead` |
| 10 | a health value forgets when it began | `View.lean` | the upgrade | `View.of_health_get?` | `aHealthKeyKeepsItsStartAndAClearedOneGoes`, `aNewHealthKeyBesideAHeldOneBeginsNow` |
| 11 | a new health value starts at zero | `View.lean` | the upgrade | `View.of_health_get?` | `rabbitSkippedOnlyWhileAssigned`, `aReviewsReadFailingFivePollsIsUnread`, `aFastLocalClockQueuesNothing`, `aNoRunAlarmNeedsTheSecondLookToFindNothing`, `aRunOffEveryHeadIsStale`, `aNewHealthKeyBesideAHeldOneBeginsNow`, `aReReadAnHourLaterChangesNoPullOrHead` |
| 12 | stale never fires | `View.lean` | the upgrade | `mem_staleAlarms` | `aRunOffEveryHeadIsStale` |
| 13 | stale always fires | `View.lean` | the upgrade | `mem_staleAlarms` | `aFastLocalClockQueuesNothing`, `aNoRunAlarmNeedsTheSecondLookToFindNothing`, `aRunOffEveryHeadIsStale`, `aHealthKeyKeepsItsStartAndAClearedOneGoes` |
| 14 | stale ignores main | `View.lean` | the upgrade | `mem_staleAlarms` | `aRunOffEveryHeadIsStale` |
| 15 | queued needs no age | `View.lean` | the upgrade | `mem_queuedAlarms` | `aFastLocalClockQueuesNothing`, `aReReadAnHourLaterChangesNoPullOrHead` |
| 16 | no state queues | `View.lean` | the upgrade | `theFourWaitingStatesQueue` | `theFourWaitingStatesQueue`, `aFastLocalClockQueuesNothing`, `aHealthKeyKeepsItsStartAndAClearedOneGoes`, `aReReadAnHourLaterChangesNoPullOrHead` |
| 17 | pending does not queue | `View.lean` | the upgrade | `theFourWaitingStatesQueue` | `theFourWaitingStatesQueue` |
| 18 | in_progress queues | `View.lean` | the upgrade | `theFourWaitingStatesQueue` | `theFourWaitingStatesQueue` |
| 19 | noRun fires without the second look | `View.lean` | the upgrade | `mem_noRunAlarms` | `aNoRunAlarmNeedsTheSecondLookToFindNothing` |
| 20 | noRun fires for a head the view does not show | `View.lean` | the upgrade | `noRunNeedsTheSecondLook` | `aNoRunAlarmNeedsItsHeadInTheView` |
| 21 | a head is suspected with a run on the page | `View.lean` | the upgrade | `aSuspectedHeadIsDueOnce` | `aSuspectedHeadIsDueOnce`, `aNoRunAlarmNeedsTheSecondLookToFindNothing` |
| 22 | a head is suspected after one minute | `View.lean` | the upgrade | `aSuspectedHeadIsDueOnce` | `aSuspectedHeadIsDueOnce`, `aNoRunAlarmNeedsTheSecondLookToFindNothing` |
| 23 | rabbitSkipped fires for any assignee | `View.lean` | the upgrade | `mem_headAlarms` | `rabbitSkippedOnlyWhileAssigned` |
| 24 | rabbitSkipped fires with no assignee | `View.lean` | the upgrade | `mem_headAlarms` | `rabbitSkippedOnlyWhileAssigned` |
| 25 | unread fires after four misses | `View.lean` | the upgrade | `mem_headAlarms` | `aReviewsReadFailingFivePollsIsUnread` |
| 26 | unread fires only for the checks route | `View.lean` | the upgrade | `HeadRoute.mem_all` | `aReviewsReadFailingFivePollsIsUnread`, `aNewHealthKeyBesideAHeldOneBeginsNow` |
| 27 | the oldest run decides a check | `View.lean` | the upgrade | `scorecardPrefersARunThatDidNotSkip` | `scorecardPrefersARunThatDidNotSkip`, `newestRunDecidesTheCheck` |
| 28 | scorecard takes the newest run even if it skipped | `View.lean` | the upgrade | `scorecardPrefersARunThatDidNotSkip` | `scorecardPrefersARunThatDidNotSkip` |
| 29 | every check prefers a run that did not skip | `View.lean` | the upgrade | `scorecardPrefersARunThatDidNotSkip` | `scorecardPrefersARunThatDidNotSkip` |
| 30 | a head of any login is shown | `View.lean` | the upgrade | `headsAreOpenOwnedPulls` | `aReadOfAnotherShaOrLoginIsNoHead` |
| 31 | a head at another sha is shown | `View.lean` | the upgrade | `headsAreOpenOwnedPulls` | `aReadOfAnotherShaOrLoginIsNoHead` |
| 32 | a head of a closed pull is shown | `View.lean` | the upgrade | `View.readOf_alone` | `aPullClosedBetweenTwoReadsLeavesTheView` |
| 33 | an unread head keeps its checks at another sha | `View.lean` | the upgrade | `HeadFacts.kept_sha` | `anUnreadHeadKeepsItsChecksAtTheSameSha` |
| 34 | an unread head loses its checks at the same sha | `View.lean` | the upgrade | `HeadFacts.kept_sha` | `anUnreadHeadKeepsItsChecksAtTheSameSha` |
| 35 | a head whose checks did not answer is dropped | `View.lean` | the upgrade | `View.headsOf_get?` | `anUnreadHeadKeepsItsChecksAtTheSameSha`, `aHeadsChecksComeOnlyFromItsOwnReads` |
| 36 | the last read of a pull decides its head | `View.lean` | the upgrade | `View.headsOf_get?` | `aHeadShowsTheChecksOfItsFirstRead` |
| 37 | View.diff drops head changes | `View.lean` | the upgrade | `theDiffNamesAPullAHeadAndAHealthChange` | `theDiffNamesAPullAHeadAndAHealthChange` |
| 38 | HeadRead.ok? calls a failed checks read answered | `View.lean` | the upgrade | `aReadSaysWhichRoutesAnswered` | `aReadSaysWhichRoutesAnswered` |
| 39 | PullFacts.ofOpen swaps labels and assignees | `View.lean` | the upgrade | `aPullIsShownWithItsFirstListing` | `aPullIsShownWithItsFirstListing`, `aPullIsShownWithItsAuthorLabelsAndAssignees`, `aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead` |
| 40 | Plan.due ignores the look already made | `View/Health.lean` | the upgrade | `Plan.due_iff` | `aSuspectedHeadIsDueOnce` |
| 41 | Plan.due is never true | `View/Health.lean` | the upgrade | `Plan.due_iff` | `aSuspectedHeadIsDueOnce` |
| 42 | noRun never fires | `View.lean` | the upgrade | `mem_noRunAlarms` | `aNoRunAlarmNeedsTheSecondLookToFindNothing` |
| 43 | noRun always fires | `View.lean` | the upgrade | `mem_noRunAlarms` | `aReviewsReadFailingFivePollsIsUnread`, `aNoRunAlarmNeedsTheSecondLookToFindNothing`, `aNewHealthKeyBesideAHeldOneBeginsNow` |
| 44 | queued never fires | `View.lean` | the upgrade | `mem_queuedAlarms` | `aFastLocalClockQueuesNothing`, `aHealthKeyKeepsItsStartAndAClearedOneGoes`, `aReReadAnHourLaterChangesNoPullOrHead` |
| 45 | queued always fires | `View.lean` | the upgrade | `mem_queuedAlarms` | `aFastLocalClockQueuesNothing`, `aNoRunAlarmNeedsTheSecondLookToFindNothing`, `aRunOffEveryHeadIsStale`, `aReReadAnHourLaterChangesNoPullOrHead` |
| 46 | rabbitSkipped never fires | `View.lean` | the upgrade | `mem_headAlarms` | `rabbitSkippedOnlyWhileAssigned` |
| 47 | rabbitSkipped always fires | `View.lean` | the upgrade | `aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead` | `aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead` |
| 48 | unread never fires | `View.lean` | the upgrade | `mem_headAlarms` | `aReviewsReadFailingFivePollsIsUnread`, `aNewHealthKeyBesideAHeldOneBeginsNow` |
| 49 | unread always fires | `View.lean` | the upgrade | `mem_headAlarms` | `aReviewsReadFailingFivePollsIsUnread`, `aNoRunAlarmNeedsTheSecondLookToFindNothing` |
| 50 | the view shows no health | `View.lean` | the upgrade | `ofIsWF` | `rabbitSkippedOnlyWhileAssigned`, `aReviewsReadFailingFivePollsIsUnread`, `aFastLocalClockQueuesNothing`, `aNoRunAlarmNeedsTheSecondLookToFindNothing`, `aRunOffEveryHeadIsStale`, `aHealthKeyKeepsItsStartAndAClearedOneGoes`, `aNewHealthKeyBesideAHeldOneBeginsNow`, `aReReadAnHourLaterChangesNoPullOrHead` |
| 51 | the view shows no head | `View.lean` | the upgrade | `ofIsWF` | `aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead`, `aHeadShowsTheChecksOfItsFirstRead`, `anUnreadHeadKeepsItsChecksAtTheSameSha`, `aHeadsChecksComeOnlyFromItsOwnReads` |
| 52 | queued is measured on the local clock | `View.lean` | the upgrade | `mem_ciHealth` | `aFastLocalClockQueuesNothing`, `aHealthKeyKeepsItsStartAndAClearedOneGoes` |
| 53 | Plan.perHead with due inverted | `Route.lean` | the upgrade | `aSuspectedHeadGetsTheSecondLook` | not run: the file is outside the slice |
| 54 | Plan.perHead with no .runsAt | `Route.lean` | the upgrade | `turn_of_perHead` | not run: the file is outside the slice |
| 55 | an unread head borrows the checks of another pull | `View.lean` | a reviewer | `HeadFacts.kept_sha` | `aHeadsChecksComeOnlyFromItsOwnReads` |
| 56 | PullFacts.ofOpen drops every label | `View.lean` | a reviewer | `aPullIsShownWithItsAuthorLabelsAndAssignees` | `aPullIsShownWithItsAuthorLabelsAndAssignees`, `aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead` |
| 57 | PullFacts.ofOpen calls every pull the owner's | `View.lean` | a reviewer | `aPullIsShownWithItsAuthorLabelsAndAssignees` | `aPullIsShownWithItsAuthorLabelsAndAssignees`, `aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead` |
| 58 | CodeRabbit also prefers a run that did not skip | `View.lean` | a reviewer | `scorecardPrefersARunThatDidNotSkip` | `scorecardPrefersARunThatDidNotSkip` |
| 59 | a new unread key takes the start of the checks key | `View.lean` | a reviewer | `View.of_health_get?` | `aNewHealthKeyBesideAHeldOneBeginsNow` |
| 60 | Checks.get reads prove for gate | `View.lean` | the build | `Checks.get_of` | `aCheckIsReadByItsName` |
| 61 | Checks.of swaps scorecard and CodeRabbit | `View.lean` | the build | `Checks.get_of` | `scorecardPrefersARunThatDidNotSkip` |
| 62 | HeadRead.ok? calls a failed second look answered | `View.lean` | the build | `aReadSaysWhichRoutesAnswered` | `aReadSaysWhichRoutesAnswered` |
| 63 | a route with no miss counted has five | `View.lean` | the build | `aReviewsReadFailingFivePollsIsUnread` | `aReviewsReadFailingFivePollsIsUnread`, `aNoRunAlarmNeedsTheSecondLookToFindNothing` |
| 64 | a failed run counts as a skip | `View.lean` | the build | `scorecardPrefersARunThatDidNotSkip` | `scorecardPrefersARunThatDidNotSkip` |
| 65 | a pending run counts as a skip | `View.lean` | the build | `scorecardPrefersARunThatDidNotSkip` | `scorecardPrefersARunThatDidNotSkip` |
| 66 | stale counts only the heads of the owner's pulls | `View.lean` | the build | `mem_staleAlarms` | `aRunOffEveryHeadIsStale` |
| 67 | stale ignores that a run completed | `View.lean` | the build | `mem_staleAlarms` | `aNoRunAlarmNeedsTheSecondLookToFindNothing`, `aRunOffEveryHeadIsStale` |
| 68 | stale ignores the open heads | `View.lean` | the build | `mem_staleAlarms` | `aFastLocalClockQueuesNothing`, `aRunOffEveryHeadIsStale`, `aHealthKeyKeepsItsStartAndAClearedOneGoes` |
| 69 | noRun is shown for a pull whose head is at another sha | `View.lean` | the build | `noRunNeedsTheSecondLook` | `aNoRunAlarmNeedsItsHeadInTheView` |
| 70 | only a merged close leaves the view | `View.lean` | the build | `View.pullsOf_get?` | `aPullClosedBetweenTwoReadsLeavesTheView` |
| 71 | only a close that did not merge leaves the view | `View.lean` | the build | `View.pullsOf_get?` | `aPullClosedBetweenTwoReadsLeavesTheView` |
| 72 | a read head with no check run keeps the checks of prev | `View.lean` | the build | `HeadRead.facts_sha` | `aHeadsChecksComeOnlyFromItsOwnReads` |
| 73 | a new health value starts on the local clock | `View.lean` | the build | `View.of_health_get?` | `rabbitSkippedOnlyWhileAssigned`, `aReviewsReadFailingFivePollsIsUnread`, `aFastLocalClockQueuesNothing`, `aNoRunAlarmNeedsTheSecondLookToFindNothing`, `aRunOffEveryHeadIsStale`, `aNewHealthKeyBesideAHeldOneBeginsNow`, `aReReadAnHourLaterChangesNoPullOrHead` |
| 74 | a head is suspected one second late | `View.lean` | the build | `aSuspectedHeadIsDueOnce` | `aSuspectedHeadIsDueOnce`, `aNoRunAlarmNeedsTheSecondLookToFindNothing` |
| 75 | a run queues one second late | `View.lean` | the build | `mem_queuedAlarms` | `aFastLocalClockQueuesNothing` |
| 76 | unread fires after six misses | `View.lean` | the build | `mem_headAlarms` | `aReviewsReadFailingFivePollsIsUnread`, `aNewHealthKeyBesideAHeldOneBeginsNow` |
| 77 | diff swaps before and after | `KeyMap.lean` | the build | `diffNamesEveryChange` | `diffNamesAChangeAnArrivalAndALeaving` |
| 78 | diff sees no leaving | `KeyMap.lean` | the build | `diffNamesEveryChange` | `diffNamesAChangeAnArrivalAndALeaving` |
| 79 | View.diff drops health changes | `View.lean` | the build | `theDiffNamesAPullAHeadAndAHealthChange` | `theDiffNamesAPullAHeadAndAHealthChange` |
| 80 | View.diff drops pull changes | `View.lean` | the build | `theDiffNamesAPullAHeadAndAHealthChange` | `theDiffNamesAPullAHeadAndAHealthChange` |
| 81 | the last listing of a pull decides its facts | `View.lean` | the build | `View.pullsOf_get?` | `aPullIsShownWithItsFirstListing`, `aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead` |
| 82 | only the first listing of a pull can give it a head | `View.lean` | the build | `View.readOf_alone` | `aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead` |
| 83 | a head is shown by its author class, not its login | `View.lean` | the build | `View.readOf_alone` | `aReadOfAnotherShaOrLoginIsNoHead` |
| 84 | rabbitSkipped reads the scorecard check | `View.lean` | the build | `mem_headAlarms` | `rabbitSkippedOnlyWhileAssigned` |
| 85 | rabbitSkipped fires for a pending CodeRabbit | `View.lean` | the build | `mem_headAlarms` | `rabbitSkippedOnlyWhileAssigned` |
| 86 | the unread alarm of a head ignores its sha | `View.lean` | the build | `mem_headAlarms` | `aReviewsReadFailingFivePollsIsUnread` |
| 87 | a check run of an unlisted name decides every check | `View.lean` | the build | `newestRunDecidesTheCheck` | `newestRunDecidesTheCheck` |
| 88 | Plan.due asks again after a look found a run | `View/Health.lean` | the build | `Plan.due_iff` | `aSuspectedHeadIsDueOnce` |
| 89 | a run at another sha clears the suspicion | `View.lean` | the build | `aNoRunAlarmNeedsTheSecondLookToFindNothing` | `aNoRunAlarmNeedsTheSecondLookToFindNothing` |
| 90 | unread never fires for the second look | `View.lean` | the build | `HeadRoute.mem_all` | `aNewHealthKeyBesideAHeldOneBeginsNow` |
| 91 | a cleared health key stays | `View.lean` | the build | `View.of_health_get?` | `aHealthKeyKeepsItsStartAndAClearedOneGoes` |
| 92 | a head with no read this poll stays from prev | `View.lean` | the build | `View.headsOf_get?` | `aHeadsChecksComeOnlyFromItsOwnReads` |
| 93 | Checks.preferNotSkipped keeps a skipped run beside one that ran | `View.lean` | the PR owner | `scorecardPrefersARunThatDidNotSkip` | `scorecardPrefersARunThatDidNotSkip` |
| 94 | Checks.preferNotSkipped drops the skipped runs when every run skipped | `View.lean` | the PR owner | `scorecardPrefersARunThatDidNotSkip` | `scorecardPrefersARunThatDidNotSkip` |
| 95 | Checks.preferNotSkipped keeps every run unless every run skipped | `View.lean` | the PR owner | `scorecardPrefersARunThatDidNotSkip` | `scorecardPrefersARunThatDidNotSkip` |
| 96 | Checks.preferNotSkipped prefers the runs that skipped | `View.lean` | the PR owner | `scorecardPrefersARunThatDidNotSkip` | `scorecardPrefersARunThatDidNotSkip` |
| 97 | every check but scorecard prefers a run that did not skip | `View.lean` | the PR owner | `scorecardPrefersARunThatDidNotSkip` | `scorecardPrefersARunThatDidNotSkip` |

Row 54 fails first in `Watch/Route.lean`'s own proofs (`turn_of_perHead`, and one more once that one is adjusted), so the build never reached `View/Health.lean` for it. ASuspectedHeadGetsTheSecondLook is false of that version by its text: `aSuspectedHeadIsDueOnce` shows a head that is due, and the plan then holds no `.runsAt` for it.

One wrong version stays with no check, on purpose: which of two check runs with one id decides (`Checks.newest` takes the later in the list). GitHub gives each check run its own id, so no fixture pins it (review, the follow-up list).

The PR owner's run, on the tree it pushes: all 97 fail `lake build MitosGate.Watch`, and the suite exits 1 on each. Each of the 95 in the slice fails a decide fixture alone. For the build's 92, the declaration that fails first and the fixtures that fail alone are the ones the table had, row for row. The five new rows fail `scorecardPrefersARunThatDidNotSkip`, in the full build and alone, so they needed no new fixture. The two passes took 11 and 6 minutes. After the last edit was put back, `lake build` (729 jobs) and the suite (133 passed) pass, and `git status` shows no Lean file. Three edits changed with the code and still mean what their rows say: row 3 ends at `def ofList` where it ended at a deleted comment, and rows 28, 29 and 58 are over the new line of `Checks.runOf`. Whoever changes a definition later runs all of them again, adds a wrong version for that definition, and keeps the second run: a wrong version that only a proof catches gets a fixture.

### the edits of the wrong versions

One line for each row of the table above: the text to find, then `==>`, then the text that takes its place. The text to find starts right after the row's number, a dot and one space, so the spaces after that are part of it, and `\n` stands for a line break. Each text occurs once in its file at the row's commit. A run makes one edit, builds, and puts the file back.

```text
1.   (k, v) :: m.filter fun p => p.1 != k\n\ndef erase ==>   [(k, v)]\n\ndef erase
2.   (k, v) :: m.filter fun p => p.1 != k\n\ndef erase ==>   m ++ [(k, v)]\n\ndef erase
3. (m : KeyMap α β) (k : α) : KeyMap α β :=\n  m.filter fun p => p.1 != k\n\ndef ofList ==> (m : KeyMap α β) (k : α) : KeyMap α β :=\n  m.filter fun p => p.1 == k\n\ndef ofList
4. Option β := m.lookup k ==> Option β := m.reverse.lookup k
5. l.foldr (fun p m => m.set p.1 p.2) [] ==> l.foldl (fun m p => m.set p.1 p.2) []
6. let ks := m.keys ++ n.keys.filter fun k => !m.keys.contains k ==> let ks := m.keys
7. if m.get? k = n.get? k then none else some ⟨k, m.get? k, n.get? k⟩\n\nsection ==> some ⟨k, m.get? k, n.get? k⟩\n\nsection
8. (fixed.pulls.filter fun p => !fixed.closed.any (·.number == p.number)).map ==> (fixed.pulls.filter fun _ => true).map
9. (fixed.pulls.filter fun p => !fixed.closed.any (·.number == p.number)).map ==> ((fixed.pulls.drop 1).filter fun p => !fixed.closed.any (·.number == p.number)).map
10. (k, (prev.health.get? k).getD ⟨fixed.serverNow⟩)) } ==> (k, ⟨fixed.serverNow⟩)) }
11. (k, (prev.health.get? k).getD ⟨fixed.serverNow⟩)) } ==> (k, (prev.health.get? k).getD ⟨⟨0⟩⟩)) }
12.     if x.status != "completed" && x.sha != fixed.main && fixed.pulls.all (·.head != x.sha) then\n      some (.stale x.id) ==>     if false then\n      some (.stale x.id)
13.     if x.status != "completed" && x.sha != fixed.main && fixed.pulls.all (·.head != x.sha) then\n      some (.stale x.id) ==>     if true then\n      some (.stale x.id)
14. x.status != "completed" && x.sha != fixed.main && fixed ==> x.status != "completed" && fixed
15.     if queuedStates.contains x.status &&\n        decide (x.created.seconds + 60 * r.ciMinutes ≤ fixed.serverNow.seconds) then ==>     if queuedStates.contains x.status then
16. def queuedStates : List String := ["queued", "waiting", "pending", "requested"] ==> def queuedStates : List String := []
17. def queuedStates : List String := ["queued", "waiting", "pending", "requested"] ==> def queuedStates : List String := ["queued", "waiting", "requested"]
18. def queuedStates : List String := ["queued", "waiting", "pending", "requested"] ==> def queuedStates : List String := ["queued", "waiting", "pending", "requested", "in_progress"]
19.       if age.look == .noRunFound && suspectsNoRun r now runs k.2 age then some (.noRun k.1 k.2) ==>       if suspectsNoRun r now runs k.2 age then some (.noRun k.1 k.2)
20.   | .noRun pr sha => (heads.get? pr).any (·.sha == sha)\n  | _ => true ==>   | _ => true
21. decide (age.firstSeen.seconds + 60 * r.ciMinutes ≤ now.seconds) && !runs.any (·.sha == sha) ==> decide (age.firstSeen.seconds + 60 * r.ciMinutes ≤ now.seconds)
22. decide (age.firstSeen.seconds + 60 * r.ciMinutes ≤ now.seconds) ==> decide (age.firstSeen.seconds + 60 ≤ now.seconds)
23. if assignees.items.contains owner && c.coderabbit == some (.done "skipped") then ==> if !assignees.items.isEmpty && c.coderabbit == some (.done "skipped") then
24. if assignees.items.contains owner && c.coderabbit == some (.done "skipped") then ==> if c.coderabbit == some (.done "skipped") then
25. if r.unreadAfter ≤ age.missesOf route then ==> if r.unreadAfter ≤ age.missesOf route + 1 then
26. def HeadRoute.all : List HeadRoute := [.checks, .reviews, .look] ==> def HeadRoute.all : List HeadRoute := [.checks]
27. | some d => if d.id < c.id then some c else some d ==> | some d => if c.id < d.id then some c else some d
28. (if n == .scorecard then Checks.preferNotSkipped named else named) ==> named
29. (if n == .scorecard then Checks.preferNotSkipped named else named) ==> (Checks.preferNotSkipped named)
30. p.number == h.head.pr && p.login == some owner && p.head == h.head.sha.text ==> p.number == h.head.pr && p.head == h.head.sha.text
31. p.number == h.head.pr && p.login == some owner && p.head == h.head.sha.text ==> p.number == h.head.pr && p.login == some owner
32. p.head == h.head.sha.text) &&\n    fixed.closed.all (·.number != h.head.pr) ==> p.head == h.head.sha.text)
33.   | some f => if f.sha = sha then f else ⟨sha, {}⟩ ==>   | some f => ⟨sha, f.checks⟩
34.   | some f => if f.sha = sha then f else ⟨sha, {}⟩ ==>   | some _ => ⟨sha, {}⟩
35. KeyMap.ofList ((reads.filter (·.shown fixed)).map fun h => (h.head.pr, h.facts prev)) ==> KeyMap.ofList ((reads.filter fun h => h.shown fixed && h.checks.isOk).map fun h => (h.head.pr, h.facts prev))
36. KeyMap.ofList ((reads.filter (·.shown fixed)).map fun h => (h.head.pr, h.facts prev)) ==> KeyMap.ofList ((reads.reverse.filter (·.shown fixed)).map fun h => (h.head.pr, h.facts prev))
37. (KeyMap.diff v.pulls w.pulls).map .pull ++ (KeyMap.diff v.heads w.heads).map .head ++ ==> (KeyMap.diff v.pulls w.pulls).map .pull ++
38.   | .checks => some h.checks.isOk ==>   | .checks => some true
39. ⟨p.author, p.labels, p.assignees⟩ ==> ⟨p.author, p.assignees, p.labels⟩
40.   | some a => a.look == .notAsked && suspectsNoRun r now runs h.sha.text a ==>   | some a => suspectsNoRun r now runs h.sha.text a
41.   | some a => a.look == .notAsked && suspectsNoRun r now runs h.sha.text a ==>   | some _ => false
42.       if age.look == .noRunFound && suspectsNoRun r now runs k.2 age then some (.noRun k.1 k.2) ==>       if false then some (.noRun k.1 k.2)
43.       if age.look == .noRunFound && suspectsNoRun r now runs k.2 age then some (.noRun k.1 k.2) ==>       if true then some (.noRun k.1 k.2)
44.     if queuedStates.contains x.status &&\n        decide (x.created.seconds + 60 * r.ciMinutes ≤ fixed.serverNow.seconds) then ==>     if false then
45.     if queuedStates.contains x.status &&\n        decide (x.created.seconds + 60 * r.ciMinutes ≤ fixed.serverNow.seconds) then ==>     if true then
46. if assignees.items.contains owner && c.coderabbit == some (.done "skipped") then ==> if false then
47. if assignees.items.contains owner && c.coderabbit == some (.done "skipped") then ==> if true then
48. if r.unreadAfter ≤ age.missesOf route then ==> if false then
49. if r.unreadAfter ≤ age.missesOf route then ==> if true then
50.     health := KeyMap.ofList ((View.alarmsOf owner r now fixed ages pulls heads).map fun k =>\n      (k, (prev.health.get? k).getD ⟨fixed.serverNow⟩)) } ==>     health := [] }
51.   let heads := View.headsOf prev.heads fixed reads\n ==>   let heads : KeyMap Pr HeadFacts := []\n
52. noRunAlarms r now fixed.runs ages ++ queuedAlarms r fixed ++ staleAlarms fixed ==> noRunAlarms r now fixed.runs ages ++ queuedAlarms r { fixed with serverNow := ⟨now.seconds⟩ } ++\n    staleAlarms fixed
53. heads.flatMap fun h => [.checks h, .reviews h] ++ (if due h then [.runsAt h] else []) ==> heads.flatMap fun h => [.checks h, .reviews h] ++ (if !due h then [.runsAt h] else [])
54. heads.flatMap fun h => [.checks h, .reviews h] ++ (if due h then [.runsAt h] else []) ==> heads.flatMap fun h => [.checks h, .reviews h]
55.   | none => ⟨sha, {}⟩\n\ndef HeadRead.facts ==>   | none => match prev with\n    | (_, g) :: _ => ⟨sha, g.checks⟩\n    | [] => ⟨sha, {}⟩\n\ndef HeadRead.facts
56. ⟨p.author, p.labels, p.assignees⟩ ==> ⟨p.author, ⟨[]⟩, p.assignees⟩
57. ⟨p.author, p.labels, p.assignees⟩ ==> ⟨.own, p.labels, p.assignees⟩
58. (if n == .scorecard then Checks.preferNotSkipped named else named) ==> (if n == .scorecard || n == .coderabbit then Checks.preferNotSkipped named else named)
59. (k, (prev.health.get? k).getD ⟨fixed.serverNow⟩)) } ==> (k, (prev.health.get? (match k with | .unread pr sha _ => .unread pr sha .checks | _ => k)).getD\n        ⟨fixed.serverNow⟩)) }
60.   | .gate => c.gate\n ==>   | .gate => c.prove\n
61. Checks.runOf runs .scorecard,\n    Checks.runOf runs .coderabbit⟩ ==> Checks.runOf runs .coderabbit,\n    Checks.runOf runs .scorecard⟩
62.   | .look => h.look.map (·.isOk) ==>   | .look => h.look.map fun _ => true
63. (a.misses.get? r).getD 0 ==> (a.misses.get? r).getD 5
64. c.run == .done "skipped" ==> c.run != .done "success" && c.run != .pending
65. c.run == .done "skipped" ==> c.run == .done "skipped" || c.run == .pending
66. fixed.pulls.all (·.head != x.sha) ==> fixed.pulls.all (fun p => p.author != .own || p.head != x.sha)
67. x.status != "completed" && x.sha != fixed.main && fixed ==> x.sha != fixed.main && fixed
68. x.sha != fixed.main && fixed.pulls.all (·.head != x.sha) then ==> x.sha != fixed.main then
69.   | .noRun pr sha => (heads.get? pr).any (·.sha == sha)\n  | _ => true ==>   | .noRun pr _ => (heads.get? pr).isSome\n  | _ => true
70. (fixed.pulls.filter fun p => !fixed.closed.any (·.number == p.number)).map ==> (fixed.pulls.filter fun p => !fixed.closed.any (fun c => c.number == p.number && c.merged)).map
71. (fixed.pulls.filter fun p => !fixed.closed.any (·.number == p.number)).map ==> (fixed.pulls.filter fun p => !fixed.closed.any (fun c => c.number == p.number && !c.merged)).map
72.   | .ok cs => ⟨h.head.sha.text, Checks.of cs⟩ ==>   | .ok cs => if cs.isEmpty then HeadFacts.kept prev h.head.pr h.head.sha.text else ⟨h.head.sha.text, Checks.of cs⟩
73. (k, (prev.health.get? k).getD ⟨fixed.serverNow⟩)) } ==> (k, (prev.health.get? k).getD ⟨⟨now.seconds⟩⟩)) }
74. decide (age.firstSeen.seconds + 60 * r.ciMinutes ≤ now.seconds) ==> decide (age.firstSeen.seconds + 60 * r.ciMinutes < now.seconds)
75. decide (x.created.seconds + 60 * r.ciMinutes ≤ fixed.serverNow.seconds) then ==> decide (x.created.seconds + 60 * r.ciMinutes < fixed.serverNow.seconds) then
76. if r.unreadAfter ≤ age.missesOf route then ==> if r.unreadAfter < age.missesOf route then
77. if m.get? k = n.get? k then none else some ⟨k, m.get? k, n.get? k⟩\n\nsection ==> if m.get? k = n.get? k then none else some ⟨k, n.get? k, m.get? k⟩\n\nsection
78. let ks := m.keys ++ n.keys.filter fun k => !m.keys.contains k ==> let ks := n.keys
79. .map .head ++\n    (KeyMap.diff v.health w.health).map .health ==> .map .head
80. (KeyMap.diff v.pulls w.pulls).map .pull ++ (KeyMap.diff v.heads w.heads).map .head ++ ==> (KeyMap.diff v.heads w.heads).map .head ++
81. (fixed.pulls.filter fun p => !fixed.closed.any (·.number == p.number)).map ==> (fixed.pulls.reverse.filter fun p => !fixed.closed.any (·.number == p.number)).map
82.   fixed.pulls.any (fun p =>\n      p.number == h.head.pr && p.login == some owner && p.head == h.head.sha.text) && ==>   (fixed.pulls.find? (·.number == h.head.pr)).any (fun p =>\n      p.login == some owner && p.head == h.head.sha.text) &&
83. p.number == h.head.pr && p.login == some owner && p.head == h.head.sha.text ==> p.number == h.head.pr && p.author == .own && p.head == h.head.sha.text
84. if assignees.items.contains owner && c.coderabbit == some (.done "skipped") then ==> if assignees.items.contains owner && c.scorecard == some (.done "skipped") then
85. if assignees.items.contains owner && c.coderabbit == some (.done "skipped") then ==> if assignees.items.contains owner && c.coderabbit != some (.done "success") && c.coderabbit.isSome then
86.   match ages.get? (pr, f.sha) with\n  | some age => unreadAlarms r age pr f.sha ==>   match ages.find? (·.1.1 == pr) with\n  | some (_, age) => unreadAlarms r age pr f.sha
87. let named := runs.filter (·.name == some n) ==> let named := runs.filter fun c => c.name == some n || c.name == none
88.   | some a => a.look == .notAsked && suspectsNoRun r now runs h.sha.text a ==>   | some a => a.look != .noRunFound && suspectsNoRun r now runs h.sha.text a
89. !runs.any (·.sha == sha) ==> runs.isEmpty
90. def HeadRoute.all : List HeadRoute := [.checks, .reviews, .look] ==> def HeadRoute.all : List HeadRoute := [.checks, .reviews]
91.     health := KeyMap.ofList ((View.alarmsOf owner r now fixed ages pulls heads).map fun k =>\n      (k, (prev.health.get? k).getD ⟨fixed.serverNow⟩)) } ==>     health := KeyMap.ofList (((View.alarmsOf owner r now fixed ages pulls heads).map fun k =>\n      (k, (prev.health.get? k).getD ⟨fixed.serverNow⟩)) ++ prev.health) }
92. KeyMap.ofList ((reads.filter (·.shown fixed)).map fun h => (h.head.pr, h.facts prev)) ==> KeyMap.ofList (((reads.filter (·.shown fixed)).map fun h => (h.head.pr, h.facts prev)) ++ prev)
93.   if ran.isEmpty then runs else ran ==>   runs
94.   if ran.isEmpty then runs else ran ==>   ran
95.   if ran.isEmpty then runs else ran ==>   if ran.isEmpty then ran else runs
96. let ran := runs.filter (!·.skipped) ==> let ran := runs.filter (·.skipped)
97. (if n == .scorecard then Checks.preferNotSkipped named else named) ==> (if n != .scorecard then Checks.preferNotSkipped named else named)
```

### budget

The upgrade wrote every body, proved the 19 statements and 24 fixtures, and ran the 54 wrong versions (its run-log record: about 30 edit-check cycles). What was left was a rebase onto `main` after #688, the readers' findings, the wrong versions again, the PR, CI and the bot's threads. So the rest of the row was set at 15 iterations · 1.5h wall · 0.8M tokens, a hard stop as `docs/process.md` says. `tasks/502-watch.md` had 100 · 5h · 4M for the row, most of it for the 19 proofs, which are done. The build's round took the readers' findings and the wrong versions out of that budget; its run-log record has what it used. The PR owner's round kept what was left: the `/no-comments` pass and its two fixes, the rebase, the checks and the wrong versions on that tree, the PR, CI and the bot's threads. Its run-log record has what it used.

### cut_line

Row 5 of `tasks/502-watch/PR-SEQUENCE.md`; the row is not split, because the alarms are stated over `View.of`. In: `KeyMap` and its delta, the view's types, `Checks.of`, `ciHealth` and the other alarm rules, `View.of`, `Plan.due`, the 19 statements, `PollerTime` and `Began`. Out, for later rows: `Shared.step`, `Shared.nextAges` (which sets `HeadAge.firstSeen`, `look` and `misses`), the feed and the poll (P2-018); the facts and notes built from `View.diff` (PR 7b); the wording of a health line (P2-020). Declared here and first used later: `View.diff` and `Change`, `HeadRead.ok?`, `Checks.get`, `KeyMap.set` and `KeyMap.erase` outside `ofList`, `View.Equiv`.

### deferrals

`tasks/502-watch.md` moves none of its deferrals to or from this row. Two came from P2-013 through the comment on #566, and both are settled under reshape. What this row moves on. This file cannot edit other rows' task files, and nobody posted during the upgrade or the build, so the root adds each line to its issue, from the row's follow-up issue (#712):

- To P2-018 (#567): the local clock is `PollerTime`. `tasks/502-watch.md` writes `Shared.nextAges : (now : Epoch) → …`; it takes a `PollerTime`, and so does whatever sets `HeadAge.firstSeen`. `PollerTime` has no order and no arithmetic of its own: this row compares `.seconds`, and the row that needs more adds it.
- To P2-018 (#567): `View.of` takes the first shown read of a pull, and the pulls map takes the first listing. `Plan.heads` keeps the order of the open list, so reads made in that order agree with the pulls map when a pull is listed twice with two heads. `Shared.step` must pass the reads in the plan's order, or say why not.
- To P2-018 (#567), from #687 item 29: this row's ASuspectedHeadGetsTheSecondLook already fails when `Plan.perHead` inverts `due` or drops `.runsAt`. The other wrong versions of that item (`.reviews h` missing, `.checks h` twice, the two of `Plan.fixed`) stay P2-018's. This row uses none of `Run.isDone`, `Sha40.short` and `Listed.all`, so their fixtures stay with the row that first uses them.
- To #617, item 3, which stays open and carries it: the name `Epoch`. It is not renamed here (reshape). This row's PR closes #566, so the comment there that brought the input cannot keep it. The same rename-only PR moves `PollerTime` from `View.lean` to `Watch/Time.lean`, beside the clock it must not be mixed with.
- To the small PR that #687 item 10 names, on `Watch/Time.lean`, `Watch/Route.lean` and the suite, before P2-022 makes the first live call: #687 items 23 (suite cases for four readers), 24 (a fixture for `pathChar`), 26 (the header of `gate/watch-fetch.sh`) and 28 (two error texts). Each is in a file outside `touches`.
- With no row, so they stay in #687: item 25 (one more shape the audit misses; it changes the audit's body in `Watch.lean` and needs a suite case, which is more than this row's "imports") and item 27 (`watch read` escaping, in `WatchCli.lean`). Item 30 is P2-022's (#571).
- To the checks reader in `Watch/Observe/Pulls.lean`, through the row's follow-up issue (#712): `CheckRun` keeps no `app.slug`, so `rabbitSkipped` takes a check run named `CodeRabbit` from any app (deviations).
- To #369, or a later row that may edit `Snapshot*.lean`: `Checks.newest` and `Snapshot.newest` are one function written twice (reuse). One `newest` over an `id` function serves both, and with Mathlib `List.argmax (·.id)` replaces both.

### owner_decisions

Default 4 (placement in `gate/`). Nothing in this row waits on the owner. Nine things are the owner's to judge when they read the PR, and the PR body opens with them:

1. The text of two statements and one predicate. HeadsAreOpenOwnedPulls and `HeadRead.alone` read `p.login = some owner`, and QueuedIsMeasuredOnGitHubsClock compares `.seconds`. Both follow types that P2-013 and P2-016 set.
2. A health key begins on GitHub's clock. `Began` wraps an `Epoch`, and a new key starts at `fixed.serverNow`. The design says a key keeps its start and does not say which clock a new one starts on.
3. `PollerTime` is defined in `View.lean`, and `Epoch` keeps its name. Both because `Watch/Time.lean` is outside this row's files.
4. Two edits outside the files that row 5 of `PR-SEQUENCE.md` lists: five names in `predicates` of `Watch.lean`, and 19 names in the audit list of `gate/watch-test.sh`. Without the first the audit refuses the build; without the second the suite fails.
5. Two rules that the statements force and the sketch's comment did not have: a read is a head when any open listing of its pull has the owner's login and the read's sha, and a `noRun` is shown only for a head the view shows (deviations). `aPullListedTwiceShowsItsFirstListingAndTheHeadThatWasRead` is the first rule on the one open list where it shows: the pull has the first listing's facts, and the head comes from the second.
6. `rabbitSkipped` takes a check run named `CodeRabbit` from any app. The bash watcher takes one only from the app `coderabbitai`. `CheckRun` keeps no app since P2-016, so this row cannot tell them apart (deviations). Either the checks reader keeps `app.slug` in a later row, or the owner accepts the difference.
7. Two rules have a plain theorem and a fixture, and no statement: a head whose checks read failed takes no checks from another pull or another sha (`View.of_new_unread_head_has_no_checks`), and every read that is `alone` is shown at its sha (`View.of_shows_each_read_head`). A statement for either is the owner's to add.
8. Two names from the `/no-comments` pass over this row's diff (no-comments). The local clock's type is `PollerTime`: the pass flagged `LocalTime`, which reads like a time zone. The scorecard rule is the definition `Checks.preferNotSkipped`, which `Checks.runOf` calls for `scorecard-comment` only. No statement names either one, so no statement's text changed. A better name for either is one rename.
9. The size of `View.lean`: 612 lines after the planned split, past the 400-line threshold, with a budget of 640 for this row (modules). A second split, for example the checks of a head or the head rules into their own file, needs a file outside `touches`.

### reshape

The one input of the `/no-comments` pass over the sketch at 588dc1a (`tasks/502-watch/REVIEW-LOG.md`, Amendment 1):

1. `View.health : KeyMap Health Epoch`: the value means "when the condition began", and `View.of` keeps it from the previous view.
   - Ruling: a named type, `structure Began where time : Epoch`. It wraps GitHub's clock, not the local one. `tasks/502-watch/DESIGN.md` (GitHub's clock) makes the `Date` header the poll's time, and leaves the local clock only the sleeps, the deadline and how long a head has waited for its first `ci` run.
   - The code now: `View.health : KeyMap Health Began` and `Change.health (d : Delta Health Began)`. A key that `prev` holds keeps its `Began`; a new key gets `⟨fixed.serverNow⟩`. `View.of_health_get?` and `View.of_health_start` prove both, and `aHealthKeyKeepsItsStartAndAClearedOneGoes` and `aReReadAnHourLaterChangesNoPullOrHead` pin them. No statement's text changed for it: the statements name no `Epoch` at that place.
   - Deferred: nothing. P2-018 and PR 7b take `Began` where their sketches write `Epoch` for a health value.

The two inputs deferred to this row by P2-013 (the comment on #566; #617 item 3):

2. The local clock gets its own type in the row that first reads it.
   - Ruling: `structure PollerTime where seconds : Nat`, with no coercion to or from `Epoch` and no instance that would let one stand for the other. The upgrade and the build named it `LocalTime`; the `/no-comments` pass over this row's diff renamed it (no-comments).
   - The code now: `View.of`'s `now`, `ciHealth`'s `now`, `suspectsNoRun`, `Plan.due` and `HeadAge.firstSeen` are `PollerTime`. `Fixed.serverNow`, a run's `created` and `Began.time` are `Epoch`. The two `#guard_msgs` examples in `View.lean` fail the build if a `PollerTime` is accepted as an `Epoch`, or if `suspectsNoRun` takes `fixed.serverNow`. The two clocks meet nowhere: `noRun` compares local with local, `queued` GitHub with GitHub, and `stale` uses no clock.
   - Deferred: `PollerTime` is in `View.lean` because `Watch/Time.lean` is outside `touches`. Moving it there goes with the rename below (deferrals).
3. The name `Epoch` does not say whose clock it is.
   - Ruling: not renamed in this row. The name is written in `Watch/Time.lean`, `Route.lean`, `Voice.lean`, both `Observe` halves and `Gh.lean`, all outside `touches` (`WatchCli.lean` prints such times and does not write the name), and in `tasks/502-watch.md` and the sketch, which this row must not edit. A rename here would also sit in the diff of a trust-critical proof PR, where a reader could not tell it from a change.
   - The code now: `Epoch` as on `main`. The other clock's name, `PollerTime`, says whose clock it is. The doc comment that said so went with the `/no-comments` pass (no-comments).
   - Deferred: a rename-only PR, `Epoch` to `GitHubTime` for example, with `PollerTime` moved beside it (deferrals). It changes no statement's meaning.

Inputs from #687, items 23 to 30: none is taken (deferrals).

### no-comments

The `/no-comments` pass over this row's own diff, at the build's commit `03d0c79` (a local commit, which the pushed commit replaces). The PR owner judged its report as `.claude/skills/no-comments/SKILL.md` step 2 says.

- Deleted: 21 doc comments, 37 lines. 6 in `Watch/KeyMap.lean`, 12 in `Watch/View.lean` (27 lines, the 9 on `View.of` among them) and 3 in `Watch/View/Health.lean`. Each one restated a theorem's type or a short body, and a statement or a fixture already says it. None was a legal header, an issue link, a suppression, or a rule that GitHub or Lean forces. Trimmed: none. Restored: none.
- No code token changed. With the comments stripped from both sides, the three files have the same 1866, 3850 and 2865 tokens. The pass touched no other file, and none of the three files is on `main`, so it touched no comment that `main` has.
- Kept: the two `/-- error: … -/` blocks above `#guard_msgs` in `View.lean`. They are the messages those two examples must give, so they are code.
- Flag 1, `LocalTime`: the name reads like a time zone, and only the deleted comment said that it is the clock of the machine that polls. Fixed: the type is `PollerTime`. It is a rename in `View.lean` and `View/Health.lean`, and no other file names the type. No statement names it either (`now` has it by inference), so no statement's text changed. One signature, `suspectsNoRun`, is wrapped again to stay within 100 characters.
- Flag 2, `Checks.runOf`: the scorecard rule was the inline test `n == .scorecard && !ran.isEmpty`. Fixed: `Checks.preferNotSkipped` is the rule (the runs that did not skip, or every run when all of them skipped), and `Checks.runOf` takes the newest of it for `scorecard-comment` only. `Checks.of` computes what it did: `Checks.get_of` and every fixture pass unchanged. Rows 28, 29, 58 and 93 to 97 of the wrong versions are its checks.
- The diff adds no other comment: `Watch.lean` and `gate/watch-test.sh` gain none.

### review

Two reviewers read the upgrade's tree before the build. Three of their ten findings are blocking. The build checked each against the files and ran each wrong version a reviewer named on that tree: all five passed every fixture of the upgrade, and three of them passed its whole build with no other line changed. What the build did with each:

1. Blocking: nothing pinned `HeadFacts.kept` for a head whose checks read failed and that `prev` holds at another sha or not at all. Real. A `kept` that takes the checks of the first head in `prev` built with one tactic line of `HeadFacts.kept_sha` changed, and it gives a new pull the green `gate` of another pull. Fixed: the fixture `aHeadsChecksComeOnlyFromItsOwnReads` (the reviewer's two cases, and a third for a read that answered), and the plain theorems `HeadFacts.kept_of_ne` and `View.of_new_unread_head_has_no_checks`.
2. Blocking: nothing pinned the labels or the author of `PullFacts.ofOpen`. Real. A version that drops every label, and one that calls every pull the owner's, each built with no other change. Fixed: `aPullIsShownWithItsAuthorLabelsAndAssignees`. It is stated on the view, where the reviewer stated it on `ofOpen`, so it also catches a `View.pullsOf` that goes round `ofOpen`. The line of this file that named `aPullIsShownWithItsFirstListing` for it is corrected (statements).
3. Blocking: the rule that only `scorecard-comment` prefers a run that did not skip was checked for `gate` only. Real. A version that prefers one for CodeRabbit too built with no other change, and it hides `rabbitSkipped` after an earlier success at the same head. Fixed: `scorecardPrefersARunThatDidNotSkip` has the case for `prove` and for CodeRabbit.
4. No fixture covered where a new health key begins beside a held one. Real: a version that gives a new `unread` key the start of another route's key passed every fixture, and only the plain theorem `View.of_health_get?` failed. It is more than one line and was still taken, because Done when asks a fixture for every wrong version: `aNewHealthKeyBesideAHeldOneBeginsNow`.
5. `rabbitSkipped` takes a check run named `CodeRabbit` from any app, where the bash watcher asks for the app `coderabbitai`. Real, and not this row's to fix: `CheckRun` keeps no app, and its reader is outside `touches`. It is under deviations and owner_decisions, and on the follow-up list.
6. AFailingHeadReadIsTold and NoRunNeedsTheSecondLook read the head from the view on both sides. Real. The check of each now names `View.of_shows_each_read_head` as its companion (statements). A statement for it is the owner's to add (owner_decisions).
7. `Checks.newest` was listed as reuse and is a copy of `Snapshot.newest`. Real. Corrected under reuse, with a deferral.
8. The `Epoch` rename had no place that outlives this PR, and five #687 items named none. Real. Each names one now (deferrals).
9. The 54 wrong versions were in words only, and their runner was outside the repository. Real. It is more than one line and was still taken, because Done when asks the PR owner to run them again: every wrong version has its exact edit in this file (the edits of the wrong versions), the two of `Watch/Route.lean` among them.
10. The upgrade's commit message would be wrong on `main`. Real. The row is one commit with a new message, which names no branch and no state of the work.

The follow-up list, for the issue the PR owner files with the PR (#712; nobody posted in the build's run): the app of a CodeRabbit check run (5); one `newest` for `Checks` and `Snapshot` (7); a statement for each of the two plain theorems, if the owner wants one (1, 6); and which of two check runs with one id decides, which no fixture pins and GitHub does not produce.

### deviations

From `tasks/502-watch.md` and the files under `tasks/502-watch/`, which this row must not edit. Each line there that is now wrong for this row:

- `View := {…, health : KeyMap Health Epoch}` and `Change := … | health (Delta Health Epoch)` (types): both are over `Began`. Reason: reshape 1.
- `ciHealth : Rules → (now : Epoch) → …` (types), and the sketch's `View.of`, `suspectsNoRun`, `Plan.due` and `HeadAge.firstSeen`: `now` and `firstSeen` are `PollerTime`. Reason: reshape 2.
- HeadsAreOpenOwnedPulls and `HeadRead.alone` in the sketch read `p.login = owner`: now `p.login = some owner`. Reason: `OpenPull.login` is an `Option String` (P2-016, review 1).
- QueuedIsMeasuredOnGitHubsClock in the sketch reads `x.created + 60 * r.ciMinutes ≤ fixed.serverNow`: now over `.seconds` on both sides, and `suspectsNoRun` the same. Reason: `Epoch` is a structure with `<` and `≤` and no `+`, and `PollerTime` is a structure with neither, so both add and compare `.seconds`.
- "`View.lean` into `View.lean` and `View/Health.lean` (`ciHealth`, the alarms and their statements)" (modules): `ciHealth` and the rule of each alarm are in `View.lean`, and `View/Health.lean` holds `Plan.due`, its statement, the five alarm statements with their lemmas, and the alarm fixtures. Reason: `View.of` calls the rules, so they must be in a module `View.lean` can read. The modules row "`View.lean` … the second look (`Plan.due`)" changes with it: `Plan.due` is in `View/Health.lean`.
- The sketch's comment on `View.of`: "Heads come only from `reads` whose pull is in the view, of the owner's login and at the same sha". As built, a read is a head when some open listing of its pull has the owner's login and the read's sha, not only the first listing, the one the pulls map shows. Reason: ReadHeadShowsItsChecks and UnreadHeadKeepsItsFacts as stated force it. With the open list `[#7 of another login at B, #7 of the owner at A]` and one read of `#7` at `A`, that read is `alone`, so both statements ask for its head; a rule that looks at the first listing only shows none. The two rules differ only when the open list names one pull twice with two logins or two heads. On that list the view shows pull #7 with the first listing's facts and a head at `A` (checked on a scratch file).
- The same comment: "Health is `ciHealth` plus `rabbitAlarm` of each head plus `unread` …". As built, less each `noRun` of a head the view does not show (`View.showsAlarm`). Reason: NoRunNeedsTheSecondLook's right side asks for the head in the view, and `ciHealth` reads `ages`, which can hold a head the poll no longer lists. `ciHealth` keeps the design's signature.
- The same comment says a health key keeps its start from `prev` and does not say where a new one starts: at `fixed.serverNow`. Reason: reshape 1.
- `rabbitAlarm` in the sketch tests `owner ∈ assignees.items && …`: now `assignees.items.contains owner && …`, the same test as a `Bool`.
- Not in the sketch, whose bodies were stubs: `PollerTime`, `Began`, `HeadRoute.all`, `Checks.newest`, `CheckRun.skipped`, `Checks.preferNotSkipped`, `Checks.runOf`, `noRunAlarms`, `queuedAlarms`, `staleAlarms`, `unreadAlarms`, `headAlarms`, `View.showsAlarm`, `View.alarmsOf`, `View.pullsOf`, `HeadRead.shown`, `HeadFacts.kept`, `HeadRead.facts`, `View.headsOf`, `View.readOf`, `KeyMap.ofList`, the `Decidable` instances of `KeyMap.WF` and `View.WF`, and every plain theorem.
- `Watch.lean (imports)` in row 5's Files column: `predicates` also gets `KeyMap.WF`, `KeyMap.Equiv`, `View.WF`, `View.Equiv` and `HeadRead.alone`. Reason: since P2-016 the audit refuses a `Prop`-valued definition with arguments that `predicates` does not name.
- `gate/watch-test.sh` is not in row 5's Files column: its audit case lists every statement by name and refuses any other, so the 19 names are added to that list, and nothing else in the file changes.
- The fixtures are 29 where the design lists 7 for `View` and none for `KeyMap`.
- The budgets: `KeyMap` 273 lines for 200, `View` 997 in two files for 560, and the row at 15 · 1.5h · 0.8M for 100 · 5h · 4M. `View.lean` was 636 lines at the build for the 620 the upgrade set, so the build set 640; it is 612 after the `/no-comments` pass (modules).
- `rabbitSkipped` reads the newest check run named `CodeRabbit`, from any app. The bash watcher reads only a run whose `app.slug` is `coderabbitai` (`watch-github.sh`, the `coderabbit-skipped` rule). Reason: `CheckRun` keeps `id`, `name` and `run`, and no app (P2-016), and its reader is outside `touches`. No file under `tasks/` asks for the slug on checks.
- `KeyMap.get?` is `m.lookup k`, Lean's own `List.lookup`. The upgrade wrote `(m.find? fun p => p.1 == k).map Prod.snd`, the same function. Reason: the owner's rule of 28 November, read for a folder that may not import Mathlib: use the library's function and its lemmas before writing one (a later Mathlib refactor).
- The local clock's type is `PollerTime`. The upgrade and the build named it `LocalTime`, and the planner's and the builder's run-log records still say so. Reason: the `/no-comments` pass (no-comments, flag 1). No file under `tasks/502-watch/` has either name.
- `Checks.preferNotSkipped` is a definition of its own. The build had the rule inside `Checks.runOf`, as `n == .scorecard && !ran.isEmpty`. Reason: the `/no-comments` pass (no-comments, flag 2). `Checks.of` computes what it did.

### a later Mathlib refactor

`gate/` may not import Mathlib on `main` (`docs/process.md`, the check matrix: gate imports only `Init`, `Std`, `Lean`, `MitosGate`; #369 is not merged). So each fact below is a small lemma written here, named for what it says. If `gate/` gets Mathlib, these go. The Mathlib names are from `Mathlib/Data/List/Sigma.lean`, `Data/List/AList.lean`, `Data/List/Nodup.lean` and `Data/List/MinMax.lean` at the version `core/` pins.

What Lean's own library has is used first. `KeyMap.get?` is `List.lookup`, and `get?_cons`, `get?_eq_none_iff` and `mem_of_get?` are two to six lines over `List.lookup_cons`, `List.lookup_eq_none_iff` and `List.lookup_eq_some_iff`. The build changed that: the upgrade had its own `find?` and three inductions. For the rest, Lean and Std have no public lemma. `set`, `erase`, `ofList` and `diff` are filters and folds over the entries. Std proves the same facts only in `Std.Internal.List` (`getValue?`, `insertEntry`, `eraseKey`, `DistinctKeys`), which is internal to its hash maps, is over `Sigma`, and keeps another order of entries, so the row does not build on it.

| Lemma (file) | What replaces it |
|---|---|
| `KeyMap.get?` (now `List.lookup`), `keys`, `WF`, `set`, `erase`, `ofList` (`KeyMap.lean`) | `List.dlookup`, `List.keys`, `List.NodupKeys`, `List.kinsert`, `List.kerase`, `List.dedupKeys` over `Sigma`, or `AList` with `AList.lookup`, `insert` and `erase`, which carries `WF` in the type |
| `get?_cons`, `get?_eq_none_iff`, `get?_isSome_iff` | `List.dlookup_cons_eq` and `List.dlookup_cons_ne`, `List.dlookup_eq_none`, `List.dlookup_isSome` |
| `mem_of_get?`, `get?_of_mem`, `get?_iff_mem` | `List.of_mem_dlookup`, `List.mem_dlookup`, `List.mem_dlookup_iff` |
| `get?_filter_ne`, `get?_erase`, `keys_filter_ne`, `erase_WF` | `List.dlookup_kerase`, `List.dlookup_kerase_ne`, `List.NodupKeys.kerase` |
| `get?_set`, `set_WF`, and SetKeepsWF's proof | `List.dlookup_kinsert`, `List.dlookup_kinsert_ne`, `List.kinsert_nodupKeys` |
| `ofList_WF`, `get?_ofList`, and OfIsWF's proof | `List.nodupKeys_dedupKeys`, `List.dlookup_dedupKeys` |
| `keys_of_diff` and the proof of DiffOnePerKey | `List.Nodup.filterMap`, with `List.Nodup.append` and `List.Nodup.filter` |
| `Checks.newest` (`View.lean`), and `Snapshot.newest`, which it copies | `List.argmax (·.id)`, with `List.argmax_mem` and `List.le_of_mem_argmax` if a statement on it is ever wanted |
| `HeadRoute.all`, `HeadRoute.mem_all` (`View.lean`, `View/Health.lean`) | `deriving Fintype` and `Finset.mem_univ` |
| `mem_noRunAlarms`, `mem_queuedAlarms`, `mem_staleAlarms`, `mem_headAlarms`, `View.mem_alarmsOf` (`View/Health.lean`) | nothing by name: each is `List.mem_filterMap` read out for one rule. With the alarms as a `Finset`, `Finset.mem_filter`, `Finset.mem_image` and `Finset.mem_biUnion` give them by `simp` |
| `get?_map_self` (`KeyMap.lean`) | nothing by name; an induction of five lines stays |

## Done when
- [x] row 5's Check column in `tasks/502-watch/PR-SEQUENCE.md` holds, and all `checks` pass locally, except `cheats`, which cannot run where `bwrap` is missing (Design, checks, has the error text)
- [x] the build fails on each wrong version tried one at a time, and a decide fixture alone fails on each of the 95 in the slice (Design, wrong versions: 97, among them an alarm that never fires and one that always fires for each of the five, a view that drops a pull, a view that keeps a closed pull, a health value that forgets when its condition began, a `set` that loses a key and an `erase` that keeps one)
- [x] the two readers' findings are checked against the files, and the three blocking ones are fixed (Design, review)
- [x] the PR owner ran the wrong versions again on the tree it pushes, after the rebase onto `main` that followed #688: 97 of them, the 92 and 5 for `Checks.preferNotSkipped` (Design, wrong versions)
- [ ] `cheats` passes in CI, and the PR body carries the local error text
- [x] no `sorry`, no new axioms: `Watch.lean`'s audit ran and found a theorem for every statement, it fails on a `sorry` and on a statement with no theorem, and `gate/watch-test.sh` shows the 34 names
- [x] run-log records written: the upgrade's (`ops/runs/2026-11-28/P2-017-planner-1.json`), the build's (`ops/runs/2026-11-29/P2-017-builder-1.json`) and the PR owner's (`ops/runs/2026-11-29/P2-017-pr-owner-1.json`)
