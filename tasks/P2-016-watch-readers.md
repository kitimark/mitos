# tasks/P2-016-watch-readers.md

phase: 2 (Watch track, #502; milestone 6)
goal: Every REST read the waiter makes is a closed `Route` with bounded argv, and each route's answer is read by its own reader from live-captured answers; a bad owner item becomes a `Refused` item and the rest applies.
statement: none locked. Named and audited in `gate/MitosGate/Watch.lean`: the 7 statements of PR 4 in `Watch/Time.lean`, `Watch/Route.lean` and `Watch/Observe/Pulls.lean`, IsoReadsBack (EXPENSIVE) among them.
touches: gate/MitosGate/Watch/Time.lean (`padChars`, `civilFromDays`, `isoChars`, `iso`, `ofIso?`, `ofHttpDate?`, IsoReadsBack), gate/MitosGate/Watch/Route.lean, gate/MitosGate/Watch/Observe.lean (two imports), gate/MitosGate/Watch/Observe/Posts.lean and gate/MitosGate/Watch/Observe/Pulls.lean (the planned split: all readers, `Plan.heads`), gate/MitosGate/Watch/Gh.lean (`Answer` and the pure header framing `frame` only), gate/MitosGate/WatchCli.lean (the test-only `read` and `argv` arms, importing `Gh`), gate/MitosGate/Watch.lean (imports, the audit, `predicates`), gate/watch-test.sh, gate/watch-fetch.sh (mode 100755), gate/watch-fixtures/routes/, tasks/P2-016-watch-readers.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, .github/, lakefile.toml, gate/Main.lean, gate/MitosGate/Watch/Voice.lean, docs/process.md, every other existing gate/ module outside `touches` (imported, never moved or edited), and every path outside `touches` (`tasks/502-watch.md`, must_not_touch)
checks: `lake build`, `lake exe mitos-gate imports`, `lake exe mitos-gate lock --check`, `lake exe mitos-lint-test`, `lake exe mitos-gate cheats` (locally since the row touches `gate/`; it needs `bwrap`), `bash gate/watch-test.sh`, `shellcheck -x gate/watch-test.sh gate/watch-fetch.sh`, `python3 -I .github/scripts/gate-tests.test.py`, `bash .claude/scripts/plan-tasks.test.sh`, `lake exe mitos-gate runlog --head ops/runs`, and one real run of `bash gate/watch-fetch.sh kitimark/mitos kitimark <since> <dir>` whose output goes in the PR body; the results are under Design (checks)
budget: 25 iterations · 2h wall · 1M tokens (re-budgeted at the upgrade, see Design, budget; `tasks/502-watch.md` had 70 · 4h · 3M)
escalation: hint → automation → stronger model → pair → split → revisit statement (a statement that looks false gets its counterexample written here and goes to the owner)

## Context
- Plan row P2-016 in `plan/phase-2.md` (Watch track), issue [#565](https://github.com/kitimark/mitos/issues/565). It is PR 4 of `tasks/502-watch/PR-SEQUENCE.md` (Rows). Tracker [#502](https://github.com/kitimark/mitos/issues/502), milestone [Watch: one Lean waiter for GitHub (#502)](https://github.com/kitimark/mitos/milestone/6).
- Waits for: nothing. P2-013 ([#562](https://github.com/kitimark/mitos/issues/562)) merged as #618 on 28 November. The upgrade ran on `main` at `fcb2113`, the commit that merge left, and the build was rebased onto `main` at `1cb59b0` before its last checks ran. The PR owner rebased it onto `main` at `f966e9b` before the first push.
- Role: PR owner, hard (`opus`, `xhigh`). The row touches `gate/`, so it is trust-critical: it also needs an `opus` verifier at `xhigh` or above, and the owner merges it.
- The design: `tasks/502-watch.md` (the Design block) and `tasks/502-watch/` (`DESIGN.md` with the owner's questions, `PR-SEQUENCE.md`, `HANDOVER.md`, `REVIEW-LOG.md` and `sketch/`). This file is the row's slice at build depth. Where it differs from those files, this file is right for this row, and Design (deviations) lists each difference.
- The Architect's upgrade wrote the Lean of the slice on the real paths, with every statement proved, the two test-only arms, `gate/watch-fetch.sh` and 37 new checks in `gate/watch-test.sh`. Two reviewers then read it, and the build took their findings (Design, review), wrote `gate/watch-fixtures/routes/` with its suite cases, and ran the suite against wrong versions (Design, wrong versions). The `/no-comments` pass then ran over the row's own diff (reshape). The PR owner ran every check again at the tree first pushed (Design, checks) and opened the PR. Its body opens with the three things the owner judges (owner_decisions) and carries one run of the fetch script.

## Design
PR 4's slice of `tasks/502-watch.md`; its row in `tasks/502-watch/PR-SEQUENCE.md` sets the files, the gate and the check.
depth: build. The slice type-checks with the repository's toolchain (Lean v4.35.0): `lake build` passes (723 jobs on `main` at `f966e9b`) with the files below. Every body is written, the readers and the two test arms included. The 7 statements and the 33 decide fixtures are proved with no `sorry`, and the audit ran in the build.
revisit_when: none. P2-013 is merged. The live read is done (live reads): `pull_request.merged_at` on the issues route, no app key on both review routes and the `Date` header framing are all as the design assumed, so no reader and no line of `ofHttpDate?` changed after it.

### modules

| File | The one topic it owns | Lines as built | Budget for this row | Layout copies |
|---|---|---|---|---|
| `gate/MitosGate/Watch/Time.lean` | epoch seconds on GitHub's clock, the one ISO form both ways (`isoChars`, `ofIso?`), GitHub's `Date` value (`ofHttpDate?`), IsoReadsBack | 243 | 260 | `Shadow/Types.lean` |
| `gate/MitosGate/Watch/Route.lean` | the closed set of REST reads, their argv, the poll plan (`clock`, `fixed`, `perHead`) with its order and its bound | 299 | 320 | `Carry.lean` |
| `gate/MitosGate/Watch/Observe.lean` | two imports | 2 | 2 | none |
| `gate/MitosGate/Watch/Observe/Posts.lean` | the post and close readers, the items a reader refuses (`Refused`, `Reading`, `Item`), the field readers | 190 | 220 | the `SnapshotCli` readers, with `SpeechCli`'s reasons |
| `gate/MitosGate/Watch/Observe/Pulls.lean` | `Names`; the pull, run and check readers; `Fixed`; `Plan.heads` and its two statements | 309 | 320 | the `SnapshotCli` readers |
| `gate/MitosGate/Watch/Gh.lean` | the pure `Date` header framing (`frame`) and `Answer`; PR 8 adds the one `gh` process | 70 | 90 | `Base/Text.lean` |
| `gate/MitosGate/WatchCli.lean` | `watch unanswered`, and the test-only `read` and `argv` | 276 | 300 | `SpeechCli.lean` |
| `gate/MitosGate/Watch.lean` | imports of the pure modules and their audit (`MitosGate.WatchAudit`) | 47 | 60 | `Snapshot.lean` |
| `gate/watch-fetch.sh` | one real read of each route, through `watch argv` and `watch read`, and whether each fact the readers rely on showed | 138 | 150 | `gate/snapshot-fetch.sh` |
| `gate/watch-test.sh` | the suite: P2-013's checks, the reader cases, the two test arms, the captured routes, the audit | 603 | 620 | `gate/speech-test.sh` |
| `gate/watch-fixtures/routes/` | one live-captured answer per route, cut down | 10 files, 82,859 bytes | about 100 KB, 10 files | `gate/watch-fixtures/posts-336/` |

`tasks/502-watch.md` budgets `Time` at 220, `Route` at 200 and `Observe` at 460 for the whole file. The proofs put `Time` at 243, `Route` at 299 and the two `Observe` halves at 499 together, so the budgets above are the Architect's new numbers (`tasks/502-watch.md`, modules: the Architect re-budgets each file at its upgrade). `Observe.lean` split along the planned line. Two budgets grew in the build, both for the reviewers' findings: the fetch script from 110 to 150 (review 7) and the suite from 520 to 620 (53 checks). A file that passes its budget for this row is a deviation the PR body reports.

### types

As they type-check (`gate/MitosGate/Watch/`). `Epoch`, `ofStamp`, `Said`, `Place`, `Via`, `Excerpt` and the field readers of P2-013 are unchanged.

```
-- Time.lean
padChars      : (width n : Nat) → List Char       -- Nat.toDigits 10 n, zero-padded on the left to width
civilFromDays : Nat → Nat × Nat × Nat             -- days since 1970-01-01 to (year, month, day): the inverse of Shadow.days
isoChars      : Epoch → List Char                 -- YYYY-MM-DDTHH:MM:SSZ
iso           : Epoch → String                    -- String.ofList (isoChars e)
ofIso?        : String → Option Epoch
  -- (Speech.stamp? s.toList).bind fun t => if isoChars (ofStamp t) = s.toList then some (ofStamp t) else none
months        : List (List Char);  monthOf? : List Char → Option Nat    -- "Jan" is 1
two?, four?   : List Char → Option Nat            -- exactly two, or four, decimal digits
ofHttpDate?   : List Char → Option Epoch          -- "Sat, 28 Nov 2026 18:48:24 GMT"
theorem iso_of_ofIso? : ofIso? s = some e → iso e = s

-- Route.lean
segChar : Char → Bool                             -- c.isAlphanum || c == '-' || c == '_' || c == '.'
abbrev SafeSegment (s : String) : Prop := s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ s.toList.all segChar = true
structure Repo where owner : String; name : String; ok : SafeSegment owner ∧ SafeSegment name
Repo.parse? : String → Option Repo                -- Base.Text.splitStr '/' s must be exactly [owner, name]
structure Sha40 where text : String; ok : Speech.isSha text.toList = true     -- DecidableEq
Sha40.of? : String → Option Sha40;  Sha40.short : Sha40 → String              -- the first 7 characters
structure OwnedHead (owner : String) where pr : Pr; sha : Sha40               -- DecidableEq
OwnedHead.of? : (owner : String) → (pr : Pr) → (login : Option String) → (sha : String) → Option (OwnedHead owner)
  -- if login = some owner then (Sha40.of? sha).map (⟨pr, ·⟩) else none
theorem OwnedHead.of?_eq_some : OwnedHead.of? owner pr login sha = some h → login = some owner ∧ h.pr = pr ∧ h.sha.text = sha
inductive Route (owner : String)
  | main | runs | openPulls
  | closedIssuesSince (t : Epoch) | issueCommentsSince (t : Epoch) | reviewCommentsSince (t : Epoch)
  | checks (h : OwnedHead owner) | reviews (h : OwnedHead owner) | runsAt (h : OwnedHead owner)
  | pull (n : Pr)
Repo.api      : Repo → (rest : String) → String   -- s!"repos/{owner}/{name}/{rest}"
Route.path    : Repo → Route owner → String
Route.paged   : Route owner → Bool                -- false for main, runs, runsAt and pull
Route.headers : Route owner → Bool                -- true for main only
Route.argv    : Repo → Route owner → List String
  -- ["api"] ++ (paged: ["--paginate", "--slurp"]) ++ (headers: ["--include"]) ++ [path]
Route.about   : Route owner → Option Pr           -- checks, reviews, runsAt: h.pr; pull n: n; else none
Route.turn    : Route owner → Nat                 -- main 0, runs 1, openPulls 2, the three Since routes 3, per-head 4, pull 5
Plan.clock    : (owner : String) → Route owner    -- .main
Plan.fixed    : (owner : String) → (since : Epoch) → List (Route owner)
  -- [.runs, .openPulls, .closedIssuesSince since, .issueCommentsSince since, .reviewCommentsSince since]
Plan.perHead  : List (OwnedHead owner) → (due : OwnedHead owner → Bool) → List (Route owner)
  -- per head: [.checks h, .reviews h] ++ (if due h then [.runsAt h] else [])
theorem Plan.runsInTurnOrder :
  ((Plan.clock owner :: Plan.fixed owner since ++ Plan.perHead heads due).map Route.turn).Pairwise (· ≤ ·)
pathChar : Char → Bool                            -- segChar c, or one of / ? = & :

-- Observe/Posts.lean
inductive Author | own | outside;  Author.of : (owner : String) → Option String → Author
structure ClosedPull where number : Pr; author : Author; merged : Bool; closedAt : Epoch
inductive ItemKind | post (place : Place) | close | openPull
structure Refused where kind : ItemKind; id : Nat; thread : Option Pr; why : Excerpt
structure Reading (α : Type) where items : List α; refused : List Refused
inductive Item (α : Type) | read (a : α) | skipped | refused (r : Refused) | refusesAnswer (why : String)
inductive Posted | post (p : Said) | draft
Field.merged : Json → Except String Bool          -- .merged_at: null is false, a time is true
collect   : (one : String → Json → Item α) → Json → Except String (Reading α)
ownerPost : Place → (owner threadKey : String) → (fields : Nat → Pr → Json → Except String Posted)
            → (path : String) → Json → Item Said
issueComments, reviewComments, reviews : (owner : String) → Json → Except String (Reading Said)
closedPull  : (owner path : String) → Json → Item ClosedPull
closedPulls : (owner : String) → Json → Except String (Reading ClosedPull)

-- Observe/Pulls.lean
structure Names where items : List String;  Names.of : List String → Names   -- (DecideList.sortStrings xs).eraseDups
theorem Names.mem_of : x ∈ (Names.of xs).items ↔ x ∈ xs
structure OpenPull where number : Pr; login : Option String; author : Author; labels : Names; assignees : Names; head : String
  -- login is none for a pull whose `user` is null, so no owner's login equals it
inductive PullNow | open (p : OpenPull) | closed (c : ClosedPull)
structure CiRun where id : Nat; sha : String; status : String; created : Epoch
inductive Run | pending | done (conclusion : String);  Run.isDone : Run → Bool
inductive Listed | gate | prove | scorecard | coderabbit;  Listed.ofName? : String → Option Listed;  Listed.all
structure CheckRun where id : Nat; name : Option Listed; run : Run
structure HeadRead (owner : String) where
  head : OwnedHead owner; checks : Except Excerpt (List CheckRun)
  reviews : Except Excerpt (Reading Said); look : Option (Except Excerpt (List CiRun))
structure Fixed where
  serverNow : Epoch; runs : List CiRun; pulls : List OpenPull; closed : List ClosedPull
  main : String; posts : List Said; refused : List Refused
Plan.heads : (owner : String) → Fixed → List (OwnedHead owner)
  -- (fixed.pulls.filterMap fun p => OwnedHead.of? owner p.number p.login p.head).eraseDups
Field.arr, Field.sha, Field.names
openPullFields : (owner : String) → (number : Pr) → (who : Option String) → Json → Except String OpenPull
openPull   : (owner path : String) → Json → Item OpenPull
openPulls  : (owner : String) → Json → Except String (Reading OpenPull)
pullNow    : (owner : String) → Json → Except String PullNow
ciRuns     : Json → Except String (List CiRun)
mainSha    : Json → Except String String
checkRun   : Json → Except String CheckRun;  checkRuns : Json → Except String (List CheckRun)

-- Gh.lean, namespace MitosGate.Watch.Gh
structure Answer where date : Option Epoch; json : Json
stripCr    : List Char → List Char                -- drops one trailing CR
dateValue? : List Char → Option (List Char)       -- the value of a `Date:` line, name without regard to case, leading spaces dropped
frameChars : List Char → Except String (Epoch × List Char)
frame      : String → Except String (Epoch × String)

-- Watch.lean, namespace MitosGate.WatchAudit
predicates : List Name                            -- [``MitosGate.Watch.SafeSegment]
propArity? : Expr → MetaM (Option Nat)            -- how many arguments a type takes before it reaches Prop, after reduction
auditedStatements : CoreM (Array Name)

-- WatchCli.lean
structure TestArgs where owner repo since pr sha : Option String; words : List String
parseTest  : List String → TestArgs → Option TestArgs
routeLines : (route owner : String) → Option (String → Except String (List String))
read, argv : TestArgs → IO UInt32
routeOf?   : (owner : String) → TestArgs → Option (Route owner)
testOnly   : (verb : String) → List String → (TestArgs → IO UInt32) → IO UInt32
```

What each route asks for and what its reader does, as written and run on live answers:

| Route | argv after `api` | Reader | What it reads |
|---|---|---|---|
| `main` | `--include repos/<repo>/branches/main` | `Gh.frame`, then `mainSha` | the `Date` header as `serverNow`; `.commit.sha`, 40 hex digits |
| `runs` | `repos/<repo>/actions/workflows/ci.yml/runs?per_page=100` | `ciRuns` | one object; each of `.workflow_runs`: `id`, `head_sha`, `status`, `created_at`. A run that does not read refuses the answer. `total_count` is not read: one page of 100 is all the waiter asks for |
| `openPulls` | `--paginate --slurp repos/<repo>/pulls?state=open&per_page=100` | `openPulls` | pages of items: `number`, `user.login` (a null `user` reads no login, `none`, and the author `outside`), `head.sha`, `labels[].name`, `assignees[].login` |
| `closedIssuesSince t` | `--paginate --slurp repos/<repo>/issues?state=closed&sort=updated&direction=desc&since=<iso t>&per_page=100` | `closedPulls` | pages of items; an item with no `pull_request` key is an issue and is skipped; else `number`, `user.login`, `pull_request.merged_at`, `closed_at` |
| `issueCommentsSince t` | `--paginate --slurp repos/<repo>/issues/comments?since=<iso t>&per_page=100` | `issueComments` | as in P2-013 |
| `reviewCommentsSince t` | `--paginate --slurp repos/<repo>/pulls/comments?since=<iso t>&per_page=100` | `reviewComments` | as in P2-013 |
| `checks h` | `--paginate --slurp repos/<repo>/commits/<sha>/check-runs?per_page=100` | `checkRuns` | pages of `{total_count, check_runs}`; each run: `id`, `name` (through `Listed.ofName?`), `conclusion` (null is `pending`) |
| `reviews h` | `--paginate --slurp repos/<repo>/pulls/<pr>/reviews?per_page=100` | `reviews` | as in P2-013 |
| `runsAt h` | `repos/<repo>/actions/workflows/ci.yml/runs?head_sha=<sha>&per_page=5` | `ciRuns` | as `runs` |
| `pull n` | `repos/<repo>/pulls/<n>` | `pullNow` | one object: `state` `open` reads as an open-list item; `closed` reads `number`, `user.login`, `merged_at`, `closed_at` |

What a reader refuses, and at which level. `Item` names the four results of one item, and `collect` is the only place that turns them into a `Reading`:
- `refusesAnswer`: the whole answer is refused, and the poll fails for that route. A post item or an open-pull item whose `user` does not read, a post item of the owner whose `id` does not read, a close item or an open-pull item whose `number` does not read, a close item that is not an object, and an open pull of the owner that does not read (`Plan.heads` needs its head).
- `refused`: one `Refused` item, and the rest of the answer applies. Any other field of an owner post that does not read (`ItemKind.post`), a close item whose `user`, `pull_request.merged_at` or `closed_at` does not read (`ItemKind.close`, with the number as id and thread), and an open pull of another login that does not read (`ItemKind.openPull`).
- `skipped`: a post of another login, a `PENDING` review (`Posted.draft`), an issue on the closes route.
- `read`: the item.
- `checkRuns` refuses the whole answer when a page's `total_count` differs from the first page's, or when the pages together do not hold `total_count` runs. `ciRuns`, `mainSha` and `pullNow` have no item level: any field that does not read refuses the answer.
- An answer of pages with no page at all (`[]`) is refused: `gh api --paginate --slurp` gives at least one page.

`Gh.frame`, on the text of a `gh api --include` answer: it splits on LF and drops one trailing CR from each line; the first line that is then empty ends the headers; among the lines before it, exactly one must be a `Date:` line (name without regard to case), and its value, after leading spaces, must read through `ofHttpDate?`. The body is every byte after that empty line's LF, unchanged, CR bytes included. It refuses with fixed words: `no empty line ends the headers`, `no Date header` (missing or unreadable), `more than one Date header`. It does not read the status line: `gh`'s exit code says whether the call succeeded, and PR 8's `runRoute` reads it.

`ofHttpDate?` reads `<any word> DD Mon YYYY HH:MM:SS GMT` split on single spaces. The day name is not checked. The date must be a real one (`civilFromDays (Shadow.days y m d) = (y, m, d)`), with the hour below 24 and the minute and second below 60.

The two test-only arms, both refused with exit 2 and `watch <verb> is for tests only: it needs MITOS_WATCH_TEST=1` on stderr unless `MITOS_WATCH_TEST` is exactly `1`. A route is named as its constructor: `main`, `runs`, `openPulls`, `closedIssuesSince`, `issueCommentsSince`, `reviewCommentsSince`, `checks`, `reviews`, `runsAt`, `pull`. `gate/Main.lean` is not touched: its `watch` arm already passes every argument on, and its usage text does not list the test arms. The usage of both is the module doc of `WatchCli.lean`.

`mitos-gate watch read <route> --owner <login> <file>`:
- It runs the route's reader on the file and prints one line per item read, each through `oneLine`, in the order read, then one `refused <kind> <id>: <why>` line per refused item, and exits 0. The kinds are `issue comment`, `review comment`, `review`, `close` and `open pull`.
- The lines: `said id=<n> thread=<n> via=<no-key|null|app:<slug>> created=<UTC> updated=<UTC> state=<state|none> body=<excerpt>` (the three post routes); `closed number=<n> author=<own|outside> merged=<true|false> at=<UTC>` (`closedIssuesSince`, and a closed `pull`); `open number=<n> author=<own|outside> login=<JSON string, or null> head=<sha> labels=<JSON list> assignees=<JSON list>` (`openPulls`, and an open `pull`); `run id=<n> sha=<sha> status=<status> created=<UTC>` (`runs`, `runsAt`); `check id=<n> name=<gate|prove|scorecard-comment|CodeRabbit|unlisted> run=<pending|done:<conclusion>>` (`checks`).
- For `main` the file is the raw `--include` answer. It goes through `Gh.frame`, and the lines are `date <UTC>` and `main <sha>`.
- Exit 1, with nothing on stdout and one line on stderr through `ciLine`, `watch read: <route> is refused: <why>`: the whole answer is refused, or the file is not UTF-8 or not JSON. A file that cannot be opened prints `watch read: stopped on an I/O error: …` and exits 1.
- Exit 2: no `MITOS_WATCH_TEST=1`; an unknown route, a missing `--owner` or file (`usage: mitos-gate watch read <route> --owner <login> <file>`); an empty `--owner`; a flag that is unknown, repeated or has no value.

`mitos-gate watch argv <route> --repo <owner/name> --owner <login> [--since <UTC>] [--pr <n>] [--sha <sha>]`:
- It prints `Route.argv` of the route, one argument per line, and exits 0. The three `Since` routes need `--since` (read by `ofIso?`), `pull` needs `--pr`, and `checks`, `reviews` and `runsAt` need `--pr` and `--sha` (through `OwnedHead.of?` with the owner as the login).
- Exit 2: no `MITOS_WATCH_TEST=1`; a missing `--owner`, or a `--repo` that `Repo.parse?` refuses (`watch argv needs --owner <login> and --repo <owner/name>`); an unknown route, or a time, number or SHA that does not read (`watch argv: the route, or a flag it needs, does not read`); an empty `--owner`; a flag that is unknown, repeated or has no value.

`gate/watch-fetch.sh <owner/name> <login> <since> <dir>`, read only, REST through `gh api` only:
- It builds `mitos-gate`, refuses a `<dir>` that is not empty, and asks `watch argv` for each route's arguments, so every call is the one `Route.argv` makes. It holds no path of its own.
- It saves `main` as `<dir>/main.raw` (the raw bytes) and every other route as `<dir>/<route>.json`, each under `timeout -k 5 120` with stdin closed. `checks`, `runsAt` and `pull` read the first open pull request of `<login>` in the `openPulls` answer. `reviews` reads the first of `<login>`'s open pull requests that has a review, among the first ten, so the fact about reviews has items to show it.
- Each saved answer goes through `watch read`. It prints `<route>: <n> read, <m> refused` per route on stdout, then four lines for the three facts: how many closed pull items carry `pull_request.merged_at`, how many items of each review route carry an app key, and how the header lines of `main.raw` end.
- A fact with no item to show it prints `<route>: unconfirmed: 0 items` in place of its line. A fact that an item contradicts prints its line, then `watch-fetch: <route>: not as the readers assume` on stderr.
- Exit 1: a read failed (no file is left, one line on stderr), a reader refused its answer, `<login>` has no open pull request, or a fact is unconfirmed or does not hold. Exit 2: usage, a tool that is not installed, or an `<owner/name>`, `<login>` or `<since>` that `watch argv` refuses.

### statements

Word for word as they type-check, each `def Name : Prop` with `theorem name : Name` beside it. All 7 are proved. Three differ from `tasks/502-watch.md` in their text: IsoReadsBack (`e.seconds`), and HeadsComeFromOpenPulls and OutsidePullsAreNeverRead (`p.login = some owner`, review 1).

```
-- Watch/Time.lean
def IsoReadsBack : Prop :=
  ∀ e : Epoch, e.seconds < 4102444800 → ofIso? (iso e) = some e

-- Watch/Route.lean
def OnlyRestReads : Prop :=
  ∀ (owner : String) (repo : Repo) (r : Route owner),
    (r.argv repo).head? = some "api" ∧ (r.path repo).startsWith "repos/" = true ∧
    ∀ a ∈ r.argv repo, a = "api" ∨ a = "--paginate" ∨ a = "--slurp" ∨ a = "--include" ∨
      a = r.path repo

def SegmentsAreSafe : Prop :=
  ∀ (owner : String) (repo : Repo) (r : Route owner), (r.path repo).all pathChar = true

def PollCallsBounded : Prop :=
  ∀ (owner : String) (since : Epoch) (heads : List (OwnedHead owner)) due,
    (Plan.clock owner :: Plan.fixed owner since ++ Plan.perHead heads due).length ≤
      6 + 3 * heads.length

-- Watch/Observe/Pulls.lean
def NamesOfIgnoresOrderAndRepeats : Prop :=
  ∀ xs ys : List String, (∀ x, x ∈ xs ↔ x ∈ ys) → Names.of xs = Names.of ys

def HeadsComeFromOpenPulls : Prop :=
  ∀ (owner : String) (fixed : Fixed), ∀ h ∈ Plan.heads owner fixed,
    ∃ p ∈ fixed.pulls, p.number = h.pr ∧ p.login = some owner ∧ p.head = h.sha.text

def OutsidePullsAreNeverRead : Prop :=
  ∀ (owner : String) (fixed : Fixed) (due : OwnedHead owner → Bool) (r : Route owner) (n : Pr),
    r ∈ Plan.perHead (Plan.heads owner fixed) due → r.about = some n →
    ∃ p ∈ fixed.pulls, p.number = n ∧ p.login = some owner ∧
      ∃ h : OwnedHead owner, (r = .checks h ∨ r = .reviews h ∨ r = .runsAt h) ∧ p.head = h.sha.text
```

Each one checked against the written bodies:
- IsoReadsBack: proved, so the run-time fallback is not taken. Its only change from the sketch is `e.seconds <` for `e <`, because `Epoch` is a structure (P2-013, deferrals). How it is proved: one kernel check (`decide +kernel`) that for every day `z` below 47,482, which is every day before 2100, `Shadow.days (civilFromDays z) = z`, the year is in 1970 to 2099 and the month and day are below 100; three small kernel checks on `padChars` and on digits; then `omega` splits the 14-digit stamp back into its parts. The day check takes about 31 s of kernel time, and `Time.lean` takes 37 to 42 s to build (three runs, one machine, 4 CPUs). The bound 4102444800 is 2100-01-01T00:00:00Z. With the new `ofIso?` the converse holds by construction and is proved as the plain theorem `iso_of_ofIso?`.
- OnlyRestReads: proved, text unchanged. `String.startsWith` goes through `String.startsWith_string_iff`. It holds for the new `pull` route too. It is not vacuous: an `argv` with another flag, or a path outside `repos/`, fails it.
- SegmentsAreSafe: proved, text unchanged, through `String.all_bool_eq`. It needs the characters of `iso` (digits, `-`, `T`, `:`, `Z`), of a decimal `Nat` and of a 40-hex SHA, and `SafeSegment` of both repo parts. It tests characters only. Two things it does not say, which hold for the ten routes as written and which a later route that adds a literal must keep: no part of a path is a `gh` placeholder (`:owner`, `:repo`, `:branch`, which `gh api` rewrites; a `:` comes only from `iso`, between digits), and no segment between two `/` is `.` or `..` (`SafeSegment` refuses both for the two repo parts). A plain theorem for both is on the follow-up list (review 3).
- PollCallsBounded: proved, text unchanged. It counts the plan of one poll as this row has it. `Plan.heads` drops a head that the open list repeats, so with it the bound is per owned head. `Route.pull` is in no plan yet, so the bound does not count those reads (deferrals).
- NamesOfIgnoresOrderAndRepeats: proved, text unchanged. `sortStrings` gives a list sorted by `≤` with the same members, `eraseDups` of it is sorted by `<` with the same members, and two such lists with the same members are equal. A constant `Names.of` would also satisfy it, so the plain theorem `Names.mem_of` says the other half: a name is in `Names.of xs` exactly when it is in `xs`.
- HeadsComeFromOpenPulls: proved. Its text changed in one place, `p.login = some owner` for `p.login = owner`, because `OpenPull.login` is now an `Option String` (review 1). With the login as a `String`, a pull whose `user` is null read the login `""`, and for the owner `""` it became an owned head while both statements still held. Now a pull with no user is no owner's head, and the statement says what its name says for every owner.
- OutsidePullsAreNeverRead: proved, with the same one change. Its premise `r.about = some n` holds for every route of `Plan.perHead`, so it is not vacuous. It speaks of `Plan.perHead` only: it says nothing of a `pull` read, which no plan makes yet (deferrals).

No statement is suspect, and none is weaker than in `tasks/502-watch.md`. The two whose text changed with the type of `login` are stronger for the empty owner and the same for every other.

### reuse

`tasks/502-watch.md` (reuse), as used: `Speech.stamp?` and `Speech.num` (the ISO form), `Shadow.days` and `Shadow.Stamp.seconds`, `Base.Text.split`, `splitStr`, `join`, `parseNat` and `parseNatStr`, `DecideList.sortStrings` (for `Names`), `Speech.isSha`, `Land.Pr`, `Util.oneLine` and `ciLine`, `Excerpt.of`, the `SnapshotCli` reader pattern, the audit pattern of `Snapshot.lean`, and the layout of `gate/snapshot-fetch.sh`. From Lean's own library, with no Mathlib: `String.startsWith_string_iff`, `String.all_bool_eq`, `String.toList_ofList`, `String.ofList_toList`, `Nat.toList_repr`, `Nat.isDigit_of_mem_toDigits`, `List.eraseDups_cons`, `List.mem_eraseDups`, `List.perm_ext_iff_of_nodup`, `List.Perm.eq_of_pairwise`, `List.Pairwise.sublist`, `List.pairwise_of_forall_mem_list`, `String.lt_irrefl`, `String.lt_asymm`, `String.le_trans`, `String.le_antisymm`, `String.not_lt`, `or_left_comm`.

### fixtures

Decide fixtures, all proved by `decide +kernel` and audited (33: 23 of the upgrade and 10 of the build):
- `Watch/Time.lean`, `Fixture` (17): `isoNow`, `isoEpoch`, `isoLeapDay`, `isoLastSecondOfNovember`, `isoFirstOfMarch` (on `isoChars`; the last two are month ends, review 2), `readNow`, `readRefusesMillis`, `readRefusesMonthThirteen`, `readRefusesFebruaryThirty`, `readRefusesSecondSixty`, `httpDateNow`, `httpDateRefusesAnotherZone`, `httpDateRefusesFebruaryThirty`, `httpDateRefusesAOneDigitDay`, `httpDateRefusesHourTwentyFour`, `httpDateRefusesMinuteSixty`, `httpDateRefusesSecondSixty` (the last four close two wrong versions that nothing caught, see wrong versions). The two `#guard_msgs` examples of P2-013 stay.
- `Watch/Route.lean`, `Fixture` (7): `mainAsksForTheHeaders`, `closesAreReadFromTheIssuesRoute`, `aHeadsChecksNameItsSha`, `aHeadsReviewsNameItsPull` (each an exact `argv`), `aRepoNameWithASlashIsRefused`, `aDotDotOwnerIsRefused` (on `Repo.parse?`), `aSlashIsNoSegmentChar` (on `segChar`).
- `Watch/Observe/Pulls.lean`, `Fixture` (4): `namesKeepACommaInsideAName` (#239), and three on `Plan.heads`: `aPullWithNoUserIsNobodysHead` (the owner `""` and a pull with no login give no head, review 1), `aPullOfAnotherLoginIsNotAHead`, `aPullOnTwoPagesIsOneHead` (review 6).
- `Watch/Gh.lean`, in the namespace `MitosGate.Watch.Fixture` (5): `frameKeepsTheBodysBytes` (a lower-case `date:` name, CR LF header lines, and a CR LF inside the body that stays), `frameRefusesNoDate`, `frameRefusesADateInTheBodyOnly`, `frameRefusesTwoDates`, `frameRefusesNoEmptyLine`. `Watch.lean` does not import `Gh`, so the build's audit does not read these five. The suite's audit file imports `MitosGate.Watch.Gh` and reads them (reshape, the audit).

File fixture `gate/watch-fixtures/routes/`: ten files, 82,859 bytes, from one run of `gate/watch-fetch.sh kitimark/mitos kitimark 2026-11-28T08:00:00Z <dir>` on 28 November 2026 at 20:03 UTC (live reads, the third read). Each answer is cut down to the keys its reader reads, and nothing else is edited. The raw answers stay out of the repository: `main.raw` holds headers of the account and the machine (`Github-Authentication-Token-Expiration`, `X-Github-Request-Id`, `X-Oauth-Client-Id`, `X-Oauth-Scopes`, `X-Accepted-*`, `X-Ratelimit-*`, `Etag`), and the cut keeps none of them. Before the files were added, a search of the cut files for a session link, a token (`ghp_` and the like, `github_pat_`, `Bearer`), a machine path (`/home/`, `/tmp/`), an email, a cookie and a request id found none; the suite repeats the search on every run.

What the capture holds: `runs` the first 10 of 100 runs (`total_count` 1696); `openPulls` 12 pulls of the owner on one page; `closedIssuesSince` 44 items, of which 19 are pull requests, all merged, and 25 are issues; `issueCommentsSince` 307 items on 4 pages, 148 of the owner (122 through the app `claude`, 26 with a null app key); `reviewCommentsSince` 20 items, 9 of the owner; `reviews` the 4 reviews of #631, 2 of the owner; `checks` the 10 check runs of #646's head (`gate` and `CodeRabbit` listed, 8 unlisted names, two runs not ended); `runsAt` one run; `pull` #646, open; `main.raw` the status line, two header lines, the empty line and the body.

| File | Read that gives it | Cut |
|---|---|---|
| `main.raw` | `main` | the status line, the `Content-Type` and `Date` lines with their CR LF bytes, one CR LF line, then the body cut with `jq -cj '{commit: {sha: .commit.sha}}'` (no newline at the end, as GitHub sends it) |
| `runs.json` | `runs` | `jq -c '{total_count, workflow_runs: [.workflow_runs[:10][] \| {id, head_sha, status, created_at}]}'` |
| `runsAt.json` | `runsAt` | the same without `[:10]` |
| `openPulls.json` | `openPulls` | `jq -c '[.[] \| [.[] \| {number, user: (.user \| if . == null then null else {login} end), head: {sha: .head.sha}, labels: [.labels[] \| {name}], assignees: [.assignees[] \| {login}]}]]'` |
| `closedIssuesSince.json` | `closedIssuesSince` | `jq -c '[.[] \| [.[] \| {number, user: (…as above…), closed_at} + (if has("pull_request") then {pull_request: {merged_at: .pull_request.merged_at}} else {} end)]]'` |
| `issueCommentsSince.json` | `issueCommentsSince` | P2-013's cut of `issue-comments.json` (`tasks/P2-013-watch-voice.md`, fixtures: an item of another login keeps `id` and `user` only), with `body: (.body \| if . == null then null else .[:200] end)` |
| `reviewCommentsSince.json` | `reviewCommentsSince` | P2-013's cut of `review-comments.json`, with the same body cut |
| `reviews.json` | `reviews` | P2-013's cut of `reviews.json`, with the same body cut, and `submitted_at` kept only where the item has it |
| `checks.json` | `checks` | `jq -c '[.[] \| {total_count, check_runs: [.check_runs[] \| {id, name, conclusion}]}]'` |
| `pull.json` | `pull` | `jq -c '{number, user: (…as above…), state, head: {sha: .head.sha}, labels: [.labels[] \| {name}], assignees: [.assignees[] \| {login}], merged_at, closed_at}'` |

In the table `\|` is a jq pipe. The main cut in full: `{ head -n 1 main.raw; grep -a -E '^(Content-Type|Date): ' main.raw; printf '\r\n'; sed -e '1,/^\r$/d' main.raw | jq -cj '{commit: {sha: .commit.sha}}'; }`. Each cut file reads to the same `watch read` lines as its raw answer (`runs` to its first 10): compared for all ten on the capture that is committed. The repository has no `.gitattributes` and no `core.autocrlf`, so git keeps the CR bytes.

What the suite checks on `routes/`:
- For each of the nine JSON files, `watch read` exits 0 with nothing on stderr, and its lines, without the `body=` part, are the lines a jq program in the suite gives from the same file. So no item is refused, and every field a reader reads but the body is checked against a second reading: ids, threads, the app key, times, states, authors, logins, heads, the sorted label and assignee names, check names and conclusions.
- `main.raw` reads as `date 2026-11-28T20:03:02Z` and `main eb093a367e8c7c0847796af30bdbd31eb69d5819`, the date worked out by hand from its `Date` header. Lines 2 and 3 are the `Content-Type` and `Date` headers and end in CR, line 4 is one CR, and three lines in all end in CR, which pins that the fixture kept its CR bytes and no other header.
- No file under `routes/` holds `claude.ai/code/` followed by more, `session_`, a GitHub token prefix, `Bearer `, `/home/`, `/tmp/` or an email shape. A new capture is checked the same way when it replaces this one.

What `gate/watch-test.sh` checks now, in 133 checks (43 from P2-013, 37 added at the upgrade, 53 added by the build). All but the `routes/` checks run on pages the suite writes itself:
- #617 items 11 to 14: words in the same second as an answer are hidden; a comment that two pages repeat is listed once; a review that is not `PENDING` and has no `submitted_at` is a refused item; `--owner`, `--issue-comments` and `--review-comments` given twice are usage errors. An answer with no page is refused.
- The guard: `watch read` and `watch argv` exit 2 without `MITOS_WATCH_TEST=1`, and `read` with `MITOS_WATCH_TEST=0`; an unknown route, `--owner` given twice and an empty `--owner` are usage errors.
- Row 4's reader cases: one bad owner item among good ones is a `refused` line and the rest is read, exit 0; the same item from another login is dropped; a review comment's app key reads as `no-key`; a file that is not UTF-8 refuses the answer; `checks` with a listed name, another name and a run that has not ended; a run with no `conclusion` key, a `total_count` its pages do not hold and a page with another `total_count` each refuse the answer; an outside open pull that does not read is a `refused` line while the owner's refuses the answer, as does the owner's pull with no `labels`; a pull with no `user` reads `login=null` and `author=outside`; closes (merged, closed without a merge, an issue skipped, no `merged_at` refused, and a close whose `user`, `closed_at` or `merged_at` does not read is a refused item, while one with no `number` refuses the answer); one review that does not read among good ones; `runs` and `runsAt`, and a run that does not read; `pull` open, merged, closed without a merge, closed with no `merged_at`, and another state.
- `main`: an answer written with `printf`, CR LF header lines and an LF status line, reads its date and SHA through `frame`; one without a `Date` header, one with two, and one whose SHA is not 40 hex digits are refused.
- `argv`: the exact arguments of each of the ten routes; refused are a `--repo` with a `..` part, eleven more repo names (`o/r/x`, `o/r?x`, `o/r#x`, `o/r x`, `o/r%2fx`, `o/r&x`, `o/r=x`, `o/r:x`, `o/.`, `/r`, `o`), a short SHA, a pull number or a SHA with a slash, a SHA with a letter outside hex, a negative pull number, a `Since` route with no `--since`, a time with an offset and 30 February.
- `routes/`: the twelve checks above.
- The audit (reshape, the audit): the 15 names; the four refused declarations of P2-013 plus five new ones (a statement and a predicate typed through another name for `Prop`, a predicate typed through another name for `Nat → Prop`, an inductive predicate, an opaque statement); and a copy of `Watch.lean` with an axiom planted after its imports does not elaborate.

### checks

Run by the build on the rebased tree, on a 4-CPU container, one `lake` command at a time: first on `main` at `3a14edb`, then again on `main` at `1cb59b0`, which added only plan and run-log files (the build, the import and lock checks, the lint test, the suite, the two script tests and the run log, with the same results). The upgrade ran the same commands on `main` at `fcb2113` with the results its run-log record gives.

The PR owner ran every command again after the `/no-comments` pass, on the same container: first on `main` at `1cb59b0`, then after a rebase onto `main` at `f966e9b`, which changed no Watch file, no fixture and no line of the suite. The results are the same, except the counts that `main` moved: 723 build jobs for 719, and 374 run-log files with 433 records for 368 with 427. The table has the numbers of the last run.

| Command | Result |
|---|---|
| `lake build` | exit 0, `Build completed successfully (723 jobs)`; 10 min 4 s after the rebase onto `3a14edb`, which rebuilt `Land` and all that imports it, and 55 s after the rebase onto `f966e9b`; `Time.lean` alone takes 42 s, of which the kernel check behind IsoReadsBack is about 31 s |
| `lake exe mitos-gate imports` | `0 import violation(s) in core/ and gate/` |
| `lake exe mitos-gate lock --check` | `statements.lock up to date (248 declarations)` |
| `lake exe mitos-lint-test` | exit 0, `all 269 cases behave as expected`, 17 to 21 s |
| `bash gate/watch-test.sh` | `133 passed, 0 failed`, 21 to 24 s on a built tree |
| `shellcheck -x gate/watch-test.sh gate/watch-fetch.sh` | no finding, exit 0 |
| `python3 -I .github/scripts/gate-tests.test.py` | `Ran 11 tests`, `OK` |
| `bash .claude/scripts/plan-tasks.test.sh` | exit 0 |
| `lake exe mitos-gate runlog --head ops/runs` | `run log OK: 374 file(s), 433 record(s), one per (task, role, attempt)`; with `--base` set to the merge base's `ops/runs`, as CI runs it, 372 files are compared and the result is the same |
| `git diff --name-status --no-renames origin/main...HEAD -- ops/runs ':!ops/runs/README.md'` | two `A` lines, the planner's record and the builder's |
| `bash gate/watch-fetch.sh kitimark/mitos kitimark 2026-11-28T08:00:00Z <dir>` | exit 0, four runs (16 s, 13 s, the capture, and the PR owner's at 21:30 UTC in 13 s); the output is under live reads. With `<since>` at the time of the run: two `unconfirmed: 0 items` lines, exit 1 |
| `MITOS_WATCH_TEST=1 lake exe mitos-gate watch read checks --owner kitimark gate/watch-fixtures/routes/checks.json` | exit 0, ten `check` lines, such as `check id=141097135148 name=gate run=pending`. Without the variable: `watch read is for tests only: it needs MITOS_WATCH_TEST=1`, exit 2 |
| the audit on three scratch files, removed after the run | the 15 names with nothing planted; `MitosGate.Watch.plantedSorry depends on the axiom sorryAx` for a theorem proved by `sorry`; `the statement MitosGate.Watch.Planted has no theorem` for a statement typed through `abbrev Claim := Prop` |
| the suite against 70 wrong versions | each one fails the build or the suite, in the build's run and in the PR owner's (wrong versions) |
| `lake exe mitos-gate cheats` | cannot pass here, exit 1 in 14 s: `bwrap` is not installed. Of 112 runs of 56 cases, 48 are rejected before the sandbox (4 at gate 0, 31 at gate 1, 13 at gate 6). The other 64 give `NO-JUDGMENT@2`, so 47 cases show `FAIL`, and 111 lines of the output carry `NO-JUDGMENT@2` (64 run lines and 47 table rows). Each of those 64 logs holds `GATE 2 sandbox build: FAIL — no judgment` and ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` The corpus runs in CI |
| `cd core && lake check` | cannot run here, exit 2: ``error: `lake check` needs `bwrap` to sandbox the code it checks, and it was not found.`` The row changes no file under `core/` |
| `cd core && lake comparator --paranoid` | cannot run here, exit 2: ``error: `lake comparator` needs `bwrap` to sandbox the code it checks, and it was not found.`` `mitos-gate accept` was not run: its gate 2 is the same sandbox step |

### wrong versions

The suite and the build against 70 wrong versions, each made alone in the worktree, built, tested and put back: 19 fail `lake build` (a decide fixture or a proof no longer holds) and 51 fail `gate/watch-test.sh`. On the first pass three were caught by nothing, and five one-line fixtures now catch them: `segChar` with a slash (`aSlashIsNoSegmentChar`; `Repo.parse?` splits on the slash first, so no call reached the gap), a one-digit day in the `Date` header (`httpDateRefusesAOneDigitDay`) and hour 24 (`httpDateRefusesHourTwentyFour`, with `httpDateRefusesMinuteSixty` and `httpDateRefusesSecondSixty` beside it).

The PR owner ran all 70 again after the `/no-comments` pass, on `main` at `1cb59b0`, with the same runner: again 19 fail `lake build` and 51 fail the suite, in 30 minutes, and the build and the suite pass after the last one is put back. Each of the 19 fails at a decide fixture or at a proof, not at a wrong version that does not type-check. The later rebase onto `f966e9b` changed no Watch file, no fixture and no line of the suite.

| Wrong versions | What catches each |
|---|---|
| Routes (9): `segChar` lets a slash or a question mark through; `Repo.parse?` keeps the first two of three parts; `SafeSegment` lets `..` through; `openPulls` not paged; `reviews`, `pull` and `runsAt` with another path; every route asks for the headers | the Route fixtures (5 at the build) and the suite's `argv` table and repo names (4) |
| Heads (2): `Plan.heads` keeps a repeated pull; `OwnedHead.of?` reads no login as the empty login | the build: `aPullOnTwoPagesIsOneHead` with the proof of HeadsComeFromOpenPulls, and `OwnedHead.of?_eq_some` |
| Time (6): `ofIso?` without the read-back test; `ofHttpDate?` with any zone, without the date test, with a one-digit day, with hour 24; `civilFromDays` one day early | the build: the Time fixtures, and `isoReadsBack` and `daysReadBack` |
| Readers that take a missing key (6): `merged_at`, the app key, `submitted_at`, `labels`, `conclusion`, a run's `created_at` | the suite, one or two cases each |
| Readers at the wrong level or with the wrong rule (16): a close or an outside open pull that refuses the answer; the owner's open pull as a refused item; `collect` that refuses the answer for one refused item; `checkRuns` without either count; an issue that refuses the closes answer; every author the owner; a review comment with a null key; another login's post read; a pending review read; `mainSha` with any string; an answer with no page read as empty; a null user's login kept as the empty text; a closed pull's author read from nothing; any other state read as closed | the suite; the null user's login by the case with `login=null` |
| `frame` (5): keeps the CR of a line; takes the first of two `Date` headers; reads a `Date` line of the body; reads the header name with its case; drops the CR bytes of the body | the build: the five `Gh` fixtures |
| The command (8): the test arms without the variable or with any value of it; `--owner` twice or empty on a test arm; `--owner`, `--issue-comments` and `--review-comments` twice on `unanswered`; `read` that prints no refused item | the suite |
| `Voice.lean`, changed only for the run (4, #617 items 11 and 12): `≤` in the tie, alone and with the statement's premise changed to match; `unansweredIn` without `eraseDups`, alone and with its proof | the first by the build (`typedWordsAreListedUntilAnswered`), the other three by the suite |
| The audit (9, #617 items 1 and 15): no `#eval` line; the written type only, and each half of that alone; no inductive types; no opaque constants; any predicate, any axiom, or a statement with no theorem let through | the suite, one to four cases each |
| The fixture folder (5): `main.raw` without its CR bytes or with a third header; an owner comment without `created_at`; a closed pull without `merged_at`; a session link in a body | the suite's `routes/` checks |

### live reads

Three real reads of `kitimark/mitos` on 28 November 2026. The first, at 18:48 UTC, used hand-written `gh api` calls with wide windows. The second, at 19:29 UTC, and the third, at 20:03 UTC, were `gate/watch-fetch.sh`, so their calls are `Route.argv`'s. The three facts the design waited on all hold, and no reader changed after any read.

1. `pull_request.merged_at` on the issues route. Of the closed items the issues route listed since 1 November, 231 are pull requests, and all 231 carry `pull_request.merged_at`: 216 a time, 15 null. A null one is a pull request closed without a merge, such as #465. #618 reads `merged_at: 2026-11-28T18:40:52Z`. The same answer holds issues too (24 of 40 items in a one-day window), and they have no `pull_request` key.
2. No app key on both review routes. Of 1,457 review comments since 1 November (796 by `coderabbitai[bot]`, 159 by `cursor[bot]`, 502 by `kitimark`), none has the key `performed_via_github_app`. Of the 12 reviews of #583, none has it. Of 241 issue comments in a one-day window, all 241 have it.
3. The `Date` header framing of `gh api --include repos/kitimark/mitos/branches/main`. The status line `HTTP/1.1 200 OK` ends in LF only. Then come 28 header lines, each `Name: value` ending in CR LF, with the names capitalised and in name order, `Date: Sat, 28 Nov 2026 18:48:24 GMT` among them. Then one empty CR LF line. Then the body, one line of JSON with no CR, no LF and no newline at its end. No second header block comes before it.

Other shapes seen: `runs` and `runsAt` answer one object, `{total_count, workflow_runs}`, and `runs` had `total_count` 1679 beside 100 runs; `checks` answers pages of `{total_count, check_runs}`; the open list held 12 pulls in one page.

The second read printed `reviews: 0 items, 0 with an app key` and exited 0, because the first open pull request had no review: the script could not show that fact, and a hand call for #583 had to (review 7). The script now reads `reviews` from the first open pull request that has one, prints `<route>: unconfirmed: 0 items` for a fact with no item, and exits 1 then.

The output of the third read, `bash gate/watch-fetch.sh kitimark/mitos kitimark 2026-11-28T08:00:00Z <dir>`, exit 0 in 16 s. It is the capture under `gate/watch-fixtures/routes/`, and the model for the PR body (the PR owner runs it again; a run for the PR body prints no `unconfirmed` line and exits 0):

```
main: 2 read, 0 refused
runs: 100 read, 0 refused
openPulls: 12 read, 0 refused
closedIssuesSince: 19 read, 0 refused
issueCommentsSince: 148 read, 0 refused
reviewCommentsSince: 9 read, 0 refused
checks: 10 read, 0 refused
reviews: 2 read, 0 refused
runsAt: 1 read, 0 refused
pull: 1 read, 0 refused
closedIssuesSince: 19 pull requests, 19 with pull_request.merged_at
reviewCommentsSince: 20 items, 0 with an app key
reviews: 4 items, 0 with an app key
main: the status line ends in LF, 28 header lines end in CR LF and 0 do not, then one empty CR LF line
```

The reviews are those of #631, the ninth of the owner's open pull requests in the answer: the eight before it had none. A fourth run, with `<since>` set to the time of the run, shows the other exit: the two `Since` facts print `closedIssuesSince: unconfirmed: 0 items` and `reviewCommentsSince: unconfirmed: 0 items`, and the script exits 1.

The PR owner's run for the PR body, with the same arguments, on 28 November at 21:30 UTC: exit 0 in 13 s, and no `unconfirmed` line. `checks`, `runsAt` and `pull` read #646, and `reviews` read #631, the sixth of the owner's seven open pull requests:

```
main: 2 read, 0 refused
runs: 100 read, 0 refused
openPulls: 7 read, 0 refused
closedIssuesSince: 24 read, 0 refused
issueCommentsSince: 187 read, 0 refused
reviewCommentsSince: 9 read, 0 refused
checks: 11 read, 0 refused
reviews: 2 read, 0 refused
runsAt: 1 read, 0 refused
pull: 1 read, 0 refused
closedIssuesSince: 24 pull requests, 24 with pull_request.merged_at
reviewCommentsSince: 20 items, 0 with an app key
reviews: 4 items, 0 with an app key
main: the status line ends in LF, 28 header lines end in CR LF and 0 do not, then one empty CR LF line
```

### budget

The upgrade proved the 7 statements and 23 fixtures and wrote the readers, the two arms, the fetch script and 37 suite checks. It set the rest of the row at 25 iterations · 2h wall · 1M tokens, a hard stop as `docs/process.md` says. The build then used about 20 iterations and under 2 hours for the reviewers' findings, the fixture folder, 53 suite checks and the wrong versions (its run-log record). What is left is the PR, CI and the bot's threads. `tasks/502-watch.md` had 70 · 4h · 3M for the whole row, with 20 iterations for IsoReadsBack, which is done.

### cut_line

Row 4 of `tasks/502-watch/PR-SEQUENCE.md`. In: `Time`'s other half, `Route`, every reader, `Gh.Answer` and `Gh.frame`, the two test arms, the fetch script, the route fixtures, the audit fix. Out, for later rows: `Plan.due` and the level view (P2-017), `Shared.step`, the feed and which pulls get a `pull` read (P2-018), the `gh` process `runRoute` and `wait` (PR 8). Declared here and first used later: `Gh.Answer`, `HeadRead`, `Fixed`, `Run.isDone`, `Listed.all`, `Sha40.short`, `Route.pull` with `pullNow` and `PullNow`.

### deferrals

Taken from `tasks/502-watch.md` (deferrals) into this row, as it assigns them:
- The reviews reader's refused items join the feed as `Refused`: `HeadRead.reviews` holds a `Reading Said`, and the suite's case with one unreadable review among good ones pins the reader. P2-018 puts them in the feed.
- The `pulls/N` read: `Route.pull`, its reader `pullNow` and `PullNow` are here, because P2-018's files hold neither `Route.lean` nor `Observe`. Which pulls get the read, in which turn and under which bound is P2-018's. `Route.turn` puts `pull` last (5), after the per-head routes.
- An unreadable outside open-pull item is skipped and told: `ItemKind.openPull`, and `openPulls` gives a `Reading OpenPull`. P2-018 tells it; P2-020 words it.

Moved from this row to a later one. This file cannot edit those rows' task files, so the root adds each line to its issue:
- To P2-018 (#567): `PollCallsBounded` counts no `pull` read, because no plan makes one yet. The row that plans those reads states their bound, or restates `PollCallsBounded` over the plan it writes, which is a statement change for the owner. It also decides whether a pull of another login gets the read: `OutsidePullsAreNeverRead` speaks of `Plan.perHead` only.
- To P2-018 (#567): `Fixed.refused` and `HeadRead.reviews` now carry `Refused` items of three kinds (`post`, `close`, `openPull`). `EntryKey := … | refused kind id` already keys them.
- To PR 8 (`wait`'s flags): an empty `--owner` must be a usage error on every verb, as it is on `unanswered`, `read` and `argv`. No head depends on that guard any more: a pull whose `user` is null has no login, so no owner owns it, the empty one included (review 1).
- To PR 8 (`runRoute`): `Gh.frame` does not read the status line, so the call's success comes from `gh`'s exit code.
- To P2-017 (#566), unchanged from P2-013: the local clock's type and the name of `Epoch`. `Fixed.serverNow` stays an `Epoch`.

### owner_decisions

Default 4 (placement in `gate/`). Nothing in this row waits on the owner. Three things are the owner's to judge when they read the PR, and the PR body opens with them: the `argv` arm, which the plan row does not name (deviations; the fallback is literal paths in the fetch script); the stricter `ofIso?`, which changes what merged P2-013 code does with a time out of range (reshape, the inputs); and the text of two statements, `p.login = some owner` (statements, review 1).

### reshape

The four inputs of the `/no-comments` pass over the sketch at 588dc1a (`tasks/502-watch/REVIEW-LOG.md`, Amendment 1), each settled inside `touches`.

1. `OwnedHead`: the public constructor, and `login` that repeats `owner`.
   - Ruling: drop `login` and `mine`. An `OwnedHead owner` is a pull number and a `Sha40`, indexed by the owner. A private constructor would not help: every later module that pattern-matches on a head would need a second way in, and the structure would still not say which pull the head came from.
   - The code now: `structure OwnedHead (owner : String) where pr : Pr; sha : Sha40`. `OwnedHead.of?` keeps the login test, on an `Option String` (review 1), and `OwnedHead.of?_eq_some` says what a made head came from. What the type cannot say is said by the two statements over `Plan.heads`: every head of the plan is an open pull whose login is the owner's, at that SHA.
   - Deferred: nothing.
2. `Route.closedSince` reads the issues route.
   - Ruling and code: `Route.closedIssuesSince`. The fixture `closesAreReadFromTheIssuesRoute` pins its argv.
   - Deferred: nothing. Later sketches that write `.closedSince` take the new name at their upgrade.
3. `Plan.fixed` and `Plan.clock`: two orders that exist only as list order.
   - Ruling: `Route.turn : Route owner → Nat` gives each route its turn, and the plain theorem `Plan.runsInTurnOrder` proves that the whole plan of a poll runs in turn order. A reordered list no longer builds. Separate phase types would change the text of `PollCallsBounded`, which this does not.
   - The orders, and why each matters: `main` first (0), because its `Date` is `serverNow`, the time the `since` of the next poll is cut from, so it must not be later than any other read. `runs` (1) before `openPulls` (2), because a run on a head pushed between the two reads is then at worst missing, never read as stale against a head the poll has not seen; the bash watcher fixed the same order (`fetch_runs_before_heads`). `openPulls` (2) before the three `Since` routes (3), because a pull closed between the two reads is then in both answers, never in neither. The per-head routes (4) follow the open list they come from.
   - Deferred: nothing.
4. `civil`.
   - Ruling and code: `civilFromDays`, the inverse of `Shadow.days`. The proof of IsoReadsBack states that inverse for every day before 2100.
   - Deferred: nothing.

The inputs deferred to this row by P2-013 (issue #565's comment; #617, items 1, 2 and 11 to 16):

- The audit (#617, items 1 and 15; #565).
  - Ruling: the audit reduces a type before it tests it, and reads `inductive` and `opaque` constants as well as definitions. `propArity?` runs `Meta.forallTelescopeReducing` on the type and `Meta.whnfD` on what is left, and gives how many arguments stand before `Prop`. With none, the constant is a statement and needs a theorem of its type. With some, it must be named in `predicates`. `predicates` is `[SafeSegment]`.
  - Shown on 13 scratch files: the 15 names with nothing planted; a statement typed through `abbrev Claim := Prop` is refused without a theorem and listed with one; a predicate typed that way, a predicate typed `abbrev Pred := Nat → Prop`, an inductive predicate, an `inductive … : Prop`, a `structure … : Prop` and an `opaque … : Prop` are each refused; the four cases of P2-013 still are. Five of the new shapes are suite cases; the build added the fifth, a predicate typed through another name for `Nat → Prop`, which only the reducing telescope sees.
  - Item 15, that removing the `#eval` line stops the build's audit: the suite elaborates a copy of `Watch.lean` with `axiom MitosGate.Watch.planted : False` after its imports and expects the audit's one error. With the `#eval` line removed the copy elaborates, and the check fails. Tried both ways.
  - `Gh.lean` is outside `Watch.lean`'s imports, as designed, so the build's audit does not read it. The suite's audit file imports `MitosGate.Watch.Gh` too, which reads its five fixtures and any theorem a later row adds there.
- A named type for one item's result in `collect` (#617, item 2; #565).
  - Ruling: two types. `Item α` is what a reader says about one item (`read`, `skipped`, `refused`, `refusesAnswer`), and `Posted` is what a post route's field reader gives (`post`, or `draft` for a pending review). `collect` takes one function from an item to an `Item α` and holds no rule of its own. Every reader of items goes through it: the three post routes through `ownerPost`, closes through `closedPull`, open pulls through `openPull`.
- IsoReadsBack over `e.seconds` (#565): done, see statements.
- `SafeSegment` in `predicates` (#565): done. It is over `s.toList.all`, not `String.all`, because the kernel does not reduce `String.all` and the fixtures need it decided. `Repo.parse?` splits with `Base.Text.splitStr` for the same reason.
- #617, items 11 to 14: four suite cases, see fixtures. `Voice.lean` is outside `touches`, so the tie is pinned in the suite, not by a decide fixture.
- #617, item 16, the ranges of a time.
  - Ruling: bound them. `ofIso?` now gives a time only for a text that `isoChars` gives back, so month 13, 30 February, hour 24, second 60 and a year before 1970 are refused. `iso_of_ofIso?` proves that every text it reads is the canonical one. `ofHttpDate?` checks its date the same way. GitHub sends no such time, so no live answer reads differently: the `posts-336` cases and the live reads are unchanged. A reader that meets one now refuses the item, where P2-013's read it as a wrong time.

The `/no-comments` pass over this row's own diff ran before the first push, at the build's commit `f695bcf`. It deleted no comment and trimmed 1: the header of `gate/watch-fetch.sh` lost two sentences on how the script works. No code token changed: with the comment lines stripped from both sides, the script's 121 other lines are the same, and the pass touched no other file. Two comments stay. One is that header, the script's contract: its usage, files, output lines and exit codes. The other is the usage text of `read` and `argv` in `WatchCli.lean`, the commands' contract. The doc comment on `reviews` in `Observe/Posts.lean` is `main`'s, moved with its function. The pass raised no flag, so no reshape line is added here.

### review

Two reviewers read the upgrade's commit before the build. Two of their thirteen findings are blocking, and both are fixed. What the build did with each:
1. Blocking: for the owner `""`, `Plan.heads` made an owned head of a pull whose `user` is null, and both statements still held. Real. Fixed in the type, the reviewer's first fix: `OpenPull.login` is an `Option String`, `OwnedHead.of?` tests `login = some owner`, and the two statements read `p.login = some owner` (statements, deviations). Pinned by `aPullWithNoUserIsNobodysHead`, by the suite's case of a pull with no user (`login=null`, `author=outside`), and by the two test arms refusing an empty `--owner`.
2. IsoReadsBack does not pin that `iso` prints a real calendar date. Real, and the code is right. Not a one-line fix. Two one-line fixtures on month ends are added, `isoLastSecondOfNovember` and `isoFirstOfMarch`. The full pin, month 1 to 12 and day 1 to the month's length in `daysReadBack`, is on the follow-up list.
3. SegmentsAreSafe tests characters only. Real, and no current route is affected. The gloss of the statement now names the two facts it does not cover. The plain theorem is on the follow-up list.
4. NamesOfIgnoresOrderAndRepeats also holds for a constant `Names.of`. Fixed: the public theorem `Names.mem_of`, which the proof uses.
5. `ofHttpDate?` does not read the day name. Real, and not a one-line fix: on the follow-up list. The contract above already says the day name is not checked.
6. `Plan.heads` kept a pull that two pages repeat. Fixed: it ends in `eraseDups`, with `aPullOnTwoPagesIsOneHead`.
7. Blocking: `gate/watch-fetch.sh` printed a count of 0 items as a result and exited 0, so it could not confirm the facts row 4 asks it to confirm. Real. Fixed: `reviews` comes from the first open pull request that has a review, a fact with no item prints `unconfirmed: 0 items`, and the script then exits 1, as it does when an item contradicts a fact. Both exits are shown by real runs (live reads).
8. This file said two things about a close item whose `user` does not read. Fixed above ("What a reader refuses"), and the suite has the case: a refused item, exit 0.
9. No box for the wrong versions. Added under Done when, and the run is under wrong versions.
10. No step checked the captures for secrets. The cut files were searched before they were added, and the suite repeats the search (fixtures).
11. Two wording errors in Context. Fixed.
12. The `docs/process.md` row for `gate/watch-test.sh` does not name the new checks. No change here: the file is the owner's, and outside `touches`. The row was read again and is still true. Its wider wording is on the follow-up list, for PR 15 or a rules PR.
13. The `argv` arm and the stricter `ofIso?` are outside the plan row's wording. Kept, as the reviewer says. They are under owner_decisions, and the PR body opens with them.

The PR's follow-up issue is [#687](https://github.com/kitimark/mitos/issues/687). It holds the findings that are real, minor and more than one line: the calendar pin in `daysReadBack` (2), the plain theorem on `:` and on `.` and `..` segments (3), the day name in `ofHttpDate?` (5), and the wording of the `docs/process.md` row (12).

### deviations

From `tasks/502-watch.md` and the files under `tasks/502-watch/`, which this row must not edit. Each line there that is now wrong for this row:
- `OwnedHead owner := {pr, login, sha : Sha40, mine : login = owner}` (types) and the sketch: now `{pr, sha}`. Reason: reshape 1.
- `Route owner := runs | openPulls | closedSince t | main | …` (types): `closedSince` is `closedIssuesSince`, and there is a tenth route, `pull n`. Reasons: reshape 2, and the `pulls/N` deferral that `tasks/502-watch.md` gives to PR 4.
- `HeadsComeFromOpenPulls` and `OutsidePullsAreNeverRead` (statements) and the sketch read `p.login = owner`: they now read `p.login = some owner`, and `OpenPull.login` is an `Option String`, `none` for a pull whose `user` is null. `OwnedHead.of?` takes that option. Reason: review 1. With a `String` login the empty owner owned every pull with no user, and both statements still held.
- `Plan.heads` in the sketch is the `filterMap` alone: it now ends in `eraseDups`, so a pull that the open list's pages repeat is read once. Reason: review 6.
- `ItemKind := post place | close` (types): a third kind, `openPull`. `openPulls` gives `Except String (Reading OpenPull)`, where the sketch has `Except String (List OpenPull)`. Reason: the deferral on an unreadable outside open pull.
- `HeadRead.reviews : Except Excerpt (List Said)` in the sketch: now `Except Excerpt (Reading Said)`. Reason: the deferral on refused reviews.
- "Refusals that still fail the poll: … any open-pull or run item the reader cannot read" (deferrals): an open pull of another login that does not read no longer fails the poll. An open pull of the owner's still does, and so does a run item.
- `civil` in the sketch: `civilFromDays`. Reason: reshape 4.
- `IsoReadsBack` over `e < 4102444800`: over `e.seconds`. "EXPENSIVE: Hinnant's inverse" stays true in build time, about 31 s of kernel time; the proof is a bounded check and arithmetic, with no fallback.
- `ofIso?` is `(Speech.stamp? s.toList).map ofStamp` on `main`: now it also asks that the text reads back. Reason: #617, item 16.
- `SafeSegment … s.all segChar` and `s.splitOn "/"` in the sketch: `s.toList.all segChar` and `Base.Text.splitStr '/' s`. Reason: the kernel reduces neither `String.all` nor `String.splitOn` (P2-013, checks).
- The sketch has `Answer` and `frame` in the namespace `MitosGate.Watch`: they are in `MitosGate.Watch.Gh`, so their names are `Gh.Answer` and `Gh.frame`, as `tasks/502-watch.md` writes them. `frame` also refuses a second `Date` header, which the design does not mention.
- `WatchCli.lean` gets a second test-only arm, `watch argv`, that neither `tasks/502-watch.md` nor row 4's Files column names. Reason: without it `gate/watch-fetch.sh` would hold its own copy of every path, and "one real read of each route" would prove the script's strings, not `Route.argv`. With it the script holds no path. It is guarded as `read` is, and it is 35 lines. If the owner does not want the arm, the script takes the ten paths as literals and the Route fixtures stay the only tie.
- "`read` and `replay` stay refused without `MITOS_WATCH_TEST=1`" (notes by module): `argv` too.
- The audit: "tests the written type" no longer holds, `predicates` is not empty, and the suite's audit file imports `Gh`. Reason: reshape, the audit.
- Not in the sketch, whose readers were stubs: `Item`, `Posted`, `ownerPost`, `closedPull`, `openPullFields`, `openPull`, `checkRun`, `Field.merged`, `Field.arr`, `Field.sha`, `Field.names`, `PullNow`, `pullNow`, `Route.turn`, `Plan.runsInTurnOrder`, `stripCr`, `dateValue?`, `frameChars`, `propArity?`, and in `WatchCli.lean` the line writers and `TestArgs`.
- The Time fixtures are 17 where the design lists 7, the Route fixtures are 7 where it lists none, `Observe/Pulls` has 4 where it lists 1, and `Gh` has 5 where `frame` was "tested, not proved". The readers stay tested, not proved.
- `gate/watch-fetch.sh` in the design only saves and reads the answers. It also exits 1 when a fact has no item to show it or an item contradicts it, and it looks through the owner's first ten open pull requests for one with a review. Reason: review 7.
- `gate/watch-fixtures/routes/` in the design holds "edited copies" beside the captures. Here the folder holds only the ten cut captures, and every edited case is a page the suite writes itself, as P2-013's refusal cases are. Reason: an edited copy of a 69 KB capture hides its one changed item.

### a later Mathlib refactor

`gate/` may not import Mathlib on `main` (`docs/process.md`, the check matrix: gate imports only `Init`, `Std`, `Lean`, `MitosGate`; #369 is not merged). So each fact below is a small private lemma, named for what it says. If `gate/` gets Mathlib, these go:

| Lemma (file) | What replaces it |
|---|---|
| `mem_insertLine`, `mem_sortStrings`, `insertLine_sorted`, `sortStrings_sorted` (`Observe/Pulls.lean`) | `List.insertionSort` with `List.perm_insertionSort` and `List.sorted_insertionSort`, once `DecideList.sortStrings` is stated as that sort |
| `Names.mem_of` (`Observe/Pulls.lean`) | `List.mem_dedup` with `List.mem_insertionSort` (through `List.Perm.mem_iff`), one `simp` line |
| `eraseDups_strictly_sorted` (`Observe/Pulls.lean`) | `List.Sorted.dedup`, or `List.nodup_dedup` with `List.dedup_sublist`, after `eraseDups` is shown to be `dedup` |
| the last step of `namesOfIgnoresOrderAndRepeats` | `List.eq_of_perm_of_sorted`; today it is the core `List.Perm.eq_of_pairwise` |
| `pathChar_of_isDigit`, `all_pathChar_toDigits`, `all_pathChar_repr`, `all_pathChar_padChars` (`Route.lean`) | the `Nat.toDigits` and `Nat.digits` lemmas (`Nat.toDigits_lt_base`-style facts on each digit) |
| `padTwoBelow100`, `padFourOfAYear`, `padChars_two`, `padChars_four`, `digitCharReads`, `num_digitChar` (`Time.lean`) | `Nat.digits` and `Nat.ofDigits` (`Nat.ofDigits_digits`), which give the round trip of a padded decimal without a bounded check |
| `seconds_of_parts` (`Time.lean`) | `Nat.ofDigits` in base 100, or `Nat.div_add_mod` with `ring_nf` and `omega` in one step each |
| `daysReadBack`, `civilFromDays_reads` (`Time.lean`) | nothing in Mathlib: it has no civil-date arithmetic. A proof of Hinnant's inverse by `omega` over the era would lift the 2100 bound and the 31 s |

## Done when
- [x] row 4's Check column in `tasks/502-watch/PR-SEQUENCE.md` holds, and all `checks` pass locally, except `cheats`, which cannot run where `bwrap` is missing (Design, checks, has the error text)
- [x] `gate/watch-fixtures/routes/` holds the ten cut captures, and the suite reads each one
- [x] the suite or the build fails on each wrong version tried one at a time (Design, wrong versions: 70, among them the `≤` tie, no `eraseDups`, `submitted_at` read as 0, the repeated flags, the `#eval` line removed, `ofIso?` without the read-back test, `collect` that refuses the whole answer for one bad owner item, and `frame` without the second-`Date` refusal)
- [x] one real run of `gate/watch-fetch.sh` is in the PR body, and it prints no `unconfirmed` line (live reads, the run at 21:30 UTC)
- [ ] `cheats` passes in CI, and the PR body carries the local error text
- [x] no `sorry`, no new axioms: `Watch.lean`'s audit ran and found a theorem for every statement, and `gate/watch-test.sh` shows the 15 names and the refused declarations
- [x] run-log records written: the upgrade's (`ops/runs/2026-11-28/P2-016-planner-1.json`) and the build's (`ops/runs/2026-11-28/P2-016-builder-1.json`); the PR owner adds its own for a later round
