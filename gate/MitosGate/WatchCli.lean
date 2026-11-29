import MitosGate.Watch
import MitosGate.Watch.Gh

/-! Usage:

  mitos-gate watch unanswered --owner <login> [--issue-comments <file>]
      [--review-comments <file>] [--reviews <file>]
  mitos-gate watch read <route> --owner <login> <file>                          (tests only)
  mitos-gate watch argv <route> --repo <owner/name> --owner <login>
      [--since <UTC>] [--pr <n>] [--sha <sha>]                                  (tests only)
  mitos-gate watch replay --owner <login> <dir>                                 (tests only)

`unanswered`: each file is one route's answer, read with `gh api --paginate --slurp`. It prints
one line, `{"<thread>":[ids]}`: the owner's words that no later answer follows, threads and ids
ascending. Exit 1: a file, an answer or one of the owner's items is refused, with nothing on
standard output. Exit 2: usage.

`read`, `argv` and `replay` need `MITOS_WATCH_TEST=1`, else exit 2. A route is named as its
constructor: `main`, `runs`, `openPulls`, `closedIssuesSince`, `issueCommentsSince`,
`reviewCommentsSince`, `checks`, `reviews`, `runsAt`, `pull`.

`read` runs the route's reader on a saved answer and prints one line for each item it read, then
one `refused <kind> <id>: <why>` line for each refused item. For `main` the file is the raw
`gh api --include` answer, and the lines are `date <UTC>` and `main <sha>`. Exit 1: the whole
answer is refused, with one line on standard error and nothing on standard output. Exit 2: usage.

`argv` prints the arguments `gh` takes for the route, one per line. The three `Since` routes need
`--since`, `pull` needs `--pr`, and `checks`, `reviews` and `runsAt` need `--pr` and `--sha`.
Exit 2: usage, or a repo, a time, a number or a SHA that does not read.

`replay` folds `Shared.step` over the folders of `<dir>`, in name order, one poll each. A folder
holds `now` (the local clock, in seconds), `main.raw` and one `<route>.json` per fixed route, and
`checks-<pr>.json`, `reviews-<pr>.json`, `runsAt-<pr>.json` and `pull-<n>.json` for the reads the
plan makes. A missing file is taken from the newest earlier folder that has it, and a `fail` file
names the routes that get no answer. A failed fixed route fails the poll. Each poll prints
`<poll> ok since <UTC>` or `<poll> failed <why>`, then `<poll> look <pr> <sha> found|none|failed`
for each second look, `<poll> new <key>` for each feed entry the poll added, and
`<poll> health <key> since <UTC>` for each health key of the view. Exit 1: an I/O error, or a
state that breaks `Shared.Inv`. Exit 2: usage. -/

namespace MitosGate.WatchCli

open Lean (Json)
open Watch

structure UnansweredArgs where
  owner : Option String := none
  issueComments : Option String := none
  reviewComments : Option String := none
  reviews : Option String := none

def parseUnanswered : List String → UnansweredArgs → Option UnansweredArgs
  | [], a => some a
  | "--owner" :: v :: rest, a =>
    if a.owner.isSome then none else parseUnanswered rest { a with owner := v }
  | "--issue-comments" :: v :: rest, a =>
    if a.issueComments.isSome then none else parseUnanswered rest { a with issueComments := v }
  | "--review-comments" :: v :: rest, a =>
    if a.reviewComments.isSome then none else parseUnanswered rest { a with reviewComments := v }
  | "--reviews" :: v :: rest, a =>
    if a.reviews.isSome then none else parseUnanswered rest { a with reviews := v }
  | _, _ => none

def placeName : Place → String
  | .issueComment => "issue comment"
  | .reviewComment => "review comment"
  | .review => "review"

def kindName : ItemKind → String
  | .post place => placeName place
  | .close => "close"
  | .openPull => "open pull"

def unansweredJson (threads : List (Land.Pr × List Nat)) : String :=
  let entry (t : Land.Pr × List Nat) :=
    s!"\"{t.1}\":[{",".intercalate ((t.2.toArray.qsort (· < ·)).toList.map toString)}]"
  "{" ++ ",".intercalate ((threads.toArray.qsort (·.1 < ·.1)).toList.map entry) ++ "}"

def unanswered (owner : String) (a : UnansweredArgs) : IO UInt32 := do
  let mut posts : List Said := []
  let mut refused := false
  for (flag, file, reader) in [("--issue-comments", a.issueComments, issueComments owner),
      ("--review-comments", a.reviewComments, reviewComments owner),
      ("--reviews", a.reviews, reviews owner)] do
    let some file := file | continue
    match (← readJsonFile file) >>= reader with
    | .error e =>
      IO.eprintln (ciLine s!"watch unanswered: {flag} is refused: {e}")
      refused := true
    | .ok r =>
      for x in r.refused do
        IO.eprintln (ciLine
          s!"watch unanswered: {flag}: {kindName x.kind} {x.id} is refused: {x.why.text}")
        refused := true
      posts := posts ++ r.items
  if refused then return 1
  IO.println (unansweredJson (Watch.unanswered owner answerApps posts))
  return 0

structure TestArgs where
  owner : Option String := none
  repo : Option String := none
  since : Option String := none
  pr : Option String := none
  sha : Option String := none
  words : List String := []

def parseTest : List String → TestArgs → Option TestArgs
  | [], a => some a
  | "--owner" :: v :: rest, a =>
    if a.owner.isSome then none else parseTest rest { a with owner := v }
  | "--repo" :: v :: rest, a =>
    if a.repo.isSome then none else parseTest rest { a with repo := v }
  | "--since" :: v :: rest, a =>
    if a.since.isSome then none else parseTest rest { a with since := v }
  | "--pr" :: v :: rest, a => if a.pr.isSome then none else parseTest rest { a with pr := v }
  | "--sha" :: v :: rest, a => if a.sha.isSome then none else parseTest rest { a with sha := v }
  | w :: rest, a =>
    if w.startsWith "--" then none else parseTest rest { a with words := a.words ++ [w] }

def authorName : Author → String
  | .own => "own"
  | .outside => "outside"

def viaName : Via → String
  | .noKey => "no-key"
  | .null => "null"
  | .app slug => s!"app:{slug}"

def listedName : Option Listed → String
  | some .gate => "gate"
  | some .prove => "prove"
  | some .scorecard => "scorecard-comment"
  | some .coderabbit => "CodeRabbit"
  | none => "unlisted"

def runName : Run → String
  | .pending => "pending"
  | .done conclusion => s!"done:{conclusion}"

def namesText (n : Names) : String := (Json.arr (n.items.toArray.map Json.str)).compress

def saidLine (p : Said) : String :=
  s!"said id={p.id} thread={p.thread} via={viaName p.via} created={iso p.created} " ++
    s!"updated={iso p.updated} state={p.state.getD "none"} body={(Excerpt.of p.body).text}"

def closedLine (c : ClosedPull) : String :=
  s!"closed number={c.number} author={authorName c.author} merged={c.merged} at={iso c.closedAt}"

def openLine (p : OpenPull) : String :=
  s!"open number={p.number} author={authorName p.author} login={(Lean.toJson p.login).compress} " ++
    s!"head={p.head} labels={namesText p.labels} assignees={namesText p.assignees}"

def runLine (r : CiRun) : String :=
  s!"run id={r.id} sha={r.sha} status={r.status} created={iso r.created}"

def checkLine (c : CheckRun) : String :=
  s!"check id={c.id} name={listedName c.name} run={runName c.run}"

def refusedLine (x : Refused) : String := s!"refused {kindName x.kind} {x.id}: {x.why.text}"

def readingLines {α : Type} (line : α → String) (r : Reading α) : List String :=
  r.items.map line ++ r.refused.map refusedLine

def routeLines (route owner : String) : Option (String → Except String (List String)) :=
  let json (k : Json → Except String (List String)) :
      Option (String → Except String (List String)) :=
    some fun text => Json.parse text >>= k
  match route with
  | "main" => some fun text => do
    let (date, body) ← Gh.frame text
    return [s!"date {iso date}", s!"main {← Json.parse body >>= mainSha}"]
  | "runs" | "runsAt" => json fun j => (·.map runLine) <$> ciRuns j
  | "openPulls" => json fun j => readingLines openLine <$> openPulls owner j
  | "closedIssuesSince" => json fun j => readingLines closedLine <$> closedPulls owner j
  | "issueCommentsSince" => json fun j => readingLines saidLine <$> issueComments owner j
  | "reviewCommentsSince" => json fun j => readingLines saidLine <$> reviewComments owner j
  | "reviews" => json fun j => readingLines saidLine <$> reviews owner j
  | "checks" => json fun j => (·.map checkLine) <$> checkRuns j
  | "pull" => json fun j => do
    match ← pullNow owner j with
    | .open p => return [openLine p]
    | .closed c => return [closedLine c]
  | _ => none

def read (a : TestArgs) : IO UInt32 := do
  let usage : IO UInt32 := do
    IO.eprintln "usage: mitos-gate watch read <route> --owner <login> <file>"
    return 2
  match a.words, a.owner with
  | [route, file], some owner =>
    let some lines := routeLines route owner | usage
    let answer := match String.fromUTF8? (← IO.FS.readBinFile file) with
      | none => Except.error "not valid UTF-8"
      | some text => lines text
    match answer with
    | .error e =>
      IO.eprintln (ciLine s!"watch read: {route} is refused: {e}")
      return 1
    | .ok ls =>
      for l in ls do IO.println (oneLine l)
      return 0
  | _, _ => usage

def routeOf? (owner : String) (a : TestArgs) : Option (Route owner) :=
  let since := a.since.bind ofIso?
  let pr := a.pr.bind Base.Text.parseNatStr
  let head := do OwnedHead.of? owner (← pr) (some owner) (← a.sha)
  match a.words with
  | ["main"] => some .main
  | ["runs"] => some .runs
  | ["openPulls"] => some .openPulls
  | ["closedIssuesSince"] => .closedIssuesSince <$> since
  | ["issueCommentsSince"] => .issueCommentsSince <$> since
  | ["reviewCommentsSince"] => .reviewCommentsSince <$> since
  | ["checks"] => .checks <$> head
  | ["reviews"] => .reviews <$> head
  | ["runsAt"] => .runsAt <$> head
  | ["pull"] => .pull <$> pr
  | _ => none

def argv (a : TestArgs) : IO UInt32 := do
  match a.owner, a.repo.bind Repo.parse? with
  | some owner, some repo =>
    match routeOf? owner a with
    | some r =>
      for x in r.argv repo do IO.println x
      return 0
    | none =>
      IO.eprintln "watch argv: the route, or a flag it needs, does not read"
      return 2
  | _, _ =>
    IO.eprintln "watch argv needs --owner <login> and --repo <owner/name>"
    return 2

def keyText : EntryKey → String
  | .post place id updated => s!"post {placeName place} {id} {iso updated}"
  | .close pr closedAt => s!"close {pr} {iso closedAt}"
  | .refused kind id => s!"refused {kindName kind} {id}"

def routeName : HeadRoute → String
  | .checks => "checks"
  | .reviews => "reviews"
  | .look => "look"

def healthText : Health → String
  | .noRun pr sha => s!"noRun {pr} {sha}"
  | .queued run => s!"queued {run}"
  | .stale run => s!"stale {run}"
  | .rabbitSkipped pr sha => s!"rabbitSkipped {pr} {sha}"
  | .unread pr sha route => s!"unread {pr} {sha} {routeName route}"

def replayAnswer {α : Type} (dirs : List System.FilePath) (fails : List String) (name : String)
    (reader : String → Except String α) : IO (Except String α) := do
  let file := name ++ if name == "main" then ".raw" else ".json"
  if fails.contains name then return .error s!"{name}: no answer"
  for d in dirs.reverse do
    if ← (d / file).pathExists then
      return match String.fromUTF8? (← IO.FS.readBinFile (d / file)) with
        | none => .error s!"{name}: not valid UTF-8"
        | some text => (reader text).mapError (s!"{name}: " ++ ·)
  return .error s!"{name}: no answer"

def replayStep (owner : String) (dirs : List System.FilePath) (label : String) (s : Shared) :
    IO (Shared × List String) := do
  let dir := dirs.getLast?.getD "."
  let fails ← if ← (dir / "fail").pathExists then
      pure ((← IO.FS.readFile (dir / "fail")).splitOn "\n" |>.map MitosGate.trim)
    else pure []
  let some now := Base.Text.parseNatStr (MitosGate.trim (← IO.FS.readFile (dir / "now")))
    | throw (IO.userError s!"{dir / "now"}: not a number")
  let now : PollerTime := ⟨now⟩
  let get {α : Type} := replayAnswer (α := α) dirs fails
  let json {α : Type} (k : Lean.Json → Except String α) (text : String) := Json.parse text >>= k
  let fixed? ← (show ExceptT String IO Fixed from do
    let (date, main) ← ExceptT.mk <| get "main" fun text => do
      let (date, body) ← Gh.frame text
      return (date, ← Json.parse body >>= mainSha)
    let runs ← ExceptT.mk <| get "runs" (json ciRuns)
    let pulls ← ExceptT.mk <| get "openPulls" (json (openPulls owner))
    let closed ← ExceptT.mk <| get "closedIssuesSince" (json (closedPulls owner))
    let ic ← ExceptT.mk <| get "issueCommentsSince" (json (issueComments owner))
    let rc ← ExceptT.mk <| get "reviewCommentsSince" (json (reviewComments owner))
    return ⟨date, runs, pulls.items, closed.items, main, ic.items ++ rc.items,
      pulls.refused ++ closed.refused ++ ic.refused ++ rc.refused⟩).run
  match fixed? with
  | .error e =>
    let why := Excerpt.of e
    return (s.step {} owner (.failed now why), [s!"{label} failed {why.text}"])
  | .ok fixed =>
    let plan := s.plan {} owner now fixed.serverNow fixed
    let since := plan.findSome? fun | .closedIssuesSince t => some t | _ => none
    let mut lines := [s!"{label} ok since {(since.map iso).getD "none"}"]
    let mut reads : List (HeadRead owner) := []
    let mut answers : List PullNow := []
    for route in plan do
      match route with
      | .checks h =>
        let checks := (← get s!"checks-{h.pr}" (json checkRuns)).mapError Excerpt.of
        reads := reads ++ [⟨h, checks, .error (Excerpt.of s!"reviews-{h.pr}: not planned"), none⟩]
      | .reviews h =>
        let rs := (← get s!"reviews-{h.pr}" (json (reviews owner))).mapError Excerpt.of
        reads := reads.map fun x => if x.head = h then { x with reviews := rs } else x
      | .runsAt h =>
        let look := (← get s!"runsAt-{h.pr}" (json ciRuns)).mapError Excerpt.of
        let seen := match look with
          | .ok runs => if runs.any (·.sha == h.sha.text) then "found" else "none"
          | .error _ => "failed"
        lines := lines ++ [s!"{label} look {h.pr} {h.sha.text} {seen}"]
        reads := reads.map fun x => if x.head = h then { x with look := some look } else x
      | .pull n =>
        if let .ok a ← get s!"pull-{n}" (json (pullNow owner)) then
          let number := match a with | .open p => p.number | .closed c => c.number
          if number == n then answers := answers ++ [a]
      | _ => pure ()
    let t := s.step {} owner (.ok now (fixed.withPulls answers) reads)
    lines := lines ++ (t.feed.newFor (.after s.polls)).map fun e =>
      s!"{label} new {keyText e.fact.key}"
    lines := lines ++ t.view.health.map fun (k, b) =>
      s!"{label} health {healthText k} since {iso b.time}"
    return (t, lines)

def replay (a : TestArgs) : IO UInt32 := do
  let some owner := a.owner | do
    IO.eprintln "usage: mitos-gate watch replay --owner <login> <dir>"
    return 2
  let [dir] := a.words | do
    IO.eprintln "usage: mitos-gate watch replay --owner <login> <dir>"
    return 2
  let mut polls : Array String := #[]
  for e in ← System.FilePath.readDir dir do
    if ← e.path.isDir then polls := polls.push e.fileName
  let mut s := Shared.start "replay" owner "replay"
  let mut dirs : List System.FilePath := []
  for label in polls.qsort (· < ·) do
    dirs := dirs ++ [(dir : System.FilePath) / label]
    let (t, lines) ← replayStep owner dirs label s
    for l in lines do IO.println (oneLine l)
    if t.checked?.isNone then
      IO.eprintln s!"watch replay: {label}: the state breaks its invariant"
      return 1
    s := t
  return 0

def testOnly (verb : String) (rest : List String) (run : TestArgs → IO UInt32) : IO UInt32 := do
  if (← IO.getEnv "MITOS_WATCH_TEST") != some "1" then
    IO.eprintln s!"watch {verb} is for tests only: it needs MITOS_WATCH_TEST=1"
    return 2
  match parseTest rest {} with
  | some a =>
    if a.owner == some "" then
      IO.eprintln s!"watch {verb}: --owner is empty"
      return 2
    try run a
    catch e =>
      IO.eprintln (ciLine s!"watch {verb}: stopped on an I/O error: {e}")
      return 1
  | none =>
    IO.eprintln s!"watch {verb}: a flag is unknown, repeated or has no value"
    return 2

def cli (args : List String) (usage : String) : IO UInt32 := do
  match args with
  | "read" :: rest => testOnly "read" rest read
  | "argv" :: rest => testOnly "argv" rest argv
  | "replay" :: rest => testOnly "replay" rest replay
  | "unanswered" :: rest =>
    match parseUnanswered rest {} with
    | some a =>
      match a.owner with
      | some owner =>
        if owner.isEmpty then
          IO.eprintln "watch unanswered: --owner is empty"
          IO.eprintln usage
          return 2
        try unanswered owner a
        catch e =>
          IO.eprintln (ciLine s!"watch unanswered: stopped on an I/O error: {e}")
          return 1
      | none =>
        IO.eprintln "watch unanswered needs --owner <login>"
        IO.eprintln usage
        return 2
    | none =>
      IO.eprintln "watch unanswered: a flag is unknown, repeated or has no value"
      IO.eprintln usage
      return 2
  | verb :: _ =>
    if ["wait", "own", "status"].contains verb then
      IO.eprintln s!"watch {verb} is not built yet"
    else IO.eprintln usage
    return 2
  | [] =>
    IO.eprintln usage
    return 2

end MitosGate.WatchCli
