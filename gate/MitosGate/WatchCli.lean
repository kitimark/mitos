import MitosGate.Watch
import MitosGate.Watch.Gh

/-! Usage:

  mitos-gate watch unanswered --owner <login> [--issue-comments <file>]
      [--review-comments <file>] [--reviews <file>]
  mitos-gate watch read <route> --owner <login> <file>                          (tests only)
  mitos-gate watch argv <route> --repo <owner/name> --owner <login>
      [--since <UTC>] [--pr <n>] [--sha <sha>]                                  (tests only)

`unanswered`: each file is one route's answer, read with `gh api --paginate --slurp`. It prints
one line, `{"<thread>":[ids]}`: the owner's words that no later answer follows, threads and ids
ascending. Exit 1: a file, an answer or one of the owner's items is refused, with nothing on
standard output. Exit 2: usage.

`read` and `argv` need `MITOS_WATCH_TEST=1`, else exit 2. A route is named as its constructor:
`main`, `runs`, `openPulls`, `closedIssuesSince`, `issueCommentsSince`, `reviewCommentsSince`,
`checks`, `reviews`, `runsAt`, `pull`.

`read` runs the route's reader on a saved answer and prints one line for each item it read, then
one `refused <kind> <id>: <why>` line for each refused item. For `main` the file is the raw
`gh api --include` answer, and the lines are `date <UTC>` and `main <sha>`. Exit 1: the whole
answer is refused, with one line on standard error and nothing on standard output. Exit 2: usage.

`argv` prints the arguments `gh` takes for the route, one per line. The three `Since` routes need
`--since`, `pull` needs `--pr`, and `checks`, `reviews` and `runsAt` need `--pr` and `--sha`.
Exit 2: usage, or a repo, a time, a number or a SHA that does not read. -/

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
