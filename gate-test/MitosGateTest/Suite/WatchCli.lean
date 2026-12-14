module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate watch` on the gate binary. `watch unanswered` lists the owner's unanswered words per
thread as Land classifies posts: on the 336 captured posts of `gate/watch-fixtures/posts-336/` it
gives the answer `expected.json` holds, and it differs from the jq of 7dfd6cb on the rows of
`classes.tsv` only. It refuses an owner item it cannot read and a bad argument list. The test-only
commands `watch read`, `watch argv` and `watch replay` need `MITOS_WATCH_TEST=1`; `watch read`
reads each route's answer as the jq oracle of each captured file of `routes/` does, and keeps a bad
item of another login as a refused item; `watch argv` builds each route's `gh` call and refuses a
bad repository name, head or time; `watch replay` prints each `history-84/` sequence's
`expected.txt`. The captured files name no session, token, machine path or email.

The two jq programs, `posts-336/jq-7dfd6cb.jq` and the routes oracle `linesJq`, are independent
oracles, so they run in `jq` as before, and so do the steps that render a JSON value as `jq -c`
does.
-/

namespace MitosGateTest.Suite.WatchCli

open System (FilePath)

def gateTimeoutMs : Nat := 120000

/-- The lines of a file as `cut`, `awk` and `grep -c` count them: a final newline ends the last
line and starts none. -/
def fileLines (s : String) : List String :=
  match (s.splitOn "\n").reverse with
  | "" :: rest => rest.reverse
  | l => l.reverse

/-- The number of lines `grep -c ''` counts. -/
def lineCount (s : String) : Nat := (fileLines s).length

def sorted (l : List String) : List String := l.mergeSort (fun a b => decide (a ≤ b))

/-- The rest of `s` after the first occurrence of `p`. -/
def dropThrough (p : List Char) : List Char → Option (List Char)
  | [] => if p.isEmpty then some [] else none
  | c :: cs => if p.isPrefixOf (c :: cs) then some ((c :: cs).drop p.length) else dropThrough p cs

/-- The extended regular expression `^p₀.*p₁.*…pₙ$` that the script gave `grep -E`, whose parts
hold no other regular expression syntax. `start` is the `^` and `stop` the `$`. -/
structure LinePat where
  parts : List String
  start : Bool := true
  stop : Bool := true

/-- `line` matches the pattern. The first part is taken at its first occurrence, which leaves the
most room to the parts after it, and each middle part at its first occurrence after that. -/
def LinePat.test (p : LinePat) (line : String) : Bool :=
  match p.parts with
  | [] => true
  | first :: more =>
    let s := line.toList
    let rest? := if p.start then (if first.toList.isPrefixOf s then some (s.drop first.length) else none)
      else dropThrough first.toList s
    match rest? with
    | none => false
    | some rest =>
      let inOrder (qs : List String) (r : List Char) : Bool :=
        (qs.foldlM (fun r q => dropThrough q.toList r) r).isSome
      if !p.stop then inOrder more rest
      else match more.getLast? with
        | none => rest.isEmpty
        | some last =>
          rest.length ≥ last.length && last.toList.isSuffixOf rest &&
            inOrder more.dropLast (rest.take (rest.length - last.length))

/-- A pattern with no `.*`: the whole line. -/
def exactly (line : String) : LinePat := { parts := [line] }

def jq (args : Array String) : IO IO.Process.Output :=
  Workspace.runProc "jq" args (timeoutMs := some gateTimeoutMs)

/-- `watch <args>`, with `MITOS_WATCH_TEST` as given, or unset. -/
def watch (root : FilePath) (args : Array String) (test : Option String := none) :
    IO IO.Process.Output :=
  Workspace.runGate root (#["watch"] ++ args) (some root) #[("MITOS_WATCH_TEST", test)]
    (timeoutMs := some gateTimeoutMs)

/-- `watch unanswered --owner o <flags>` exits 0 with nothing on standard error and prints `want`. -/
def answers (root : FilePath) (name want : String) (flags : Array String) : CheckM Unit := do
  let r ← watch root (#["unanswered", "--owner", "o"] ++ flags)
  expect name (r.exitCode == 0 && r.stderr.isEmpty && r.stdout == want ++ "\n")
    s!"exit {r.exitCode}, stdout: {r.stdout}, want: {want}, stderr: {r.stderr}"

/-- `watch <args>` exits `code` with nothing on standard output, and the first line of its standard
error matches `pat`; a refusal (exit 1) prints that one line only. -/
def refuses (root : FilePath) (name : String) (code : UInt32) (pat : LinePat) (args : Array String)
    (test : Option String := none) : CheckM Unit := do
  let r ← watch root args test
  let first := (r.stderr.splitOn "\n").headD ""
  let why :=
    if r.exitCode != code || !r.stdout.isEmpty then s!"exit {r.exitCode} (expected {code}), stdout: {r.stdout}"
    else if !pat.test first then s!"stderr: {r.stderr}, want: {repr pat.parts}"
    else if code == 1 && lineCount r.stderr != 1 then s!"stderr is not one line: {r.stderr}"
    else ""
  expect name why.isEmpty why

/-- `watch read <route> --owner <login> <file>` with `MITOS_WATCH_TEST=1` exits 0 with nothing on
standard error and prints `want`. -/
def reads (root : FilePath) (login name want route : String) (file : FilePath) : CheckM Unit := do
  let r ← watch root #["read", route, "--owner", login, file.toString] (some "1")
  expect name (r.exitCode == 0 && r.stderr.isEmpty && r.stdout == want ++ "\n")
    s!"exit {r.exitCode}, stdout: {r.stdout}, want: {want}, stderr: {r.stderr}"

/-- `watch argv <args>` with `MITOS_WATCH_TEST=1` prints the words of `want`, one per line. -/
def argv (root : FilePath) (name want : String) (args : Array String) : CheckM Unit := do
  let r ← watch root (#["argv"] ++ args) (some "1")
  let got := String.ofList (r.stdout.toList.map fun c => if c == '\n' then ' ' else c)
  expect name (r.exitCode == 0 && r.stderr.isEmpty && got == want ++ " ")
    s!"exit {r.exitCode}, stdout: {got}, want: {want}, stderr: {r.stderr}"

/-! ## Hand-made answers, as the script's `printf` wrote them -/

def at_ (t : String) : String :=
  if t.all Char.isDigit then s!"2026-11-13T12:00:{if t.length < 2 then "0" ++ t else t}Z" else t

def issue (id login via t thread body : String) (key := true) : String :=
  let app := if key then s!"\"performed_via_github_app\":{via}," else ""
  s!"\{\"id\":{id},\"user\":\{\"login\":\"{login}\"},{app}\"created_at\":\"{at_ t}\",\"updated_at\":\"{at_ t}\",\"issue_url\":\"https://api.github.com/repos/o/r/issues/{thread}\",\"body\":{body}}"

def inline (id login t body : String) (app := "") : String :=
  s!"\{\"id\":{id},\"user\":\{\"login\":\"{login}\"},\"created_at\":\"{at_ t}\",\"updated_at\":\"{at_ t}\",\"pull_request_url\":\"https://api.github.com/repos/o/r/pulls/7\",\"body\":{body}{app}}"

def review (id state t body : String) : String :=
  s!"\{\"id\":{id},\"user\":\{\"login\":\"o\"},\"state\":\"{state}\",\"submitted_at\":\"{at_ t}\",\"pull_request_url\":\"https://api.github.com/repos/o/r/pulls/7\",\"body\":{body}}"

/-- An issue comment of `login` with no `performed_via_github_app` key. -/
def keyless (id login : String) : String := issue id login "null" "2" "7" "\"words\"" (key := false)

def footer : String := "\\n\\n---\\n_Generated by [Claude Code](https://claude.ai/code)_"

def sha : String := "0123456789abcdef0123456789abcdef01234567"

def pullItem (n login head : String) (user? : Option String := none) (labels := true) : String :=
  let user := user?.getD s!"\{\"login\":\"{login}\"}"
  let ls := if labels then ",\"labels\":[{\"name\":\"b\"},{\"name\":\"a,c\"},{\"name\":\"b\"}]" else ""
  s!"\{\"number\":{n},\"user\":{user},\"state\":\"open\",\"head\":\{\"sha\":\"{head}\"}{ls},\"assignees\":[\{\"login\":\"o\"}]}"

def closedItem (n extra : String) (user := "{\"login\":\"o\"}") (closedAt := true) (number := true) :
    String :=
  let num := if number then s!"\"number\":{n}," else ""
  let at' := if closedAt then ",\"closed_at\":\"2026-11-13T12:00:04Z\"" else ""
  s!"\{{num}\"user\":{user}{at'}{extra}}"

/-- The routes oracle: the lines `watch read` prints for each route, less each line's body, as a jq
of the captured file gives them. -/
def linesJq : String := "def author: if .user.login == $o then \"own\" else \"outside\" end;
def names(f): map(f) | unique | tojson;
def said(thread; via; created; updated; state):
  select(.user.login == $o)
  | \"said id=\\(.id) thread=\\(thread | split(\"/\") | last) via=\\(via) created=\\(created) updated=\\(updated) state=\\(state)\";
def open:
  \"open number=\\(.number) author=\\(author) login=\\(.user.login | tojson) head=\\(.head.sha) labels=\\(.labels | names(.name)) assignees=\\(.assignees | names(.login))\";
if $route == \"issueCommentsSince\" then
  .[][] | said(.issue_url; .performed_via_github_app | if . == null then \"null\" else \"app:\\(.slug)\" end;
    .created_at; .updated_at; \"none\")
elif $route == \"reviewCommentsSince\" then
  .[][] | said(.pull_request_url; \"no-key\"; .created_at; .updated_at; \"none\")
elif $route == \"reviews\" then
  .[][] | select(.state != \"PENDING\")
  | said(.pull_request_url; \"no-key\"; .submitted_at; .submitted_at; .state)
elif $route == \"closedIssuesSince\" then
  .[][] | select(has(\"pull_request\"))
  | \"closed number=\\(.number) author=\\(author) merged=\\(.pull_request.merged_at != null) at=\\(.closed_at)\"
elif $route == \"openPulls\" then .[][] | open
elif $route == \"pull\" then select(.state == \"open\") | open
elif $route == \"runs\" or $route == \"runsAt\" then
  .workflow_runs[] | \"run id=\\(.id) sha=\\(.head_sha) status=\\(.status) created=\\(.created_at)\"
elif $route == \"checks\" then
  .[].check_runs[]
  | \"check id=\\(.id) name=\\(.name | if IN(\"gate\", \"prove\", \"scorecard-comment\") then . else \"unlisted\" end) run=\\(.conclusion | if . == null then \"pending\" else \"done:\\(.)\" end)\"
else error(\"no such route\") end
"

/-- Each line cut before its first ` body=`, as `sed 's/ body=.*$//'` does. -/
def dropBodies (s : String) : String :=
  "\n".intercalate <| (s.splitOn "\n").map fun l => (l.splitOn " body=").headD l

/-- Whether `s` holds what `grep -E 'claude\.ai/code/|session_|gh[pousr]_|github_pat_|Bearer |/home/|/tmp/|<email>'`
finds, where `<email>` is `[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+\.[A-Za-z]{2,}`. -/
def namesPrivate (s : String) : Bool :=
  let cs := s.toList
  let fixed := ["claude.ai/code/", "session_", "github_pat_", "Bearer ", "/home/", "/tmp/"] ++
    ['p', 'o', 'u', 's', 'r'].map (fun c => String.ofList ['g', 'h', c, '_'])
  let local_ (c : Char) := c.isAlphanum || "._%+-".toList.contains c
  let host (c : Char) := c.isAlphanum || c == '-'
  let email := Id.run do
    let mut prev : Option Char := none
    let mut rest := cs
    while !rest.isEmpty do
      match rest with
      | '@' :: after =>
        if prev.any local_ then
          let run := after.takeWhile host
          match after.drop run.length with
          | '.' :: a :: b :: _ =>
            if !run.isEmpty && a.isAlpha && b.isAlpha then return true
          | _ => pure ()
        prev := some '@'
        rest := after
      | c :: after =>
        prev := some c
        rest := after
      | [] => rest := []
    return false
  fixed.any (fun f => Workspace.has s f) || email

/-- Every regular file under `dir`, recursively. -/
partial def filesUnder (dir : FilePath) : IO (List FilePath) := do
  let mut out := []
  for e in ← dir.readDir do
    let md ← e.path.symlinkMetadata
    if md.type == .dir then out := out ++ (← filesUnder e.path)
    else out := out ++ [e.path]
  return out

/-- The whitespace-separated fields of an `awk` record. -/
def fields (line : String) : List String :=
  ((line.splitOn " ").flatMap (·.splitOn "\t")).filter (!·.isEmpty)

/-- No `health noRun <a> <b>` line comes before a `look <a> <b> none` line, as the script's awk
program checked. -/
def noRunAfterLook (out : String) : Bool := Id.run do
  let mut looked : List (String × String) := []
  for line in fileLines out do
    let f := fields line
    if f[1]? == some "look" && f[4]? == some "none" then
      looked := (f[2]?.getD "", f[3]?.getD "") :: looked
    if f[1]? == some "health" && f[2]? == some "noRun" &&
        !looked.contains (f[3]?.getD "", f[4]?.getD "") then
      return false
  return true

/-- The bag of `a` less one copy of each line of `b`, as `comm -23` gives it on sorted input. -/
def bagDiff (a b : List String) : List String := b.foldl List.erase a

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let posts := root / "gate" / "watch-fixtures" / "posts-336"
  let cases := ["live", "class-1", "class-2", "class-3", "class-4-quoted", "class-4-other-tool"]
  let routes := ["issue-comments", "review-comments", "reviews"]
  let classes := fileLines (← IO.FS.readFile (posts / "classes.tsv"))
  let col (i : Nat) := classes.map fun l => ((l.splitOn "\t")[i]?).getD ""
  let classSet := (sorted (col 2)).eraseDups
  expect "classes.tsv has a row for each of the four classes, each in a case of the suite"
    (classSet == ["1", "2", "3", "4"] && (col 0).all cases.contains) (String.intercalate "\n" classes)

  IO.FS.withTempDir fun tmp => do
    for c in cases do
      let mut files : Array String := #[]
      for r in routes do
        if c == "live" then files := files.push (posts / s!"{r}.json").toString; continue
        let made ← jq #["-c", "--arg", "c", c, "--arg", "r", r, "--slurpfile", "add",
          (posts / "added.json").toString, ". + [($add[0][$c][$r] // [])]", (posts / s!"{r}.json").toString]
        unless made.exitCode == 0 do throw <| IO.userError s!"jq failed: {made.stderr}"
        IO.FS.writeFile (tmp / s!"{c}-{r}.json") made.stdout
        files := files.push (tmp / s!"{c}-{r}.json").toString
      let out ← watch root #["unanswered", "--owner", "kitimark", "--issue-comments", files[0]!,
        "--review-comments", files[1]!, "--reviews", files[2]!]
      let want ← jq #["-c", "--arg", "c", c, ".[$c]", (posts / "expected.json").toString]
      expect s!"posts-336 {c}: the answer is the one in expected.json"
        (out.exitCode == 0 && out.stderr.isEmpty && want.exitCode == 0 && out.stdout == want.stdout)
        s!"exit {out.exitCode}, stdout: {out.stdout}, want: {want.stdout}, stderr: {out.stderr}"

      let name := s!"posts-336 {c}: it differs from the jq of 7dfd6cb on the rows of classes.tsv only"
      let old ← jq #["-n", "-c", "--arg", "owner", "kitimark", "--slurpfile", "ic", files[0]!,
        "--slurpfile", "rc", files[1]!, "--slurpfile", "rv", files[2]!, "-f", (posts / "jq-7dfd6cb.jq").toString]
      if old.exitCode != 0 then
        expect name false s!"the jq failed: {old.stderr}"
        continue
      IO.FS.writeFile (tmp / "jq.json") old.stdout
      IO.FS.writeFile (tmp / "out.json") out.stdout
      let jqIds ← jq #["-r", ".[]", (tmp / "jq.json").toString]
      let leanIds ← jq #["-r", ".[\"336\"] // [] | .[]", (tmp / "out.json").toString]
      let a := fileLines jqIds.stdout
      let b := fileLines leanIds.stdout
      let differs := sorted ((bagDiff a b).map (· ++ "\tlisted\tnot-listed") ++
        (bagDiff b a).map (· ++ "\tnot-listed\tlisted"))
      let listed := sorted <| classes.filterMap fun l =>
        match l.splitOn "\t" with
        | c' :: id :: _ :: j :: l' :: _ => if c' == c then some s!"{id}\t{j}\t{l'}" else none
        | _ => none
      expect name (differs == listed) s!"id, jq, lean: {differs}; classes.tsv: {listed}"

    let page (file : String) (items : List String) : IO FilePath := do
      IO.FS.writeFile (tmp / s!"{file}.json") s!"[[{",".intercalate items}]]\n"
      return tmp / s!"{file}.json"
    let f (file : String) : String := (tmp / s!"{file}.json").toString
    let ref (name : String) (code : UInt32) (pat : LinePat) (args : Array String) (test : Option String := none) :=
      refuses root name code pat args test
    let unknownFlag := exactly "watch unanswered: a flag is unknown, repeated or has no value"

    discard <| page "nokey" [issue "20" "o" "null" "1" "7" "\"first\"", keyless "21" "o"]
    ref "the owner's issue comment without the app key is refused" 1
      (exactly "watch unanswered: --issue-comments: issue comment 21 is refused: [0][1].performed_via_github_app: missing")
      #["unanswered", "--owner", "o", "--issue-comments", f "nokey"]
    discard <| page "otherskey" [issue "20" "o" "null" "1" "7" "\"first\"", keyless "21" "someone"]
    answers root "another login's issue comment without the app key is dropped" "{\"7\":[20]}"
      #["--issue-comments", f "otherskey"]
    discard <| page "nulluser" [issue "20" "o" "null" "1" "7" "\"first\"", "{\"id\":22,\"user\":null}"]
    answers root "an item with a null user is dropped" "{\"7\":[20]}" #["--issue-comments", f "nulluser"]
    discard <| page "nouser" ["{\"id\":23,\"body\":\"words\"}"]
    ref "an item with no user refuses the answer" 1
      (exactly "watch unanswered: --issue-comments is refused: [0][0].user: missing")
      #["unanswered", "--owner", "o", "--issue-comments", f "nouser"]
    let noId := (issue "24" "o" "null" "1" "7" "\"words\"").replace "{\"id\":24," "{"
    discard <| page "noid" [noId]
    ref "the owner's item with no id refuses the answer" 1
      (exactly "watch unanswered: --issue-comments is refused: [0][0].id: missing")
      #["unanswered", "--owner", "o", "--issue-comments", f "noid"]
    discard <| page "millis" [inline "25" "o" "2026-11-13T12:00:01.000Z" "\"words\""]
    ref "a time of another shape is refused" 1
      (exactly "watch unanswered: --review-comments: review comment 25 is refused: [0][0].created_at: expected YYYY-MM-DDTHH:MM:SSZ")
      #["unanswered", "--owner", "o", "--review-comments", f "millis"]
    IO.FS.writeFile (tmp / "flat.json") s!"[{issue "26" "o" "null" "1" "7" "\"words\""}]\n"
    ref "an answer read without --slurp is refused" 1
      (exactly "watch unanswered: --issue-comments is refused: [0]: expected a page, a list of items")
      #["unanswered", "--owner", "o", "--issue-comments", f "flat"]
    IO.FS.writeFile (tmp / "object.json") "{\"id\":1}\n"
    ref "an object is not a list of pages" 1 (exactly "watch unanswered: --reviews is refused: expected a list of pages")
      #["unanswered", "--owner", "o", "--reviews", f "object"]
    IO.FS.writeFile (tmp / "nopages.json") "[]\n"
    ref "an answer with no page is refused" 1
      (exactly "watch unanswered: --reviews is refused: expected at least one page")
      #["unanswered", "--owner", "o", "--reviews", f "nopages"]
    IO.FS.writeBinFile (tmp / "latin.json") (ByteArray.mk #[0x5b, 0x5b, 0x22, 0xff, 0x22, 0x5d, 0x5d])
    ref "a file that is not UTF-8 is refused" 1
      { parts := ["watch unanswered: --reviews is refused: ", "latin.json: not valid UTF-8"] }
      #["unanswered", "--owner", "o", "--reviews", f "latin"]
    IO.FS.writeFile (tmp / "cut.json") "[[{\n"
    ref "cut JSON is refused" 1 { parts := ["watch unanswered: --issue-comments is refused: ", "cut.json: "], stop := false }
      #["unanswered", "--owner", "o", "--issue-comments", f "cut"]
    ref "a missing file is an I/O error" 1 { parts := ["watch unanswered: stopped on an I/O error: "], stop := false }
      #["unanswered", "--owner", "o", "--issue-comments", f "none"]

    discard <| page "appkey" [inline "31" "o" "1" "\"words\"" (app := ",\"performed_via_github_app\":{\"slug\":\"claude\"}")]
    answers root "a review comment's app key is not read, so it is words" "{\"7\":[31]}"
      #["--review-comments", f "appkey"]
    discard <| page "pending"
      ["{\"id\":41,\"user\":{\"login\":\"o\"},\"state\":\"PENDING\",\"pull_request_url\":\"https://api.github.com/repos/o/r/pulls/7\",\"body\":\"draft\"}"]
    answers root "a pending review is skipped" "{}" #["--reviews", f "pending"]
    discard <| page "commented" [review "42" "COMMENTED" "1" "null"]
    answers root "a COMMENTED review with no body does not count" "{}" #["--reviews", f "commented"]
    discard <| page "approved" [review "43" "APPROVED" "1" "\"\""]
    answers root "an APPROVED review with an empty body counts" "{\"7\":[43]}" #["--reviews", f "approved"]

    discard <| page "words" [issue "51" "o" "null" "1" "7" "\"first\"", issue "53" "o" "null" "9" "7" "\"again\""]
    discard <| page "answer" [review "52" "COMMENTED" "5" s!"\"Done.{footer}\""]
    answers root "a review with a footer answers the words before its submitted_at" "{\"7\":[53]}"
      #["--issue-comments", f "words", "--reviews", f "answer"]
    answers root "a route whose flag is left out has no posts" "{\"7\":[51,53]}" #["--issue-comments", f "words"]
    discard <| page "order" [issue "5" "o" "null" "1" "1000" "\"a\"", issue "3" "o" "null" "2" "1000" "\"b\"",
      issue "9" "o" "null" "3" "999" "\"c\""]
    answers root "one line, with threads and ids in ascending order" "{\"999\":[9],\"1000\":[3,5]}"
      #["--issue-comments", f "order"]

    ref "no --owner is a usage error" 2 (exactly "watch unanswered needs --owner <login>")
      #["unanswered", "--issue-comments", f "order"]
    ref "an empty --owner is a usage error" 2 (exactly "watch unanswered: --owner is empty")
      #["unanswered", "--owner", "", "--issue-comments", f "order"]
    ref "a flag given twice is a usage error" 2 unknownFlag
      #["unanswered", "--owner", "o", "--reviews", f "answer", "--reviews", f "answer"]
    ref "an unknown flag is a usage error" 2 unknownFlag #["unanswered", "--owner", "o", "--pr", "7"]
    ref "a flag with no value is a usage error" 2 unknownFlag #["unanswered", "--owner", "o", "--reviews"]
    ref "watch wait is not built yet" 2 (exactly "watch wait is not built yet") #["wait", "--state", tmp.toString]

    discard <| page "tiewords" [issue "61" "o" "null" "5" "7" "\"words\""]
    discard <| page "tieanswer" [review "62" "COMMENTED" "5" s!"\"Done.{footer}\""]
    answers root "words in the same second as an answer are hidden" "{}"
      #["--issue-comments", f "tiewords", "--reviews", f "tieanswer"]
    let twice := issue "71" "o" "null" "1" "7" "\"words\""
    IO.FS.writeFile (tmp / "twice.json") s!"[[{twice}],[{twice}]]\n"
    answers root "a comment that two pages repeat is listed once" "{\"7\":[71]}" #["--issue-comments", f "twice"]
    discard <| page "nosubmitted"
      ["{\"id\":44,\"user\":{\"login\":\"o\"},\"state\":\"COMMENTED\",\"pull_request_url\":\"https://api.github.com/repos/o/r/pulls/7\",\"body\":\"words\"}"]
    ref "a review that is not pending and has no submitted_at is refused" 1
      (exactly "watch unanswered: --reviews: review 44 is refused: [0][0].submitted_at: missing")
      #["unanswered", "--owner", "o", "--reviews", f "nosubmitted"]
    for flag in ["--owner", "--issue-comments", "--review-comments"] do
      ref s!"{flag} given twice is a usage error" 2 unknownFlag
        #["unanswered", "--owner", "o", flag, f "order", flag, f "order"]

    let rd (name want route : String) (file : FilePath) := reads root "o" name want route file
    let forTests (cmd : String) := exactly s!"watch {cmd} is for tests only: it needs MITOS_WATCH_TEST=1"
    ref "watch read is refused without MITOS_WATCH_TEST=1" 2 (forTests "read")
      #["read", "issueCommentsSince", "--owner", "o", f "order"]
    ref "watch argv is refused without MITOS_WATCH_TEST=1" 2 (forTests "argv")
      #["argv", "main", "--repo", "o/r", "--owner", "o"]
    ref "watch read is refused with MITOS_WATCH_TEST=0" 2 (forTests "read")
      #["read", "issueCommentsSince", "--owner", "o", f "order"] (some "0")
    ref "watch read: --owner given twice is a usage error" 2
      (exactly "watch read: a flag is unknown, repeated or has no value")
      #["read", "issueCommentsSince", "--owner", "o", "--owner", "o", f "order"] (some "1")
    ref "watch read of an unknown route is a usage error" 2
      (exactly "usage: mitos-gate watch read <route> --owner <login> <file>")
      #["read", "issue-comments", "--owner", "o", f "order"] (some "1")

    let said (id t state body : String) (via := "null") :=
      s!"said id={id} thread=7 via={via} created=2026-11-13T12:00:0{t}Z updated=2026-11-13T12:00:0{t}Z state={state} body={body}"
    discard <| page "badamong" [issue "20" "o" "null" "1" "7" "\"first\"", keyless "21" "o",
      issue "22" "o" "null" "3" "7" "\"third\""]
    rd "one bad owner item among good ones is a refused item, and the rest is read"
      s!"{said "20" "1" "none" "first"}\n{said "22" "3" "none" "third"}\nrefused issue comment 21: [0][1].performed_via_github_app: missing"
      "issueCommentsSince" (f "badamong")
    rd "the same item from another login is dropped" (said "20" "1" "none" "first") "issueCommentsSince" (f "otherskey")
    rd "a review comment's app key is read as no key" (said "31" "1" "none" "words" (via := "no-key"))
      "reviewCommentsSince" (f "appkey")
    ref "watch read refuses a file that is not UTF-8" 1 (exactly "watch read: reviews is refused: not valid UTF-8")
      #["read", "reviews", "--owner", "o", f "latin"] (some "1")

    let checksRuns := "[{\"id\":1,\"name\":\"gate\",\"conclusion\":null},{\"id\":2,\"name\":\"lint\",\"conclusion\":\"success\"}]"
    IO.FS.writeFile (tmp / "checks.json") s!"[\{\"total_count\":2,\"check_runs\":{checksRuns}}]\n"
    rd "checks: a listed name, another name and a run that has not ended"
      "check id=1 name=gate run=pending\ncheck id=2 name=unlisted run=done:success" "checks" (f "checks")
    IO.FS.writeFile (tmp / "short.json") s!"[\{\"total_count\":3,\"check_runs\":{checksRuns}}]\n"
    ref "checks: a total_count that its pages do not hold refuses the answer" 1
      (exactly "watch read: checks is refused: total_count is 3, but the pages hold 2 check runs")
      #["read", "checks", "--owner", "o", f "short"] (some "1")

    let openLine (n author login : String) :=
      s!"open number={n} author={author} login={login} head={sha} labels=[\"a,c\",\"b\"] assignees=[\"o\"]"
    discard <| page "pulls" [pullItem "7" "o" sha, pullItem "8" "someone" sha, pullItem "9" "someone" "short"]
    rd "open pulls: an outside pull that does not read is a refused item, and the rest is read"
      s!"{openLine "7" "own" "\"o\""}\n{openLine "8" "outside" "\"someone\""}\nrefused open pull 9: [0][2].head.sha: expected 40 hex digits"
      "openPulls" (f "pulls")
    discard <| page "ownpull" [pullItem "7" "o" "short"]
    ref "open pulls: the owner's pull that does not read refuses the answer" 1
      (exactly "watch read: openPulls is refused: [0][0].head.sha: expected 40 hex digits")
      #["read", "openPulls", "--owner", "o", f "ownpull"] (some "1")
    discard <| page "nouserpull" [pullItem "7" "o" sha (user? := some "null")]
    rd "open pulls: a pull with no user is read with no login, as an outside pull" (openLine "7" "outside" "null")
      "openPulls" (f "nouserpull")
    ref "watch read refuses an empty --owner" 2 (exactly "watch read: --owner is empty")
      #["read", "openPulls", "--owner", "", f "nouserpull"] (some "1")
    ref "watch argv refuses an empty --owner" 2 (exactly "watch argv: --owner is empty")
      #["argv", "main", "--repo", "o/r", "--owner", ""] (some "1")
    discard <| page "nolabels" [pullItem "7" "o" sha (labels := false)]
    ref "open pulls: the owner's pull with no labels refuses the answer" 1
      (exactly "watch read: openPulls is refused: [0][0].labels: missing")
      #["read", "openPulls", "--owner", "o", f "nolabels"] (some "1")

    let mergedAt (v : String) := s!",\"pull_request\":\{\"merged_at\":{v}}"
    discard <| page "closed" [closedItem "5" (mergedAt "\"2026-11-13T12:00:04Z\""), closedItem "6" (mergedAt "null"),
      closedItem "4" "", closedItem "3" ",\"pull_request\":{}"]
    rd "closes: merged, closed without a merge, an issue is skipped, no merged_at is refused"
      "closed number=5 author=own merged=true at=2026-11-13T12:00:04Z\nclosed number=6 author=own merged=false at=2026-11-13T12:00:04Z\nrefused close 3: [0][3].pull_request.merged_at: missing"
      "closedIssuesSince" (f "closed")
    discard <| page "closedbad" [closedItem "5" (mergedAt "null"), closedItem "6" (mergedAt "null") (user := "{}"),
      closedItem "7" (mergedAt "null") (closedAt := false), closedItem "8" (mergedAt "\"soon\"")]
    rd "closes: a close whose user, closed_at or merged_at does not read is a refused item"
      "closed number=5 author=own merged=false at=2026-11-13T12:00:04Z\nrefused close 6: [0][1].user.login: missing\nrefused close 7: [0][2].closed_at: missing\nrefused close 8: [0][3].pull_request.merged_at: expected YYYY-MM-DDTHH:MM:SSZ"
      "closedIssuesSince" (f "closedbad")
    discard <| page "closednonumber" [closedItem "5" (mergedAt "null") (number := false)]
    ref "closes: a close with no number refuses the answer" 1
      (exactly "watch read: closedIssuesSince is refused: [0][0].number: missing")
      #["read", "closedIssuesSince", "--owner", "o", f "closednonumber"] (some "1")

    discard <| page "reviewsmixed" [review "42" "COMMENTED" "1" "\"first\"",
      "{\"id\":44,\"user\":{\"login\":\"o\"},\"state\":\"COMMENTED\",\"pull_request_url\":\"https://api.github.com/repos/o/r/pulls/7\",\"body\":\"words\"}",
      review "45" "APPROVED" "3" "\"\""]
    rd "reviews: one review that does not read is a refused item, and the rest is read"
      s!"{said "42" "1" "COMMENTED" "first" (via := "no-key")}\n{said "45" "3" "APPROVED" "" (via := "no-key")}\nrefused review 44: [0][1].submitted_at: missing"
      "reviews" (f "reviewsmixed")

    let runItem (created : Bool) :=
      let c := if created then ",\"created_at\":\"2026-11-13T12:00:02Z\"" else ""
      s!"\{\"total_count\":1679,\"workflow_runs\":[\{\"id\":9,\"head_sha\":\"{sha}\",\"status\":\"queued\"{c}}]}\n"
    IO.FS.writeFile (tmp / "runs.json") (runItem true)
    let runLine := s!"run id=9 sha={sha} status=queued created=2026-11-13T12:00:02Z"
    rd "runs: one object, read without its total_count" runLine "runs" (f "runs")
    rd "runsAt reads the same shape" runLine "runsAt" (f "runs")
    IO.FS.writeFile (tmp / "runsbad.json") (runItem false)
    ref "runs: a run that does not read refuses the answer" 1
      (exactly "watch read: runs is refused: .workflow_runs[0].created_at: missing")
      #["read", "runs", "--owner", "o", f "runsbad"] (some "1")

    IO.FS.writeFile (tmp / "noconclusion.json")
      "[{\"total_count\":2,\"check_runs\":[{\"id\":1,\"name\":\"gate\"},{\"id\":2,\"name\":\"lint\",\"conclusion\":\"success\"}]}]\n"
    ref "checks: a run with no conclusion key refuses the answer" 1
      (exactly "watch read: checks is refused: [0].check_runs[0].conclusion: missing")
      #["read", "checks", "--owner", "o", f "noconclusion"] (some "1")
    IO.FS.writeFile (tmp / "counts.json")
      s!"[\{\"total_count\":2,\"check_runs\":{checksRuns}},\{\"total_count\":3,\"check_runs\":[]}]\n"
    ref "checks: a page with another total_count refuses the answer" 1
      (exactly "watch read: checks is refused: [1].total_count: expected 2, as on the first page")
      #["read", "checks", "--owner", "o", f "counts"] (some "1")

    IO.FS.writeFile (tmp / "pullopen.json") (pullItem "7" "o" sha)
    rd "pull: an open pull reads as the open list reads it" (openLine "7" "own" "\"o\"") "pull" (f "pullopen")
    let pullClosed (merged : Option String) (state := "closed") :=
      let m := match merged with | some v => s!",\"merged_at\":{v}" | none => ""
      s!"\{\"number\":7,\"user\":\{\"login\":\"someone\"},\"state\":\"{state}\"{m},\"closed_at\":\"2026-11-13T12:00:04Z\"}\n"
    IO.FS.writeFile (tmp / "pullmerged.json") (pullClosed (some "\"2026-11-13T12:00:04Z\""))
    rd "pull: a merged pull of another login" "closed number=7 author=outside merged=true at=2026-11-13T12:00:04Z"
      "pull" (f "pullmerged")
    IO.FS.writeFile (tmp / "pullclosed.json") (pullClosed (some "null"))
    rd "pull: a pull closed without a merge" "closed number=7 author=outside merged=false at=2026-11-13T12:00:04Z"
      "pull" (f "pullclosed")
    IO.FS.writeFile (tmp / "pullnomerged.json") (pullClosed none)
    ref "pull: a closed pull with no merged_at refuses the answer" 1
      (exactly "watch read: pull is refused: .merged_at: missing") #["read", "pull", "--owner", "o", f "pullnomerged"] (some "1")
    IO.FS.writeFile (tmp / "pullstate.json") (pullClosed (some "\"2026-11-13T12:00:04Z\"") (state := "draft"))
    ref "pull: another state refuses the answer" 1 (exactly "watch read: pull is refused: .state: expected open or closed")
      #["read", "pull", "--owner", "o", f "pullstate"] (some "1")

    let body (s : String) := s!"\{\"commit\":\{\"sha\":\"{s}\"}}"
    IO.FS.writeFile (tmp / "main.raw")
      s!"HTTP/2.0 200 OK\nContent-Type: application/json\r\nDate: Fri, 13 Nov 2026 12:00:01 GMT\r\n\r\n{body sha}"
    rd "main: the Date header and the body are read through the CR LF framing" s!"date 2026-11-13T12:00:01Z\nmain {sha}"
      "main" (tmp / "main.raw")
    IO.FS.writeFile (tmp / "nodate.raw") s!"HTTP/2.0 200 OK\nContent-Type: application/json\r\n\r\n{body sha}"
    ref "main: an answer with no Date header is refused" 1 (exactly "watch read: main is refused: no Date header")
      #["read", "main", "--owner", "o", (tmp / "nodate.raw").toString] (some "1")
    IO.FS.writeFile (tmp / "twodates.raw")
      s!"HTTP/2.0 200 OK\nDate: Fri, 13 Nov 2026 12:00:01 GMT\r\nDate: Fri, 13 Nov 2026 12:00:02 GMT\r\n\r\n{body sha}"
    ref "main: an answer with two Date headers is refused" 1 (exactly "watch read: main is refused: more than one Date header")
      #["read", "main", "--owner", "o", (tmp / "twodates.raw").toString] (some "1")
    IO.FS.writeFile (tmp / "shortmain.raw") s!"HTTP/2.0 200 OK\nDate: Fri, 13 Nov 2026 12:00:01 GMT\r\n\r\n{body "0123456"}"
    ref "main: a commit SHA that is not 40 hex digits is refused" 1
      (exactly "watch read: main is refused: .commit.sha: expected 40 hex digits")
      #["read", "main", "--owner", "o", (tmp / "shortmain.raw").toString] (some "1")

    for (route, want) in [
        ("main", "api --include repos/o/r/branches/main"),
        ("runs", "api repos/o/r/actions/workflows/ci.yml/runs?per_page=100"),
        ("openPulls", "api --paginate --slurp repos/o/r/pulls?state=open&per_page=100"),
        ("closedIssuesSince", "api --paginate --slurp repos/o/r/issues?state=closed&sort=updated&direction=desc&since=2026-11-13T12:00:01Z&per_page=100"),
        ("issueCommentsSince", "api --paginate --slurp repos/o/r/issues/comments?since=2026-11-13T12:00:01Z&per_page=100"),
        ("reviewCommentsSince", "api --paginate --slurp repos/o/r/pulls/comments?since=2026-11-13T12:00:01Z&per_page=100"),
        ("checks", s!"api --paginate --slurp repos/o/r/commits/{sha}/check-runs?per_page=100"),
        ("reviews", "api --paginate --slurp repos/o/r/pulls/7/reviews?per_page=100"),
        ("runsAt", s!"api repos/o/r/actions/workflows/ci.yml/runs?head_sha={sha}&per_page=5"),
        ("pull", "api repos/o/r/pulls/7")] do
      argv root s!"argv: {route} is {want}" want
        #[route, "--repo", "o/r", "--owner", "o", "--since", "2026-11-13T12:00:01Z", "--pr", "7", "--sha", sha]
    let needsRepo := exactly "watch argv needs --owner <login> and --repo <owner/name>"
    let noRead := exactly "watch argv: the route, or a flag it needs, does not read"
    ref "argv: a repo name with a dot-dot part is refused" 2 needsRepo
      #["argv", "main", "--repo", "../r", "--owner", "o"] (some "1")
    ref "argv: a short SHA is refused" 2 noRead
      #["argv", "checks", "--repo", "o/r", "--owner", "o", "--pr", "7", "--sha", "0123456"] (some "1")
    ref "argv: a Since route with no --since is refused" 2 noRead
      #["argv", "issueCommentsSince", "--repo", "o/r", "--owner", "o"] (some "1")
    for name in ["o/r/x", "o/r?x", "o/r#x", "o/r x", "o/r%2fx", "o/r&x", "o/r=x", "o/r:x", "o/.", "/r", "o"] do
      ref s!"argv: the repo name {name} is refused" 2 needsRepo #["argv", "main", "--repo", name, "--owner", "o"] (some "1")
    let cut (n : Nat) := String.ofList (sha.toList.take (sha.length - n))
    for (pr, head) in [("7/x", sha), ("-7", sha), ("7", cut 2 ++ "/x"), ("7", cut 1 ++ "G")] do
      ref s!"argv: checks with --pr {pr} --sha {head} is refused" 2 noRead
        #["argv", "checks", "--repo", "o/r", "--owner", "o", "--pr", pr, "--sha", head] (some "1")
    ref "argv: a time of another shape is refused" 2 noRead
      #["argv", "closedIssuesSince", "--repo", "o/r", "--owner", "o", "--since", "2026-11-13T12:00:01+00:00"] (some "1")
    ref "argv: 30 February is refused" 2 noRead
      #["argv", "closedIssuesSince", "--repo", "o/r", "--owner", "o", "--since", "2026-02-30T12:00:01Z"] (some "1")

    let captured := root / "gate" / "watch-fixtures" / "routes"
    let history := root / "gate" / "watch-fixtures" / "history-84"
    IO.FS.writeFile (tmp / "lines.jq") linesJq
    for route in ["runs", "openPulls", "closedIssuesSince", "issueCommentsSince", "reviewCommentsSince", "checks",
        "reviews", "runsAt", "pull"] do
      let file := (captured / s!"{route}.json").toString
      let out ← watch root #["read", route, "--owner", "kitimark", file] (some "1")
      let want ← jq #["-r", "--arg", "o", "kitimark", "--arg", "route", route, "-f", (tmp / "lines.jq").toString, file]
      expect s!"routes/{route}.json: every item reads, and the lines are the ones a jq of the same file gives"
        (out.exitCode == 0 && out.stderr.isEmpty && want.stderr.isEmpty && !want.stdout.isEmpty &&
          dropBodies out.stdout == want.stdout)
        s!"exit {out.exitCode}, stderr: {out.stderr}{want.stderr}; got: {dropBodies out.stdout}; want: {want.stdout}"
    let raw := fileLines (← IO.FS.readFile (captured / "main.raw"))
    let crEnded := raw.filter (·.endsWith "\r")
    let headers := (raw.drop 1).take 2 |>.filter fun l =>
      (l.startsWith "Content-Type: " || l.startsWith "Date: ") && l.endsWith "\r"
    expect "routes/main.raw keeps the CR bytes of its two header lines and of the empty line"
      (crEnded.length == 3 && headers.length == 2 && raw[3]? == some "\r") s!"{repr (raw.take 4)}"
    reads root "kitimark" "routes/main.raw: the captured --include answer reads through frame"
      "date 2026-11-28T20:03:02Z\nmain eb093a367e8c7c0847796af30bdbd31eb69d5819" "main" (captured / "main.raw")
    let mut named : List String := []
    for file in (← filesUnder captured) ++ (← filesUnder history) do
      let bytes ← IO.FS.readBinFile file
      let text := String.fromUTF8? bytes |>.getD (String.ofList (bytes.toList.map (Char.ofNat ·.toNat)))
      if namesPrivate text then named := named ++ [file.toString]
    expect "routes/ and history-84/ name no session, token, machine path or email" named.isEmpty s!"{named}"

    ref "watch replay is refused without MITOS_WATCH_TEST=1" 2
      (exactly "watch replay is for tests only: it needs MITOS_WATCH_TEST=1")
      #["replay", "--owner", "kitimark", (history / "push").toString]
    for seq in ["push", "past-the-page", "no-run"] do
      let out ← watch root #["replay", "--owner", "kitimark", (history / seq).toString] (some "1")
      let want ← IO.FS.readFile (history / seq / "expected.txt")
      expect s!"history-84 {seq}: the replay prints expected.txt"
        (out.exitCode == 0 && out.stderr.isEmpty && out.stdout == want) s!"exit {out.exitCode}, stderr: {out.stderr}"
      expect s!"history-84 {seq}: each noRun follows a second look that found no run at its head"
        (noRunAfterLook out.stdout) out.stdout

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.WatchCli
