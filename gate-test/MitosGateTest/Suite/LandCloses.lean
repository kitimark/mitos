module

public import Lean.Data.Json
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate land-closes <owner/name> <pull.json> [<issues-dir>]` on the gate binary: the issues a
pull request's body names with a closing keyword, and, given the issues Land read, the ones it
closes, which are the open issues of the same repository with the same number. A missing folder,
an issue or pull of another shape and a bad argument list are refused. The cases write the pull and
issue answers as JSON files in a scratch directory.
-/

namespace MitosGateTest.Suite.LandCloses

open Lean
open System (FilePath)

def api : String := "https://api.github.com/repos"

def pull (n : Nat) (body : String) : String :=
  (Json.mkObj [("number", toJson n), ("body", toJson body), ("title", toJson "x")]).compress

/-- The issue answer Land reads for issue `n`, with any fields of `extra` added or replaced. -/
def issue (n : Nat) (state : String) (repo := "kitimark/mitos") (extra : List (String × Json) := [])
    (drop : List String := []) : String :=
  let base : List (String × Json) :=
    [("number", toJson n), ("repository_url", toJson s!"{api}/{repo}"), ("state", toJson state),
      ("title", toJson "x")]
  let fields := (base.filter fun (k, _) => !drop.contains k && !(extra.any (·.1 == k))) ++ extra
  (Json.mkObj fields).compress

/-- One run: exit `code`, the standard output `out` (without its trailing newlines), and, when
`err` is not empty, `err` in the standard error. -/
def expectRun (root : FilePath) (name : String) (args : Array String) (code : UInt32) (out : String)
    (err : String := "") : CheckM Unit := do
  let r ← Workspace.runGate root (#["land-closes"] ++ args) (timeoutMs := some 60000)
  let ok := r.exitCode == code && Workspace.chomp r.stdout == out &&
    (err.isEmpty || Workspace.has r.stderr err)
  expect name ok s!"exit {r.exitCode}, stdout [{r.stdout}], stderr [{r.stderr}]"

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  IO.FS.withTempDir fun tmp => do
    let pullFile := (tmp / "pull.json").toString
    let issues := tmp / "issues"
    let dir := issues.toString
    let fresh : IO Unit := do
      if ← issues.pathExists then IO.FS.removeDirAll issues
      IO.FS.createDirAll issues
    let put (n : Nat) (text : String) : IO Unit := IO.FS.writeFile (issues / s!"issue-{n}.json") text
    let repo := "kitimark/mitos"

    IO.FS.writeFile pullFile (pull 7
      "<!-- marker -->\r\nCloses #509, fixes kitimark/mitos#485.\r\n\r\nPart of #179\r\n- Resolves #12\r\nCloses other/mitos#13")
    expectRun root "named-from-the-body" #[repo, pullFile] 0 "{\"named\":[509,485,12],\"pr\":7}"

    fresh
    put 509 (issue 509 "open")
    put 485 (issue 485 "closed")
    put 12 (issue 12 "open")
    expectRun root "closes-the-open-ones" #[repo, pullFile, dir] 0
      "{\"closes\":[509,12],\"named\":[509,485,12],\"pr\":7}"

    fresh
    put 509 (issue 509 "open")
    expectRun root "an-issue-not-found-is-not-closed" #[repo, pullFile, dir] 0
      "{\"closes\":[509],\"named\":[509,485,12],\"pr\":7}"

    fresh
    put 509 (issue 509 "open" (extra := [("pull_request", Json.mkObj [("url", toJson "x")])]))
    put 485 (issue 485 "open" "other/mitos")
    put 12 (issue 12 "open" (extra := [("number", toJson (13 : Nat))]))
    expectRun root "a-pull-another-repository-or-another-number-is-not-closed" #[repo, pullFile, dir] 0
      "{\"closes\":[],\"named\":[509,485,12],\"pr\":7}"

    expectRun root "a-missing-folder-is-refused" #[repo, pullFile, (tmp / "no-such-folder").toString] 1 ""
      "is not a folder"

    fresh
    put 509 (issue 509 "open" (drop := ["repository_url"]))
    expectRun root "an-issue-of-another-shape-is-refused" #[repo, pullFile, dir] 1 ""
      "issue 509: repository_url: missing"
    put 509 "not JSON\n"
    expectRun root "an-issue-not-json-is-refused" #[repo, pullFile, dir] 1 "" "issue 509 is not JSON"

    IO.FS.writeFile pullFile "{\"number\": 8, \"body\": null}\n"
    expectRun root "a-null-body-names-none" #[repo, pullFile] 0 "{\"named\":[],\"pr\":8}"
    IO.FS.writeFile pullFile "{\"number\": 8}\n"
    expectRun root "a-missing-body-is-refused" #[repo, pullFile] 1 "" "body: missing"
    IO.FS.writeFile pullFile "{\"number\": 8, \"body\": 5}\n"
    expectRun root "a-body-of-another-type-is-refused" #[repo, pullFile] 1 "" "body: expected a string or null"
    IO.FS.writeFile pullFile "{\"number\": -8, \"body\": \"\"}\n"
    expectRun root "a-number-of-another-type-is-refused" #[repo, pullFile] 1 ""
      "number: expected a natural number"

    IO.FS.writeFile pullFile (pull 9 "Closes #1")
    expectRun root "a-bad-repository-name-is-usage" #["kitimark/mitos/x", pullFile] 2 ""
      "is not a repository name"
    expectRun root "too-few-arguments-is-usage" #[repo] 2 "" "land-closes takes"
    expectRun root "too-many-arguments-is-usage" #[repo, pullFile, dir, "extra"] 2 "" "land-closes takes"

    IO.FS.writeFile pullFile (pull 10 ("\n".intercalate ((List.range 11).map (s!"Closes #{· + 1}"))))
    expectRun root "more-than-ten-name-none" #[repo, pullFile] 0 "{\"named\":[],\"pr\":10}"

    IO.FS.writeFile pullFile (pull 11 "Closes #4\na\r\r    Closes #5")
    expectRun root "a-lone-carriage-return-stops-reading" #[repo, pullFile] 0 "{\"named\":[4],\"pr\":11}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LandCloses
