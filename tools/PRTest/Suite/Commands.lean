module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import PR.Client
public import TestSupport.Offline

@[expose] public section

/-!
Run the actual CLI with a private PATH containing only this fake gh. Compare every
argument of every attempted call, even for failures and ambiguous write outcomes.
-/
namespace PRTest.Suite.Commands

open MitosGateTest

def fake := r#"#!/bin/sh
set -eu
first=yes
if test -s "$LOG"; then first=no; fi
printf '%s\n' "$@" >> "$LOG"
echo private-detail >&2
case "$5" in
  GET)
    if test "$MODE" = read-error; then exit 1; fi
    if test "$MODE" = stale && test "$first" = no; then
      printf '%s\n' "$MOVED"
    else
      printf '%s\n' "$PR"
    fi ;;
  POST)
    if test "$MODE" = post-error; then exit 1; fi
    printf '%s\n' "$RECEIPT" ;;
  *) exit 2 ;;
esac
"#

def sha := "0123456789abcdef0123456789abcdef01234567"

def pr := r#"{"number":42,"state":"open","draft":false,"base":{"repo":{"full_name":"kitimark/mitos"}},"head":{"sha":""# ++ sha ++ r#""}}"#

def receipt (body : String) := r#"{"id":7,"issue_url":"https://api.github.com/repos/kitimark/mitos/issues/42","body":""# ++ body ++ r#""}"#

def get := ["api", "--hostname", "github.com", "--method", "GET", "-H", "Cache-Control: no-cache",
  "repos/kitimark/mitos/pulls/42"]

def post (body : String) := get ++ get ++ ["api", "--hostname", "github.com", "--method", "POST",
  "repos/kitimark/mitos/issues/42/comments", "--raw-field", "body=" ++ body]

def run (ctx : Context) : CheckM Unit := do
  let main := "tools/PR/Main.lean"
  TestSupport.tracked ctx.root #[main, "tools/PR/Client.lean", "tools/PR/Commands.lean"]
  let lean := (← Lean.findSysroot) / "bin" / "lean"
  IO.FS.withTempDir fun dir => do
    Workspace.writeFile dir "gh" fake
    Workspace.runOk "chmod" #["700", (dir / "gh").toString]
    let log := dir / "calls"
    let check (name : String) (args calls : List String) (status : UInt32) (message : String)
        (mode := "ok") (reply := pr) (result := receipt "/land") : CheckM Unit := do
      IO.FS.writeFile log ""
      let out ← TestSupport.offline ctx.root lean.toString
        (#["-DwarningAsError=true", "--run", main] ++ args.toArray)
        #[s!"PATH={dir}", s!"LOG={log}", s!"MODE={mode}", s!"PR={reply}",
          s!"MOVED={pr.replace sha (String.ofList sha.toList.reverse)}", s!"RECEIPT={result}"]
      let actual ← IO.FS.readFile log
      expectEq s!"{name} API calls" actual (String.join (calls.map (· ++ "\n")))
      let text := out.stdout ++ out.stderr
      expect name (out.exitCode == status && text.contains message &&
        !text.contains "private-detail" && (status == 0 || !text.contains "Posted "))
        s!"exit {out.exitCode}: {text}"
    for (args, body) in [(["land", "42"], "/land"), (["hold", "42"], "/hold"),
        (["bench", "42"], "/bench"), (["bench", "42", "--profile", "full"], "/bench full")] do
      check s!"preview {body}" args get 0
        s!"github.com/kitimark/mitos#42 at {sha}\nComment: {body}\nPreview only"
      check s!"post {body}" (args ++ ["--post"]) (post body) 0
        "Posted https://github.com/kitimark/mitos/pull/42#issuecomment-7\nWorkflow acceptance is unconfirmed"
        "ok" pr (receipt body)
    let args := ["land", "42", "--post"]
    for bad in [args ++ ["--post"], ["hold", "42", "43", "--post"],
        ["bench", "42", "--profile", "other"], ["land", "42", "--profile", "full"],
        ["land", "0"], ["land", "042"], ["land", "owner/repo#42"], ["merge", "42"]] do
      expectEq s!"reject {bad}" (PR.parse bad) none
    check "duplicate flag" (args ++ ["--post"]) [] 2 "usage:"
    check "another explicit request is one fresh comment" args (post "/land") 0
      "Posted https://github.com/kitimark/mitos/pull/42#issuecomment-8"
      "ok" pr ((receipt "/land").replace "id\":7" "id\":8")
    check "ambiguous PR" ["hold", "42", "43", "--post"] [] 2 "usage:"
    check "read failed" args get 1 "Cannot read" "read-error"
    for (label, bad) in [("repo", pr.replace "kitimark" "other"), ("number", pr.replace "42" "43"),
        ("closed", pr.replace "open" "closed"), ("draft", pr.replace "false" "true"),
        ("invalid head", pr.replace sha "secret"),
        ("null head", pr.replace sha (String.ofList (List.replicate 40 '0')))] do
      check label args get 1 "Cannot confirm" "ok" bad
    check "moved head" args (get ++ get) 1 "Preview again" "stale"
    let retry := "Posting unconfirmed. Check the PR before retrying"
    check "failed POST" args (post "/land") 1 retry "post-error"
    for (label, bad) in [("bad JSON", "{"), ("wrong command", receipt "/bench"),
        ("wrong PR", (receipt "/land").replace "42" "43"), ("no receipt", "{}")] do
      check label args (post "/land") 1 retry "ok" pr bad

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end PRTest.Suite.Commands
