module

public import Lean.Data.Json
public import PR.Commands

@[expose] public section

namespace PR

open Lean (Json)

def repo := "kitimark/mitos"

def usage := "usage: mitos-pr (land|hold|bench) PR [--profile full (bench only)] [--post]\n" ++
  "Use one positive decimal PR number for github.com/kitimark/mitos. Preview is the default."

/-- A second read is a last client-side check against the preview. It cannot pin a
GitHub comment to a commit. Only the trusted workflow can decide what to act on. -/
def submission (r : Request) (shown current : String) : Option String :=
  if r.post && shown == current then some r.action.body else none

theorem submission_iff (r : Request) (shown current body : String) :
    submission r shown current = some body ↔
      r.post = true ∧ shown = current ∧ r.action.body = body := by
  unfold submission
  split <;> simp_all

/- GitHub JSON and process glue. Never show GitHub's raw response or a process error:
both can contain untrusted text. Only the two REST routes below are used. -/
def readHead (number : Nat) (pr : Json) : Except String String := do
  let base ← pr.getObjVal? "base"
  let repoName ← (← base.getObjVal? "repo").getObjValAs? String "full_name"
  let n ← pr.getObjValAs? Nat "number"
  let state ← pr.getObjValAs? String "state"
  let draft ← pr.getObjValAs? Bool "draft"
  let sha ← (← pr.getObjVal? "head").getObjValAs? String "sha"
  unless n == number && repoName == repo && state == "open" && !draft do
    throw "unexpected target"
  unless sha.length == 40 && sha.toList.any (· != '0') &&
      sha.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw "invalid head"
  return sha

def receipt (r : Request) (comment : Json) : Except String Nat := do
  let url ← comment.getObjValAs? String "issue_url"
  let body ← comment.getObjValAs? String "body"
  let id ← comment.getObjValAs? Nat "id"
  unless url == s!"https://api.github.com/repos/{repo}/issues/{r.number}" &&
      body == r.action.body && id > 0 do throw "unexpected comment"
  return id

private def api (args : Array String) : IO (Option Json) := do
  try
    let output ← IO.Process.output {
      cmd := "gh"
      args := #["api", "--hostname", "github.com"] ++ args
      env := #[("GH_PROMPT_DISABLED", some "1")] }
    if output.exitCode != 0 then return none
    return (Json.parse output.stdout).toOption
  catch _ => return none

private def head (number : Nat) : IO String := do
  let some pr ← api #["--method", "GET", "-H", "Cache-Control: no-cache",
      s!"repos/{repo}/pulls/{number}"] |
    throw <| IO.userError s!"Cannot read {repo}#{number}. Check gh, PR number and read access."
  let .ok sha := readHead number pr |
    throw <| IO.userError s!"Cannot confirm {repo}#{number}. Check the repository, open non-draft PR and head."
  return sha

private def request (r : Request) : IO Unit := do
  let shown ← head r.number
  IO.println s!"github.com/{repo}#{r.number} at {shown}\nComment: {r.action.body}"
  unless r.post do
    IO.println "Preview only. Add --post to send one new comment."
    return
  (← IO.getStdout).flush
  let some body := submission r shown (← head r.number) |
    throw <| IO.userError "The PR head changed. Preview again before posting."
  let response ← api #["--method", "POST", s!"repos/{repo}/issues/{r.number}/comments",
    "--raw-field", s!"body={body}"]
  let some id := response.bind (fun j => (receipt r j).toOption) |
    throw <| IO.userError "Posting unconfirmed. Check the PR before retrying to avoid a duplicate. Check comment access."
  IO.println s!"Posted https://github.com/{repo}/pull/{r.number}#issuecomment-{id}"
  IO.println "Workflow acceptance is unconfirmed. Check the PR and Actions."

@[no_expose]
def run (args : List String) : IO UInt32 := do
  let some r := parse args | IO.eprintln usage; return 2
  try
    request r
    return 0
  catch e =>
    IO.eprintln s!"mitos-pr: {e}"
    return 1

end PR
