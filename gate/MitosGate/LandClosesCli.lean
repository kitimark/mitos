import Lean.Data.Json
import MitosGate.LandCloses
import MitosGate.Util

/-!
# `mitos-gate land-closes`: the issues a land merge closes

`mitos-gate land-closes <owner/name> <pull.json> [<issues-dir>]` reads one pull request, as the
REST pull request routes return it, and prints one line, `{"pr": <n>, "named": [...]}`: the issue
numbers its body closes (`LandCloses.named`). With `<issues-dir>`, which holds
`issue-<n>.json` for a named `<n>` as `repos/<owner>/<name>/issues/<n>` returns it, the line
also has `"closes"`, the named numbers whose read is an open issue of this repository
(`LandCloses.closes`). A named number without its file is one that route did not find, and it is
not closed. A file that is not of its shape is refused with exit 1. A usage error is exit 2.
-/

open Lean (Json)

namespace MitosGate.LandClosesCli

private def field (k : String) (j : Json) : Except String Json := do
  let o ← j.getObj? |>.mapError fun _ => "expected an object"
  match o.get? k with
  | some v => return v
  | none => throw s!"{k}: missing"

private def nat (k : String) (j : Json) : Except String Nat := do
  (← field k j).getNat? |>.mapError fun _ => s!"{k}: expected a natural number"

private def str (k : String) (j : Json) : Except String String := do
  (← field k j).getStr? |>.mapError fun _ => s!"{k}: expected a string"

def pull (j : Json) : Except String (Nat × String) := do
  let n ← nat "number" j
  match ← field "body" j with
  | .null => return (n, "")
  | .str body => return (n, body)
  | _ => throw "body: expected a string or null"

def issue (j : Json) : Except String LandCloses.Issue := do
  let n ← nat "number" j
  let url ← str "repository_url" j
  let state ← str "state" j
  let isPull := (field "pull_request" j).toOption.isSome
  return ⟨n, url.toList, isPull, state.toList⟩

private def nats (ns : List Nat) : Json := Json.arr (ns.map fun n => Lean.toJson n).toArray

private def readJson (path : System.FilePath) (what : String) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => return j
  | .error e => throw (IO.userError s!"{what} is not JSON: {e}")

private def orThrow (what : String) : Except String α → IO α
  | .ok a => return a
  | .error e => throw (IO.userError s!"{what}: {e}")

def cli (args : List String) (usage : String) : IO UInt32 := do
  let some (repo, pullPath, dir?) := (match args with
    | [r, p] => some (r, p, none)
    | [r, p, d] => some (r, p, some d)
    | _ => none) | do
    IO.eprintln "land-closes takes <owner/name> <pull.json> and, optionally, <issues-dir>"
    IO.eprintln usage
    return 2
  unless LandCloses.repoName repo.toList do
    IO.eprintln (ciLine s!"land-closes: {repo.quote} is not a repository name")
    return 2
  try
    let (pr, body) ← orThrow "the pull request" (pull (← readJson pullPath "the pull request"))
    let named := LandCloses.named repo.toList body.toList
    let base := [("pr", Lean.toJson pr), ("named", nats named)]
    let some dir := dir? | do
      IO.println (Json.mkObj base).compress
      return 0
    unless ← System.FilePath.isDir dir do throw (IO.userError s!"{dir.quote} is not a folder")
    let mut reads : List (Nat × LandCloses.Issue) := []
    for n in named do
      let path := System.FilePath.mk dir / s!"issue-{n}.json"
      if ← path.pathExists then
        reads := (n, ← orThrow s!"issue {n}" (issue (← readJson path s!"issue {n}"))) :: reads
    let closes := LandCloses.closes repo.toList body.toList (reads.lookup ·)
    IO.println (Json.mkObj (base ++ [("closes", nats closes)])).compress
    return 0
  catch e =>
    IO.eprintln (ciLine s!"land-closes: refused: {e}")
    return 1

end MitosGate.LandClosesCli
