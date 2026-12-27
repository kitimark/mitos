import Cli.Passed
import Lean.Data.Json
import Mitos.Ledger
/-!
# The readers that come with Mitos and are not written in Lean

The program carries their source. A reader is built once for a user, and its output is kept under `.git` for the
exact files that it read.
-/

set_option autoImplicit false

namespace Cli
open Mitos

structure Reader where
  name : String
  /-- It runs only if the repository has a file with this name. -/
  file : String
  rels : List String
  source : List (String × String)
  /-- Commands whose output changes when the result can. -/
  env : List (String × List String)
  build : String × List String

def readers : List Reader := [
  { name := "go", file := "go.mod", rels := ["uses", "can-be", "sends", "serves"]
    source := [("main.go", include_str ".." / "readers" / "go" / "main.go"), ("go.mod", include_str ".." / "readers" / "go" / "go.mod"),
      ("go.sum", include_str ".." / "readers" / "go" / "go.sum")]
    env := [("go", ["env", "GOVERSION", "GOOS", "GOARCH", "GOFLAGS", "GOWORK", "CGO_ENABLED"])]
    build := ("go", ["build", "-o", "reader", "."]) }]

/-- What a reader printed, in the terms of the ledger. -/
structure Found where
  links : List Link := []
  reports : List Report := []

private def fail (r : Reader) (why : String) : Found :=
  { reports := r.rels.map fun rel => ⟨s!"reader {r.name}", rel, [], .tool, [⟨none, none, s!"the reader {r.name} failed: {why}"⟩]⟩ }

private def place (s : String) : Place :=
  match s.splitOn ":" with
  | [f, n] => ⟨f, n.toNat?.getD 0⟩
  | _ => ⟨s, 0⟩

/-- Every line is a link, a hole or "I read this relation". A line that is none of them is an error. -/
def Found.parse (r : Reader) (text : String) : Except String Found := do
  let mut links := #[]
  let mut holes : Std.HashMap (String × String) (List Hole) := {}
  let mut read := #[]
  for l in lines text do
    let j ← Lean.Json.parse l
    let get (k : String) := (j.getObjValAs? String k).toOption
    let some unit := get "unit" | throw s!"a line has no unit: {l}"
    let some rel := get "rel" | throw s!"a line has no relation: {l}"
    unless r.rels.contains rel do throw s!"a line has an unknown relation: {l}"
    if let some why := get "hole" then
      holes := holes.insert (unit, rel) (⟨(get "from").map ([·]), (get "to").map ([·]), why⟩ :: holes.getD (unit, rel) [])
    else if (j.getObjValAs? Bool "read").toOption == some true then read := read.push (unit, rel, (get "reader").getD r.name)
    else match get "from", get "to" with
      | some a, some b => links := links.push ⟨unit, rel, [a], [b], place ((get "at").getD ""), r.name⟩
      | _, _ => throw s!"a link has no end: {l}"
  let reports := read.toList.map fun (u, rel, who) => ⟨u, rel, [who], .tool, (holes.getD (u, rel) []).reverse⟩
  for l in links do
    unless read.any fun (u, rel, _) => u == l.unit && rel == l.rel do throw s!"no line says that {l.rel} was read in {l.unit}"
  return ⟨links.toList, reports⟩

private def home : IO System.FilePath := do
  if let some d := ← IO.getEnv "XDG_CACHE_HOME" then return d
  if let some d := ← IO.getEnv "HOME" then return System.FilePath.mk d / ".cache"
  throw (.userError "HOME is not set")

/-- Build the reader once for each version of its source. -/
private def built (r : Reader) : IO System.FilePath := do
  let dir := (← home) / "mitos" / s!"{r.name}-{hash r.source}"
  let exe := dir / "reader"
  unless ← exe.pathExists do
    IO.FS.createDirAll dir
    for (f, text) in r.source do IO.FS.writeFile (dir / f) text
    IO.eprintln s!"mitos: building the reader {r.name}, once"
    discard <| sh r.build.1 r.build.2.toArray dir.toString
  return exe

def Reader.read (r : Reader) (root tree : String) : IO Found := do
  try
    let env ← r.env.mapM fun (c, as) => sh c as.toArray root
    let key := s!"{r.name}-{hash (tree, env, r.source)}"
    let dir := System.FilePath.mk (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "mitos-read"] root).trimAscii.copy
    let kept := dir / key
    let text ← if ← kept.pathExists then IO.FS.readFile kept else do
      let exe ← built r
      let text ← sh exe.toString #[root] root
      IO.FS.createDirAll dir
      -- Only the newest is kept: it can be large, and an old one is of no use.
      for e in ← dir.readDir do if e.fileName.startsWith s!"{r.name}-" then IO.FS.removeFile e.path
      IO.FS.writeFile (dir / s!"tmp-{key}") text
      IO.FS.rename (dir / s!"tmp-{key}") kept
      pure text
    match Found.parse r text with
    | .ok f => return f
    | .error e => return fail r e
  catch e => return fail r (((toString e).take 600).copy)

end Cli
