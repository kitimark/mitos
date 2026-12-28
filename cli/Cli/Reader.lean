module

public import Cli.Found
public import Cli.Passed

public section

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
  /-- The build also needs the text of `file`, because the reader has to fit the project. -/
  fits : Bool := false

def readers : List Reader := [
  { name := "go", file := "go.mod", rels := ["uses", "can-be", "sends", "serves"]
    source := [("main.go", include_str ".." / "readers" / "go" / "main.go"), ("code.go", include_str ".." / "readers" / "go" / "code.go"),
      ("services.go", include_str ".." / "readers" / "go" / "services.go"), ("go.mod", include_str ".." / "readers" / "go" / "go.mod"),
      ("go.sum", include_str ".." / "readers" / "go" / "go.sum")]
    env := [("go", ["env", "GOVERSION", "GOOS", "GOARCH", "GOFLAGS", "GOWORK", "CGO_ENABLED"])]
    build := ("go", ["build", "-o", "reader", "."]) },
  -- Only the Lean that made a compiled file can read it, so the reader is built with the Lean of the project.
  { name := "lean", file := "lean-toolchain", rels := ["states", "computes", "proves", "names"], fits := true
    source := [("Main.lean", include_str ".." / "readers" / "lean" / "Main.lean"), ("Files.lean", include_str ".." / "readers" / "lean" / "Files.lean")]
    -- Git ignores what Lake builds. A trace has the hash of each file that it made.
    env := [("sh", ["-c", "find . -name '*.trace' -path '*/.lake/build/lib/*' -not -path '*/.lake/packages/*' -exec cksum {} + | sort"])]
    build := ("sh", ["-c", "lean -o Files.olean -c files.c Files.lean && LEAN_PATH=. lean -c reader.c Main.lean && leanc -O3 -o reader files.c reader.c && rm files.c reader.c Files.olean"]) }]

/-- Whether this file turns the reader on. -/
def named (r : Reader) (f : String) : Bool := (f.splitOn "/").getLast! == r.file

/-- Where a user keeps what can be made again. -/
def home : IO System.FilePath := do
  if let some d := ← IO.getEnv "XDG_CACHE_HOME" then return d
  if let some d := ← IO.getEnv "HOME" then return System.FilePath.mk d / ".cache"
  throw (.userError "HOME is not set")

/-- Build the reader once for each version of its source. -/
private def built (r : Reader) (root : String) (onDisk : List String) : IO System.FilePath := do
  -- The one nearest to the root speaks for the project.
  let first := (onDisk.filter (named r)).mergeSort (fun a b => (a.splitOn "/").length ≤ (b.splitOn "/").length) |>.head?
  let source ← match r.fits, first with
    | true, some f => do pure ((r.file, ← IO.FS.readFile s!"{root}/{f}") :: r.source)
    | _, _ => pure r.source
  let dir := (← home) / "mitos" / s!"{r.name}-{hash source}"
  let exe := dir / "reader"
  unless ← exe.pathExists do
    IO.FS.createDirAll dir
    for (f, text) in source do IO.FS.writeFile (dir / f) text
    IO.eprintln s!"mitos: building the reader {r.name}, once"
    -- Inside of `lake`, this variable names the Lean of another project.
    discard <| sh r.build.1 r.build.2.toArray dir.toString #[("ELAN_TOOLCHAIN", none)]
  return exe

/-- Keep the output of a reader for the exact files that it read. -/
def kept (root name : String) (key : UInt64) (make : IO String) : IO String := do
  let dir := System.FilePath.mk (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "mitos-read"] root).trimAscii.copy
  let file := s!"{name.replace "/" "_"}-{key}"
  if ← (dir / file).pathExists then return ← IO.FS.readFile (dir / file)
  let text ← make
  IO.FS.createDirAll dir
  -- Only the newest is kept: it can be large, and an old one is of no use.
  for e in ← dir.readDir do if e.fileName.startsWith s!"{name.replace "/" "_"}-" then IO.FS.removeFile e.path
  IO.FS.writeFile (dir / s!"tmp-{file}") text
  IO.FS.rename (dir / s!"tmp-{file}") (dir / file)
  return text

def Reader.read (r : Reader) (root tree : String) (onDisk : List String) (calls : List String) : IO Found := do
  try
    let env ← r.env.mapM fun (c, as) => sh c as.toArray root
    let text ← kept root r.name (hash (tree, env, r.source, calls)) do sh (← built r root onDisk).toString (root :: calls).toArray root
    match Found.parse r.name r.rels text with
    | .ok f => return f
    | .error e => return .fail "reader" r.name r.rels e
  catch e => return .fail "reader" r.name r.rels (((toString e).take 600).copy)

end Cli
