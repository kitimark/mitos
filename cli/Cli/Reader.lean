module

public import Cli.Lake
public import Cli.Passed
public import Lean.Data.Json
public import Mitos.Ledger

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
    source := [("Main.lean", include_str ".." / "readers" / "lean" / "Main.lean")]
    -- Git ignores what Lake builds. A trace has the hash of each file that it made.
    env := [("sh", ["-c", "find . -name '*.trace' -path '*/.lake/build/lib/*' -not -path '*/.lake/packages/*' -exec cksum {} + | sort"])]
    build := ("sh", ["-c", "lean -c reader.c Main.lean && leanc -O3 -o reader reader.c && rm reader.c"]) }]

/-- Whether this file turns the reader on. -/
def named (r : Reader) (f : String) : Bool := (f.splitOn "/").getLast! == r.file

/-- The lines of a declaration, in the text with the hash `of` that the compiled file was made from. -/
structure Span where
  name : String
  file : String
  first : Nat
  last : Nat
  of : String

/-- As Lake makes it: line ends do not count. The reader for Lean has the same. -/
def textHash (text : String) : String :=
  let h := mixHash 1723 (hash (text.replace "\r\n" "\n"))
  let digits := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - digits.length) ++ digits

/-- What a reader printed, in the terms of the ledger. -/
structure Found where
  links : List Link := []
  reports : List Report := []
  /-- The calls that an extension asked for, as the reader printed them. -/
  calls : List Lean.Json := []
  /-- Each name that the reader has read, by a relation that has such names at its `from` end. -/
  names : List (String × String) := []
  spans : List Span := []
  /-- The file that has each name. -/
  homes : Std.HashMap String String := {}
  /-- The files that each group of names comes from. -/
  groups : Std.HashMap String (Std.HashSet String) := {}

/-- A name that nobody listed could be in any group. -/
def Found.inside (f : Found) (group : String) (n : Name) : Bool :=
  match f.groups[group]?, f.homes[n.headD ""]? with
  | some files, some home => files.contains home
  | _, _ => true

/-- A reader that fails has read nothing, and that opens each answer that needs it. -/
def Found.fail (what name : String) (rels : List String) (why : String) : Found :=
  { reports := rels.map fun rel => ⟨name, rel, [], .tool, [⟨none, none, s!"the {what} {name} failed: {why}", none⟩]⟩ }

private def place (s : String) : Place :=
  match s.splitOn ":" with
  | [f, n] => ⟨f, n.toNat?.getD 0⟩
  | _ => ⟨s, 0⟩

/-- Every line is a link, a hole, a name or "I read this relation". A line that is none of them is an error. -/
def Found.parse (name : String) (rels : List String) (text : String) : Except String Found := do
  let mut links := #[]
  let mut holes : Std.HashMap (String × String) (List Hole) := {}
  let mut read := #[]
  let mut calls := #[]
  let mut names := #[]
  let mut spans := #[]
  let mut homes : Std.HashMap String String := {}
  let mut groups : Std.HashMap String (Std.HashSet String) := {}
  for l in lines text do
    let j ← Lean.Json.parse l
    if (j.getObjValAs? Bool "call").toOption == some true then
      calls := calls.push j
      continue
    if let .ok g := j.getObjValAs? String "group" then
      groups := groups.insert g (.ofList (← j.getObjValAs? (Array String) "in").toList)
      continue
    let get (k : String) := (j.getObjValAs? String k).toOption
    let some unit := get "unit" | throw s!"a line has no unit: {l}"
    let some rel := get "rel" | throw s!"a line has no relation: {l}"
    unless rels.contains rel do throw s!"a line has an unknown relation: {l}"
    if let some n := get "name" then
      names := names.push (rel, n)
      if let some file := get "in" then homes := homes.insert n file
      if let (some file, some of, .ok first, .ok last) := (get "file", get "of", j.getObjValAs? Nat "first", j.getObjValAs? Nat "last") then
        spans := spans.push ⟨n, file, first, last, of⟩
    else if let some why := get "hole" then
      holes := holes.insert (unit, rel) (⟨(get "from").map ([·]), (get "to").map ([·]), why, get "among"⟩ :: holes.getD (unit, rel) [])
    else if (j.getObjValAs? Bool "read").toOption == some true then read := read.push (unit, rel, (get "reader").getD name)
    else match get "from", get "to" with
      | some a, some b => links := links.push ⟨unit, rel, [a], [b], place ((get "at").getD ""), name⟩
      | _, _ => throw s!"a link has no end: {l}"
  let reports := read.toList.map fun (u, rel, who) => ⟨u, rel, [who], .tool, (holes.getD (u, rel) []).reverse⟩
  for l in links do
    unless read.any fun (u, rel, _) => u == l.unit && rel == l.rel do throw s!"no line says that {l.rel} was read in {l.unit}"
  return ⟨links.toList, reports, calls.toList, names.toList, spans.toList, homes, groups⟩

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
private def kept (root name : String) (key : UInt64) (make : IO String) : IO String := do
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

/-! ### Extensions that a project writes in Lean -/

/-- What an extension says about itself. -/
structure Wants where
  dir : String
  name : String
  files : List String
  calls : List String
  rels : List String
  newCode : Bool

private def program (root dir : String) : String := s!"{root}/{dir}/.lake/build/bin/extension"

/-- Build the package in `dir`. Lean checks its proofs here. -/
def extension (root tree dir : String) : IO Wants := do
  let text ← kept root s!"wants-{dir}" (hash (tree, dir)) do
    if (← IO.Process.output { cmd := "git", args := #["check-ignore", "-q", s!"{dir}/.lake/"], cwd := some root }).exitCode != 0 then
      throw (.userError s!"add `.lake/` to .gitignore, or each build of the extension {dir} counts as a change")
    let out ← IO.Process.output { cmd := "lake", args := #["build", "extension"], cwd := some s!"{root}/{dir}" }
    if out.exitCode != 0 then throw (.userError s!"the extension {dir} does not compile:\n{out.stdout}{out.stderr}")
    sh (program root dir) #["wants"] root
  let j ← IO.ofExcept (Lean.Json.parse text)
  let list (k : String) : IO (List String) := do return (← IO.ofExcept (j.getObjValAs? (Array String) k)).toList
  return ⟨dir, ← IO.ofExcept (j.getObjValAs? String "name"), ← list "files", ← list "calls", ← list "rels", ← IO.ofExcept (j.getObjValAs? Bool "newCode")⟩

/-- Why a proved extension does not run what it proved, or rests on more than Lean's own three axioms. -/
private def refused (root dir : String) (onDisk : List String) : IO (List String) := IO.FS.withTempDir fun tmp => do
  -- The check looks at the module `Extension`, so the program has to be made from it.
  let roots := ((← readPackages root (onDisk.filter (below dir))).flatMap (·.targets)).filter (·.name == "extension") |>.map (·.globs)
  unless roots == [["Extension"]] do return ["its program is not made from Extension.lean"]
  let file := (tmp / "Check.lean").toString
  IO.FS.writeFile file (include_str ".." / "readers" / "proof" / "Check.lean")
  let out := lines (← sh "lake" #["env", "lean", file] s!"{root}/{dir}")
  unless out.contains "checked" do throw (.userError s!"its proof could not be checked: {out}")
  return out.filterMap fun l => (l.dropPrefix? "no: ").map (·.copy)

def Wants.read (w : Wants) (root tree : String) (onDisk : List String) (calls : List Lean.Json) (salt : UInt64) : IO Found := do
  try
    let text ← kept root s!"extension-{w.dir}" (hash (tree, w.dir, salt)) do
      let mut files : Array Lean.Json := #[]
      for f in onDisk do
        if w.files.any (globMatch · f) then
          files := files.push (.mkObj [("path", f), ("text", ← IO.FS.readFile s!"{root}/{f}")])
      let mine := calls.filter fun c => (c.getObjValAs? String "to").toOption.any fun to =>
        w.calls.any fun n => to == n || to.endsWith ("." ++ n) || to.endsWith ("/" ++ n)
      let input := (Lean.Json.mkObj [("files", .arr files), ("calls", .arr mine.toArray)]).compress
      let out ← IO.FS.withTempDir fun tmp => do
        IO.FS.writeFile (tmp / "input.json") input
        sh (program root w.dir) #["read", (tmp / "input.json").toString] root
      if (out.splitOn s!"{w.name} (proved)").length > 1 then
        let no ← refused root w.dir onDisk
        unless no.isEmpty do throw (.userError s!"it says that it is proved, and {", ".intercalate no}")
      pure out
    match Found.parse w.name w.rels text with
    | .ok f => return f
    | .error e => return .fail "extension" w.name w.rels e
  catch e => return .fail "extension" w.name w.rels (((toString e).take 600).copy)

end Cli
