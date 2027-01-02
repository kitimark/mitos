module

public import Cli.Commands.Options
public import Cli.DeclaredIn
public import Cli.Head
public import Cli.Near
public import Cli.Report
public import Cli.Languages

public section

/-!
# The forms of an answer, and what `outline`, `at` and `show` have in common

An experiment. In the forms `name` and `line` another program reads standard output. So what can be missing goes to standard error, and the exit code is 3.
-/

namespace Cli.Commands
open Decl

/-- Says it on standard error. The exit code is 3 if there is something. -/
def sayOpen (why : List String) : IO UInt32 := do
  for l in why do IO.eprintln s!"mitos: {l}"
  return if why.isEmpty then 0 else 3

/-- A declaration of a file with its head, and how deep it stands in others. -/
structure Row where
  /-- Several have one place, such as the names of one `const (…)`. -/
  names : List String
  decl : Decl
  head : Head
  deep : Nat := 0
  members : Nat := 0
  /-- Functions right inside of it, if it is long. -/
  inside : Nat := 0

instance : Inhabited Row := ⟨⟨[], { name := "", file := "", first := 0, last := 0 }, ⟨0, "", "", ""⟩, 0, 0, 0⟩⟩

/-- A name without what the place says already: the folder in Go, and the file in TypeScript. -/
def shortName (d : Decl) : String :=
  let last := (d.name.splitOn "/").getLastD ""
  -- In C and C++ a class and a namespace stand in the name too, and only a folder before it.
  if d.kind == .unnamed || d.file.endsWith ".lean" || Head.tongue d.file == .c && !d.file.contains '/' then d.name else let ps := last.splitOn "."; if ps.length > 1 then ".".intercalate (ps.drop 1) else last

/-- What stands before a name of Lean and is not written at it: `Ir.Only` for `def Net.take` that is `Ir.Only.Net.take`. Nothing if its line does not have the name, as in an
instance without one. -/
def spaceOf (name head : String) : Option String :=
  let words := ((head.map fun c => if "([{:⦃".contains c then ' ' else c).splitOn " ").map fun w => if w.endsWith "." then (w.dropEnd 1).copy else w
  words.findSome? fun w => if w == "" then none else if name == w then some "" else
    if name.endsWith ("." ++ w) then some (name.dropEnd (w.length + 1)).copy else none

#guard spaceOf "Ir.Only.Net.take" "def Net.take (N : Net σ) : Nat" == some "Ir.Only" && spaceOf "twice" "def twice (n : Nat)" == some "" && spaceOf "A.b" "theorem b.{u} (x : A.b)" == some "A" &&
  spaceOf "A.instX" "instance : X Y" == none

/-- The folders around a path, the nearest first, and the path itself before them. -/
def foldersOf (path : String) : List String :=
  let ps := (path.splitOn "/").filter (· != "")
  (List.range (ps.length + 1)).map fun i => "/".intercalate (ps.take (ps.length - i))

#guard foldersOf "a/b/c.go" == ["a/b/c.go", "a/b", "a", ""] && foldersOf "" == [""]

/-- The `README.md` that says how this file or folder works: the nearest one. That of the whole repository only if that was asked for. -/
def readmeOf (root path : String) : IO (Option String) := do
  for f in foldersOf path do
    if f == "" && path != "" then return none
    let r := if f == "" then "README.md" else f ++ "/README.md"
    if ← System.FilePath.pathExists s!"{root}/{r}" then return some r
  return none

/-- Whether this is worth a line though it has no name: a test in TypeScript. -/
private def isTest (d : Decl) : Bool := ["describe", "it", "test"].any fun w => d.name.startsWith (w ++ "(") || d.name.startsWith (w ++ ".")

/-- What is right inside of `d`, and not inside of one that is there itself. -/
def rightIn (d : Decl) (ds : List Decl) : List Decl :=
  let here := (ds.filter fun e => e.kind == .inner && d.first ≤ e.first && e.last ≤ d.last && e.place != d.place).mergeSort fun a b => a.first < b.first || a.first == b.first && a.last ≥ b.last
  (here.foldl (init := ((#[] : Array Decl), 0)) fun (out, to) e => if e.first > to then (out.push e, e.last) else (out, to)).1.toList

/-- One row for each place, in the order of the file. `all` also has members and what has no name. -/
def rowsOf (ds : List Decl) (text : Array String) (all : Bool) : List Row := Id.run do
  let mut out : Array Row := #[]
  let inOrder := ds.mergeSort fun a b => a.first < b.first || a.first == b.first && a.last ≥ b.last
  let mut open_ : List (Decl × Nat) := [] -- what is around this, the innermost first, with its row
  for d in inOrder do
    open_ := open_.filter fun (o, _) => o.last ≥ d.last && (o.place != d.place || o.kind == .unnamed)
    if d.kind == .part && !all then
      if let some (_, i) := open_.find? (·.1.kind == .named) then out := out.modify i fun r => { r with members := r.members + 1 }
      continue
    -- In this order those of one place stand side by side, so only the last row can be it.
    if out.back?.any (·.decl.place == d.place) then
      let i := out.size - 1
      if out[i]!.decl.kind == d.kind then out := out.modify i fun r => { r with names := r.names ++ [d.name] }; continue
    let h := Head.of d.file (d.kind == .part) d.first ((text.extract (d.first - 1) d.last).toList)
    -- In `const ( … )` the word stands before the bracket.
    let word := ((open_.find? (·.1.kind == .unnamed)).map fun (o, _) => (o.name.splitOn " ").headD "").getD ""
    let h := if h.kind != "" then h else { h with kind := word, text := s!"{word} {h.text}" }
    let shown := d.kind != .unnamed || all || isTest d
    if shown then
      out := out.push { names := [d.name], decl := d, head := h, deep := (open_.filter fun (o, _) => o.kind != .unnamed || all || isTest o).length }
    open_ := (d, out.size - 1) :: open_
  return out.toList.map fun r =>
    if r.names.length < 2 then r else
      let short := r.names.map fun n => shortName { r.decl with name := n }
      { r with head := { r.head with text := s!"{r.head.kind} {", ".intercalate (short.take 12)}{if short.length > 12 then s!", … {short.length} names" else ""}" } }

/-- A file that was asked about or found in a folder, parsed. -/
structure Parsed where
  file : String
  text : Array String := #[]
  decls : List Decl := []

/-- Parse these files. With `inner` there are the functions inside of others too. -/
def parse (root : String) (files : List String) (inner : Bool := false) : IO (List Parsed × List String) := do
  let read ← declsOf root files "" inner
  let by_ := read.decls.foldl (init := (∅ : Std.HashMap String (Array Decl))) fun m d => m.insert d.file ((m.getD d.file #[]).push d)
  let out ← files.filterMapM fun f => do
    let .ok text ← (IO.FS.readFile s!"{root}/{f}").toBaseIO | return none
    return some { file := f, text := (text.splitOn "\n").toArray, decls := (by_.getD f #[]).toList }
  return (out, read.unread)

/-- Files with a syntax error, which can make a place wrong. -/
def brokenIn (ps : List Parsed) : List String := ps.filterMap fun p =>
  (p.decls.findSome? (·.broken)).map fun n => s!"{p.file} has a syntax error in line {n}, or a text that looks like one, so its rows can be wrong"

def rangeOf (d : Decl) : String := if d.last == d.first then s!"{d.first}" else s!"{d.first}-{d.last}"

/-- The readers that these languages mean. None means all. -/
def readersOf (langs : List String) : IO (List String) := langs.mapM fun l =>
  match l.toLower with
  | "go" | "golang" => pure "go"
  | "typescript" | "ts" | "javascript" | "js" => pure "ts"
  | "lean" | "lean4" => pure "lean"
  | "c" | "c++" | "cpp" => pure "c"
  | _ => throw (.userError s!"--lang takes go, typescript, lean or c, not {l}")

/-- What to type after `--lang` for a language of `spoken`. -/
def langOf (language : String) : String := match language with | "TypeScript or JavaScript" => "typescript" | "C or C++" => "c" | l => l.toLower

/-- Whether a file is code of one of these readers. -/
def ofLangs (readers : List String) (file : String) : Bool := readers.isEmpty || readers.any (codeFor · file)

def inFolders (folders : List String) (file : String) : Bool := folders.isEmpty || folders.any fun f => f == "" || file == f || file.startsWith (f ++ "/")

/-- A test has names of its own, and few questions are about them. -/
def inTest (file : String) : Bool :=
  file.endsWith "_test.go" || ([".test.", ".spec."].any fun e => (((file.splitOn "/").getLastD "").splitOn e).length > 1) || (file.splitOn "/").contains "__tests__"

/-- The declarations of these files whose names are nearest to one that is not there. Those of tests come only if nothing else is near. -/
def nearDecls (root asked : String) (files : List String) : IO (List Decl) := do
  let bare := withDots (tidy asked)
  let every := (← declsOf root (files.filter fun f => !aside f && showers.any (·.reads f))).decls.filter fun d => d.kind == .named || d.kind == .part && bare.contains '.'
  let ds := match every.filter (!inTest ·.file) with | [] => every | own => own
  return (nearestNames 5 bare (ds.map fun d => ("", plain d.name))).filterMap fun (_, n) => ds.find? fun d => plain d.name == n

/-- A script easily gives an empty name, and that means nothing. -/
def noEmpty (command : String) (names : List String) : IO Unit :=
  if names.any (·.trimAscii.isEmpty) then throw (.userError s!"{command} got an empty name. Give one, as in `mitos {command} Server.Get`") else pure ()

end Cli.Commands
