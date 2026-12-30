import Imports
import Entries
import Commands

/-! # All the files of a project together -/

set_option autoImplicit false

open Lean

/-- The names that a source writes down, with file and line. The rest is made by Lean. -/
abbrev Written := Std.HashMap Name (String × Nat)

/-- A name that Lean made belongs to the written one that it is under: `f.match_1` is a part of `f`. Lean can make such a
part private, also when `f` is not. -/
def Written.owner (k : Written) (n : Name) : Name :=
  ((up n).orElse fun _ => (privateToUserName? n).bind up).getD n
where
  up (m : Name) : Option Name :=
    if k.contains m then some m else match m with
      | .str p _ | .num p _ => up p
      | .anonymous => none

/-- Lean keeps a `match`, a case split or a proof as a definition of its own, named after the first declaration that needs
it. Another one with the same `match` uses it again, and that is no use of the first. The same holds for what Lean proves about such a
part, as `f.match_1.eq_1`. -/
def isShared : Name → Bool
  | .str p s => (["match_", "_sparseCasesOn_", "_proof_"].any fun k => s.startsWith k && (s.drop k.length).all fun c => c.isDigit || c == '_') || isShared p
  | .num p _ => isShared p
  | .anonymous => false

#guard isShared `f._sparseCasesOn_1.else_eq && isShared `f.match_1.eq_1 && isShared `f.match_1 && !isShared `f.eq_1 && !isShared `f.matched

/-- All that was read, and which name is where. Each file has a number, and those that were read come first. -/
structure Project where
  reads : Array Read
  /-- Files that could not be read, and why. -/
  bad : Array (String × String)
  /-- The text of each of them, without its comments. -/
  texts : Std.HashMap String String
  /-- Path, package, the module if it is known, and what it imports now. -/
  nodes : Array (String × String × Option Name × Option (Array Name))
  imports : Array (Array Nat)
  /-- What each file imported when it was built. -/
  compiledImports : Array (Array Nat)
  /-- Builds that are not to be trusted, with the changed file. -/
  old : Std.HashMap Nat String
  known : Written
  own : Std.HashSet Name
  /-- Two programs both have a `main`, and two packages can have more names in common. -/
  homes : Std.HashMap Name (Array Nat)
  /-- How many names look like this one in a source. Each file can have a private name of its own. -/
  alike : Std.HashMap Name Nat
  /-- What each part that declarations share uses itself. -/
  shared : Std.HashMap Name (List Name)
  /-- The written names by their last part. -/
  byLast : Std.HashMap String (List Name)
  /-- Names that a command which is no declaration writes, so that it could register them. -/
  loud : Std.HashSet Name

/-- The names that the sources write, without what Lean makes for a type. -/
def writtenIn (reads : Array Read) : Written := Id.run do
  let mut written : Written := {}
  for r in reads do
    let all := Std.HashMap.ofList (ranges r.mod).toList
    for (n, d) in all do
      -- What Lean makes for a type, such as `casesOn`, has the place of the type.
      let made := all[n.getPrefix]?.any fun p => p.range.pos == d.range.pos && p.range.endPos == d.range.endPos
      unless made do written := written.insert n (r.path, d.range.pos.line)
  return written

def Project.load (root : String) : IO Project := do
  let list ← run root "git" #["ls-files", "-z", "--cached", "--others", "--exclude-standard", "*.lean", "lakefile.toml", "*/lakefile.toml"]
  let files := ((list.splitOn "\x00").filter (· != "")).eraseDups
  -- Git lists one too that was deleted and not yet committed.
  let files ← (files ++ (← ignored root files)).filterM fun f => System.FilePath.pathExists s!"{root}/{f}"
  let isLake (f : String) := f == "lakefile.toml" || f == "lakefile.lean" || f.endsWith "/lakefile.toml" || f.endsWith "/lakefile.lean"
  let folder (f : String) := "/".intercalate (f.splitOn "/").dropLast
  -- The nearest package comes first.
  let packages := ((files.filter isLake).map folder).eraseDups.mergeSort fun a b => a.length ≥ b.length
  let whole := (← IO.FS.realPath root).toString
  let mut reads := #[]
  let mut bad := #[]
  -- Each file is read apart from the others, so all cores can read.
  let loads ← (files.filter (!isLake ·)).mapM fun f => return (f, ← IO.asTask (_root_.load whole packages files f))
  for (f, t) in loads do
    match ← IO.ofExcept t.get with
    | .ok r => reads := reads.push r
    | .error e => bad := bad.push (f, e)
  let header (f : String) := headerOf s!"{root}/{f}"
  let package (f : String) := (packageOf packages f).getD ""
  let nodes := (← reads.mapM fun r => do
      let now ← if r.old.isNone then pure (some (r.mod.imports.map (·.module))) else header r.path
      return (r.path, r.package, some r.index.module, now)) ++
    (← bad.mapM fun (f, _) => return (f, package f, none, ← header f))
  let needs ← neededBy root packages
  let compiledImports := importsOf needs (reads.map fun r => (r.path, r.package, some r.index.module, some (r.mod.imports.map (·.module))))
  let mut own : Std.HashSet Name := {}
  let mut homes : Std.HashMap Name (Array Nat) := {}
  for (r, i) in reads.zipIdx do
    own := own.insertMany r.mod.constNames
    for n in r.mod.constNames do homes := homes.insert n ((homes.getD n #[]).push i)
  let shared := reads.foldl (init := (∅ : Std.HashMap Name (List Name))) fun m r => r.mod.constants.foldl (init := m) fun m c =>
    if !isShared c.name then m else
      m.insert c.name (c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).toList
  let known := writtenIn reads
  let byLast := known.fold (init := (∅ : Std.HashMap String (List Name))) fun m n _ =>
    let x := ((n.components.getLast?.map toString).getD "")
    m.insert x (n :: m.getD x [])
  -- `wordsOf` cannot find a name in `«»`.
  let mut loud := Std.HashSet.ofList (known.toList.filterMap fun (n, _) => if (toString n).contains '«' then some n else none)
  for (r, i) in reads.zipIdx do
    let lines := (r.code.splitOn "\n").toArray
    let words := loudWords lines ((ranges r.mod).toList.map (·.2.range))
    -- A command can only write what its file can import.
    let below := reachOf compiledImports i
    for w in Std.HashSet.ofList words do
      for n in byLast.getD w [] do
        if (homes.getD n #[]).any below.contains then loud := loud.insert n
  let texts ← bad.foldlM (init := (∅ : Std.HashMap String String)) fun m (f, _) => do
    match ← (IO.FS.readFile s!"{root}/{f}").toBaseIO with
    | .ok t => return m.insert f (bare t)
    | .error _ => return m
  let alike := homes.fold (init := (∅ : Std.HashMap Name Nat)) fun m n _ =>
    let u := (privateToUserName? n).getD n
    m.insert u (m.getD u 0 + 1)
  return { reads, bad, texts, nodes, compiledImports, own, homes, alike, shared, byLast, loud, known
           imports := importsOf needs nodes, old := oldOf reads compiledImports }

/-- Every file after what it imports. -/
def Project.ordered (p : Project) : Array (Read × Nat) := Id.run do
  let mut order := #[]
  let mut done : Std.HashSet Nat := {}
  let mut waiting := p.reads.zipIdx
  while !waiting.isEmpty do
    let (now, later) := waiting.partition fun (_, i) => p.compiledImports[i]!.all done.contains
    -- Imports cannot go in a circle. If they seem to, two packages have a module with one name.
    let (now, later) := if now.isEmpty then (later, #[]) else (now, later)
    order := order ++ now
    done := done.insertMany (now.map (·.2))
    waiting := later
  return order
