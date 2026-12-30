import Project

/-! # How a name is written in the output, and the lines about each name -/

set_option autoImplicit false

open Lean

def rels : List String := ["states", "computes", "proves", "names", "runs"]

/-- A private name is only unique together with its module. -/
def shown (n : Name) : String :=
  match privateToUserName? n, privatePrefix? n with
  | some u, some p => s!"{(privateModule p)}/{u}"
  | _, _ => toString n
where
  privateModule : Name → Name
    | .num p _ => privateModule p
    | .str (.str .anonymous "_private") s => .mkSimple s
    | .str p s => if p == .anonymous then (if s == "_private" then .anonymous else .mkSimple s) else .str (privateModule p) s
    | .anonymous => .anonymous

/-- Run this on another core. What it says is kept, and `tell` prints it. -/
def apart (act : IO Unit) : IO (Task (Except IO.Error String)) := IO.asTask do
  let buffer ← IO.mkRef {}
  -- Each thread has its own output.
  let out ← IO.setStdout (.ofBuffer buffer)
  try act finally discard <| IO.setStdout out
  let some text := String.fromUTF8? (← buffer.get).data | throw (.userError "the output is no text")
  return text

def tell (t : Task (Except IO.Error String)) : IO Unit := do (← IO.getStdout).putStr (← IO.ofExcept t.get)

def say (fields : List (String × Json)) : IO Unit := do
  (← IO.getStdout).putStrLn (Json.mkObj (("unit", "lean") :: fields)).compress

/-- Say a group of names, or give the one that has the same names already. Many declarations of a file can use the same ones. -/
def sayOnce (said : IO.Ref (Std.HashMap (List String) String)) (group : String) (names : List String) : IO String := do
  if let some g := (← said.get)[names]? then return g
  said.modify (·.insert names group)
  say [("group", group), ("names", .arr (names.map Json.str).toArray)]
  return group

/-- A file can use no more than it can import, so what is not known of it matters to no other name. This gives the field
that says so, and prints each group of files once. -/
def Project.among (p : Project) (groups : IO.Ref (Std.HashMap (List Nat) String)) (i : Nat) : IO (List (String × Json)) := do
  let reached := (reachOf p.imports i).toList
  if reached.any fun j => p.nodes[j]!.2.2.2.isNone then return []
  let key := (reached.filter (· < p.reads.size)).mergeSort
  if let some g := (← groups.get)[key]? then return [("among", g)]
  let g := s!"imports {(← groups.get).size}"
  groups.modify (·.insert key g)
  say [("group", g), ("in", .arr (key.map fun j => (p.nodes[j]!.1 : Json)).toArray)]
  return [("among", g)]

/-- One file that was read, with what the steps below need of it. -/
structure File where
  r : Read
  i : Nat
  /-- The files that it could import when it was built. -/
  below : Std.HashSet Nat
  spans : Std.HashMap Name DeclarationRanges
  /-- The written declarations of the file. -/
  named : Std.HashSet Name
  lines : Array String
  /-- What is no part of a declaration, by the first line of each command. -/
  commands : List (Nat × String)

def Project.file (p : Project) (r : Read) (i : Nat) : File where
  r := r
  i := i
  below := reachOf p.compiledImports i
  spans := .ofList (ranges r.mod).toList
  named := r.mod.constNames.foldl (init := ∅) fun s n => s.insert (p.known.owner n)
  lines := (r.text.splitOn "\n").toArray
  commands := otherCommands (r.code.splitOn "\n").toArray ((ranges r.mod).toList.map (·.2.range))

/-- A name that several files have is told apart by its file, and a private name by its module if another name looks like it. -/
def Project.shown (p : Project) (u : File) (n : Name) : String :=
  match p.homes[n]? with
  | some hs => if hs.size < 2 then
      match privateToUserName? n with
      | some u => if p.alike[u]? == some 1 then toString u else _root_.shown n
      | none => toString n
    else
    let h := if hs.contains u.i then u.i else (hs.find? u.below.contains).getD hs[0]!
    s!"{p.nodes[h]!.1}/{(privateToUserName? n).getD n}"
  | none => _root_.shown n

/-- The same for a name without the file that uses it. If several files have it, this gives the one for each. -/
def Project.called (p : Project) (n : Name) : List String :=
  (p.homes.getD n #[]).toList.filterMap fun i => p.reads[i]?.map fun r => p.shown { r, i, below := {}, spans := {}, named := {}, lines := #[], commands := [] } n

def Project.place (p : Project) (u : File) (src : Name) (line : Option Nat) : String :=
  match line, u.spans[src]?, p.known[src]? with
  | some l, _, _ => s!"{u.r.path}:{l}"
  | none, some d, _ => s!"{u.r.path}:{d.range.pos.line}"
  | none, none, some (f, l) => s!"{f}:{l}"
  | none, none, none => u.r.path

def File.textOf (u : File) (n : Name) : String :=
  match u.spans[n]? with
  | some d => "\n".intercalate (u.lines.extract (d.range.pos.line - 1) d.range.endPos.line).toList
  | none => ""

/-- The names of a file, and that none of them can be trusted if its build is old. -/
def Project.sayNames (p : Project) (u : File) (registered noted : Std.HashSet Name) : IO Unit := do
  let r := u.r
  for n in u.named do
    -- Lean can put a part of `f`, such as `f.match_1`, into another file than `f`.
    let home := if (p.homes[n]?.any (·.contains u.i)) then [("in", (r.path : Json))] else []
    say ([("rel", ("states" : Json)), ("name", (p.shown u n : Json)), ("registered", (registered.contains n || !u.spans.contains n : Bool))] ++
      (if noted.contains n && u.spans.contains n then [("note", Json.str s!"Lean can use {p.shown u n} without a trace. The known ways are followed (README).")] else []) ++ home ++ match u.spans[n]? with
      | some d => [("file", (r.path : Json)), ("of", (r.of : Json)), ("first", (d.range.pos.line : Json)), ("last", (d.range.endPos.line : Json))]
      | none => [])
  -- What the source names outside of a declaration is used by the file itself.
  say [("rel", "states"), ("name", r.path), ("in", r.path)]
  if let some o := p.old[u.i]? then
    let why := if o == r.path then s!"{o} changed since it was built" else s!"{r.path} was built before {o} changed"
    -- It can also have a name that it did not have when it was built.
    let g := s!"names of {r.path}"
    say [("group", g), ("in", .arr #[(r.path : Json)])]
    for rel in rels do
      say [("rel", rel), ("from-among", g), ("hole", why)]
      say [("rel", rel), ("from", r.path), ("hole", why)]
      for n in u.named do say [("rel", rel), ("from", p.shown u n), ("hole", why)]
