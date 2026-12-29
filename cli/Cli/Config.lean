module

public import Cli.Found
public import Cli.Lake
public import Mitos.Walk

public section

/-!
# What a project says about its own wiring

`mitos.toml` is the only place where it is written. Everything after this file sees a `Config`, so another
format would need a second parser and nothing else.
-/

namespace Cli
open Mitos

/-- A kind of thing that a walk can stand on, such as `operation`. -/
structure Point where
  name : String
  /-- Answers list these first. -/
  main : Bool := false
  /-- One of these that leads nowhere is a finding. -/
  mustLead : Bool := false
  deriving Repr

/-- A link that a person wrote. -/
structure Written where
  rel : String
  src : String
  dst : String
  /-- Where the link is in the project, if the person said so. -/
  place : Option String
  /-- The line of the row itself. -/
  row : Place
  deriving Repr

structure Rule where
  says : String
  start : String
  never : List String := []
  must : List String := []
  deriving Repr

structure Config where
  /-- Wirings that come with Mitos, such as `grpc`. -/
  uses : List String := []
  readers : List String := []
  /-- Folders of Lake packages with a reader of the project's own. -/
  extensions : List String := []
  wires : List Wire := []
  points : List Point := []
  links : List Written := []
  /-- Relations that have all their links in the file. A person vouches for that. -/
  complete : List String := []
  rules : List Rule := []
  deriving Repr

def Config.append (a b : Config) : Config :=
  ⟨a.uses ++ b.uses, (a.readers ++ b.readers).eraseDups, a.extensions ++ b.extensions, (a.wires ++ b.wires).eraseDups, a.points ++ b.points,
    a.links ++ b.links, a.complete ++ b.complete, a.rules ++ b.rules⟩

/-- What a `NO` about Go or TypeScript is not about, or nothing. There a value can lead on without a call: one goroutine
sends it, and another one acts on it. Which one, no type says. Lean has no such thing. -/
def Config.notFollowed (c : Config) : Option String :=
  if c.readers.any (· != "lean") then
    some "This is about calls. What goes through a queue, a log, a database or HTTP is not followed. A [[link]] in mitos.toml adds it."
  else none

def Config.keys : List Lean.Name := [`use, `extensions, `wire, `point, `link, `complete, `rule]

/-- The wirings that come with Mitos. They are written as a project would write them. -/
def builtIn : List (String × String) := [
  ("grpc", include_str ".." / "wiring" / "grpc.toml"), ("lean", include_str ".." / "wiring" / "lean.toml")]

private def flag (t : Lake.Toml.Table) (k : Lean.Name) : Bool := t.find? k matches some (.boolean _ true)

/-- Read one file. `more` is the keys that belong to others. -/
def Config.ofToml (file text : String) (more : List Lean.Name) (t : Lake.Toml.Table) : Except String Config := do
  let only (what : String) (ks : List Lean.Name) (t : Lake.Toml.Table) : Except String Unit :=
    for k in t.keys do unless ks.contains k do throw s!"{file}: unknown key {k}{what}"
  only "" (keys ++ more) t
  let need (what : String) (t : Lake.Toml.Table) (k : Lean.Name) : Except String String :=
    match str? t k with
    | some "" | none => throw s!"{file}: {what} has no `{k}`"
    | some s => pure s
  let wires ← (tables t `wire).mapM fun x => do
    only " in a wire" [`from, `follow, `to, `back] x
    pure ({ source := ← need "a wire" x `from, rel := ← need "a wire" x `follow, target := ← need "a wire" x `to, back := flag x `back } : Wire)
  let points ← (tables t `point).mapM fun x => do
    only " in a point" [`name, `show, `must_lead] x
    pure ({ name := ← need "a point" x `name, main := flag x `show, mustLead := flag x `must_lead } : Point)
  let links ← (tables t `link).mapM fun x => do
    only " in a link" [`rel, `from, `to, `at] x
    pure ({ rel := ← need "a link" x `rel, src := ← need "a link" x `from, dst := ← need "a link" x `to, place := str? x `at, row := ⟨file, lineOf text x `from⟩ } : Written)
  let rules ← (tables t `rule).mapM fun x => do
    only " in a rule" [`says, `from, `never, `must] x
    let r : Rule := { says := ← need "a rule" x `says, start := ← need "a rule" x `from, never := (strs? x `never).getD [], must := (strs? x `must).getD [] }
    if r.never.isEmpty == r.must.isEmpty then throw s!"{file}: the rule \"{r.says}\" needs `never` or `must`, and not both"
    pure r
  return { uses := (strs? t `use).getD [], readers := (strs? t `readers).getD [], extensions := ((strs? t `extensions).getD []).map clean, wires, points, links, complete := (strs? t `complete).getD [], rules }

/-- The file, with the wirings that it uses. -/
def Config.load (file text : String) (extra : List String := []) : IO Config := do
  let parse (file text : String) (more : List Lean.Name) : IO Config := do
    match ← parseToml file text with
    | .error e => throw (.userError e)
    | .ok t => match Config.ofToml file text more t with
      | .error e => throw (.userError e)
      | .ok c => pure c
  let own ← parse file text [`check, `skip, `ignore, `draft]
  let mut c := own
  for u in (own.uses ++ extra).eraseDups do
    let some (_, text) := builtIn.find? (·.1 == u) |
      throw (.userError s!"{file}: `use` names {u}. Mitos has {", ".intercalate (builtIn.map (·.1))}")
    c := (← parse u text [`readers]).append c
  -- A row that no reader and no person can fill is a slip of the pen.
  for w in c.links do
    unless c.wires.any (·.rel == w.rel) do throw (.userError s!"{file}: a link says `{w.rel}`, which no wire follows")
  for r in c.complete do
    unless c.wires.any (·.rel == r) do throw (.userError s!"{file}: `complete` names `{r}`, which no wire follows")
  for p in c.points do
    unless c.wires.any fun w => w.source == p.name || w.target == p.name do
      throw (.userError s!"{file}: no wire touches the point `{p.name}`")
  return c

end Cli
