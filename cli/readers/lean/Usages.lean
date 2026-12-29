import Names
import Acting

/-! # Where a source writes names, and what can act where it writes none -/

set_option autoImplicit false

open Lean Registered

/-- Where a source writes names. -/
structure Usages where
  /-- By the declaration that it is in, the first line of each name. -/
  inside : Std.HashMap (Name × String) Nat := {}
  /-- Outside of every declaration that is kept. -/
  loose : Array (String × Nat) := #[]
  /-- The file has something that Lean checks and forgets. -/
  hidden : Bool

def Project.usages (p : Project) (u : File) : Usages := Id.run do
  let strings := u.r.mod.constNames.foldl (init := (∅ : Std.HashMap String Name)) fun m n => m.insert (toString n) n
  let mut inside : Std.HashMap (Name × String) Nat := {}
  let mut loose := #[]
  -- Commands of these kinds count also if they write no name of this project.
  let commands := u.commands
  let mut hidden := checksOnly u.r.code || commands.any fun (_, t) => (wordsOf t).any ["run_cmd", "run_meta", "run_elab"].contains
  -- A command of the project that makes a declaration, as in `clone a b`, says by its links what it uses.
  let makes_ (start : Nat) (t : String) : Bool :=
    let first := firstWord t
    let indent := (t.toList.takeWhile (· == ' ')).length
    !quietWords.contains first && !first.startsWith "#" && !first.startsWith "run_" && u.spans.toList.any fun (_, d) =>
      start ≤ d.range.pos.line && d.range.pos.line < start + (t.splitOn "\n").length && (start < d.range.pos.line || indent < d.range.pos.column)
  let forgotten := (commands.filter fun (start, t) => forgets t && !makes_ start t).map fun (start, t) => (start, start + (t.splitOn "\n").length)
  for (i, info) in u.r.index.references do
    if let .const _ n := i then
      for use in info.usages do
        let line := use.startPosLine + 1
        match use.parentDecl?.bind (strings[·]?) with
        | some d =>
          let k := (p.known.owner d, n)
          unless inside.contains k do inside := inside.insert k line
        | none =>
          unless hidden do hidden := forgotten.any fun (a, b) => a ≤ line && line < b
          loose := loose.push (n, line)
  return { inside, loose, hidden }

/-- The known names of some words that the index does not have in a command that Lean forgets. A tactic of a project can take a
name that it does not tell to the index. -/
def Project.untold (p : Project) (u : File) (w : Usages) (words : List String) : List Name := Id.run do
  let told := Std.HashSet.ofList (w.loose.toList.filterMap fun (n, _) => n.toName.components.getLast?.map toString)
  let mut out := []
  for x in Std.HashSet.ofList words do
    unless told.contains x do
      out := (p.byLast.getD x []).filter (fun n => (p.homes.getD n #[]).any u.below.contains) ++ out
  return out

/-- The group of the names that can act in the file `i` without being written there, by the names that it writes. If an import of it
is not known, or one of its `commands` goes through all declarations, each registered name can. -/
def Project.acted (p : Project) (a : Acts) (groups : IO.Ref (Std.HashMap (List Nat) String)) (i : Nat) (start : List Name) (commands : List String) (words : Option (List String) := none) : IO (List (String × Json)) := do
  let path := p.nodes[i]!.1
  let g := s!"acting in {path}"
  let words := (words.map fun ws => [("words", Json.arr (ws.map Json.str).toArray)]).getD []
  let near ← p.among groups i
  if commands.any searches then return near
  let (more, all) := p.lints a i commands
  if near.isEmpty || all then
    say ([("group", (g : Json)), ("registered", true)] ++ words ++ near.map fun (_, of) => ("of", of))
  else
    let below := reachOf p.imports i
    let can (n : Name) : Bool := (p.homes[n]?).all (·.any below.contains)
    let names := (p.acting a i can start more).flatMap fun n => (p.called n).map Json.str
    say ([("group", (g : Json)), ("names", .arr names.toArray)] ++ words ++ near.map fun (_, of) => ("of", of))
  return [("among", g)]
