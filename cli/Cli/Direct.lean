module

public import Cli.Code
public import Cli.Homes
public import Mitos.Direct
meta import Cli.Found
meta import Cli.Reader

public section

/-!
# `mitos uses A --in folder`: each direct use, from one part of the code

Before an edit, the question is who has to change with it. That is one step and not all of a walk, so a file elsewhere
that nobody could read does not matter. `Mitos/Direct.lean` has the proof.
-/

namespace Cli
open Mitos

/-- This relation joins things with one signature: a method with that of an interface, and a function with the field or
the parameter that it is put into. -/
private def oneSignature := "can-be"

structure Direct where
  start : State
  back : Bool
  scope : Scope
  /-- What has to have the same signature, with its place if a link has it. -/
  same : List (State × Place)
  /-- The same outside of the repository, with the number of its uses in the scope. -/
  beyond : List (State × Nat)
  /-- One for each user and place, in the order of the files. -/
  hops : List Hop
  /-- Users that no file has, such as an operation. They count in every folder. -/
  anywhere : List Hop
  doubts : List String
  /-- Files that open the answer. -/
  blind : List String
  given : List String
  /-- What a reader says of the start, if the answer is complete. -/
  note : Option String := none

/-- The word that a source has to write to use this. For a parameter, `pkg.Run(f)`, it is the function. -/
def word (n : String) : String := lastPart ((n.splitOn "(").headD "")

#guard word "a/b.T.Get" == "Get" && word "a/b.Run(f)" == "Run"

/-- How the files of each reader end. -/
private def sources : List (String × List String) :=
  [("go", ["go"]), ("lean", ["lean"]), ("ts", ["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs"])]

#guard readers.all fun r => sources.any (·.1 == r.name)

/-- Files that look like those that were read, and of which no reader says anything: tests, and code for another system. -/
private def Wired.unread (w : Wired) (c : Scope) : List String :=
  let ending (f : String) := (((f.splitOn "/").getLastD "").splitOn ".").getLastD ""
  let told := w.read.foldl (init := (∅ : Std.HashSet String)) fun s f =>
    let s := f.links.foldl (fun s l => s.insert l.place.path) s
    let s := f.holes.foldl (fun s h => h.src.name?.elim s s.insert) s
    f.homes.fold (fun s _ file => s.insert file) s
  let files := w.files.filter told.contains
  let endings := Std.HashSet.ofList (files.map ending)
  -- Code without a single link has no file that a reader names. Then each file of its language is one of which nobody says anything.
  let ran := sources.filter fun (r, es) => w.config.readers.contains r && (readers.filter (·.name == r)).any (w.files.any <| named ·) && !es.any endings.contains
  let endings := endings.insertMany (ran.flatMap (·.2))
  w.files.filter fun f => c.hasFile f && !told.contains f && endings.contains (ending f)

def Wired.direct (w : Wired) (root : String) (start : State) (back : Bool) (scope : Scope) : IO Direct := do
  let homes ← w.homes root
  let q : Query := { wires := w.config.wires }
  let (alike, others) := q.wires.partition (·.rel == oneSignature)
  -- A type of a library cannot change with this one, so what else fits it does not matter.
  let same : Query := if !back || homes.unknown start.name then { wires := [] } else
    { wires := alike ++ alike.map (·.flip), skip := fun s => homes.unknown s.name }
  let q := if !back then q else if same.wires.isEmpty then q.flip else ({ q with wires := others } : Query).flip
  -- Who uses a field of a structure uses the structure.
  let code : Code := { spans := .ofList (w.spans.map fun s => (s.name, s)) }
  let file := (code.spans[start.name]?).map (·.file)
  let parts := (w.spans.filter fun s => some s.file == file && s.name != start.name && s.name.startsWith (start.name ++ ".") && code.whole s.name == code.whole start.name).map fun s => { start with name := s.name }
  let starts := w.config.begin (start :: parts)
  let lost {α : Type} : IO α := throw (.userError "the search did not pass its check")
  let some a := ask w.graph same starts | lost
  let mut holes := #[]
  -- Go lets only the same folder use a name that starts with a small letter.
  let usable (n f text : String) : Bool := !f.endsWith ".go" || !((word n).startsWith "_" || ((word n).toList.head?.any Char.isLower)) ||
    (homes.of n).isEmpty || (homes.of n).any (fun | .folder d => d == folderOf f | _ => true) || (text.splitOn "go:linkname").length > 1
  if back then
    for f in w.unread scope do
      if let some text ← (try some <$> IO.FS.readFile s!"{root}/{f}" catch _ => pure none) then
        let words := unique ((a.states.filter fun s => usable s.name f text).map (word ·.name))
        if let some x := words.find? fun x => (text.splitOn x).length > 1 && (text.splitOn "\n").any (mentions f [x]) then
          holes := holes.push fun rel => ({ rel, src := .name f, why := s!"{f} has the word {x}, and no reader says anything of it" } : Hole)
  let more : Part := { unit := "files that were not read", holes := holes.toList.flatMap fun h => q.rels.map h }
  let G := w.graph.more more rfl
  let some a := ask G same starts | lost
  let region := homes.region scope
  let steps := a.steps q region
  -- One line can use two of the names that count as one. Then it is a use of the one that was asked for.
  let (asked, others) := steps.partition fun (s, _, _) => shownState s == start
  let steps := asked ++ others
  let whole (s : State) : State := { s with name := code.whole s.name }
  let users := steps.foldl (init := ((∅ : Std.HashSet (State × String)), #[])) fun (seen, out) (s, l, t) =>
    let own := starts.contains (shownState t)
    let (s, t) := (shownState s, whole (shownState t))
    -- What a declaration does with its own parts is no use of it. For a part, such as a function after `where`, the one around it is a user.
    if seen.contains (t, l.at_) || (own || t == start) && starts.contains s then (seen, out) else (seen.insert (t, l.at_), out.push (⟨s, l, t⟩ : Hop))
  let hops := users.2.toList
  -- A function without a name is a part of the one around it, which has the same line.
  let lines := Std.HashSet.ofList (hops.map fun h => (h.after.name, h.link.at_))
  let hops := hops.filter fun h => match h.after.name.splitOn ".func" with
    | [_] => true
    | ps => !lines.contains (".func".intercalate ps.dropLast, h.link.at_)
  let hops := hops.mergeSort fun a b => let (p, r) := (a.link.place, b.link.place); p.path < r.path || p.path == r.path && p.line ≤ r.line
  let places := a.states.foldl (init := (∅ : Std.HashMap String Place)) fun m s => (w.graph.next { same with skip := fun _ => false } s).foldl (fun m (l, _) => m.insert l.dst l.place) m
  let near := unique (a.states.flatMap fun s => ((w.graph.next { same with skip := fun _ => false } s).map (·.2)).filter (homes.unknown ·.name))
  let missing := a.directHoles q region
  let (anywhere, hops) := hops.partition fun h => scope.at_ != "" && homes.unknown h.after.name
  return { start, back, scope, hops, anywhere
           same := ((a.states.filter fun s => !starts.contains s).map fun s => (s, places.getD s.name ⟨"", 0⟩)).mergeSort fun a b => a.1.name ≤ b.1.name
           beyond := (near.map fun s => (s, (unique (((w.graph.next q s).map (·.2)).filter (region <| .name ·.name))).length)).mergeSort fun a b => a.2 ≥ b.2
           doubts := unique (missing.map (·.why)), blind := unique (missing.filterMap (·.src.name?))
           given := unique ((G.ledger.given (same.rels ++ q.rels)).flatMap (·.who)), note := w.note start back missing.isEmpty }

end Cli
