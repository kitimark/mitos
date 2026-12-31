module

public import Cli.Code
public import Cli.GoText
public import Cli.Homes
public import Mitos.Direct
meta import Cli.Found
meta import Cli.Code
meta import Cli.GoText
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
    f.homes.fold (fun s _ file => s.insert file) (s.insertMany f.files)
  let files := w.files.filter told.contains
  -- TypeScript can import data. No text in another file of data is a use.
  let endings := (Std.HashSet.ofList (files.map ending)).erase "json"
  -- Code without a single link has no file that a reader names. Then each file of its language is one of which nobody says anything.
  let ran := sources.filter fun (r, es) => w.config.readers.contains r && (readers.filter (·.name == r)).any (w.files.any <| named ·) && !es.any endings.contains
  let endings := endings.insertMany (ran.flatMap (·.2))
  w.files.filter fun f => c.hasFile f && !told.contains f && endings.contains (ending f)

/-! ### The question -/

/-- The things that count as one with the start, because they have the same signature. A type of a library cannot change with this
one, so what else fits it does not matter. -/
def Wired.same (w : Wired) (homes : Homes) (start : State) (back : Bool) : Query :=
  let alike := w.config.wires.filter (·.rel == oneSignature)
  if !back || homes.unknown start.name then { wires := [] } else { wires := alike ++ alike.map (·.flip), skip := fun s => homes.unknown s.name }

/-- One step from each of them. -/
def Wired.step (w : Wired) (homes : Homes) (start : State) (back : Bool) : Query :=
  let q : Query := { wires := w.config.wires }
  if !back then q else if (w.same homes start back).wires.isEmpty then q.flip else ({ wires := q.wires.filter (·.rel != oneSignature) } : Query).flip

def Wired.written (w : Wired) : Code := { spans := .ofList (w.spans.map fun s => (s.name, s)) }

/-- The start with its parts. Who uses a field of a structure uses the structure. -/
def Wired.starts (w : Wired) (start : State) : List State :=
  let code := w.written
  let file := (code.spans[start.name]?).map (·.file)
  let parts := (w.spans.filter fun s => some s.file == file && s.name != start.name && s.name.startsWith (start.name ++ ".") && code.whole s.name == code.whole start.name).map fun s => { start with name := s.name }
  w.config.begin (start :: parts)

/-! ### Files that nobody read -/

/-- Go lets only the same folder use a name that starts with a small letter. -/
private def usable (homes : Homes) (n f text : String) : Bool := !f.endsWith ".go" || !((word n).startsWith "_" || ((word n).toList.head?.any Char.isLower)) ||
  (homes.of n).isEmpty || (homes.of n).any (fun | .folder d => d == folderOf f | _ => true) || (text.splitOn "go:linkname").length > 1

/-- Whether a file has a word where it can be a use. -/
def writes (f text x : String) : Bool := (text.splitOn x).length > 1 && ((codeText f text).splitOn "\n").any (mentions f [x])

#guard writes "a.go" "/* F */ F()" "F" && !writes "a.go" "x()\n/*\nF\n*/" "F" && writes "a.ts" "/*\nF\n*/" "F"

/-- A hole for each of these files that has the word of one of these things, in each relation. A file without a text could not be read. In one
that is not UTF-8, nobody knows which letters other than those of ASCII are there. -/
def unreadPart (homes : Homes) (things : List State) (rels : List String) (texts : List (String × Option String)) : Part where
  unit := "files that were not read"
  holes := texts.flatMap fun
    | (f, none) => rels.map fun rel => { rel, src := .name f, why := s!"{f} could not be read" }
    | (f, some text) =>
      let words := unique ((things.filter fun s => usable homes s.name f text).map (word ·.name))
      match words.find? (writes f text), words.find? fun x => x.any (fun (c : Char) => c.toNat ≥ 128) && text.contains strange with
      | some x, _ => rels.map fun rel => { rel, src := .name f, why := s!"{f} has the word {x}, and no reader says anything of it" }
      | none, some x => rels.map fun rel => { rel, src := .name f, why := s!"{f} is not UTF-8 and can have the word {x}" }
      | none, none => []

/-! ### The users -/

/-- What a declaration does with its own parts is no use of it. For a part, such as a function after `where`, the one around it is a user. -/
def ownUse (whole : State → State) (start : State) (starts : List State) (s t : State) : Bool :=
  (starts.contains (shownState t) || whole (shownState t) == start) && starts.contains (shownState s)

/-- Each user once for each line. -/
def users (whole : State → State) (start : State) (starts : List State) (steps : List (State × Link × State)) : List Hop :=
  (steps.foldl (init := ((∅ : Std.HashSet (State × String)), #[])) fun (seen, out) (s, l, t) =>
    let u := whole (shownState t)
    if seen.contains (u, l.at_) || ownUse whole start starts s t then (seen, out) else (seen.insert (u, l.at_), out.push (⟨shownState s, l, u⟩ : Hop))).2.toList

/-- The function around one without a name, as the reader for Go writes it: `pkg.F` for `pkg.F.func1`. It is always a shorter name, and
with that a proof can go from one to the next. -/
def around (n : String) : Option String := match n.splitOn ".func" with
  | [_] => none
  | ps => some (".func".intercalate ps.dropLast) |>.filter (·.length < n.length)

#guard around "p.F.func1.func2" == some "p.F.func1" && around "p.F" == none

/-- A function without a name is a part of the one around it, if that one has the same line. -/
def oneLine (hops : List Hop) : List Hop :=
  let lines := Std.HashSet.ofList (hops.map fun h => (h.after.name, h.link.at_))
  hops.filter fun h => !(around h.after.name).any fun n => lines.contains (n, h.link.at_)

/-- The answer, from what was read. It is `none` only if the search did not pass its check. `Cli/Proofs/Uses.lean` proves that a complete one lacks no use. -/
def Wired.directOf (w : Wired) (homes : Homes) (texts : List (String × Option String)) (start : State) (back : Bool) (scope : Scope) : Option Direct := do
  let same := w.same homes start back
  let q := w.step homes start back
  let starts := w.starts start
  let first ← ask w.graph same starts
  let G := w.graph.more (unreadPart homes first.states q.rels texts) rfl
  let a ← ask G same starts
  let region := homes.region scope
  let steps := a.steps q region
  -- One line can use two of the names that count as one. Then it is a use of the one that was asked for.
  let (asked, others) := steps.partition fun (s, _, _) => shownState s == start
  let code := w.written
  let whole (s : State) : State := { s with name := code.whole s.name }
  let hops := (oneLine (users whole start starts (asked ++ others))).mergeSort fun a b =>
    let (p, r) := (a.link.place, b.link.place); p.path < r.path || p.path == r.path && p.line ≤ r.line
  let places := a.states.foldl (init := (∅ : Std.HashMap String Place)) fun m s => (w.graph.next { same with skip := fun _ => false } s).foldl (fun m (l, _) => m.insert l.dst l.place) m
  let near := unique (a.states.flatMap fun s => ((w.graph.next { same with skip := fun _ => false } s).map (·.2)).filter (homes.unknown ·.name))
  let missing := a.directHoles q region
  let (anywhere, hops) := hops.partition fun h => scope.at_ != "" && homes.unknown h.after.name
  return { start, back, scope, hops, anywhere
           same := ((a.states.filter fun s => !starts.contains s).map fun s => (s, places.getD s.name ⟨"", 0⟩)).mergeSort fun a b => a.1.name ≤ b.1.name
           beyond := (near.map fun s => (s, (unique (((w.graph.next q s).map (·.2)).filter (region <| .name ·.name))).length)).mergeSort fun a b => a.2 ≥ b.2
           doubts := unique (missing.map (·.why)), blind := unique (missing.filterMap (·.src.name?))
           given := unique ((G.ledger.given (same.rels ++ q.rels)).flatMap (·.who)), note := w.note start back missing.isEmpty }

def Wired.direct (w : Wired) (root : String) (start : State) (back : Bool) (scope : Scope) : IO Direct := do
  let mut texts := #[]
  if back then
    for f in w.unread scope do
      -- A folder can end like a file. What is in it has a line of its own.
      if ← System.FilePath.isDir s!"{root}/{f}" then continue
      texts := texts.push (f, ← textOf s!"{root}/{f}")
  let some d := w.directOf (← w.homes root) texts.toList start back scope | throw (.userError "the search did not pass its check")
  return d

end Cli
