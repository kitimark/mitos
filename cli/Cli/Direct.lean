module

public import Cli.Code
public import Cli.GoText
public import Cli.Homes
public import Cli.Languages
public import Mitos.Direct
meta import Cli.Found
meta import Cli.Code
meta import Cli.Languages
meta import Cli.GoText
meta import Cli.Reader

public section

/-!
# `mitos uses A --in folder`: each direct use, from one part of the code

That is one step and not all of a walk, so a file elsewhere that nobody could read does not matter. `Mitos/Direct.lean` has the proof.

There are two questions. **Who uses A** has the users of A, of what A can be when the code runs, and of what can be one of these: a call through an
interface is a use of the method behind it. **What must I edit with a new signature** also has the users of all else that needs the same signature. The
first one says how many the second one has more, so nothing is left out in silence (`Cli/Proofs/Apart.lean`).
-/

namespace Cli
open Mitos

structure Direct where
  start : State
  back : Bool
  /-- Whether it was asked what has to change with the signature. -/
  signature : Bool := false
  scope : Scope
  /-- What has to have the same signature, with its place if a link has it. -/
  same : List (State × Place)
  /-- Those of them whose users are listed. -/
  through : List State := []
  /-- Generated code that stands for an operation. Its users are those of the operation, and it is none of them. -/
  standsIn : List State := []
  /-- Uses that only something else with this signature has. They are listed if the signature was asked for. -/
  siblings : List Hop := []
  /-- The same outside of the repository, with the number of its uses in the scope. -/
  beyond : List (State × Nat)
  /-- One for each user and place, in the order of the files. -/
  hops : List Hop
  /-- Where it uses itself. That is no user, and it has to change all the same. -/
  itself : List Place := []
  /-- Whether a user is a test, or code that only tests have. -/
  inTest : State → Bool := fun _ => false
  /-- Users that no file has, such as an operation. They count in every folder. -/
  anywhere : List Hop
  /-- Where the start calls a value, such as `c(1)`. No name there says who that is, so it is not in the list. With the signature the values were asked. -/
  values : List Place := []
  /-- Where a use can be missing. -/
  holes : List Hole
  /-- Files that open the answer. -/
  blind : List String
  given : List String
  /-- Who resolved what is known of the start, if nobody can know more than that. -/
  resolves : List String := []
  /-- What a reader says of the start, if the answer is complete. -/
  note : Option String := none
  /-- The rule for each reason. -/
  ruleOf : String → Book.Rule := Book.ofReason
  /-- How sure each link is, if it is known which of them the code writes, and how sure it is that a use of a thing is one of the start. -/
  grades : (Link → Bool) → Std.HashMap Link Book.Grade := fun _ => ∅
  member : State → Book.Grade := fun _ => .written

#guard readers.all fun r => endingsOf.any (·.1 == r.name)

/-- Files that look like those that were read, and of which no reader says anything: tests, and code for another system. -/
def Wired.unread (w : Wired) (c : Scope) : List String :=
  let told := w.read.foldl (init := (∅ : Std.HashSet String)) fun s f =>
    let s := f.links.foldl (fun s l => s.insert l.place.path) s
    let s := f.holes.foldl (fun s h => h.src.name?.elim s s.insert) s
    f.homes.fold (fun s _ file => s.insert file) (s.insertMany f.files)
  let files := w.files.filter told.contains
  -- TypeScript can import data. No text in another file of data is a use.
  let endings := (Std.HashSet.ofList (files.map ending)).erase "json"
  -- Code without a single link has no file that a reader names. Then each file of its language is one of which nobody says anything.
  let ran := endingsOf.filter fun (r, es) => w.config.readers.contains r && (readers.filter (·.name == r)).any (w.files.any <| named ·) && !es.any endings.contains
  let endings := endings.insertMany (ran.flatMap (·.2))
  w.files.filter fun f => c.hasFile f && !told.contains f && endings.contains (ending f)

/-- Whether two files are code of two languages. No code of one names a thing of the other one. -/
def twoLanguages (a b : String) : Bool :=
  let of (f : String) := (endingsOf.filter (·.2.contains (ending f))).map (·.1)
  !(of a).isEmpty && !(of b).isEmpty && !(of a).any (of b).contains

#guard twoLanguages "a.go" "b.tsx" && !twoLanguages "a.js" "b.ts" && !twoLanguages "a.go" "b.vue" && !twoLanguages "" "b.go"

/-! ### The question -/

/-- Whether it is a type with fields. Who uses what is put into a field does not use the type. -/
def Wired.holds (w : Wired) (start : State) : Bool := w.spans.any fun s => s.name.startsWith (start.name ++ ".")

/-- The things that count as one with the start, because they have the same signature. A type of a library cannot change with this
one, so what else fits it does not matter. -/
def Wired.same (w : Wired) (homes : Homes) (start : State) (back : Bool) : Query :=
  let alike := w.config.wires.filter (·.rel == oneSignature)
  if !back || homes.unknown start.name || w.holds start then { wires := [] } else { wires := alike ++ alike.map (·.flip), skip := fun s => homes.unknown s.name }

/-- What the start can be when the code runs: a method behind this interface, or a function that is put here. -/
def Wired.below (w : Wired) (homes : Homes) (start : State) (back : Bool) : Query :=
  if !back || homes.unknown start.name || w.holds start then { wires := [] } else { wires := w.config.wires.filter (·.rel == oneSignature), skip := fun s => homes.unknown s.name }

/-- What can be one of these. -/
def Wired.above (w : Wired) (homes : Homes) (start : State) (back : Bool) : Query := (w.below homes start back).flip

/-- The two questions that find the things whose users are listed. The second one starts at all that the first one came to. For a signature the
second one goes in both directions, so the first one has nothing to do. -/
def Wired.first (w : Wired) (homes : Homes) (start : State) (back signature : Bool) : Query :=
  if signature then { wires := [] } else w.below homes start back

def Wired.second (w : Wired) (homes : Homes) (start : State) (back signature : Bool) : Query :=
  if signature then w.same homes start back else w.above homes start back

/-- One step from each of them. -/
def Wired.step (w : Wired) (homes : Homes) (start : State) (back : Bool) : Query :=
  let q : Query := { wires := w.config.wires }
  if !back then q else if (w.same homes start back).wires.isEmpty then q.flip else ({ wires := q.wires.filter (·.rel != oneSignature) } : Query).flip

def Wired.written (w : Wired) : Code := { spans := .ofList (w.spans.map fun s => (s.name, s)) }

/-- What these have inside, at any depth: functions and classes that are no declaration of their own. -/
def Wired.enclosed (w : Wired) (ss : List State) : List State := Id.run do
  let inside := w.read.foldl (init := (∅ : Std.HashMap String (List String))) fun m f => f.links.foldl (init := m) fun m l =>
    if l.rel == encloses || l.rel == enclosesNameless then m.alter l.src fun o => some (l.dst :: o.getD []) else m
  if inside.isEmpty then return []
  let mut (seen, out, todo) := (Std.HashSet.ofList (ss.map (·.name)), #[], ss)
  repeat
    let s :: rest := todo | break
    todo := rest
    for n in inside.getD s.name [] do
      unless seen.contains n do
        seen := seen.insert n
        out := out.push { s with name := n }
        todo := { s with name := n } :: todo
  return out.toList

/-- The start with its parts. Who uses a field of a structure uses the structure, and who uses `It.At(of int)` uses `It.At`. -/
def Wired.own (w : Wired) (start : State) (back : Bool) : List State :=
  let code := w.written
  let file := (code.spans[start.name]?).map (·.file)
  let parts := (w.spans.filter fun s => some s.file == file && s.name != start.name && s.name.startsWith (start.name ++ ".") && code.whole s.name == code.whole start.name).map fun s => { start with name := s.name }
  w.config.begin (w.from_ back (start :: parts))

/-- What is asked for. What the start uses is also what the functions inside of it use. -/
def Wired.starts (w : Wired) (start : State) (back : Bool) : List State :=
  let own := w.own start back
  if back then own else own ++ w.config.begin (w.enclosed own)

/-! ### Files that nobody read -/

/-- Go lets only the same folder use a name that starts with a small letter. -/
private def usable (homes : Homes) (n f text : String) : Bool := !f.endsWith ".go" || !((word n).startsWith "_" || ((word n).toList.head?.any Char.isLower)) ||
  (homes.of n).isEmpty || (homes.of n).any (fun | .folder d => d == folderOf f | .file g => folderOf g == folderOf f) || (text.splitOn "go:linkname").length > 1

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
      let only := (buildTag f text).elim "" (s!". Go builds it only with `{·}`")
      let words := unique ((things.filter fun s => usable homes s.name f text).map (word ·.name))
      match words.find? (writes f text), words.find? fun x => x.any (fun (c : Char) => c.toNat ≥ 128) && text.contains strange with
      | some x, _ => rels.map fun rel => { rel, src := .name f, why := s!"{f} has the word {x}, and no reader says anything of it{only}" }
      | none, some x => rels.map fun rel => { rel, src := .name f, why := s!"{f} is not UTF-8 and can have the word {x}" }
      | none, none => []

theorem unreadPart_links {homes : Homes} {things : List State} {rels : List String} {texts : List (String × Option String)} :
    (unreadPart homes things rels texts).links = [] := by rfl

/-! ### The users -/

/-- What a declaration does with its own parts is no use of it. For a part, such as a function after `where`, the one around it is a user. -/
def ownUse (whole : State → State) (start : State) (own starts : List State) (s t : State) : Bool :=
  (own.contains (shownState t) || whole (shownState t) == start) && starts.contains (shownState s)

/-- Each user once for each line. `row` gives the name that it has in the list. -/
def users (row whole : State → State) (start : State) (own starts : List State) (steps : List (State × Link × State)) : List Hop :=
  (steps.foldl (init := ((∅ : Std.HashSet (State × String)), #[])) fun (seen, out) (s, l, t) =>
    let u := row (shownState t)
    if seen.contains (u, l.at_) || ownUse whole start own starts s t then (seen, out) else (seen.insert (u, l.at_), out.push (⟨shownState s, l, u⟩ : Hop))).2.toList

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

/-- The function around each one, as long as the relation is one of these. -/
def Wired.outers (w : Wired) (rels : List String) : Std.HashMap String String :=
  w.read.foldl (init := ∅) fun m f => f.links.foldl (init := m) fun m l => if rels.contains l.rel then m.insert l.dst l.src else m

/-- From a function as far out as `up` leads. -/
def climb (up : Std.HashMap String String) (n : String) : String :=
  let rec go (fuel : Nat) (n : String) : String := match fuel, up[n]? with | k + 1, some m => go k m | _, _ => n
  go 50 n

/-- From a function without a name to the nearest one that has one, and from any function to the one at the top. -/
def Wired.toNamed (w : Wired) (back : Bool) : Std.HashMap String String := if back then w.outers [enclosesNameless] else ∅
def Wired.toTop (w : Wired) (back : Bool) : Std.HashMap String String := if back then w.outers [encloses, enclosesNameless] else ∅

/-- The name of a row. A user is a whole declaration or a function with a name inside of one, and what somebody uses can be a part of one, such as a field. -/
def Wired.rowName (w : Wired) (back : Bool) (n : String) : String := if back then w.written.whole (climb (w.toNamed back) n) else n

/-- The declaration that a user is a part of, also if it is a function inside of it. What a declaration does with its own parts is no use of it. -/
def Wired.wholeOf (w : Wired) (back : Bool) (n : String) : String := w.written.whole (climb (w.toTop back) n)

/-- Where these call a value: in themselves, or in a function without a name inside. -/
def Wired.valuesIn (w : Wired) (starts : List State) : List Place :=
  let own := Std.HashSet.ofList (starts.map (·.name))
  let rec inside (fuel : Nat) (n : String) : Bool := own.contains n || match fuel, around n with | k + 1, some m => inside k m | _, _ => false
  unique (w.read.flatMap fun f => (f.links.filter fun l => l.rel == callsValue && inside 20 l.src).flatMap fun l => Place.all l.at_)

/-- The users that these steps have, in the order of the files. -/
def Wired.listed (w : Wired) (back : Bool) (start : State) (own starts : List State) (steps : List (State × Link × State)) : List Hop :=
  -- One line can use two of the names that count as one. Then it is a use of the one that was asked for.
  let (asked, others) := steps.partition fun (s, _, _) => shownState s == start
  let (code, named, top) := (w.written, w.toNamed back, w.toTop back)
  (oneLine (users (fun s => { s with name := if back then code.whole (climb named s.name) else s.name }) (fun s => { s with name := code.whole (climb top s.name) }) start own starts (asked ++ others))).mergeSort fun a b =>
    let (p, r) := (a.link.place, b.link.place); p.path < r.path || p.path == r.path && p.line ≤ r.line

/-- Two rows for one user in one line. -/
def Hop.key (h : Hop) : State × String := (h.after, h.link.at_)

/-- The rows of `all` that `some_` does not have. -/
def others (some_ all : List Hop) : List Hop :=
  let have_ := Std.HashSet.ofList (some_.map (·.key))
  all.filter fun h => !have_.contains h.key

/-- The answer, from what was read. It is `none` only if the search did not pass its check. `Cli/Proofs/Uses.lean` proves that a complete one lacks no use. -/
def Wired.directOf (w : Wired) (homes : Homes) (texts : List (String × Option String)) (start : State) (back signature : Bool) (scope : Scope) : Option Direct := do
  let (below, above) := (w.first homes start back signature, w.second homes start back signature)
  let q := w.step homes start back
  let (own, starts) := (w.own start back, w.starts start back)
  let known ← ask w.graph below starts
  let known ← ask w.graph above known.states
  let G := w.graph.more (unreadPart homes known.states q.rels texts) unreadPart_links
  let first ← ask G below starts
  let a ← ask G above first.states
  let region := homes.region scope
  let all := w.listed back start own starts (a.steps q region)
  let group ← ask w.graph (w.same homes start back) starts
  let next (q : Query) (s : State) := w.graph.next { q with skip := fun _ => false } s
  let places := group.states.foldl (init := (∅ : Std.HashMap String Place)) fun m s => (next (w.same homes start back) s).foldl (fun m (l, _) => m.insert l.dst l.place) m
  let lines := Std.HashMap.ofList (w.spans.map fun s => (s.name, (⟨s.file, s.first⟩ : Place)))
  let near := unique ((first.states.flatMap (next below) ++ a.states.flatMap (next above)).map (·.2) |>.filter (homes.unknown ·.name))
  let missing := first.holes ++ a.directHoles q region
  let links := group.states.flatMap fun s => ((w.graph.next (w.same homes start back) s) ++ w.graph.next q s).map (·.1)
  let grades := w.grades start links (edit := back)
  let likely (l : Link) := grades.getD l .wide != .wide
  -- Without one of many that fit. A link that only fits is never written, so what is not here and not the start is wide.
  let close ← ask (first.strong likely) below starts
  let close ← ask (a.strong likely) above close.states
  let (sure, fits) := (Std.HashSet.ofList (starts.map shownState), Std.HashSet.ofList (close.states.map shownState))
  let (anywhere, hops) := all.partition fun h => !scope.all && homes.unknown h.after.name
  -- A part of it, such as a function after `where`, can use it too. But each field has its structure in its type, and nobody wrote that. Only a type states its parts.
  let code := w.written
  let steps := a.steps q region
  let top := w.toTop back
  let isPart (s : State) := shownState s != start && code.whole (climb top (shownState s).name) == start.name
  let isType := steps.any fun (s, l, t) => shownState t == start && l.rel == "states" && isPart s
  let itself := steps.filter fun (s, _, t) => !back && shownState t == start && starts.contains (shownState s) || shownState s == start && (shownState t == start || !isType && isPart t)
  return { start, back, signature, scope, hops, anywhere, itself := unique (itself.flatMap fun (_, l, _) => Place.all l.at_), inTest := fun s => w.inTest s.name
           same := ((group.states.filter fun s => !starts.contains s).map fun s => (s, match places[s.name]?, lines[s.name]? with | some p, l => if p.path == "" then l.getD p else p | none, l => l.getD ⟨"", 0⟩)).mergeSort fun a b => a.1.name ≤ b.1.name
           through := (a.states.filter fun s => !starts.contains s).mergeSort fun a b => a.name ≤ b.name
           siblings := others all (w.listed back start own starts (group.steps q region))
           beyond := (near.map fun s => (s, (unique (((w.graph.next q s).map (·.2)).filter (region <| .name ·.name))).length)).mergeSort fun a b => a.2 ≥ b.2
           values := if back || signature then [] else w.valuesIn starts
           holes := missing, blind := unique (missing.filterMap (·.src.name?))
           given := unique ((G.ledger.given (below.rels ++ (above.rels ++ q.rels))).flatMap (·.who)), note := w.note start back missing.isEmpty, ruleOf := w.ruleOf (direct := !overHttp start.name)
           resolves := w.resolvers start.name []
           grades := fun writes => w.grades start links writes back
           member := fun s => if sure.contains s then .written else if fits.contains s then .fits else .wide }

def Wired.direct (w : Wired) (root : String) (start : State) (back signature : Bool) (scope : Scope) : IO Direct := do
  let mut texts := #[]
  if back then
    let own := ((w.spans.find? (·.name == start.name)).map (·.file)).or (w.read.findSome? fun f => (f.homesOf start.name).head?)
    for f in w.unread scope do
      if own.any (twoLanguages · f) then continue
      -- A folder can end like a file. What is in it has a line of its own.
      if ← System.FilePath.isDir s!"{root}/{f}" then continue
      let text ← textOf s!"{root}/{f}"
      unless text.any (isXml f) do texts := texts.push (f, text)
  let some d := w.directOf (← w.homes root) texts.toList start back signature scope | throw (.userError "the search did not pass its check")
  return d

/-- The same answer with who calls a value that can be this function, or with what a value can be that this function calls. No line there has its name, so who only asks for its users does not hear of them. But a new signature breaks the call. -/
@[expose] def Direct.withCallers (d : Direct) (parts : List Direct) : Direct :=
  -- What only code outside can do is no matter here: no edit of this repository follows from it.
  let parts : List Direct := parts.map fun e => { e with holes := e.holes.filter fun h => (e.ruleOf h.why).effect != Book.Effect.unless }
  let key (h : Hop) := (h.after.name, h.link.place)
  -- What needs the same signature stands in a list of its own.
  let alike := if d.back then Std.HashSet.ofList (d.start.name :: d.same.map (·.1.name)) else ∅
  let have_ := Std.HashSet.ofList (d.hops.map key)
  let more := (parts.flatMap (·.hops)).filter fun h => h.after.point != library && !alike.contains h.after.name && !have_.contains (key h)
  let more := (more.foldl (init := ((∅ : Std.HashSet (Name × Place)), (#[] : Array Hop))) fun (seen, out) h => if seen.contains (key h) then (seen, out) else (seen.insert (key h), out.push h)).2.toList
  { d with
    hops := d.hops ++ more, holes := d.holes ++ parts.flatMap (·.holes), blind := unique (d.blind ++ parts.flatMap (·.blind)), given := unique (d.given ++ parts.flatMap (·.given))
    note := if parts.all (·.holes.isEmpty) then d.note else none
    ruleOf := let theirs := Std.HashMap.ofList (parts.flatMap fun e => e.holes.map fun h => (h.why, e.ruleOf h.why)); fun why => (theirs[why]?).getD (d.ruleOf why)
    grades := fun writes => more.foldl (fun m h => m.insertIfNew h.link .fits) (d.grades writes) }

/-- **The users of an operation are those of the generated code that stands for it.** `d` is the answer about the operation, and each of `parts` is one about a thing that stands for it. A use
that is lacking lies behind a hole of one of them, since each has its own holes. -/
@[expose] def Direct.withStandIns (d : Direct) (parts : List Direct) (made : State → Bool) : Direct :=
  if parts.isEmpty then d else
  let all := d :: parts
  let hops := (others [] (all.flatMap (·.hops))).filter fun h => !made h.after
  let hops := (hops.foldl (init := ((∅ : Std.HashSet (State × String)), (#[] : Array Hop))) fun (seen, out) h => if seen.contains h.key then (seen, out) else (seen.insert h.key, out.push h)).2.toList
  { d with
    hops, standsIn := (parts.foldl (init := ((∅ : Std.HashSet Name), (#[] : Array State))) fun (seen, out) e => if seen.contains e.start.name then (seen, out) else (seen.insert e.start.name, out.push e.start)).2.toList, holes := all.flatMap (·.holes), blind := unique (all.flatMap (·.blind)), given := unique (all.flatMap (·.given)), resolves := unique (all.flatMap (·.resolves))
    itself := [], note := if parts.all (·.note.isSome) then d.note else none
    ruleOf := let theirs := Std.HashMap.ofList (parts.flatMap fun e => e.holes.map fun h => (h.why, e.ruleOf h.why)); fun why => (theirs[why]?).getD (d.ruleOf why)
    grades := fun writes => all.foldl (fun m e => (e.grades writes).fold (·.insertIfNew · ·) m) ∅
    member := fun s => if parts.any (·.start == s) then .written else (all.map (·.member s)).foldl (fun a b => if a == .written || b == .written then .written else if a == .fits || b == .fits then .fits else .wide) .wide }

end Cli
