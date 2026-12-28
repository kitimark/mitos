module

public import Mitos.Wiring
public import Lean.Data.Json.Parser
public import Lean.Data.Json.Printer
public import Lean.Data.Json.FromToJson.Basic

@[expose] public section

/-!
# An extension: a reader that a project writes in Lean

It is a function from what was read to links and holes. It never opens a file by itself, so it can be proved.
An extension says what its links mean. `Proved` asks for the proof that it reports them all and no others.
-/

set_option autoImplicit false

namespace Mitos

/-- A file of the repository, by its path from the root. -/
structure File where
  path : String
  text : String

/-- An argument of a call, as the reader of its language knows it. -/
inductive Arg where
  /-- A constant text, also when a named constant or a sum of constants gives it. -/
  | text (value : String)
  /-- A function or a variable of a package, by its name. -/
  | name (value : String)
  /-- Anything else. Only a run of the program would tell. -/
  | other
  deriving DecidableEq, Repr

/-- A call in code that a reader of Mitos has resolved. `callee` is the function that is named there. -/
structure Call where
  unit : String
  caller : String
  callee : String
  args : List Arg
  place : Place
  deriving DecidableEq, Repr

structure Input where
  files : List File := []
  calls : List Call := []

/-- A link as an extension gives it. -/
structure Fact where
  rel : String
  src : String
  dst : String
  place : Place
  deriving DecidableEq, Repr

/-- A place that the extension could not read. An end that is `none` can be anything. -/
structure Gap where
  rel : String
  src : Option String := none
  dst : Option String := none
  why : String
  deriving DecidableEq, Repr

def Gap.covers (g : Gap) (f : Fact) : Prop :=
  g.rel = f.rel ∧ (∀ s ∈ g.src, s = f.src) ∧ ∀ d ∈ g.dst, d = f.dst

structure Output where
  facts : List Fact := []
  gaps : List Gap := []

structure Extension where
  name : String
  /-- The files that it wants, such as `**/*.routes`. -/
  files : List String := []
  /-- The functions whose calls it wants, by the end of their name, such as `bus.Client.Publish`. -/
  calls : List String := []
  /-- The relations that it reports. -/
  rels : List String
  /-- Whether it reads code that no other reader reads, such as another language. Then a relation of the wiring
  that is not in `rels` opens the answer. -/
  newCode : Bool
  read : Input → Output

/-- An extension with the author's own meaning of a link, and the proof that `read` agrees with it. -/
structure Proved extends Extension where
  /-- When a link is there. This is the sentence to review: nothing else says what the extension is for. -/
  Means : Input → Fact → Prop
  /-- Each link that it reports is there. -/
  sound : ∀ i, ∀ f ∈ (read i).facts, Means i f
  /-- Each link that is there is reported, or is under a gap. -/
  complete : ∀ i f, Means i f → f ∈ (read i).facts ∨ ∃ g ∈ (read i).gaps, g.covers f

/-! ### What the proof gives to an answer -/

def Fact.link (unit reader : String) (f : Fact) : Link := ⟨unit, f.rel, [f.src], [f.dst], f.place, reader⟩
def Gap.hole (g : Gap) : Hole := ⟨g.src.map ([·]), g.dst.map ([·]), g.why, none⟩

theorem Gap.covers_hole {g : Gap} {f : Fact} {unit reader : String} {of : Groups} (h : g.covers f) :
    g.hole.covers of (f.link unit reader) = true := by
  obtain ⟨-, hs, hd⟩ := h
  obtain ⟨rel, src, dst, why⟩ := g
  cases src <;> cases dst <;> simp_all [Gap.hole, Hole.covers, Hole.allows, Fact.link]

/-- The world in which exactly the links of one proved extension are there. -/
def Proved.World (p : Proved) (i : Input) (unit : String) : World :=
  fun l => ∃ f, p.Means i f ∧ l = f.link unit p.name

/-- The one sentence that an answer has to trust about a reader. For a proved extension it is a theorem. -/
theorem Proved.accounted (p : Proved) (i : Input) {L : Ledger} {unit rel : String} {r : Report}
    (hl : ∀ f ∈ (p.read i).facts, f.link unit p.name ∈ L.links) (hr : L.report? unit rel = some r)
    (hg : ∀ g ∈ (p.read i).gaps, g.rel = rel → g.hole ∈ r.holes) :
    Accounted L (p.World i unit) (unit, rel) := by
  intro r' hr' l ⟨f, hf, he⟩ _ hrel
  obtain rfl : r = r' := by simpa [hr] using hr'
  subst he
  rcases p.complete i f hf with h | ⟨g, hg', hc⟩
  · exact .inl (hl f h)
  · exact .inr ⟨g.hole, hg g hg' (hc.1.trans hrel), g.covers_hole hc⟩

/-! ### How the program talks to it -/

open Lean (Json)

def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k

def Input.ofJson (j : Json) : Except String Input := do
  let files ← (← j.getObjValAs? (Array Json) "files").mapM fun f => return ⟨← str f "path", ← str f "text"⟩
  let calls ← (← j.getObjValAs? (Array Json) "calls").mapM fun c => do
    let args ← (← c.getObjValAs? (Array Json) "args").mapM fun a =>
      return match a.getObjValAs? String "text", a.getObjValAs? String "name" with
        | .ok t, _ => Arg.text t | _, .ok n => .name n | _, _ => .other
    return ⟨← str c "unit", ← str c "from", ← str c "to", args.toList, ⟨← str c "path", ← c.getObjValAs? Nat "line"⟩⟩
  return ⟨files.toList, calls.toList⟩

def Output.lines (o : Output) (e : Extension) (who : String) : List Json :=
  let unit := ("unit", Json.str e.name)
  o.facts.map (fun f => .mkObj [unit, ("rel", f.rel), ("from", f.src), ("to", f.dst),
    ("at", if f.place.line == 0 then f.place.path else s!"{f.place.path}:{f.place.line}")]) ++
  o.gaps.map (fun g => .mkObj <| [unit, ("rel", g.rel), ("hole", Json.str g.why)] ++
    (g.src.map fun s => ("from", Json.str s)).toList ++ (g.dst.map fun d => ("to", Json.str d)).toList) ++
  e.rels.map fun r => .mkObj [unit, ("rel", r), ("reader", who), ("read", true)]

def serve (e : Extension) (who : String) (args : List String) : IO UInt32 := do
  match args with
  | ["wants"] =>
    let strs (xs : List String) : Json := .arr (xs.map Json.str).toArray
    IO.println (Json.mkObj [("name", e.name), ("files", strs e.files), ("calls", strs e.calls), ("rels", strs e.rels), ("newCode", e.newCode)]).compress
    return 0
  | ["read", file] =>
    let text ← IO.FS.readFile file
    match Json.parse text >>= Input.ofJson with
    | .ok i => for l in (e.read i).lines e who do IO.println l.compress
               return 0
    | .error m => IO.eprintln s!"the input is not understood: {m}"; return 1
  | _ => IO.eprintln "`mitos ask` runs this program"; return 1

/-- `def main := extension.main`. An answer then names it as tested only by its author. -/
def Extension.main (e : Extension) : List String → IO UInt32 := serve e s!"{e.name} (not proved)"

/-- `def main := extension.main`. An answer then names it as proved. -/
def Proved.main (p : Proved) : List String → IO UInt32 := serve p.toExtension s!"{p.name} (proved)"

end Mitos
