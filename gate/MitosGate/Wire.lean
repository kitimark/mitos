module

public import Lean.Data.Json
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic

@[expose] public section

/-!
# What a worker prints

One line of JSON for each observation (`Mark`): its type, and a name and a byte span for each field.
A mark holds no text of the file, no key, no scope and no role, since the consumer reads the texts
from bytes it holds and takes the rest from the types that the model declares. `extract types`
prints those as one line each (`TypeDecl`), and the runner reads them. Both grammars are closed, and
each reads back what it prints.
-/

namespace MitosGate.Worker

open Lean (Json)

inductive Scope where
  | runtime | dev | test | build
  deriving BEq, Repr

def Scope.tag : Scope → String
  | .runtime => "runtime" | .dev => "dev" | .test => "test" | .build => "build"

def Scope.all : List Scope := [.runtime, .dev, .test, .build]

def Scope.ofTag? (s : String) : Option Scope := Scope.all.find? (·.tag == s)

theorem Scope.ofTag?_tag (s : Scope) : Scope.ofTag? s.tag = some s := by
  cases s <;> rfl

/-- A text that the gate passes on. It is not empty and holds no control character, so it cannot end
a line or a column of the lines the runner writes from it. -/
def fieldText (s : String) : Bool :=
  !s.isEmpty && !s.any fun c => c.toNat < 32 || (127 ≤ c.toNat && c.toNat ≤ 159)

theorem bind_ok {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a := rfl

/-- The list under `key`, each element read by `parse`. -/
def listAt {α : Type} (parse : Json → Except String α) (j : Json) (key : String) :
    Except String (List α) := do
  (← (← j.getObjVal? key).getArr?).toList.mapM parse

def arrOf {α : Type} (print : α → Json) (xs : List α) : Json := .arr (xs.map print).toArray

theorem listAt_arrOf {α : Type} {parse : Json → Except String α} {print : α → Json}
    (h : ∀ x, parse (print x) = .ok x) {j : Json} {key : String} {xs : List α}
    (hj : j.getObjVal? key = .ok (arrOf print xs)) : listAt parse j key = .ok xs := by
  have : (xs.map print).mapM parse = .ok xs := by
    clear hj
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.mapM_cons, h, ih, bind_ok]; rfl
  simp only [listAt, hj, bind_ok, arrOf, Json.getArr?]
  exact this

/-- `parse`, less the values whose texts the gate does not pass on. -/
def checked {α : Type} (ok : α → Bool) (parse : Json → Except String α) (j : Json) :
    Except String α := do
  let x ← parse j
  unless ok x do throw "a name or a text is empty or holds a control character"
  return x

theorem checked_eq_ok_iff {α : Type} {ok : α → Bool} {parse : Json → Except String α} {j : Json}
    {x : α} : checked ok parse j = .ok x ↔ parse j = .ok x ∧ ok x = true := by
  unfold checked
  cases h : parse j with
  | error e => simp [bind, Except.bind]
  | ok y =>
    by_cases hy : ok y = true
    · simp only [bind_ok, hy]
      constructor
      · intro h; cases h; exact ⟨rfl, hy⟩
      · rintro ⟨h, -⟩; cases h; rfl
    · simp only [bind_ok, hy]
      constructor
      · intro h; cases h
      · rintro ⟨h, hx⟩; cases h; exact absurd hx hy

/-! ## Marks -/

structure FieldMark where
  name : String
  start : Nat
  len : Nat
  deriving BEq, Repr

/-- What a worker prints for an observation: all of it but the texts. -/
structure Mark where
  type : String
  fields : List FieldMark
  deriving BEq, Repr

def FieldMark.toJson (f : FieldMark) : Json :=
  Json.mkObj [("name", Lean.toJson f.name), ("start", Lean.toJson f.start),
    ("len", Lean.toJson f.len)]

def Mark.toJson (m : Mark) : Json :=
  Json.mkObj [("type", Lean.toJson m.type), ("fields", arrOf FieldMark.toJson m.fields)]

/-- A mark has a field, and each name is a `fieldText`. What a name says is the plugin's: the types
that the trusted model declares decide which names and which fields are admitted. -/
def Mark.textOk (m : Mark) : Bool :=
  fieldText m.type && !m.fields.isEmpty && m.fields.all fun f => fieldText f.name

def FieldMark.parse (j : Json) : Except String FieldMark := do
  return { name := ← j.getObjValAs? String "name", start := ← j.getObjValAs? Nat "start",
           len := ← j.getObjValAs? Nat "len" }

/-- The shape of one mark from one line's JSON. The keys are read by name and a key a worker adds is
ignored; the values are texts and natural numbers. -/
def Mark.parseShape (j : Json) : Except String Mark := do
  return { type := ← j.getObjValAs? String "type", fields := ← listAt FieldMark.parse j "fields" }

/-- One mark from one line's JSON: its shape (`parseShape`) with texts the gate passes on
(`Mark.textOk`). -/
def Mark.parse (j : Json) : Except String Mark := checked Mark.textOk Mark.parseShape j

theorem FieldMark.parse_toJson (f : FieldMark) : FieldMark.parse f.toJson = .ok f := by
  have g1 : f.toJson.getObjValAs? String "name" = .ok f.name := rfl
  have g2 : f.toJson.getObjValAs? Nat "start" = .ok f.start := rfl
  have g3 : f.toJson.getObjValAs? Nat "len" = .ok f.len := rfl
  simp only [FieldMark.parse, g1, g2, g3, bind_ok]
  rfl

/-- The grammar's shape reads back what `toJson` writes. -/
theorem Mark.parseShape_toJson (m : Mark) : Mark.parseShape m.toJson = .ok m := by
  have g1 : m.toJson.getObjValAs? String "type" = .ok m.type := rfl
  have g2 : listAt FieldMark.parse m.toJson "fields" = .ok m.fields :=
    listAt_arrOf FieldMark.parse_toJson rfl
  simp only [Mark.parseShape, g1, g2, bind_ok]
  rfl

/-- The grammar reads back what `toJson` writes for every mark whose texts it passes on. -/
theorem Mark.parse_toJson {m : Mark} (h : m.textOk = true) : Mark.parse m.toJson = .ok m :=
  checked_eq_ok_iff.2 ⟨m.parseShape_toJson, h⟩

/-- A mark the grammar reads has texts the gate passes on. -/
theorem Mark.textOk_of_parse {j : Json} {m : Mark} (h : Mark.parse j = .ok m) : m.textOk = true :=
  (checked_eq_ok_iff.1 h).2

/-! ## Declared types -/

inductive Part where
  | lit (text : String)
  | field (name : String)
  deriving BEq, Repr

structure KeyRule where
  kind : String
  parts : List Part
  deriving BEq, Repr

structure Shape where
  fields : List String
  key : Option KeyRule
  deriving BEq, Repr

/-- One type that a model declares, as core's `ObsType` has it. -/
structure TypeDecl where
  name : String
  scope : Scope
  site : String
  gap : Bool
  shapes : List Shape
  deriving BEq, Repr

def Part.toJson : Part → Json
  | .lit s => Json.mkObj [("lit", Lean.toJson s)]
  | .field n => Json.mkObj [("field", Lean.toJson n)]

def KeyRule.toJson (k : KeyRule) : Json :=
  Json.mkObj [("kind", Lean.toJson k.kind), ("parts", arrOf Part.toJson k.parts)]

/-- A shape without a key prints none. -/
def Shape.toJson (s : Shape) : Json :=
  match s.key with
  | none => Json.mkObj [("fields", arrOf Json.str s.fields)]
  | some k => Json.mkObj [("fields", arrOf Json.str s.fields), ("key", k.toJson)]

def TypeDecl.toJson (t : TypeDecl) : Json :=
  Json.mkObj [("name", Lean.toJson t.name), ("scope", Lean.toJson t.scope.tag),
    ("site", Lean.toJson t.site), ("gap", Lean.toJson t.gap),
    ("shapes", arrOf Shape.toJson t.shapes)]

def Part.textOk : Part → Bool
  | .lit s | .field s => fieldText s

def Shape.textOk (s : Shape) : Bool :=
  s.fields.all fieldText && s.key.all fun k => fieldText k.kind && k.parts.all Part.textOk

def TypeDecl.textOk (t : TypeDecl) : Bool :=
  fieldText t.name && fieldText t.site && t.shapes.all Shape.textOk

def Part.parse (j : Json) : Except String Part := do
  match j.getObjVal? "lit", j.getObjVal? "field" with
  | .ok s, .error _ => return .lit (← s.getStr?)
  | .error _, .ok n => return .field (← n.getStr?)
  | _, _ => throw "a part of a key is not one text or one field"

def KeyRule.parse (j : Json) : Except String KeyRule := do
  return { kind := ← j.getObjValAs? String "kind", parts := ← listAt Part.parse j "parts" }

def Shape.parse (j : Json) : Except String Shape := do
  let fields ← listAt Json.getStr? j "fields"
  match j.getObjVal? "key" with
  | .error _ => return { fields, key := none }
  | .ok k => return { fields, key := some (← KeyRule.parse k) }

def TypeDecl.parseShape (j : Json) : Except String TypeDecl := do
  let tag ← j.getObjValAs? String "scope"
  let some scope := Scope.ofTag? tag | throw s!"unknown scope {tag}"
  return { name := ← j.getObjValAs? String "name", scope, site := ← j.getObjValAs? String "site",
           gap := ← j.getObjValAs? Bool "gap", shapes := ← listAt Shape.parse j "shapes" }

/-- One declared type from one line's JSON, by the rules of `Mark.parse`. Whether the types are
consistent (core's `TypesOk`) is gate 6's to prove and the runner's to check. -/
def TypeDecl.parse (j : Json) : Except String TypeDecl := checked TypeDecl.textOk parseShape j

theorem Part.parse_toJson (p : Part) : Part.parse p.toJson = .ok p := by
  cases p <;> rfl

theorem KeyRule.parse_toJson (k : KeyRule) : KeyRule.parse k.toJson = .ok k := by
  have g1 : k.toJson.getObjValAs? String "kind" = .ok k.kind := rfl
  have g2 : listAt Part.parse k.toJson "parts" = .ok k.parts := listAt_arrOf Part.parse_toJson rfl
  simp only [KeyRule.parse, g1, g2, bind_ok]
  rfl

theorem Shape.parse_toJson (s : Shape) : Shape.parse s.toJson = .ok s := by
  obtain ⟨fields, key⟩ := s
  cases key with
  | none =>
    have g1 : listAt Json.getStr? (Shape.toJson ⟨fields, none⟩) "fields" = .ok fields :=
      listAt_arrOf (print := Json.str) (fun _ => rfl) rfl
    have g2 : ∃ e, (Shape.toJson ⟨fields, none⟩).getObjVal? "key" = .error e := ⟨_, rfl⟩
    obtain ⟨e, g2⟩ := g2
    simp only [Shape.parse, g1, g2, bind_ok]
    rfl
  | some k =>
    have g1 : listAt Json.getStr? (Shape.toJson ⟨fields, some k⟩) "fields" = .ok fields :=
      listAt_arrOf (print := Json.str) (fun _ => rfl) rfl
    have g2 : (Shape.toJson ⟨fields, some k⟩).getObjVal? "key" = .ok k.toJson := rfl
    simp only [Shape.parse, g1, g2, bind_ok, KeyRule.parse_toJson]
    rfl

theorem TypeDecl.parse_toJson {t : TypeDecl} (h : t.textOk = true) :
    TypeDecl.parse t.toJson = .ok t := by
  refine checked_eq_ok_iff.2 ⟨?_, h⟩
  have g1 : t.toJson.getObjValAs? String "scope" = .ok t.scope.tag := rfl
  have g2 : t.toJson.getObjValAs? String "name" = .ok t.name := rfl
  have g3 : t.toJson.getObjValAs? String "site" = .ok t.site := rfl
  have g4 : t.toJson.getObjValAs? Bool "gap" = .ok t.gap := rfl
  have g5 : listAt Shape.parse t.toJson "shapes" = .ok t.shapes :=
    listAt_arrOf Shape.parse_toJson rfl
  simp only [TypeDecl.parseShape, g1, g2, g3, g4, g5, bind_ok, Scope.ofTag?_tag]
  rfl

theorem TypeDecl.textOk_of_parse {j : Json} {t : TypeDecl} (h : TypeDecl.parse j = .ok t) :
    t.textOk = true := (checked_eq_ok_iff.1 h).2

end MitosGate.Worker
