module

public import Mitos.Core.Role

@[expose] public section

/-!
# Typed observations

An observation is one occurrence in one file: a type and named fields, each with its own bytes. A
model declares its types (`ObsType`), and nothing in an observation says more than its type and its
fields. A key is built from the fields' raw text (`KeyRule`), and the scope and the role come from
the type and the file.
-/

namespace Mitos

/-! ## Observations -/

structure Field where
  name : String
  span : Span
  text : String
  deriving DecidableEq, Repr

structure Observation where
  type   : String
  fields : List Field
  deriving DecidableEq, Repr

def Observation.names (o : Observation) : List String := o.fields.map (·.name)

def Observation.texts (o : Observation) : List String := o.fields.map (·.text)

def Observation.field? (o : Observation) (name : String) : Option Field :=
  o.fields.find? (·.name == name)

/-! ## Types -/

/-- A piece of a key: fixed text, or the raw text of a field. -/
inductive Part where
  | lit (text : String)
  | field (name : String)
  deriving DecidableEq, Repr

/-- The identity that an observation names. Its key is raw source text and fixed text, joined. A
decoded name, such as an unescaped path, is no key: a relation derives it and says so. No condition
here stops two field lists that join to one text, such as `ab`, `c` and `a`, `bc`, so a rule of
several fields needs a separator that they cannot hold. Its model review checks that. -/
structure KeyRule where
  kind  : String
  parts : List Part
  deriving DecidableEq, Repr

/-- The fields of an observation, in this order. Their spans may come in any order. -/
structure Shape where
  fields : List String
  key    : Option KeyRule := none
  deriving DecidableEq, Repr

structure ObsType where
  name   : String
  scope  : Scope
  /-- The field whose span tells two occurrences of the type apart. -/
  site   : String
  shapes : List Shape
  /-- A form that the model recognises and does not support. It is reported, and it has no key. -/
  gap    : Bool := false
  deriving DecidableEq, Repr

def KeyRule.fields (k : KeyRule) : List String :=
  k.parts.filterMap fun | .field n => some n | .lit _ => none

def Shape.Ok (t : ObsType) (sh : Shape) : Prop :=
  sh.fields.Nodup ∧ t.site ∈ sh.fields ∧
    ∀ k ∈ sh.key, t.gap = false ∧ k.fields ≠ [] ∧ ∀ n ∈ k.fields, n ∈ sh.fields

/-- Each type has a name of its own, and each of its shapes a field list of its own, so an
observation has at most one type and one shape. -/
def TypesOk (ts : List ObsType) : Prop :=
  (ts.map (·.name)).Nodup ∧
    ∀ t ∈ ts, t.shapes ≠ [] ∧ (t.shapes.map (·.fields)).Nodup ∧ ∀ sh ∈ t.shapes, sh.Ok t

instance (t : ObsType) (sh : Shape) : Decidable (sh.Ok t) := by unfold Shape.Ok; infer_instance

instance (ts : List ObsType) : Decidable (TypesOk ts) := by unfold TypesOk; infer_instance

/-- The type and the shape that `ts` declares for an observation with this type and these field
names. -/
def declared? (ts : List ObsType) (type : String) (names : List String) :
    Option (ObsType × Shape) := do
  let t ← ts.find? (·.name == type)
  let sh ← t.shapes.find? (·.fields == names)
  pure (t, sh)

def Conforms (ts : List ObsType) (o : Observation) : Prop :=
  (declared? ts o.type o.names).isSome

instance (ts : List ObsType) (o : Observation) : Decidable (Conforms ts o) := by
  unfold Conforms; infer_instance

def Part.text? (o : Observation) : Part → Option String
  | .lit s => some s
  | .field n => (o.field? n).map (·.text)

def KeyRule.ident? (k : KeyRule) (o : Observation) : Option Identity :=
  (k.parts.mapM (Part.text? o)).map fun ps => ⟨k.kind, String.ofList (ps.flatMap String.toList)⟩

/-- The identity that `o` names, when its shape has a key. -/
def ident? (ts : List ObsType) (o : Observation) : Option Identity := do
  let (_, sh) ← declared? ts o.type o.names
  let k ← sh.key
  k.ident? o

/-- The span that tells `o` apart from the other observations of its type in the file. -/
def site? (ts : List ObsType) (o : Observation) : Option Span := do
  let (t, _) ← declared? ts o.type o.names
  let f ← o.field? t.site
  pure f.span

def FieldsRead (s : String) (o : Observation) : Prop :=
  ∀ f ∈ o.fields, f.span.text s.toList = some f.text.toList

instance (s : String) (o : Observation) : Decidable (FieldsRead s o) := by
  unfold FieldsRead; infer_instance

end Mitos
