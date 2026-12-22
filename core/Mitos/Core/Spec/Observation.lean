module

public import Mitos.Core.Graph
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Typed observations

An observation is one occurrence in one file: a type and named fields, each with its own bytes. A
model declares its types (`ObsType`), and nothing in an observation says more than its type and its
fields. A key is built from the fields' raw text (`KeyRule`), and the scope and the role come from
the type and the file.

No model, plugin or runner uses these statements yet. `Mitos.Fact`, `Mitos.Model` and
`Mitos.Run.admit` stay in force until they move here in one change (#1316). `view` gives that change
the resolver's present input, and #1311 removes it.
-/

namespace Mitos.Obs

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

/-! ## Extractors and models -/

structure Extractor where
  run : String → List Observation

structure Model where
  types : List ObsType
  Holds : String → Observation → Prop

def FieldsRead (s : String) (o : Observation) : Prop :=
  ∀ f ∈ o.fields, f.span.text s.toList = some f.text.toList

instance (s : String) (o : Observation) : Decidable (FieldsRead s o) := by
  unfold FieldsRead; infer_instance

/-- `a` may stand before `b`: its site starts no later, and earlier when the two have one type. -/
def Before (ts : List ObsType) (a b : Observation) : Prop :=
  ∀ x ∈ site? ts a, ∀ y ∈ site? ts b, x.start ≤ y.start ∧ (a.type = b.type → x.start < y.start)

instance (ts : List ObsType) (a b : Observation) : Decidable (Before ts a b) := by
  unfold Before; infer_instance

/-- Every observation has a declared shape, every field reads its text in the file, and the
observations come in the order of their sites. -/
def Anchored (M : Model) (x : Extractor) : Prop :=
  ∀ s, (∀ o ∈ x.run s, Conforms M.types o ∧ FieldsRead s o) ∧ (x.run s).Pairwise (Before M.types)

def SoundWrt (M : Model) (x : Extractor) : Prop :=
  ∀ s, ∀ o ∈ x.run s, M.Holds s o

/-- Every occurrence is found, with its own spans: a second read of one key counts. -/
def CompleteWrt (M : Model) (x : Extractor) : Prop :=
  ∀ s o, M.Holds s o → o ∈ x.run s

/-- The start of a site belongs to one occurrence of a type. So no mix of two occurrences holds
(`mix_holds`). -/
def SiteUnique (M : Model) : Prop :=
  ∀ s a b, M.Holds s a → M.Holds s b → a.type = b.type →
    (site? M.types a).map (·.start) = (site? M.types b).map (·.start) → a = b

/-! ## Adequate models -/

/-- An observation, and by hand what its type must make of it. Without the last three, a type with a
wrong key, or with none, would pass each golden file. -/
structure GoldenFact where
  obs   : Observation
  ident : Option Identity
  scope : Scope
  gap   : Bool := false
  deriving DecidableEq, Repr

structure GoldenFile where
  file  : String
  facts : List GoldenFact

def GoldenFile.observations (g : GoldenFile) : List Observation := g.facts.map (·.obs)

def GoldenFact.Meant (ts : List ObsType) (e : GoldenFact) : Prop :=
  ident? ts e.obs = e.ident ∧
    (declared? ts e.obs.type e.obs.names).map (fun d => (d.1.scope, d.1.gap)) =
      some (e.scope, e.gap)

instance (ts : List ObsType) (e : GoldenFact) : Decidable (e.Meant ts) := by
  unfold GoldenFact.Meant; infer_instance

structure ModelExamples where
  golden : List GoldenFile

/-- What the golden files must show about a field `n` that shares a shape with others: two
occurrences in one file, since an exact golden file tells the right grouping from a wrong one only
then. They take `n` from two places, or the model proves that all occurrences in a file share it,
such as the package that a `.proto` file names once. A type that occurs at most once in a file, as
the model then proves, has nothing to group. -/
def Grouped (M : Model) (ex : ModelExamples) (t : ObsType) (sh : Shape) (n : String) : Prop :=
  (∃ g ∈ ex.golden, ∃ a ∈ g.observations, ∃ b ∈ g.observations, a ≠ b ∧
    a.type = t.name ∧ b.type = t.name ∧ a.names = sh.fields ∧ b.names = sh.fields ∧
    ((a.field? n).map (·.span) ≠ (b.field? n).map (·.span) ∨
      ∀ s a b, M.Holds s a → M.Holds s b → a.type = t.name → b.type = t.name →
        a.names = sh.fields → b.names = sh.fields → a.field? n = b.field? n)) ∨
  ∀ s a b, M.Holds s a → M.Holds s b → a.type = t.name → b.type = t.name → a = b

structure Model.Adequate (M : Model) (ex : ModelExamples) : Prop where
  typesOk : TypesOk M.types
  exact : ∀ g ∈ ex.golden, ∀ o, M.Holds g.file o ↔ o ∈ g.observations
  meant : ∀ g ∈ ex.golden, ∀ e ∈ g.facts, e.Meant M.types
  read : ∀ g ∈ ex.golden, ∀ o ∈ g.observations, FieldsRead g.file o
  conforms : ∀ s o, M.Holds s o → Conforms M.types o
  siteUnique : SiteUnique M
  /-- A model declares no shape that its golden files do not show. -/
  shown : ∀ t ∈ M.types, ∀ sh ∈ t.shapes, ∃ g ∈ ex.golden, ∃ o ∈ g.observations,
    o.type = t.name ∧ o.names = sh.fields
  grouped : ∀ t ∈ M.types, ∀ sh ∈ t.shapes, ∀ n ∈ sh.fields, n ≠ t.site → Grouped M ex t sh n
  told_apart : ∃ g ∈ ex.golden, ∃ g' ∈ ex.golden, ∃ o ∈ g.observations,
    ∀ e ∈ g'.observations, ¬ (e.type = o.type ∧ e.texts = o.texts)

/-! ## Admission -/

/-- What a worker prints for an observation: all of it but the texts. -/
structure Mark where
  type   : String
  fields : List (String × Span)
  deriving DecidableEq, Repr

def Observation.mark (o : Observation) : Mark := ⟨o.type, o.fields.map fun f => (f.name, f.span)⟩

/-- A mark with what the trusted selection knows about its file. -/
structure Reading where
  repo   : String
  rev    : String
  path   : String
  text   : String
  origin : Assumption
  role   : Role
  /-- The types of the model that selected the file, never those of a mark or a report. -/
  types  : List ObsType
  mark   : Mark
  deriving DecidableEq, Repr

structure Placed where
  id     : Nat
  repo   : String
  rev    : String
  path   : String
  origin : Assumption
  role   : Role
  scope  : Scope
  gap    : Bool
  ident  : Option Identity
  site   : Span
  obs    : Observation
  deriving DecidableEq, Repr

/-- The observation at the mark's spans. One field that does not read refuses all of it. -/
def Mark.read (m : Mark) (text : String) : Option Observation :=
  (m.fields.mapM fun (n, sp) => (Span.text sp text.toList).map fun t =>
    (⟨n, sp, String.ofList t⟩ : Field)).map (⟨m.type, ·⟩)

def Reading.place (r : Reading) (id : Nat) : Option Placed := do
  let (t, _) ← declared? r.types r.mark.type (r.mark.fields.map (·.1))
  let o ← r.mark.read r.text
  let site ← site? r.types o
  pure { id, repo := r.repo, rev := r.rev, path := r.path, origin := r.origin, role := r.role
         scope := t.scope.within r.role, gap := t.gap, ident := ident? r.types o, site, obs := o }

/-- The reading at position `i` gives the observation with id `i`, or none. -/
def admit (rs : List Reading) : List Placed :=
  rs.zipIdx.filterMap fun (r, i) => r.place i

/-! ## The view of the present resolver -/

/-- How the present resolver reads a type: its fact kind, and the identity kind that it matches. -/
structure ViewRow where
  type      : String
  kind      : FactKind
  identKind : String
  deriving DecidableEq, Repr

/-- The fact that the present resolver reads for `p`. A gap has none. Neither has a key that is not
the text of the site, since a `Fact` anchors its key at its one span. -/
def view (rows : List ViewRow) (p : Placed) : Option Located := do
  let row ← rows.find? (·.type == p.obs.type)
  let i ← p.ident
  let f ← p.obs.fields.find? (·.span == p.site)
  if p.gap = false ∧ f.text = i.key then
    pure { id := p.id, repo := p.repo, rev := p.rev, path := p.path, origin := p.origin
           role := p.role
           fact := { kind := row.kind, ident := ⟨row.identKind, i.key⟩, span := p.site
                     scope := p.scope } }
  else none

end Mitos.Obs
