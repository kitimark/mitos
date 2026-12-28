module

public import Mitos.Core.Obligations

@[expose] public section

namespace Mitos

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

end Mitos
