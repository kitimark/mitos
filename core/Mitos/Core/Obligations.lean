module

public import Mitos.Core.Observation

@[expose] public section

/-! What an extractor owes its model. -/

namespace Mitos

structure Extractor where
  run : String → List Observation

/-- `types` declares the types of the observations that can hold (`Model.Adequate`, `conforms`). The
runner refuses a mark of any other type or shape. -/
structure Model where
  types : List ObsType
  Holds : String → Observation → Prop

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

/-- Observations whose sites start one after the other come in the order that `Anchored` asks
for. -/
theorem Before.of_lt {ts : List ObsType} {a b : Observation}
    (h : ∀ x ∈ site? ts a, ∀ y ∈ site? ts b, x.start < y.start) : Before ts a b :=
  fun x hx y hy => ⟨Nat.le_of_lt (h x hx y hy), fun _ => h x hx y hy⟩

end Mitos
