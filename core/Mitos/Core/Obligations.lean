module

public import Mitos.Core.Fact

@[expose] public section

namespace Mitos

structure Extractor where
  run : String → List Fact

/-- What a fact says besides its key and its place: its role, the kind of its identity and its
scope. A `binds` role carries its whole target. -/
structure Emission where
  kind      : FactKind
  identKind : String
  scope     : Scope
  deriving DecidableEq, Repr

def Fact.emission (f : Fact) : Emission := ⟨f.kind, f.ident.kind, f.scope⟩

/-- `emits` declares the emissions of the facts that can hold (`Model.Adequate` proves it covers
them). The runner refuses a mark of any other emission. -/
structure Model where
  emits : List Emission
  Holds : String → Fact → Prop

/-- Facts in file order, each once: no fact occurs twice, and each fact starts no earlier than
every fact before it in the list. Facts that start at the same byte may come in either order. -/
def InFileOrder (fs : List Fact) : Prop :=
  fs.Nodup ∧ fs.Pairwise fun f g => f.span.start ≤ g.span.start

def Anchored (x : Extractor) : Prop :=
  ∀ s, InFileOrder (x.run s) ∧ ∀ f ∈ x.run s, f.span.text s.toList = some f.ident.key.toList

def SoundWrt (M : Model) (x : Extractor) : Prop :=
  ∀ s, ∀ f ∈ x.run s, M.Holds s f

def CompleteWrt (M : Model) (x : Extractor) : Prop :=
  ∀ s f, M.Holds s f → ∃ g ∈ x.run s, g.kind = f.kind ∧ g.ident = f.ident

theorem InFileOrder.nil : InFileOrder [] := ⟨List.nodup_nil, List.Pairwise.nil⟩

theorem InFileOrder.of_lt {fs : List Fact}
    (h : fs.Pairwise fun f g => f.span.start < g.span.start) : InFileOrder fs :=
  ⟨h.imp fun hlt he => by subst he; exact Nat.lt_irrefl _ hlt, h.imp Nat.le_of_lt⟩

end Mitos
