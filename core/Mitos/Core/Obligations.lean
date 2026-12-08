module

public import Mitos.Core.Fact

@[expose] public section

namespace Mitos

structure Extractor where
  run : String → List Fact

structure Model where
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
