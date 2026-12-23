module

public import Mitos.Core.Spec.Obligation

@[expose] public section

def Mitos.Impl.resolve : Mitos.Resolver := sorry
def Mitos.Impl.impact : List Mitos.Edge → String → List String := sorry

theorem Mitos.Proofs.correct : Mitos.Spec.Correct ⟨Mitos.Impl.resolve, Mitos.Impl.impact⟩ := sorry
