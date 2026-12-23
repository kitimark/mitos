module

public import Mitos.Core.Spec.JsonText.Obligation

@[expose] public section

def Mitos.Impl.JsonText.write : Mitos.JsonText.Writer := sorry
def Mitos.Impl.JsonText.read : Mitos.JsonText.Reader := sorry

theorem Mitos.Proofs.json_correct :
    Mitos.JsonText.Correct ⟨Mitos.Impl.JsonText.write, Mitos.Impl.JsonText.read⟩ := sorry
