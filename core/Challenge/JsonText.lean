module

public import Mitos.Core.Spec

@[expose] public section

def Mitos.Impl.JsonText.write : Mitos.JsonText.Writer := sorry
def Mitos.Impl.JsonText.read : Mitos.JsonText.Reader := sorry

theorem Mitos.Proofs.json_write_exact : Mitos.JsonText.WriteExact Mitos.Impl.JsonText.write := sorry
theorem Mitos.Proofs.json_write_valid : Mitos.JsonText.WriteValid Mitos.Impl.JsonText.write := sorry
theorem Mitos.Proofs.json_read_exact : Mitos.JsonText.ReadExact Mitos.Impl.JsonText.read := sorry
theorem Mitos.Proofs.json_read_refuses : Mitos.JsonText.ReadRefuses Mitos.Impl.JsonText.read := sorry
theorem Mitos.Proofs.json_round_trip : Mitos.JsonText.RoundTrip Mitos.Impl.JsonText.write Mitos.Impl.JsonText.read := sorry
