module

public import Mitos.Core.Spec.JsonText.Obligation
public import Mitos.Proofs.JsonText.Read

@[expose] public section

namespace Mitos.Proofs

theorem json_correct : JsonText.Correct ⟨Impl.JsonText.write, Impl.JsonText.read⟩
  | .write_exact  => JsonText.json_write_exact
  | .write_valid  => JsonText.json_write_valid
  | .read_exact   => JsonText.json_read_exact
  | .read_refuses => JsonText.json_read_refuses
  | .round_trip   => JsonText.json_round_trip

end Mitos.Proofs
