module

public import Mitos.Proofs.JsonText.Read

@[expose] public section

/-! The theorems that `Challenge/JsonText.lean` asks for, under its names. -/

theorem Mitos.Proofs.json_write_exact : Mitos.JsonText.WriteExact Mitos.Impl.JsonText.write :=
  Mitos.Proofs.JsonText.json_write_exact

theorem Mitos.Proofs.json_write_valid : Mitos.JsonText.WriteValid Mitos.Impl.JsonText.write :=
  Mitos.Proofs.JsonText.json_write_valid

theorem Mitos.Proofs.json_read_exact : Mitos.JsonText.ReadExact Mitos.Impl.JsonText.read :=
  Mitos.Proofs.JsonText.json_read_exact

theorem Mitos.Proofs.json_read_refuses : Mitos.JsonText.ReadRefuses Mitos.Impl.JsonText.read :=
  Mitos.Proofs.JsonText.json_read_refuses

theorem Mitos.Proofs.json_round_trip :
    Mitos.JsonText.RoundTrip Mitos.Impl.JsonText.write Mitos.Impl.JsonText.read :=
  Mitos.Proofs.JsonText.json_round_trip
