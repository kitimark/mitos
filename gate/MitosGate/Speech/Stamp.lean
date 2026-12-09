module

public import MitosGate.Speech.Syntax
public import Std.Time.Date.Unit.Year

@[expose] public section

namespace MitosGate.Speech

def validStamp (stamp : Stamp) : Bool :=
  let year := stamp / 10000000000
  let month := stamp / 100000000 % 100
  let day := stamp / 1000000 % 100
  let hour := stamp / 10000 % 100
  let minute := stamp / 100 % 100
  let second := stamp % 100
  if validMonth : 1 ≤ month ∧ month ≤ 12 then
    let ordinal := Std.Time.Month.Ordinal.ofNat month validMonth
    let leap := (Std.Time.Year.Offset.ofNat year).isLeap
    1000 ≤ year && year ≤ 9999 && 1 ≤ day && day ≤ (ordinal.days leap).val.toNat &&
      hour < 24 && minute < 60 && second < 60
  else false

end MitosGate.Speech
