module

public import Mitos.Core.Spec.JsonText

@[expose] public section

namespace Mitos.JsonText

/-- The codec that the core ships. -/
structure Programs where
  write : Writer
  read  : Reader

/-- What the codec owes, one constructor for each obligation. -/
inductive Obligation where
  | write_exact
  | write_valid
  | read_exact
  | read_refuses
  | round_trip

def Obligation.Holds (p : Programs) : Obligation → Prop
  | .write_exact  => WriteExact p.write
  | .write_valid  => WriteValid p.write
  | .read_exact   => ReadExact p.read
  | .read_refuses => ReadRefuses p.read
  | .round_trip   => RoundTrip p.write p.read

def Correct (p : Programs) : Prop := ∀ o : Obligation, o.Holds p

end Mitos.JsonText
