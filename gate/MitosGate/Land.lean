module

@[expose] public section

namespace MitosGate.Land

abbrev Sha := String
abbrev Pr := Nat

inductive Gate
  | success | failure | cancelled | skipped | pending | missing
  deriving DecidableEq

end MitosGate.Land
