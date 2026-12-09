module

public import MitosGate.Land

@[expose] public section

namespace MitosGate.Snapshot

open Land (Sha)

inductive GateRun where
  | running (checkId : Nat) (head : Sha) (attempt : Nat)
  | completed (checkId : Nat) (head : Sha) (attempt : Nat) (conclusion : String) (jobs : List Nat)
      (cancelledAnnotations : List String)

def GateRun.checkId : GateRun → Nat
  | .running c .. | .completed c .. => c

def GateRun.head : GateRun → Sha
  | .running _ h _ | .completed _ h .. => h

def GateRun.attempt : GateRun → Nat
  | .running _ _ a | .completed _ _ a .. => a

structure Check where
  id : Nat
  name : String
  app : String
  sha : Sha
  status : String
  conclusion : String

end MitosGate.Snapshot
