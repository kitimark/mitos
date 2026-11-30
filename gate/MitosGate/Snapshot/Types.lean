import MitosGate.Speech
import MitosGate.Provenance

namespace MitosGate.Snapshot

open Land (Sha Pr Teammate Obs Verdict Author Result Base Gate Word Mark Push Entry)
open Speech (Comment Stamp lines lead blank isSha hex digit)

structure Protection where
  admins : Bool
  strict : Bool
  checks : List String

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

structure Global where
  repo : String
  owner : String
  protection : Option Protection
  stacked : Option (List Nat)
  issueRead : Bool
  provenance : Option (List Provenance.PullFact) := none
  gateRuns : List (Pr × GateRun) := []

def Global.gateRun (g : Global) (n : Pr) : Option GateRun := g.gateRuns.lookup n

structure Pull where
  number : Nat
  state : String
  draft : Bool
  head : Sha
  headRepo : Option String
  baseRef : String
  baseRepo : String
  labels : List String
  body : String

structure Check where
  id : Nat
  name : String
  app : String
  sha : Sha
  status : String
  conclusion : String

/-- The review routes have no app field. -/
structure Post where
  login : String
  slug : Option String
  created : Stamp
  updated : Stamp
  body : String
  review : Option Nat

structure Review where
  id : Nat
  login : String
  state : String
  commit : String
  submitted : Stamp
  body : String

structure Reads where
  comments : Option (List Comment)
  reviewComments : Option (List Post)
  reviews : Option (List Review)
  activity : Option (List Carry.Push)
  files : Option (List String)
  checks : Option (List Check)

structure Git where
  ids : List (Sha × String)
  base : Base

end MitosGate.Snapshot
