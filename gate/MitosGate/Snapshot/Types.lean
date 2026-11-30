import MitosGate.Speech
import MitosGate.Provenance

namespace MitosGate.Snapshot

open Land (Sha Pr Teammate Obs Verdict Author Result Base Gate Word Mark Push Entry)
open Speech (Comment Stamp lines lead blank isSha hex digit)

structure Protection where
  admins : Bool
  strict : Bool
  checks : List String

/-- The run of a cancelled `gate` check, read again: `repos/{repo}/actions/runs/{run}` for the run
that the check's `details_url` names (`check` is that check's id), the ids of the jobs of the run's
latest attempt, and the annotations of each of those jobs that concluded cancelled. While the run is
not completed, `jobs` and `notes` are not read and stay empty. -/
structure GateRun where
  check : Nat
  head : Sha
  status : String
  conclusion : String
  attempt : Nat
  jobs : List Nat
  notes : List String

structure Global where
  repo : String
  owner : String
  protection : Option Protection
  stacked : Option (List Nat)
  issueRead : Bool
  provenance : Option (List Provenance.PullFact) := none
  /-- The run of a pull request's newest `gate` check, read again where that check concluded
  cancelled. A pull request missing here has no such read. -/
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
