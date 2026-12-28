module

public import Mitos.Core.Fact

@[expose] public section

/-!
# Findings outside the verified answers

A query about Lean declarations (#1392) reports what no accepted model stands behind. A `Diagnostic` carries
its own places, coverage and origin, so it can neither support an admitted answer nor name one.
-/

namespace Mitos.Query

/-- A pinned repository, a file in it, or bytes of that file with their text. -/
structure Place where
  repo : String
  path : Option String
  span : Option Span
  text : Option String
  deriving DecidableEq, Repr

inductive Found where
  | found
  /-- Nothing was found among what was looked at. It does not say that nothing exists. -/
  | noneFound
  /-- The subject itself is not in the inputs. -/
  | unknown
  deriving DecidableEq, Repr

/-- A coded remark, with what it is about. -/
structure Note where
  code  : String
  about : List String
  deriving DecidableEq, Repr

structure DiagnosticSupport where
  /-- Positions in `Diagnostic.places`, in order. -/
  places : List Nat
  notes  : List Note
  deriving DecidableEq, Repr

structure DiagnosticAnswer where
  name     : String
  place    : Option Nat
  /-- The length of the shortest route, for an answer about reachability. -/
  steps    : Option Nat
  /-- Whether the tool found nothing against the answer. It is no `Status`. -/
  sure     : Bool
  supports : List DiagnosticSupport
  deriving DecidableEq, Repr

/-- A limit on what is listed. It says nothing about `found`. -/
@[ext] structure Bound where
  steps : Nat
  more  : Bool
  deriving DecidableEq, Repr

/-- What made the diagnostic. A digest names the inputs and vouches for nothing. -/
structure DiagnosticOrigin where
  tool      : String
  toolchain : String
  inputs    : String
  deriving DecidableEq, Repr

structure Diagnostic where
  origin   : DiagnosticOrigin
  /-- What is asked, such as `lean.import` or `lean.impact`. -/
  relation : String
  /-- The build that the question is about. -/
  context  : String
  subject  : Nat
  start    : Option Nat
  found    : Found
  bound    : Option Bound
  answers  : List DiagnosticAnswer
  reasons  : List Note
  gaps     : List Note
  places   : List Place
  deriving DecidableEq, Repr

def Diagnostic.refs (d : Diagnostic) : List Nat :=
  d.subject :: d.start.toList ++
    d.answers.flatMap fun a => a.place.toList ++ a.supports.flatMap (·.places)

def Diagnostic.Ok (d : Diagnostic) : Prop :=
  (∀ i ∈ d.refs, i < d.places.length) ∧ d.places.Nodup ∧ (d.found ≠ .found → d.answers = [])

instance Diagnostic.decidableOk (d : Diagnostic) : Decidable d.Ok := by
  unfold Diagnostic.Ok; infer_instance

end Mitos.Query
