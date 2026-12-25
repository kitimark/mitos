module

public import Mitos.Core.Spec.Modules
public import Mitos.Core.Spec.Rules
public import Mitos.Core.Query.Request

@[expose] public section

/-!
# The answers about Lean imports

What `mitos impact` and `mitos path` answer (#1391), in one value for both renderers. Each build context
answers for itself. `Mitos.Core.Spec.Modules` says what the parts are, and here they have the form that
the JSON gives them: a file is a repository and a path, an import is the id of its observation, and a route is
a list of positions in the steps of its context.
-/

namespace Mitos.Query

/-- One support of one value. The status is of this support alone. -/
structure Witness where
  key     : Rules.Key
  assumes : List Assumption
  status  : Status
  deriving DecidableEq, Repr

/-- One import and one file that can provide it, with a witness for each library that maps the module to that
file. The witnesses have one status, and it is that of the step. -/
structure ImportStep where
  imp       : Nat
  file      : FileRef
  witnesses : List Witness
  deriving DecidableEq, Repr

/-- `LeanProvider.Reason`: why the answer of an import is not settled. -/
inductive ImportReason where
  | notPinned (file : FileRef)
  | noFile (file : FileRef)
  | noTarget
  | executableRoot (package target : String)
  | toolchain
  | unsupportedPart
  | noContext
  deriving DecidableEq, Repr

/-- `Modules.Gap`: what an answer in the context could not see. -/
inductive ImportGap where
  | context (why : String)
  | unread (file : FileRef)
  | unresolved (imp : Nat) (why : ImportReason)
  | outside (file : FileRef)
  | unlisted (repo : String)
  deriving DecidableEq, Repr

/-- Every route within the bound, each by the positions of its steps in order. -/
structure RouteList where
  routes : List (List Nat)
  /-- Whether there is a route longer than the bound. -/
  longer : Bool
  deriving DecidableEq, Repr

inductive Reached where
  /-- The context builds none of these. That is not the same as an answer that is empty. -/
  | unknown (what : List String)
  | files (l : List (Modules.Affected FileRef))
  /-- Each hop between repositories stands alone, so no one route has to join them. -/
  | repositories (l : List (Modules.Affected String))
  /-- The routes of at most `bound` steps, or no list when there are more than `Modules.routeLimit`. The
  imports in `sole` are on every known route. -/
  | routes (bound : Nat) (listed : Option RouteList) (sole : List Nat)
  deriving DecidableEq, Repr

structure ImportAnswer where
  context : String
  found   : Reached
  /-- The steps that the supports of an impact name. For a path, each step from the start or after it to the
  finish or before it, whatever the bound. -/
  steps   : List ImportStep
  gaps    : List ImportGap
  /-- Imports in files that no context builds and that name a file of the answer. They are no answers. -/
  likely  : List Nat
  deriving DecidableEq, Repr

structure Imports where
  /-- The name of each build context of the snapshot. -/
  contexts : List String
  /-- The context that was asked for, or each that builds all that the query names. -/
  answers  : List ImportAnswer
  deriving DecidableEq, Repr

/-! ## The occurrences that an answer names -/

def ImportStep.refs (s : ImportStep) : List Nat := s.imp :: s.witnesses.flatMap (·.key.support)

def Reached.refs : Reached → List Nat
  | .unknown _ => []
  | .files l => l.flatMap (·.supports)
  | .repositories l => l.flatMap (·.supports)
  | .routes _ _ sole => sole

def ImportGap.refs : ImportGap → List Nat
  | .unresolved i _ => [i]
  | _ => []

def ImportAnswer.refs (a : ImportAnswer) : List Nat :=
  a.found.refs ++ a.steps.flatMap ImportStep.refs ++ a.gaps.flatMap ImportGap.refs ++ a.likely

def Imports.refs (x : Imports) : List Nat := x.answers.flatMap ImportAnswer.refs

end Mitos.Query
