module

public import Mitos.Core.Spec.Rules
public import Mitos.Core.Query.Imports
public import Mitos.Core.Query.Diagnostic

@[expose] public section

/-!
# What a query answers

One value holds all that either renderer shows. An observation is written once, in `evidence`, and
everything else names it by its occurrence id.
-/

namespace Mitos.Query

open Rules (Key Value)

/-! ## One question about one subject -/

inductive Topic where
  | dependency | operation | contract | registrations | definitions | destination | source
  deriving DecidableEq, Repr

/-- The questions of a trace, in the order in which a result gives them. -/
def Topic.ofTrace : List Topic :=
  [.operation, .contract, .registrations, .definitions, .destination, .source]

def Topic.takesEnv : Topic → Bool
  | .destination | .source => true
  | _ => false

inductive Outcome where
  | unresolved
  | one
  /-- Several values, and the question allows them: compatible registrations. -/
  | alternatives
  /-- Several values compete for one place. -/
  | conflict
  deriving DecidableEq, Repr

/-- The outcome counts distinct values, never supports or complete paths. -/
def Topic.outcome (t : Topic) : Nat → Outcome
  | 0 => .unresolved
  | 1 => .one
  | _ + 2 => if t = .registrations then .alternatives else .conflict

structure Answer where
  value     : Value
  witnesses : List Witness
  deriving DecidableEq, Repr

/-- An environment that the snapshot names, and the observations that name it, unsupported forms and
other scopes included. -/
structure EnvName where
  name    : String
  support : List Nat
  deriving DecidableEq, Repr

/-- Why a question has no answer, or why one of its values goes no further. -/
inductive Reason where
  /-- No rule takes the subject: its model states no dependency, or its scope is not asked about. -/
  | noRule
  | noEnvironment (known : List EnvName)
  | unknownEnvironment (known : List EnvName)
  /-- A rule followed `support` and found no occurrence of the types `wants` to go on with. -/
  | stopped (rule : String) (param : List String) (support : List Nat) (wants : List String)
  /-- An open item: the chain `support` may lead to an answer, and nothing of the types `wants` lets
  it go on (`Rules.Unlinked`). Another answer may be missing, so none is confirmed. For
  `registrations` the chain ends at the registration. For `definitions` it goes on through the
  registration's links. -/
  | unlinked (support : List Nat) (wants : List String)
  /-- A question that this one rests on is not settled. -/
  | restsOn (topic : Topic) (outcome : Outcome)
  deriving DecidableEq, Repr

structure Finding where
  topic   : Topic
  subject : Nat
  env     : Option String
  outcome : Outcome
  answers : List Answer
  /-- Reasons can stand next to an answer: one target has source and another has none. -/
  reasons : List Reason
  /-- The coverage gaps that reach this question, as positions in `Coverage.gaps`. -/
  gaps    : List Nat
  deriving DecidableEq, Repr

/-! ## Coverage -/

inductive FileGap where
  | unaskable | link | submodule | notUtf8 | tooLarge
  /-- The extractor did not end well on the file. -/
  | failed
  /-- Admission refused what the extractor gave. -/
  | refused
  deriving DecidableEq, Repr

inductive Gap where
  /-- The role is the one in which a worker reads the file, and is absent when no model was asked. -/
  | file (repo path : String) (plugin : Option String) (role : Option Role) (why : FileGap)
  /-- An admitted occurrence of a form that its model recognises and does not support. -/
  | form (id : Nat)
  /-- The scan could not state this question in full (`Rules.Incomplete`). -/
  | question (topic : Topic) (env : Option String) (why : String)
  /-- Paths whose names are not UTF-8, which nothing here can spell. -/
  | unnamed (count : Nat)
  deriving DecidableEq, Repr

structure Coverage where
  /-- Files that an extractor read, one count for each extractor. -/
  read     : Nat
  /-- Files that the reviewed policy leaves out. They are no gaps. -/
  excluded : Nat
  /-- Every gap of the snapshot, those that reach no finding included. A question that has no
  `Topic` has no place here. -/
  gaps     : List Gap
  deriving DecidableEq, Repr

/-! ## The answers of each query -/

/-- An extractor that the file policy kept from the file, and why. -/
structure Excluded where
  extractor : String
  why       : Exclusion
  deriving DecidableEq, Repr

/-- What stands at the position of a trace. None of these is an error. -/
inductive Trace where
  /-- The snapshot read no such file. `gaps` and `excluded` tell a file that was passed over from one
  that is not there. -/
  | noFile (gaps : List Nat) (excluded : List Excluded)
  /-- No call is at the position, as far as the file was read. An excluded extractor could have found
  one. An extractor does not read every form of a call either. So each of `clients` goes from an import of
  the file to a method of a generated client in the package that it names, by the ids of its observations.
  A call of such a method can stand here unread. None of them says that one does. -/
  | noSite (gaps : List Nat) (excluded : List Excluded) (clients : List (List Nat))
  /-- Two or more calls are at the position. -/
  | choose (sites : List Nat)
  | site (id : Nat) (findings : List Finding)
  deriving DecidableEq, Repr

structure Dependencies where
  /-- The declarations that the query is about, used or not. -/
  providers : List Nat
  /-- One finding for each reference. It holds all its answers, those outside the query included. -/
  findings  : List Finding
  /-- References in the query's reach that have no answer and are not listed. -/
  unlisted  : Nat
  deriving DecidableEq, Repr

/-- One edge between repositories, for one witness. -/
structure RepoEdge extends RepoKey where
  through : List String
  key     : Key
  deriving DecidableEq, Repr

inductive Body where
  | trace (t : Trace)
  | dependencies (d : Dependencies)
  | graph (d : Dependencies) (edges : List RepoEdge)
  | imports (x : Imports)
  deriving DecidableEq, Repr

/-! ## The response -/

/-- What the reader knows about the snapshot. An offline query replays nothing, so this is the one
claim that it can make. -/
inductive Verification where
  | unverified
  deriving DecidableEq, Repr

structure Result where
  request      : Request
  verification : Verification
  body         : Body
  coverage     : Coverage
  evidence     : List Run.Placed
  /-- Findings that no accepted model stands behind. Nothing above refers to them. -/
  diagnostics  : List Diagnostic
  deriving DecidableEq, Repr

inductive ErrorCode where
  | invalidRequest
  | unreadableSnapshot
  | malformedSnapshot
  | unsupportedSnapshotVersion
  /-- Nothing in the scan looked for a type that the rules read. A scan with an extractor for it helps. -/
  | incompleteScan
  deriving DecidableEq, Repr

structure Failure where
  code    : ErrorCode
  /-- For people. Only the code is stable. -/
  message : String
  deriving DecidableEq, Repr

inductive Response where
  | result (r : Result)
  | error (e : Failure)
  deriving DecidableEq, Repr

/-- The version of this contract. It is not the snapshot's version. -/
def version : Nat := 1

/-- The exit statuses of today's `consumers` and `explain`. Today `providers` gives 2 for an
unreadable file. -/
def Response.exit : Response → Nat
  | .result _ => 0
  | .error e => if e.code = .unreadableSnapshot then 1 else 2

end Mitos.Query
