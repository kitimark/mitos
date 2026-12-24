module

public import Mitos.Core.Spec.LeanProvider
public import Mitos.Core.Spec.Observation

@[expose] public section

/-!
# The evidence of one scan

A snapshot holds what each extractor was given, what it found and what was not read. It holds no
edge, key, scope, status or unresolved id: `Mitos.Snapshot.scan` gives them back from the types and
the roles, so no stored copy can disagree. It cannot say that it was verified either.
-/

namespace Mitos.Snapshot

/-- A pinned repository: its row of `repos.tsv`. -/
structure Repo where
  name    : String
  url     : String
  commit  : String
  licence : String
  /-- How many of its paths are not UTF-8, so that no `String` holds them. -/
  unnamed : Nat
  deriving DecidableEq, Repr

structure Extractor where
  name   : String
  /-- The digest of all that the extractor is built from (`mitos-gate extract digest`). -/
  inputs : String
  /-- The types of its model. An observation of any other type is refused. -/
  types  : List ObsType
  deriving DecidableEq, Repr

/-- One occurrence. Its id is its position among all those of the snapshot. -/
structure Entry where
  id  : Nat
  obs : Observation
  deriving DecidableEq, Repr

/-- Why a path that a model reads was not given to its extractor. -/
inductive Skip where
  /-- The path holds a tab or a line break, so no model was asked about it. -/
  | unaskable
  | link
  | submodule
  | notUtf8
  | tooLarge
  deriving DecidableEq, Repr

/-- Why the marks of a file were refused, all of them. -/
inductive Problem where
  | tooMany (count : Nat)
  /-- The model declares no such type with these fields. -/
  | undeclared (type : String) (fields : List String)
  /-- Two marks of one type start their sites at one place. -/
  | repeated
  | outOfOrder
  /-- A span of the mark at this position is no text of the file. The span itself is not kept: a worker
  can print a number that is too large to write. -/
  | unread (mark : Nat)
  deriving DecidableEq, Repr

/-- How a file ended for an extractor. `blob` is the Git object that it was given. -/
inductive Outcome where
  | read (role : Role) (blob : String) (found : List Entry)
  /-- The worker did not end well. -/
  | failed (role : Role) (blob status : String)
  /-- The worker ended well and its marks were refused. -/
  | refused (role : Role) (blob : String) (why : Problem)
  | skipped (why : Skip)
  /-- The reviewed file policy leaves the file out, so it is no gap. -/
  | excluded (why : Exclusion)
  deriving DecidableEq, Repr

/-- One path as one extractor saw it. Two models can give a path different roles, so a file that two
extractors read has two records. -/
structure File where
  /-- `none` for a path that no extractor was asked about. -/
  extractor : Option String
  repo      : String
  path      : String
  outcome   : Outcome
  deriving DecidableEq, Repr

/-- A Lake file that a build context was derived from. -/
structure Input where
  repo : String
  path : String
  blob : String
  deriving DecidableEq, Repr

/-- One Lean build context (#1390). -/
structure Build where
  /-- The text of its `lean-toolchain`. -/
  toolchain : String
  context   : LeanProvider.Context
  inputs    : List Input
  deriving DecidableEq, Repr

end Mitos.Snapshot

namespace Mitos

structure Snapshot where
  /-- The version of the rules that the scan was made for (`Mitos.Rules.version`). -/
  rules      : Nat
  repos      : List Snapshot.Repo
  extractors : List Snapshot.Extractor
  builds     : List Snapshot.Build
  /-- A scan lists the paths that no extractor was asked about, then the records by extractor,
  repository and path. The order is evidence too: a new scan has to give the same one. -/
  files      : List Snapshot.File
  deriving DecidableEq, Repr

namespace Snapshot

def File.found (f : File) : List Entry :=
  match f.outcome with
  | .read _ _ es => es
  | _ => []

/-- Every occurrence, in the order of the files. -/
def entries (s : Snapshot) : List Entry := s.files.flatMap (·.found)

def repo? (s : Snapshot) (name : String) : Option Repo := s.repos.find? (·.name == name)

/-- The types that the extractor of that name declares. -/
def types? (s : Snapshot) (extractor : String) : Option (List ObsType) :=
  (s.extractors.find? (·.name == extractor)).map (·.types)

end Snapshot

end Mitos
