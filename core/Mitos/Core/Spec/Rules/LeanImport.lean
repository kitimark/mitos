module

public import Mitos.Core.Spec.LeanProvider
public import Mitos.Core.Spec.Rules

@[expose] public section

/-!
# Which files provide a Lean import, as rules

`table` makes the rules from the Lake build contexts that a scan read. Each context asks a question
of its own about each `lean.import` in a file that it builds, and each library of the context is one
rule. A library answers when `Context.witnesses` says that it maps the module to a known file.

Two things keep an answer from being confirmed. A context that is not `closed` is reported as an
`Incomplete` question (`incomplete`). An import that `Context.reasons` has something to say about is
an open item (`unsettled`), because a chain that ends at the one known file does not show that
another library maps the module to a file that is missing.

`MitosRun.leanView` asks these questions of a snapshot's build contexts with the proved resolver (#1390).
-/

namespace Mitos.Rules.LeanImport

open Run (Placed)
open LeanProvider

/-! ## Names

The key of an import is its name as written, such as `Mitos.«Core»`. `decode` gives the parts. -/

/-- A part of a name as written, bare or between `«` and `»`. -/
inductive Part where
  | plain (text : List Char)
  | escaped (text : List Char)
  deriving DecidableEq, Repr

def Part.text : Part → String
  | .plain t | .escaped t => String.ofList t

def Part.raw : Part → List Char
  | .plain t => t
  | .escaped t => '«' :: t ++ ['»']

/-- A bare part is not empty and holds no dot and no quote. An escaped part can hold all but its own
end. Which letters a bare part can have is the model's to say. -/
def Part.Ok : Part → Prop
  | .plain t => t ≠ [] ∧ ∀ c ∈ t, c ≠ '.' ∧ c ≠ '«' ∧ c ≠ '»'
  | .escaped t => '»' ∉ t

def rawName : List Part → List Char
  | [] => []
  | [a] => a.raw
  | a :: b :: rest => a.raw ++ '.' :: rawName (b :: rest)

/-- Where a reading of a name stands. The text so far is backwards. -/
inductive At where
  | start
  | plain (text : List Char)
  | escaped (text : List Char)
  /-- After the `»`. -/
  | closed (text : List Char)

def decodeFrom : At → List Char → Option Module
  | .start, [] | .escaped _, [] => none
  | .plain t, [] | .closed t, [] => some [String.ofList t.reverse]
  | .start, c :: cs =>
    if c = '«' then decodeFrom (.escaped []) cs
    else if c = '.' ∨ c = '»' then none
    else decodeFrom (.plain [c]) cs
  | .plain t, c :: cs =>
    if c = '.' then (decodeFrom .start cs).map (String.ofList t.reverse :: ·)
    else if c = '«' ∨ c = '»' then none
    else decodeFrom (.plain (c :: t)) cs
  | .escaped t, c :: cs =>
    if c = '»' then decodeFrom (.closed t) cs else decodeFrom (.escaped (c :: t)) cs
  | .closed t, c :: cs =>
    if c = '.' then (decodeFrom .start cs).map (String.ofList t.reverse :: ·) else none

/-- The module that a name spells, or `none` for a text that is no name. -/
def decode (name : String) : Option Module := decodeFrom .start name.toList

/-! ## Observations and files -/

def isImport (p : Placed) : Bool := !p.gap && p.obs.type == "lean.import"

def moduleOf (p : Placed) : Option Module := (p.obs.field? "name").bind fun f => decode f.text

/-- `cs` cut at each `/`. -/
def segments : List Char → List (List Char)
  | [] => [[]]
  | c :: cs => if c = '/' then [] :: segments cs else (segments cs).modifyHead (c :: ·)

/-- The file that holds the observation. -/
def fileOf (p : Placed) : Loc := ⟨p.repo, (segments p.path.toList).map String.ofList⟩

def joined : List String → List Char
  | [] => []
  | [a] => a.toList
  | a :: b :: rest => a.toList ++ '/' :: joined (b :: rest)

def fileValue (f : Loc) : Value := .file f.repo (String.ofList (joined f.path))

/-- The path has a part, and no part holds a slash, so the path as text names this file alone. -/
def Plain (f : Loc) : Prop := f.path ≠ [] ∧ ∀ a ∈ f.path, '/' ∉ a.toList

instance (f : Loc) : Decidable (Plain f) := by unfold Plain; infer_instance

/-! ## The table -/

def libs (c : Context) : List Target := c.targets.filter (·.isLib)

/-- The library `t` provides the module of the import. -/
def rule (c : Context) (t : Target) : Rule where
  name  := "lean.import"
  param := [c.name, t.package, t.name]
  steps := [{ types := ["lean.import"]
              ok := fun _ p => (moduleOf p).any fun m => (c.witnesses m).contains (t, t.file m) }]
  value ch := ((ch.head?.bind moduleOf).map fun m => fileValue (t.file m)).getD (.file "" "")

/-- Why the answer for this import is not settled in this context. A context that is not `closed` is
apart from these (`incomplete`). -/
def reasons (c : Context) (p : Placed) : List Reason :=
  ((moduleOf p).map c.reasons).getD [.unsupportedPart]

/-- An import with a reason against its answer. Nothing in the scan can settle it, so there is no way
to go on. -/
def unsettled (c : Context) : Debt where
  upto := [{ types := ["lean.import"], ok := fun _ p => !(reasons c p).isEmpty }]
  ways := []

/-- The gap types of a header that gives no import. -/
def headerGaps : List String := ["lean.header-invalid", "lean.header-unsupported"]

def table (cs : List Context) : Table where
  rules
    | .provider n => (cs.filter (·.name == n)).flatMap fun c => (libs c).map (rule c)
    | _ => []
  asks
    | .provider n, p => isImport p && cs.any fun c => c.name == n && c.builds (fileOf p)
    | _, _ => false
  debts
    | .provider n => (cs.filter (·.name == n)).map unsettled
    | _ => []
  gapTypes := headerGaps

/-- What the scan has to show before it can use the table. Each part can fail: a manifest can list
one package name twice. -/
structure Valid (cs : List Context) : Prop where
  names : (cs.map (·.name)).Nodup
  targets : ∀ c ∈ cs, ((libs c).map fun t => (t.package, t.name)).Nodup
  files : ∀ c ∈ cs, ∀ f ∈ c.files, Plain f

instance (cs : List Context) : Decidable (Valid cs) :=
  decidable_of_iff ((cs.map (·.name)).Nodup ∧
      (∀ c ∈ cs, ((libs c).map fun t => (t.package, t.name)).Nodup) ∧
      ∀ c ∈ cs, ∀ f ∈ c.files, Plain f)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-! ## What the scan reports beside the answers -/

/-- Why the context is not `closed`. -/
def openings (c : Context) : List String :=
  (if c.complete then [] else ["not every file is known"]) ++
    (c.packages.filter fun p => p.mapping != .toml).map (fun p => "targets not all known: " ++ p.name) ++
    if linked c.packages then [] else ["the packages are not those that Lake loads"]

def incomplete (cs : List Context) : List Incomplete :=
  cs.flatMap fun c => (openings c).map (⟨.provider c.name, ·⟩)

/-- The scan says of exactly the contexts that are not `closed` that their question is incomplete.
`Scan.skipped` does not reach a question about a provider, so a scan that skipped a file which a
context could need has to say so with `complete := false`. -/
def Reported (cs : List Context) (S : Scan) : Prop :=
  ∀ c ∈ cs, (∃ i ∈ S.incomplete, i.question = .provider c.name) ↔ c.closed = false

/-- The imports in a file that no known target of any context builds, so that no question is about
them. A context that is not `closed` can have a target that is not known. -/
def noContext (cs : List Context) (ps : List Placed) : List Placed :=
  ps.filter fun p => isImport p && !cs.any (·.builds (fileOf p))

/-- The context when the file `f` is gone. -/
def without (f : Loc) (c : Context) : Context := { c with files := c.files.filter (· != f) }

/-- A file with a header gap holds no import. The `LeanImport` model owes this. -/
def GapsAlone (ps : List Placed) : Prop :=
  ∀ g ∈ ps, g.obs.type ∈ headerGaps → ∀ p ∈ ps, fileOf p = fileOf g → p.obs.type ≠ "lean.import"

instance (ps : List Placed) : Decidable (GapsAlone ps) := by unfold GapsAlone; infer_instance

end Mitos.Rules.LeanImport
