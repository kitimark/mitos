module

public import Mathlib.Logic.Relation
public import Mitos.Core.Snapshot.Scan

@[expose] public section

/-!
# What a Lean import can affect (#1391)

`mitos impact` and `mitos path` answer from the imports of one build context. This file says what each
part of an answer has to be. `Modules.Obligation` lists what the programs owe, and `Modules.Theorems`
what follows for any that are correct.

A **step** is one import and one file that can provide it. A file is **affected** by another when one or
more steps lead from it to that file. That names files to inspect. It does not say that one breaks, and
a route does not say that a name is visible through it: `public`, `meta` and `all` stop no step.

A module is a file here and never a name, since a context can hold two modules with one name.

## The labels of #1419

`eval/oracle/leanimpact/` holds answers that were labelled by hand. This is how its words map to those of
this file, written before any comparison ran.

* An import that a view withdraws leaves the scan (`Scan.withdraw`).
* A file that a view does not pin leaves the context (`LeanImport.without`) and the Lean files of the
  scan, and its observations leave too. It is then not known as a subject, and no step ends in it. The
  label `unpinned` is checked against the view, since a scan holds whole trees. An import that named the
  file has a `Gap.unresolved` then, in a closed context too, and no label.
* A repository that a view does not pin loses all its files in the same way, and its packages are
  `unexamined`.
* The labels `unexamined` and `part` are `Gap.context`, `unreadable` is `Gap.unread` and `no-provider` is
  `Gap.unresolved`. In a context that is not closed the labels name no import without a provider, and
  `Gap.unresolved` does.
* The label `outside` is `Gap.outside`. The labels name such a file only in a context with a package of its
  repository that has pinned files, and `Gap.outside` names it in every context.
* A comparison lists by name each gap that has no label for one of these reasons, and allows no other.
* A context that labels only some of its steps is compared on those alone.
-/

namespace Mitos.Modules

open Run (Placed)
open LeanProvider (Loc Context Reason moduleAt)
open Rules (Scan derivations Supported)
open Rules.LeanImport

/-! ## Steps -/

/-- One import and one file that can provide it. A node is a file, or a repository (`ofRepos`). -/
structure Step (α : Type) where
  /-- The id of the import. -/
  imp    : Nat
  /-- The file that holds the import. -/
  user   : α
  /-- The file that can provide it. -/
  file   : α
  /-- Each answer of the rules that names this file, one for each library that maps the module to it. -/
  via    : List Rules.Answer
  status : Status
  deriving DecidableEq, Repr

abbrev Stepper := List Context → Scan → Context → List (Step Loc)

/-- `s` is the import `p` with one of its files, and holds all that the rules say of the two. -/
def Step.Of (cs : List Context) (S : Scan) (c : Context) (p : Placed) (s : Step Loc) : Prop :=
  s.imp = p.id ∧ s.user = fileOf p ∧ s.file ∈ c.files ∧ s.via ≠ [] ∧ (s.via.map (·.key)).Nodup ∧
    (∀ k, k ∈ s.via.map (·.key) ↔
      k ∈ ((derivations (table cs) S.placed (.provider c.name) p).filter
        (·.value = fileValue s.file)).map (·.key)) ∧
    (∀ a ∈ s.via, a.value = fileValue s.file ∧ a.assumes = [p.origin] ∧ a.status = s.status) ∧
    (s.status = .confirmed ↔
      p.origin.isAI = false ∧ Supported (table cs) S (.provider c.name) p)

instance (cs : List Context) (S : Scan) (c : Context) (p : Placed) (s : Step Loc) :
    Decidable (s.Of cs S c p) := by unfold Step.Of; infer_instance

/-- The steps are those of the answers in the context, one for each import and file. So two imports of
one module are two steps, and so are two providers of one import. -/
def AreSteps (cs : List Context) (S : Scan) (c : Context) (ss : List (Step Loc)) : Prop :=
  (ss.map fun s => (s.imp, s.file)).Nodup ∧ (∀ s ∈ ss, ∃ p ∈ S.placed, s.Of cs S c p) ∧
    ∀ p ∈ S.placed, ∀ d ∈ derivations (table cs) S.placed (.provider c.name) p,
      ∃ s ∈ ss, s.imp = p.id ∧ fileValue s.file = d.value

instance (cs : List Context) (S : Scan) (c : Context) (ss : List (Step Loc)) :
    Decidable (AreSteps cs S c ss) := by unfold AreSteps; infer_instance

def StepsExact (F : Stepper) : Prop :=
  ∀ cs S c, Valid cs → S.WellFormed → c ∈ cs → AreSteps cs S c (F cs S c)

/-! ## Reachability -/

section
variable {α : Type}

/-- `y` imports `x`. -/
def Uses (ss : List (Step α)) (x y : α) : Prop := ∃ s ∈ ss, s.file = x ∧ s.user = y

/-- One or more steps lead from `y` to `x`. So a file affects itself only on a cycle. -/
def Affects (ss : List (Step α)) : α → α → Prop := Relation.TransGen (Uses ss)

/-- The steps go from `a` to `b`, each from where the one before it ends. -/
def Chain : List (Step α) → α → α → Prop
  | [], _, _ => False
  | [s], a, b => s.user = a ∧ s.file = b
  | s :: t :: r, a, b => s.user = a ∧ Chain (t :: r) s.file b

instance Chain.decidable [DecidableEq α] : (r : List (Step α)) → (a b : α) → Decidable (Chain r a b)
  | [], _, _ => .isFalse id
  | [s], a, b => inferInstanceAs (Decidable (s.user = a ∧ s.file = b))
  | s :: t :: r, a, b =>
    have := Chain.decidable (t :: r) s.file b
    inferInstanceAs (Decidable (s.user = a ∧ Chain (t :: r) s.file b))

/-- A route from `a` to `b`, as its imports in order. No file repeats, but a route from a file to itself
ends where it began. -/
def IsRoute (ss : List (Step α)) (a b : α) (r : List (Step α)) : Prop :=
  (∀ s ∈ r, s ∈ ss) ∧ Chain r a b ∧ (r.map (·.user)).Nodup ∧ b ∉ r.tail.map (·.user)

instance [DecidableEq α] (ss : List (Step α)) (a b : α) (r : List (Step α)) :
    Decidable (IsRoute ss a b r) := by unfold IsRoute; infer_instance

/-- The steps that are confirmed. -/
def sure (ss : List (Step α)) : List (Step α) := ss.filter (·.status == .confirmed)

/-- The steps without those of the imports `ids`. -/
def cut (ids : List Nat) (ss : List (Step α)) : List (Step α) := ss.filter (!ids.contains ·.imp)

/-! ## Impact -/

structure Affected (α : Type) where
  node     : α
  /-- The length of its shortest route to the subject. -/
  distance : Nat
  /-- The ids of its own imports that lead to the subject or to another node of the answer. -/
  supports : List Nat
  status   : Status
  deriving DecidableEq, Repr

/-- `l` holds each node that `x` affects, once and the nearest first. A step into `x` is a support, and so
is a step into another node of the answer that `counts`. -/
def IsImpact (counts : Step α → Prop) (ss : List (Step α)) (x : α) (l : List (Affected α)) : Prop :=
  (l.map (·.node)).Nodup ∧ (l.map (·.distance)).Pairwise (· ≤ ·) ∧
    (∀ y, y ∈ l.map (·.node) ↔ Affects ss x y) ∧
    ∀ m ∈ l,
      (∃ r, r.length = m.distance ∧ (∀ s ∈ r, s ∈ ss) ∧ Chain r m.node x) ∧
      (∀ r, (∀ s ∈ r, s ∈ ss) → Chain r m.node x → m.distance ≤ r.length) ∧
      m.supports.Nodup ∧
      ∀ i, i ∈ m.supports ↔
        ∃ s ∈ ss, s.imp = i ∧ s.user = m.node ∧ (s.file = x ∨ counts s ∧ Affects ss x s.file)

/-- A node is confirmed exactly when some route has only confirmed steps. It need not be the shortest. -/
def StatusExact (ss : List (Step α)) (x : α) (l : List (Affected α)) : Prop :=
  ∀ m ∈ l, m.status = .confirmed ↔ Affects (sure ss) x m.node

end

/-- What `x` affects, over nodes of any type. -/
abbrev Impacter := (α : Type) → [DecidableEq α] → [Hashable α] → List (Step α) → α → List (Affected α)

def ImpactExact (I : Impacter) : Prop :=
  ∀ (α : Type) [DecidableEq α] [Hashable α] (ss : List (Step α)) (x : α),
    IsImpact (fun _ => True) ss x (I α ss x)

def ImpactStatus (I : Impacter) : Prop :=
  ∀ (α : Type) [DecidableEq α] [Hashable α] (ss : List (Step α)) (x : α), StatusExact ss x (I α ss x)

/-! ## Repositories -/

/-- The steps between the repositories of the two files. -/
def ofRepos (ss : List (Step Loc)) : List (Step String) :=
  ss.map fun s => { s with user := s.user.repo, file := s.file.repo }

abbrev RepoImpacter := List (Step Loc) → String → List (Affected String)

/-- What a repository affects. An effect through a repository counts, even when no route of files shows
it, so `confirmed` says that each hop between repositories is confirmed and not that one route joins
them. An import inside a repository leads nowhere new, so it supports only the subject itself. -/
def RepositoriesExact (R : RepoImpacter) : Prop :=
  ∀ ss x, IsImpact (fun s => s.file ≠ s.user) (ofRepos ss) x (R ss x) ∧
    StatusExact (ofRepos ss) x (R ss x)

/-! ## Routes -/

structure Listed (α : Type) where
  routes : List (List (Step α))
  /-- Whether there is a route longer than the bound. -/
  longer : Bool
  deriving DecidableEq, Repr

structure Routes (α : Type) where
  /-- The routes within the bound, or `none` when there are too many to list. -/
  listed  : Option (Listed α)
  /-- The steps from `a` or after it to `b` or before it, whatever the bound. On a cycle one of them can
  be on no route. -/
  between : List (Step α)
  /-- The imports without which no route is left. Such an import is on every route that is known, and
  that is all it says: another route can be missing from the scan. -/
  sole    : List Nat
  deriving DecidableEq, Repr

/-- The routes from `a` to `b` of at most `n` steps, unless there are more than `limit`. -/
abbrev Router := (α : Type) → [DecidableEq α] → [Hashable α] → List (Step α) → (a b : α) →
  (n limit : Nat) → Routes α

/-- The most routes that a command lists. -/
def routeLimit : Nat := 1000

section
variable {α : Type} (ss : List (Step α)) (a b : α)

/-- The answer is "too many" exactly when more routes than the limit fit the bound. Otherwise every route
within the bound is there, once, and `longer` holds exactly when there is a longer one. So a list that
was cut never looks whole. -/
def IsListed (n limit : Nat) (x : Option (Listed α)) : Prop :=
  (x = none ↔ ∃ rs : List (List (Step α)), rs.Nodup ∧ limit < rs.length ∧
    ∀ r ∈ rs, IsRoute ss a b r ∧ r.length ≤ n) ∧
  ∀ l ∈ x, l.routes.Nodup ∧ (∀ r, r ∈ l.routes ↔ IsRoute ss a b r ∧ r.length ≤ n) ∧
    (l.longer = true ↔ ∃ r, IsRoute ss a b r ∧ n < r.length)

def IsBetween (l : List (Step α)) : Prop :=
  (ss.Nodup → l.Nodup) ∧
    ∀ s, s ∈ l ↔ s ∈ ss ∧ (s.user = a ∨ Affects ss s.user a) ∧ (s.file = b ∨ Affects ss b s.file)

def AreSole (l : List Nat) : Prop :=
  l.Nodup ∧ ∀ i, i ∈ l ↔ Affects ss b a ∧ ¬ Affects (cut [i] ss) b a

end

def RoutesExact (R : Router) : Prop :=
  ∀ (α : Type) [DecidableEq α] [Hashable α] (ss : List (Step α)) (a b : α) (n limit : Nat),
    ss.Nodup → IsListed ss a b n limit (R α ss a b n limit).listed

def RoutesBetween (R : Router) : Prop :=
  ∀ (α : Type) [DecidableEq α] [Hashable α] (ss : List (Step α)) (a b : α) (n limit : Nat),
    IsBetween ss a b (R α ss a b n limit).between

def RoutesSole (R : Router) : Prop :=
  ∀ (α : Type) [DecidableEq α] [Hashable α] (ss : List (Step α)) (a b : α) (n limit : Nat),
    AreSole ss a b (R α ss a b n limit).sole

/-! ## What an answer could not see -/

/-- The types that a scan has to look for, or these questions have no answer. The other queries need
none of them. -/
def needs : List String := "lean.import" :: "lean.header" :: headerGaps

/-- An extractor of the snapshot looks for each type that these questions need. -/
def Covered (s : Snapshot) : Prop := ∀ ty ∈ needs, ∃ x ∈ s.extractors, ∃ t ∈ x.types, t.name = ty

instance (s : Snapshot) : Decidable (Covered s) := by unfold Covered; infer_instance

/-- Whether an answer can speak of the file. A file that the context does not build is unknown, which is
not the same as a file that affects nothing. -/
def known (c : Context) (f : Loc) : Bool := c.builds f

def knownRepo (c : Context) (repo : String) : Bool := c.files.any fun f => f.repo == repo && c.builds f

def locOf (repo path : String) : Loc := ⟨repo, (segments path.toList).map String.ofList⟩

/-- Each Lean file of the snapshot that has a path: those that an extractor of Lean headers was asked
about, whatever came of it, and those that no extractor could be asked about. A file whose path is not
UTF-8 has none (`Gap.unlisted`). -/
def leanFiles (s : Snapshot) : List Loc :=
  s.files.filterMap fun f =>
    let l := locOf f.repo f.path
    let asked : Bool := match f.extractor with
      | some x => (s.types? x).any (·.any (·.name == "lean.header"))
      | none => (moduleAt l.path).isSome
    if asked then some l else none

/-- Something that an answer in the context could not see. It counts for every question there, and it
takes nothing from a route that was found. -/
inductive Gap where
  /-- The context is not closed: a file, a package's targets or the packages are not all known. -/
  | context (why : String)
  /-- The context builds the file, and its header was not read. -/
  | unread (file : Loc)
  /-- There is a reason against the answer of an import, other than that it can come with Lean. -/
  | unresolved (imp : Nat) (why : Reason)
  /-- No context builds the file, so its imports are in no answer. -/
  | outside (file : Loc)
  /-- The scan can hold a file of the repository without its path, since some path is not UTF-8. -/
  | unlisted (repo : String)
  deriving DecidableEq, Repr

/-- An extractor read the header of the file, and none that looks for imports or headers skipped it or
failed on it. The model gives a `lean.header` to exactly the files whose header it reads. So a header that Lean
refuses, a file that was skipped and a worker that failed are all the same here. An AI's word closes
nothing. -/
def headerRead (S : Scan) (f : Loc) : Bool :=
  (S.placed.any fun p => !p.gap && p.obs.type == "lean.header" && !p.origin.isAI && fileOf p == f) &&
    !S.skipped.any fun k => k.path.any (locOf k.repo · == f) && k.types.all (·.any needs.contains)

/-- Every gap of the context `c`, in no order. `files` are the Lean files of the scan. -/
def gapsOf (cs : List Context) (S : Scan) (files : List Loc) (c : Context) : List Gap :=
  (openings c).map .context ++
  (c.files.filter fun f => c.builds f && !headerRead S f).map .unread ++
  ((S.placed.filter fun p => isImport p && c.builds (fileOf p)).flatMap fun p =>
    ((reasons c p).filter (· != .toolchain)).map (.unresolved p.id)) ++
  (files.filter fun f => !cs.any (·.builds f)).map .outside ++
  (S.skipped.filter (·.path.isNone)).map (.unlisted ·.repo)

/-- The imports in files that no context builds and that name a file of `about` as `c` would read the
name. They are no answers: nothing says what such a file can see. -/
def likely (cs : List Context) (S : Scan) (c : Context) (about : List Loc) : List Nat :=
  ((noContext cs S.placed).filter fun p => (moduleOf p).any fun m =>
    (c.witnesses m).any fun w => about.contains w.2).map (·.id)

structure Coverage where
  gaps   : List Gap
  likely : List Nat
  deriving DecidableEq, Repr

/-- The coverage of an answer in a context that speaks of the files `about`, its subject among them. -/
abbrev Coverer := List Context → Scan → (files : List Loc) → Context → (about : List Loc) → Coverage

/-- Every gap and every likely importer is there, once, and nothing else. -/
def IsCoverage (cs : List Context) (S : Scan) (files : List Loc) (c : Context) (about : List Loc)
    (x : Coverage) : Prop :=
  (x.gaps.Nodup ∧ ∀ g, g ∈ x.gaps ↔ g ∈ gapsOf cs S files c) ∧
    x.likely.Nodup ∧ ∀ i, i ∈ x.likely ↔ i ∈ likely cs S c about

instance (cs : List Context) (S : Scan) (files : List Loc) (c : Context) (about : List Loc)
    (x : Coverage) : Decidable (IsCoverage cs S files c about x) := by
  unfold IsCoverage; infer_instance

def CoverageExact (C : Coverer) : Prop :=
  ∀ cs S files c about, IsCoverage cs S files c about (C cs S files c about)

end Mitos.Modules
