module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Dedup

@[expose] public section

/-!
# Which files can provide a Lean import (#1390)

`answer` derives the providers of a module from one Lake build context: its packages in order, the
libraries and executables that their Lake files declare, and the paths of the files that are known.
It reads no file and runs no Lake configuration. `Mitos.Rules.LeanImport` makes a table of rules
from it.

The rule follows Lake 4.37.1 (`Lake.LeanLibConfig.isBuildableModule`): a library maps a module that
a glob matches, or that lies under a root which a glob matches. Lake then takes one library and
stops there, even when the file is missing. The rule keeps every candidate instead, and says why an
answer is not settled. It differs from Lake on purpose in one place: a name with a part that is not
a plain file name, such as `..`, is refused (`supported`).

A provider is a file, a target and the module name that follows. It has no span, because a file does
not spell its own module name.
-/

namespace Mitos.LeanProvider

/-- The parts of a module name. -/
abbrev Module := List String

/-- A file, by the parts of its path in a repository. -/
structure Loc where
  repo : String
  path : List String
  deriving DecidableEq, Repr

inductive Glob where
  | one (m : Module)
  | submodules (m : Module)
  | andSubmodules (m : Module)
  deriving DecidableEq, Repr

/-- `Lake.Glob.matches`. -/
def Glob.maps (m : Module) : Glob → Bool
  | .one n => n == m
  | .submodules n => n.isPrefixOf m && n != m
  | .andSubmodules n => n.isPrefixOf m

inductive Shape where
  | lib (roots : List Module) (globs : List Glob)
  | exe (root : Module)
  deriving DecidableEq, Repr

/-- A library or an executable of a Lake file. `dir` is its source folder: the package's folder, the
package's `srcDir` and its own. -/
structure Target where
  package : String
  name : String
  dir : Loc
  shape : Shape
  deriving DecidableEq, Repr

def Target.isLib (t : Target) : Bool := t.shape matches .lib ..

/-- Whether the target is built from the module's file. Lake resolves an import only to a library. -/
def Target.maps (t : Target) (m : Module) : Bool :=
  match t.shape with
  | .lib roots globs =>
    globs.any (·.maps m) || roots.any fun r => r.isPrefixOf m && globs.any (·.maps r)
  | .exe root => root == m

/-- What is known about a package's targets. -/
inductive Mapping where
  /-- Every library and executable of its `lakefile.toml`. -/
  | toml
  /-- Its Lake file is a program. The targets are those a person read there, and nothing ran it, so
  others may exist. -/
  | code
  /-- Its Lake file is not at hand or does not read. -/
  | unexamined
  deriving DecidableEq, Repr

structure Package where
  name : String
  mapping : Mapping
  targets : List Target
  /-- The names of the packages that its `lakefile.toml` requires. -/
  requires : List String := []
  deriving DecidableEq, Repr

/-- One build context: what `lake` sees from one folder. -/
structure Context where
  name : String
  /-- The folder's own package, then those of its manifest. -/
  packages : List Package
  /-- Whether `files` holds every file of the packages. -/
  complete : Bool
  files : List Loc
  deriving DecidableEq, Repr

def Context.targets (c : Context) : List Target := c.packages.flatMap (·.targets)

/-! ## Modules and files -/

/-- A part that is one plain file name. Lake joins the parts to a path, so `..` or a slash would
leave the folder that the name suggests. -/
def supportedPart (s : String) : Bool :=
  s != "" && s != "." && s != ".." && !s.toList.any fun c => c == '/' || c == '\\' || c == '\x00'

def supported (m : Module) : Bool := !m.isEmpty && m.all supportedPart

/-- The path of a module in a source folder. -/
def pathOf : Module → List String
  | [] => []
  | [a] => [a ++ ".lean"]
  | a :: b :: m => a :: pathOf (b :: m)

/-- The module of a path in a source folder. -/
def moduleAt : List String → Option Module
  | [] => none
  | [f] =>
    if f.toList.length > 5 ∧ ".lean".toList.isSuffixOf f.toList then
      some [String.ofList (f.toList.take (f.toList.length - 5))]
    else none
  | a :: b :: p => (moduleAt (b :: p)).map (a :: ·)

theorem moduleAt_eq_some {p : List String} {m : Module} :
    moduleAt p = some m → pathOf m = p := by
  fun_induction moduleAt p generalizing m with
  | case1 | case3 => simp
  | case2 f h =>
    rintro ⟨⟩
    obtain ⟨t, ht⟩ := List.isSuffixOf_iff_suffix.1 h.2
    simp only [pathOf, List.cons.injEq, and_true, ← String.toList_inj, String.toList_append,
      String.toList_ofList]
    rw [← ht]
    simp
  | case4 a b p ih =>
    simp only [Option.map_eq_some_iff]
    rintro ⟨n, hn, rfl⟩
    have := ih hn
    cases n with
    | nil => simp [pathOf] at this
    | cons c n => simp [pathOf, this]

theorem moduleAt_pathOf {m : Module} (hm : supported m) : moduleAt (pathOf m) = some m := by
  fun_induction pathOf m with
  | case1 => simp [supported] at hm
  | case2 a =>
    have ha : a.toList ≠ [] := by
      intro h
      have : a = "" := String.toList_inj.1 (by simpa using h)
      simp [this, supported, show supportedPart "" = false by decide] at hm
    have := List.length_pos_iff.2 ha
    have hs : ".lean".toList.isSuffixOf (a ++ ".lean").toList :=
      List.isSuffixOf_iff_suffix.2 ⟨a.toList, by simp⟩
    simp only [moduleAt]
    rw [ite_eq_left ⟨by simp; omega, hs⟩]
    simp
  | case3 a b m ih =>
    have h : supported (b :: m) := by simp_all [supported]
    have hi := ih h
    cases m <;> simp_all [pathOf, moduleAt]

/-- The file that a target builds the module from. -/
def Target.file (t : Target) (m : Module) : Loc := ⟨t.dir.repo, t.dir.path ++ pathOf m⟩

/-- The module that a file is in a target, or `none` when the target does not hold it. -/
def Target.moduleOf (t : Target) (f : Loc) : Option Module :=
  if f.repo = t.dir.repo ∧ t.dir.path.isPrefixOf f.path then
    (moduleAt (f.path.drop t.dir.path.length)).filter fun m => supported m && t.maps m
  else none

/-- The two directions agree: a file is a module of the target exactly when the target maps the
module to that file. -/
theorem Target.moduleOf_eq_some {t : Target} {f : Loc} {m : Module} :
    t.moduleOf f = some m ↔ supported m ∧ t.maps m ∧ f = t.file m := by
  constructor
  · intro h
    obtain ⟨repo, path⟩ := f
    unfold moduleOf at h
    split at h
    · next hp =>
      obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
      obtain ⟨hr, hp⟩ := hp
      obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 hp
      simp only [List.drop_left] at h1
      simp only [Bool.and_eq_true] at h2
      exact ⟨h2.1, h2.2, by simpa [file, moduleAt_eq_some h1] using hr⟩
    · simp at h
  · rintro ⟨h1, h2, rfl⟩
    simp [moduleOf, file, moduleAt_pathOf h1, h1, h2, Option.filter]

/-! ## Answers -/

/-- Why an answer is not settled. -/
inductive Reason where
  /-- A library maps the module to this file, which is not among the known files, and those are not
  all files. -/
  | notPinned (file : Loc)
  /-- The same, and the known files are all files. -/
  | noFile (file : Loc)
  /-- No known target maps the module. -/
  | noTarget
  /-- Only this executable has the module as its root. Lake resolves no import to it. -/
  | executableRoot (package target : String)
  /-- Lean itself ships modules under this root, and their sources are not part of a context. -/
  | toolchain
  | unsupportedPart
  /-- No target of any context maps the importing file, so nothing says what it can see. -/
  | noContext
  deriving DecidableEq, Repr

inductive Outcome where
  | one
  | conflict
  | unresolved
  deriving DecidableEq, Repr

structure Answer where
  /-- Each library that maps the module, with the file, when the file is known. -/
  witnesses : List (Target × Loc)
  reasons : List Reason
  outcome : Outcome
  /-- Whether the evidence leaves exactly one provider. -/
  unique : Bool
  deriving DecidableEq, Repr

/-- The libraries of the context that map a supported module. -/
def Context.libraries (c : Context) (m : Module) : List Target :=
  if supported m then c.targets.filter fun t => t.isLib && t.maps m else []

def Context.witnesses (c : Context) (m : Module) : List (Target × Loc) :=
  ((c.libraries m).map fun t => (t, t.file m)).filter fun w => c.files.contains w.2

/-- The roots of the modules that come with Lean. -/
def toolchainRoots : List String := ["Init", "Lake", "Lean", "Std"]

def fromToolchain (m : Module) : Bool := m.head?.any toolchainRoots.contains

def Context.reasons (c : Context) (m : Module) : List Reason :=
  if !supported m then [.unsupportedPart]
  else
    let libs := c.libraries m
    let missing := ((libs.map (·.file m)).filter fun f => !c.files.contains f).dedup
    let exes := c.targets.filter fun t => !t.isLib && t.maps m
    missing.map (if c.complete then .noFile else .notPinned) ++
      (if fromToolchain m then [.toolchain] else []) ++
      (if libs.isEmpty then
        if exes.isEmpty then if fromToolchain m then [] else [.noTarget]
        else exes.map fun t => .executableRoot t.package t.name
      else [])

def Context.outcome (c : Context) (m : Module) : Outcome :=
  match ((c.witnesses m).map (·.2)).dedup with
  | [] => .unresolved
  | [_] => .one
  | _ => .conflict

/-- The packages that Lake loads: the folder's own, and each one that a loaded package requires
(`Lake.Workspace.resolveDepsCore`). A manifest can also list a package that nothing requires. -/
inductive Loaded (ps : List Package) : String → Prop where
  | own {p : Package} : ps.head? = some p → Loaded ps p.name
  | require {p : Package} {r : String} : p ∈ ps → Loaded ps p.name → r ∈ p.requires → Loaded ps r

/-- The names in `seen`, and those that at most `n` more rounds of requirements add. -/
def reach (ps : List Package) : Nat → List String → List String
  | 0, seen => seen
  | n + 1, seen =>
    reach ps n (seen ++ (ps.filter fun p => seen.contains p.name).flatMap (·.requires)).dedup

/-- Whether the known packages are the ones that Lake loads, each under one name. -/
def linked (ps : List Package) : Bool :=
  let names := ps.map (·.name)
  let loaded := reach ps ps.length (ps.head?.map (·.name)).toList
  decide names.Nodup && names.all loaded.contains &&
    ps.all fun p => p.requires.all names.contains

/-- Whether every package's targets are all known, and so are its files, and Lake loads exactly
these packages. -/
def Context.closed (c : Context) : Bool :=
  c.complete && c.packages.all (·.mapping == .toml) && linked c.packages

/-- The providers of module `m` in context `c`. -/
def Context.answer (c : Context) (m : Module) : Answer where
  witnesses := c.witnesses m
  reasons := c.reasons m
  outcome := c.outcome m
  unique := c.outcome m == .one && (c.reasons m).isEmpty && c.closed

/-- What an import of a file that no context builds gets. -/
def noContextAnswer (m : Module) : Answer where
  witnesses := []
  reasons := .noContext :: if supported m then [] else [.unsupportedPart]
  outcome := .unresolved
  unique := false

/-- Each file of the context with a target that builds it and the module it is there. -/
def Context.providers (c : Context) : List (Target × Loc × Module) :=
  c.targets.flatMap fun t => c.files.filterMap fun f => (t.moduleOf f).map (t, f, ·)

/-- Whether a target of the context, a library or an executable, builds the file. -/
def Context.builds (c : Context) (f : Loc) : Bool :=
  c.files.contains f && c.targets.any fun t => (t.moduleOf f).isSome

/-! ## What an answer means -/

/-- **Provider derivation.** The witnesses are the libraries of the context that map the module,
each with the one file it maps it to, and that file is known. None is left out and none is added. -/
theorem Context.mem_witnesses {c : Context} {m : Module} {t : Target} {f : Loc} :
    (t, f) ∈ c.witnesses m ↔
      t ∈ c.targets ∧ t.isLib ∧ f ∈ c.files ∧ t.moduleOf f = some m := by
  rw [Target.moduleOf_eq_some]
  unfold witnesses libraries
  by_cases hs : supported m
  · simp only [hs, ite_true, List.mem_filter, List.mem_map, Bool.and_eq_true, Prod.mk.injEq,
      List.contains_iff_mem, true_and]
    constructor
    · rintro ⟨⟨u, ⟨h1, h2, h3⟩, rfl, rfl⟩, h4⟩; exact ⟨h1, h2, h4, h3, rfl⟩
    · rintro ⟨h1, h2, h4, h3, rfl⟩; exact ⟨⟨t, ⟨h1, h2, h3⟩, rfl, rfl⟩, h4⟩
  · simp [hs]

theorem Context.mem_providers {c : Context} {t : Target} {f : Loc} {m : Module} :
    (t, f, m) ∈ c.providers ↔ t ∈ c.targets ∧ f ∈ c.files ∧ t.moduleOf f = some m := by
  simp only [providers, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, g, hg, n, hn, rfl, rfl, rfl⟩; exact ⟨hu, hg, hn⟩
  · rintro ⟨ht, hf, hm⟩; exact ⟨t, ht, f, hf, m, hm, rfl, rfl, rfl⟩

theorem Context.builds_iff {c : Context} {f : Loc} :
    c.builds f = true ↔ ∃ t m, (t, f, m) ∈ c.providers := by
  simp only [builds, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true,
    Option.isSome_iff_exists, mem_providers]
  exact ⟨fun ⟨hf, t, ht, m, hm⟩ => ⟨t, m, ht, hf, hm⟩, fun ⟨t, m, ht, hf, hm⟩ => ⟨hf, t, ht, m, hm⟩⟩

/-- Each witness of an answer is a provider of that module. -/
theorem Context.mem_providers_of_mem_witnesses {c : Context} {m : Module} {t : Target} {f : Loc}
    (h : (t, f) ∈ c.witnesses m) : (t, f, m) ∈ c.providers := by
  obtain ⟨h1, _, h3, h4⟩ := mem_witnesses.1 h
  exact mem_providers.2 ⟨h1, h3, h4⟩

theorem reach_loaded {ps : List Package} {n : Nat} {seen : List String}
    (h : ∀ s ∈ seen, Loaded ps s) : ∀ s ∈ reach ps n seen, Loaded ps s := by
  induction n generalizing seen with
  | zero => exact h
  | succ n ih =>
    refine ih fun s hs => ?_
    simp only [List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_filter,
      List.contains_iff_mem] at hs
    rcases hs with hs | ⟨p, ⟨hp, hn⟩, hr⟩
    · exact h s hs
    · exact .require hp (h _ hn) hr

/-- The known packages have distinct names, and those are exactly the names that Lake loads. -/
theorem linked_sound {ps : List Package} (h : linked ps) :
    (ps.map (·.name)).Nodup ∧ ∀ s, s ∈ ps.map (·.name) ↔ Loaded ps s := by
  simp only [linked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨hd, hl⟩, hr⟩ := h
  refine ⟨hd, fun s => ⟨fun hs => reach_loaded ?_ s (hl s hs), fun hs => ?_⟩⟩
  · intro s hs
    simp only [Option.mem_toList, Option.map_eq_some_iff] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    exact .own hp
  · cases hs with
    | own hp => exact List.mem_map.2 ⟨_, List.mem_of_mem_head? hp, rfl⟩
    | require hp _ hm => exact hr _ hp _ hm

/-- **What a unique answer means in its context.** One known file `f` provides the module, every
library of the context that maps the module maps it to `f`, every file of the context is known, each
package's Lake file is a `lakefile.toml` that was read, the packages have the names that `Loaded`
gives, and Lean ships no module under the same root. Whether the context is the one on disk is up to
whoever reads the Lake files. -/
theorem Context.unique_sound {c : Context} {m : Module} (h : (c.answer m).unique) :
    supported m ∧ fromToolchain m = false ∧ c.complete ∧ (∀ p ∈ c.packages, p.mapping = .toml) ∧
      (∀ s, s ∈ c.packages.map (·.name) ↔ Loaded c.packages s) ∧
      ∃ f ∈ c.files, (∃ t ∈ c.targets, t.isLib ∧ t.maps m) ∧
        ∀ t ∈ c.targets, t.isLib → t.maps m → t.file m = f := by
  simp only [answer, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, closed, List.all_eq_true] at h
  obtain ⟨⟨ho, hr⟩, ⟨hc, hp⟩, hk⟩ := h
  have hs : supported m := by
    cases hs : supported m
    · simp [reasons, hs] at hr
    · rfl
  simp only [reasons, hs, Bool.not_true, Bool.false_eq_true, ite_false, List.append_eq_nil_iff,
    List.map_eq_nil_iff, List.dedup_eq_nil] at hr
  obtain ⟨⟨hmiss, htool⟩, _⟩ := hr
  have htool : fromToolchain m = false := by
    by_contra ht
    simp [ht] at htool
  have known : ∀ t ∈ c.targets, t.isLib → t.maps m → t.file m ∈ c.files := by
    intro t h1 h2 h3
    have := List.filter_eq_nil_iff.1 hmiss (t.file m)
      (List.mem_map.2 ⟨t, by simp [libraries, hs, h1, h2, h3], rfl⟩)
    simpa using this
  unfold outcome at ho
  split at ho
  · simp at ho
  case h_3 => simp at ho
  next f hf =>
  have one : ∀ t g, (t, g) ∈ c.witnesses m → g = f := by
    intro t g hg
    have : g ∈ ((c.witnesses m).map (·.2)).dedup :=
      List.mem_dedup.2 (List.mem_map.2 ⟨(t, g), hg, rfl⟩)
    simpa [hf] using this
  have hmem : f ∈ (c.witnesses m).map (·.2) := List.mem_dedup.1 (by simp [hf])
  obtain ⟨⟨t, g⟩, hw, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨h1, h2, h3, h4⟩ := mem_witnesses.1 hw
  refine ⟨hs, htool, hc, hp, (linked_sound hk).2, g, h3, ⟨t, h1, h2, (Target.moduleOf_eq_some.1 h4).2.1⟩, ?_⟩
  intro u h1 h2 h3
  exact one u _ (mem_witnesses.2 ⟨h1, h2, known u h1 h2 h3, Target.moduleOf_eq_some.2 ⟨hs, h3, rfl⟩⟩)

/-- An answer without a witness always says why. -/
theorem Context.reasons_ne_nil {c : Context} {m : Module} (h : c.witnesses m = []) :
    c.reasons m ≠ [] := by
  by_cases hs : supported m
  · intro hr
    simp only [reasons, hs, Bool.not_true, Bool.false_eq_true, ite_false, List.append_eq_nil_iff,
      List.map_eq_nil_iff, List.dedup_eq_nil] at hr
    obtain ⟨⟨hmiss, htool⟩, hl⟩ := hr
    cases hlib : c.libraries m with
    | nil =>
      simp only [hlib, List.isEmpty_nil, ite_true] at hl
      split at hl
      · split at hl <;> simp_all
      · next he => simp only [List.map_eq_nil_iff] at hl; simp [hl] at he
    | cons t ts =>
      have h1 := List.filter_eq_nil_iff.1 hmiss (t.file m) (by simp [hlib])
      have h2 := List.filter_eq_nil_iff.1 h (t, t.file m) (by simp [hlib])
      simp_all
  · simp [reasons, hs]

end Mitos.LeanProvider
