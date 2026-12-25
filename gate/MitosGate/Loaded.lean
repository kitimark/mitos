module

import MitosGate.CodeAudit
public import Std.Data.HashMap.Lemmas
public import Std.Data.HashSet

@[expose] public section

/-!
Which modules Lean loads for a `module` file: the modules it imports, and every module a loaded
module imports with `public import`, and so on. A module that a loaded module imports without
`public` is not loaded, so its syntax, tokens and namespaces are not in the file's parser state.
The file may not use `import all`, so no private edge is followed (`Lint.importRules`).

This is `Lean.importModulesCore` with `globalLevel := .exported`: its `go` loop follows an import
`i` of a module `B` when `needsData && (i.isExported || importAll)`, with `importAll` false below
the root. A non-`module` root loads at `.private`, where `importAll` holds everywhere and every
edge is followed. Judged files are modules, so gate 1 reads only this closure.

`loaded` is the closure, by the search that the audits of compiled code share (`CodeAudit.closure`).
`loaded_iff` says it is exactly Lean's, and `loaded_isSome` that its fuel lasts. Gate 1 reads it
two ways: over the imports of the core, model and plugin sources, for the library modules a file loads
(`Sources.libraries`), and over the environment of every library module, for the entries of the
loaded ones (`positions`).
-/

namespace MitosGate.Loaded

open Lean Std

/-- One `import` of a module: what it names, and whether it is `public`. -/
structure Edge where
  target : Name
  isPublic : Bool
  deriving DecidableEq, Repr

set_option linter.dupNamespace false in
/-- The modules Lean loads for a `module` file whose imports are `roots`, given each module's
imports (`edges`): Lean's lattice with `importAll` false below the root. -/
inductive Loaded (edges : Name → List Edge) (roots : List Name) : Name → Prop
  | root {m : Name} : m ∈ roots → Loaded edges roots m
  | pub {m : Name} {e : Edge} :
      Loaded edges roots m → e ∈ edges m → e.isPublic = true → Loaded edges roots e.target

/-- The modules that `m` imports with `public import`. -/
private def publicTargets (edges : Name → List Edge) (m : Name) : Array Name :=
  (((edges m).filter (·.isPublic)).map (·.target)).toArray

private theorem mem_publicTargets {edges : Name → List Edge} {m t : Name} :
    t ∈ publicTargets edges m ↔ ∃ e ∈ edges m, e.isPublic = true ∧ e.target = t := by
  simp [publicTargets, and_assoc]

/-- The modules Lean loads for a module with these imports, each once and in the order the search
first meets it. `none` is a run out of `fuel`, which `loaded_isSome` rules out. -/
@[no_expose]
def loaded (edges : Name → List Edge) (fuel : Nat) (roots : List Name) : Option (List Name) :=
  (CodeAudit.closure (publicTargets edges) roots.toArray fuel).map Array.toList

/-- What the shared search reaches through public imports is what Lean loads. -/
private theorem reached_iff {edges : Name → List Edge} {roots : List Name} {m : Name} :
    CodeAudit.Reached (publicTargets edges) roots.toArray m ↔ Loaded edges roots m := by
  constructor
  · rintro ⟨r, hr, hpath⟩
    induction hpath with
    | refl => exact .root (List.mem_toArray.mp hr)
    | tail _ hstep ih =>
      obtain ⟨e, he, hp, rfl⟩ := mem_publicTargets.mp hstep
      exact .pub ih he hp
  · intro h
    induction h with
    | root hr => exact ⟨_, List.mem_toArray.mpr hr, .refl⟩
    | pub _ he hp ih => exact ih.step (mem_publicTargets.mpr ⟨_, he, hp, rfl⟩)

/-- **`loaded` is exactly Lean's loaded set.** When it returns a list, that list holds a module if
and only if `Loaded` derives it. -/
theorem loaded_iff {edges : Name → List Edge} {fuel : Nat} {roots S : List Name}
    (h : loaded edges fuel roots = some S) : ∀ m, m ∈ S ↔ Loaded edges roots m := by
  obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp h
  exact fun m => Array.mem_toList_iff.trans ((CodeAudit.mem_closure_iff hT m).trans reached_iff)

/-- **The search never runs out of fuel** when it has one unit for each module that imports
something, whatever the roots. -/
theorem loaded_isSome {edges : Name → List Edge} {univ : List Name}
    (huniv : ∀ m, edges m ≠ [] → m ∈ univ) (roots : List Name) {fuel : Nat}
    (hfuel : univ.length ≤ fuel) : (loaded edges fuel roots).isSome := by
  rw [loaded, Option.isSome_map]
  exact CodeAudit.closure_isSome
    (fun m hm => huniv m fun he => hm (by simp [publicTargets, he])) _ hfuel

/-- The imports of the core, model and plugin sources gate 1 reads, by module, and the sources whose header
does not parse. -/
structure Sources where
  edges : HashMap Name (List Edge)
  unparsed : List Name

/-- The library modules a file with these imports loads, with `Init`: the library modules (`isLib`)
among those Lean loads for a `module` with these imports, followed through the sources. An import
that is neither a library module nor a source adds nothing: gate 1's import rule rejects a root that
the file may not import (`Imports.Layer.plugin`, `Imports.pluginAllowed`), gate 0 refuses a plugin
that imports a missing module of `Plugins/` (`PluginModules.closureOf`), and a file that imports any
other missing module does not build. -/
def Sources.libraries (s : Sources) (isLib : Name → Bool) (imports : List Name) :
    Except String (Array Name) :=
  match loaded (s.edges.getD · []) s.edges.size imports with
  | none => .error "the imports of the file nest deeper than gate 1 follows"
  | some ms =>
    match ms.find? s.unparsed.contains with
    | some m => .error s!"the header of {m}, which it imports, does not parse"
    | none =>
      .ok (((`Init :: ms.filter isLib).eraseDups.mergeSort
        fun a b => decide (a.toString ≤ b.toString)).toArray)

/-- **What `Sources.libraries` returns.** When it returns libraries, they are `Init` and the library
modules Lean loads for the file, and no module Lean loads for it has a header that did not parse.
`libraries_isOk_iff` says when it returns them. -/
theorem Sources.libraries_ok {s : Sources} {isLib : Name → Bool} {imports : List Name}
    {libs : Array Name} (h : s.libraries isLib imports = .ok libs) :
    (∀ m, m ∈ libs.toList ↔ m = `Init ∨ (isLib m = true ∧ Loaded (s.edges.getD · []) imports m)) ∧
    ∀ m, Loaded (s.edges.getD · []) imports m → m ∉ s.unparsed := by
  unfold Sources.libraries at h
  split at h
  · cases h
  · rename_i ms hl
    split at h
    · cases h
    · rename_i hnone
      cases h
      have hiff := loaded_iff hl
      refine ⟨fun m => ?_, fun m hm hu => ?_⟩
      · simp [List.mem_mergeSort, List.mem_eraseDups, hiff, and_comm]
      · exact List.find?_eq_none.mp hnone m ((hiff m).mpr hm) (List.contains_iff_mem.mpr hu)

/-- **`Sources.libraries` refuses a file only for a header.** It returns libraries exactly when no
module Lean loads for the file has a header that did not parse, so it never runs out of fuel. -/
theorem Sources.libraries_isOk_iff {s : Sources} {isLib : Name → Bool} {imports : List Name} :
    (∃ libs, s.libraries isLib imports = .ok libs) ↔
      ∀ m, Loaded (s.edges.getD · []) imports m → m ∉ s.unparsed := by
  refine ⟨fun ⟨_, h⟩ => (libraries_ok h).2, fun h => ?_⟩
  have huniv : ∀ m, s.edges.getD m [] ≠ [] → m ∈ s.edges.keys := fun m hm =>
    HashMap.mem_keys.mpr <| Decidable.byContradiction fun hn =>
      hm (HashMap.getD_eq_fallback hn)
  obtain ⟨ms, hl⟩ := Option.isSome_iff_exists.mp
    (loaded_isSome huniv imports (Nat.le_of_eq HashMap.length_keys))
  have hnone : ms.find? s.unparsed.contains = none := List.find?_eq_none.mpr fun m hm hu =>
    h m ((loaded_iff hl m).mp hm) (List.contains_iff_mem.mp hu)
  simp only [Sources.libraries, hl, hnone]
  exact ⟨_, rfl⟩

/-- The positions in `names` of the modules Lean loads for a `module` that imports `mods`: them and
what they import with `public import`, in the order of `names`. `none` is a run out of `fuel`, which
`positions_isSome` rules out. -/
def positions (names : Array Name) (edges : Name → List Edge) (mods : Array Name)
    (fuel : Nat := names.size) : Option (Array Nat) :=
  (loaded edges fuel mods.toList).map fun ms =>
    let want : HashSet Name := .ofList ms
    (Array.range names.size).filter fun i => names[i]?.any want.contains

/-- **What `positions` returns.** Position `i` is returned exactly when `names` has a module there
that Lean loads. -/
theorem positions_iff {names : Array Name} {edges : Name → List Edge} {mods : Array Name}
    {fuel : Nat} {idxs : Array Nat} (h : positions names edges mods fuel = some idxs) :
    ∀ i, i ∈ idxs ↔ ∃ m, names[i]? = some m ∧ Loaded edges mods.toList m := by
  obtain ⟨ms, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  intro i
  simp only [Array.mem_filter, Array.mem_range, Option.any_eq_true, HashSet.contains_ofList,
    List.contains_iff_mem, loaded_iff hl]
  exact ⟨fun ⟨_, hw⟩ => hw, fun ⟨m, hn, hL⟩ => ⟨(Array.getElem?_eq_some_iff.mp hn).1, m, hn, hL⟩⟩

/-- `positions` never runs out of fuel when it has one unit for each module that imports something. -/
theorem positions_isSome {names : Array Name} {edges : Name → List Edge} {univ : List Name}
    (huniv : ∀ m, edges m ≠ [] → m ∈ univ) (mods : Array Name) {fuel : Nat}
    (hfuel : univ.length ≤ fuel) : (positions names edges mods fuel).isSome := by
  rw [positions, Option.isSome_map]
  exact loaded_isSome huniv _ hfuel

/-! The fixtures: a chain `D → C → B → A` where `D` imports `C` and `B` imports `A` with
`public import`, and `C` imports `B` without. -/

private def pub (n : Name) : Edge := ⟨n, true⟩
private def priv (n : Name) : Edge := ⟨n, false⟩

private def chainEdges : Name → List Edge
  | `A => []
  | `B => [pub `A]
  | `C => [priv `B]
  | `D => [pub `C]
  | _ => []

private def sorted (xs : Option (List Name)) : Option (List String) :=
  xs.map fun l => (l.map toString).toArray.qsort (· < ·) |>.toList

-- Importing `D`: its public import `C` is loaded, and `C`'s private import `B`, so `A`, is not.
#guard sorted (loaded chainEdges 10 [`D]) == some ["C", "D"]

-- Importing `C` loads it and not the module it imports privately.
#guard sorted (loaded chainEdges 10 [`C]) == some ["C"]

-- Importing `B` loads `A` through the public import.
#guard sorted (loaded chainEdges 10 [`B]) == some ["A", "B"]

-- Importing `B` and `A`, and `B` twice, loads each once.
#guard sorted (loaded chainEdges 10 [`B, `A, `B]) == some ["A", "B"]

-- Nothing is imported.
#guard sorted (loaded chainEdges 10 []) == some []

-- A module the graph does not list has no imports.
#guard sorted (loaded chainEdges 10 [`Nowhere]) == some ["Nowhere"]

-- A module imported by both a private and a public edge is loaded.
private def diamond : Name → List Edge
  | `Z => [pub `X, priv `Y]
  | `Y => [priv `X]
  | _ => []

#guard sorted (loaded diamond 10 [`Z]) == some ["X", "Z"]

-- A chain of 30 public imports finishes within a fuel of its length.
private def longChain (n : Name) : List Edge :=
  match n with
  | .num p (i + 1) => [pub (.num p i)]
  | _ => []

#guard (loaded longChain 31 [Name.mkNum `M 29]).map List.length == some 30

-- A source that imports 40 libraries is read to the end: the fuel counts the sources that import something.
private def wide : Sources :=
  ⟨HashMap.ofList [(`Plugin.W, (List.range 40).map fun i => pub (Name.mkNum `Lib i))], []⟩

#guard (wide.libraries (·.getRoot == `Lib) [`Plugin.W]).toOption.map (·.size) == some 41

-- A source whose header does not parse refuses every file that loads it.
#guard (({ wide with unparsed := [`Plugin.W] } : Sources).libraries (·.getRoot == `Lib)
  [`Plugin.W]).toOption.isNone

-- Only the public imports of a source are followed, and `Init` is always loaded.
private def twoSources : Sources :=
  ⟨HashMap.ofList [(`Models.A, [pub `Mitos.Core]),
    (`Mitos.Core, [priv `Mathlib.X, pub `Mathlib.Y])], []⟩

#guard (twoSources.libraries (·.getRoot == `Mathlib) [`Models.A]).toOption.map
  (·.toList.map toString) == some ["Init", "Mathlib.Y"]

#guard (twoSources.libraries (·.getRoot == `Mathlib) [`Mitos.Core]).toOption.map
  (·.toList.map toString) == some ["Init", "Mathlib.Y"]

-- The positions of the loaded modules among a module list: `D` loads `C`, not `B` or `A`.
#guard (positions #[`A, `B, `C, `D] chainEdges #[`D]) == some #[2, 3]

-- With too little fuel `loaded` returns `none`, which gate 1 would refuse.
#guard (loaded longChain 3 [Name.mkNum `M 29]).isNone

end MitosGate.Loaded
