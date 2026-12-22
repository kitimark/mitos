module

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

`loaded` is the closure, `loaded_iff` says it is exactly Lean's. Gate 1 reads it two ways: over the
imports of the core and model sources, for the library modules a file loads (`Sources.libraries`),
and over the environment of every library module, for the entries of the loaded ones (`positions`).
-/

namespace MitosGate.Loaded

open Lean Std

/-- One `import` of a module: what it names, and whether it is `public`. -/
structure Edge where
  target : Name
  isPublic : Bool
  deriving DecidableEq, Repr

/-- The modules Lean loads for a `module` file whose imports are `roots`, given each module's
imports (`edges`): Lean's lattice with `importAll` false below the root. -/
inductive Loaded (edges : Name → List Edge) (roots : List Name) : Name → Prop
  | root {m : Name} : m ∈ roots → Loaded edges roots m
  | pub {m : Name} {e : Edge} :
      Loaded edges roots m → e ∈ edges m → e.isPublic = true → Loaded edges roots e.target

private def publicTargets (es : List Edge) : List Name :=
  (es.filter (·.isPublic)).map (·.target)

/-- `m` imports each module of `seen` with a public import. -/
private def Closed (edges : Name → List Edge) (seen : HashSet Name) (m : Name) : Prop :=
  ∀ e ∈ edges m, e.isPublic = true → e.target ∈ seen

/-- Depth-first search from the modules on `stack`: pop one, add the targets of its public imports
that `seen` lacks, and push them. A module enters `seen` once, when it is pushed, so the search
pops each module at most once. `none` is a run out of `fuel`, which gate 1 reports as a file it
cannot read: a graph the fuel does not cover refuses the file. -/
private def search (edges : Name → List Edge) :
    Nat → List Name → HashSet Name → Option (HashSet Name)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, m :: stack, seen =>
    let new := (publicTargets (edges m)).filter (!seen.contains ·)
    search edges fuel (new ++ stack) (seen.insertMany new)

/-- The modules Lean loads for a module with these imports, in no order. -/
@[no_expose]
def loaded (edges : Name → List Edge) (fuel : Nat) (roots : List Name) : Option (List Name) :=
  (search edges fuel roots (HashSet.ofList roots)).map HashSet.toList

/-- What `search` keeps true, and what it ends with, by `search`'s own induction principle
(`fun_induction`): one case for each equation of `search`. -/
private theorem search_spec {edges : Name → List Edge} {roots : List Name} {fuel : Nat}
    {stack : List Name} {seen S : HashSet Name}
    (h1 : ∀ x ∈ seen, Loaded edges roots x) (h2 : ∀ x ∈ seen, x ∈ stack ∨ Closed edges seen x)
    (h3 : ∀ x ∈ stack, x ∈ seen) (h4 : ∀ r ∈ roots, r ∈ seen)
    (h : search edges fuel stack seen = some S) :
    (∀ x ∈ S, Loaded edges roots x) ∧ (∀ r ∈ roots, r ∈ S) ∧ ∀ x ∈ S, Closed edges S x := by
  fun_induction search edges fuel stack seen with
  | case1 seen =>
    cases h
    exact ⟨h1, h4, fun x hx => (h2 x hx).resolve_left List.not_mem_nil⟩
  | case2 => cases h
  | case3 fuel m stack seen new ih =>
    have hm := h3 m List.mem_cons_self
    have hnew : ∀ t, t ∈ new ↔ (∃ e ∈ edges m, e.isPublic = true ∧ e.target = t) ∧ t ∉ seen := by
      simp [new, publicTargets, and_assoc]
    refine ih (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun r hr => ?_) h
    · rcases HashSet.mem_insertMany_list.mp hx with hx | hx
      · exact h1 x hx
      · obtain ⟨⟨e, he, hp, rfl⟩, -⟩ := (hnew x).mp (List.contains_iff_mem.mp hx)
        exact .pub (h1 m hm) he hp
    · simp only [Closed, HashSet.mem_insertMany_list, List.contains_iff_mem, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · rcases h2 x hx with hs | hc
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact .inr fun e he hp => by
              by_cases hin : e.target ∈ seen
              · exact .inl hin
              · exact .inr ((hnew _).mpr ⟨⟨e, he, hp, rfl⟩, hin⟩)
          · exact .inl (.inr hs)
        · exact .inr fun e he hp => .inl (hc e he hp)
      · exact .inl (.inl hx)
    · simp only [HashSet.mem_insertMany_list, List.contains_iff_mem]
      rcases List.mem_append.mp hx with hx | hx
      · exact .inr hx
      · exact .inl (h3 x (List.mem_cons_of_mem _ hx))
    · exact HashSet.mem_insertMany_list.mpr (.inl (h4 r hr))

/-- **`loaded` is exactly Lean's loaded set.** When it returns a list, that list holds a module if
and only if `Loaded` derives it. -/
theorem loaded_iff {edges : Name → List Edge} {fuel : Nat} {roots S : List Name}
    (h : loaded edges fuel roots = some S) : ∀ m, m ∈ S ↔ Loaded edges roots m := by
  obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp h
  have hroots : ∀ r, r ∈ HashSet.ofList roots ↔ r ∈ roots := by simp [HashSet.mem_ofList]
  obtain ⟨hl, hr, hc⟩ := search_spec (fun x hx => .root ((hroots x).mp hx))
    (fun x hx => .inl ((hroots x).mp hx)) (fun x hx => (hroots x).mpr hx)
    (fun x hx => (hroots x).mpr hx) hT
  intro m
  rw [HashSet.mem_toList]
  refine ⟨hl m, fun hm => ?_⟩
  induction hm with
  | root hr' => exact hr _ hr'
  | pub _ he hp ih => exact hc _ ih _ he hp

/-- The imports of the core and model sources gate 1 reads, by module, and the sources whose header
does not parse. -/
structure Sources where
  edges : HashMap Name (List Edge)
  unparsed : List Name

/-- How many imports the sources hold. `search` pushes a module only when an import names it, or it
is one of the roots, so it pops at most this many modules plus the roots: the fuel that
`Sources.libraries` and `positions` give `loaded` always lasts. -/
def Sources.edgeCount (s : Sources) : Nat :=
  s.edges.fold (fun n _ es => n + es.length) 0

/-- The library modules a file with these imports loads, with `Init`: the library modules (`isLib`)
among those Lean loads for a `module` with these imports, followed through the sources. An import
that is neither a library module nor a source adds nothing: no row of
`lake exe mitos-gate imports --policy` for a judged module lists such a root, so gate 1's import rule
rejects the file before it is built. -/
def Sources.libraries (s : Sources) (isLib : Name → Bool) (imports : List Name) :
    Except String (Array Name) :=
  match loaded (s.edges.getD · []) (s.edgeCount + imports.length + 1) imports with
  | none => .error "the imports of the file nest deeper than gate 1 follows"
  | some ms =>
    match ms.find? s.unparsed.contains with
    | some m => .error s!"the header of {m}, which it imports, does not parse"
    | none =>
      .ok (((`Init :: ms.filter isLib).eraseDups.mergeSort
        fun a b => decide (a.toString ≤ b.toString)).toArray)

/-- **What `Sources.libraries` returns.** When it returns libraries, they are `Init` and the library
modules Lean loads for the file, and no module Lean loads for it has a header that did not parse.
When Lean's chain of imports is deeper than the fuel, or a loaded source has no readable header, it
returns an error and gate 1 refuses the file. -/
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

/-- The positions in `names` of the modules Lean loads for a `module` that imports `mods`: them and
what they import with `public import`, in the order of `names`. `none` is an import chain longer
than the module list. -/
def positions (names : Array Name) (edges : Name → List Edge) (mods : Array Name) :
    Option (Array Nat) :=
  (loaded edges (names.foldl (fun n m => n + (edges m).length) 0 + mods.size + 1) mods.toList).map fun ms =>
    let want : HashSet Name := .ofList ms
    (Array.range names.size).filter fun i => names[i]?.any want.contains

/-- **What `positions` returns.** Position `i` is returned exactly when `names` has a module there
that Lean loads. -/
theorem positions_iff {names : Array Name} {edges : Name → List Edge} {mods : Array Name}
    {idxs : Array Nat} (h : positions names edges mods = some idxs) :
    ∀ i, i ∈ idxs ↔ ∃ m, names[i]? = some m ∧ Loaded edges mods.toList m := by
  obtain ⟨ms, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  intro i
  simp only [Array.mem_filter, Array.mem_range, Option.any_eq_true, HashSet.contains_ofList,
    List.contains_iff_mem, loaded_iff hl]
  exact ⟨fun ⟨_, hw⟩ => hw, fun ⟨m, hn, hL⟩ => ⟨(Array.getElem?_eq_some_iff.mp hn).1, m, hn, hL⟩⟩

/-- Compute the same search budget from import counts and keep the set returned by
the search. No list of results or second index is needed to filter the positions. -/
@[no_expose]
def positionsWithCounts (names : Array Name) (edges : Name → List Edge) (mods : Array Name)
    (count : Name → Nat) : Option (Array Nat) :=
  let fuel := names.foldl (fun n m => n + count m) 0 + mods.size + 1
  (search edges fuel mods.toList (.ofList mods.toList)).map fun want =>
    (Array.range names.size).filter fun i => names[i]?.any want.contains

theorem positions_eq_positionsWithCounts (names : Array Name) (edges : Name → List Edge)
    (mods : Array Name) :
    positions names edges mods = positionsWithCounts names edges mods (fun m => (edges m).length) := by
  unfold positions loaded positionsWithCounts
  dsimp only
  cases search _ _ _ _ with
  | none => rfl
  | some seen =>
    have h : (HashSet.ofList seen.toList).contains = seen.contains := by
      funext m
      apply Bool.eq_iff_iff.mpr
      simp [HashSet.contains_ofList]
    simp only [Option.map_some, h]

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

-- A source that imports 40 libraries is read to the end: the fuel counts imports, not sources.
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

-- With too little fuel `search` returns `none`, and gate 1 refuses the file.
#guard (loaded longChain 3 [Name.mkNum `M 29]).isNone

end MitosGate.Loaded
