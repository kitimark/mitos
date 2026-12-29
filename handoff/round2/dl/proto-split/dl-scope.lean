module
public import Cli.Direct
public import Cli.Homes
import Mitos.Direct

public section

/-!
# Prototype: which names are in a folder (`Cli/Homes.lean`)

`Mitos.Answer.steps_of_given` says that no step is missing if `scope` says yes for each region that has a name of the folder (`hs`).
Nothing says that yet of `Homes.region`. Here it is proved for the same rules on paths that are lists of names, so that a folder above
another one is a prefix. What stays to be trusted is `Homes.True`: where the readers say that a name is.
-/

namespace Cli.Proto
open Mitos

abbrev Path := List String

/-- The path without the ending of the file. A module of TypeScript has this name. -/
def stem (f : Path) : Path := match f.getLast? with
  | none => []
  | some n => f.dropLast ++ [match (n.splitOn ".") with | [] | [_] => n | ps => ".".intercalate ps.dropLast]

structure Scope where
  at_ : Path := []
  isFile : Bool := false

def Scope.hasFile (c : Scope) (f : Path) : Bool := if c.isFile then f == c.at_ else c.at_.isPrefixOf f

/-- Whether something right in this folder can be in the scope. -/
def Scope.hasFolder (c : Scope) (d : Path) : Bool := c.at_.isPrefixOf d || c.isFile && (d == stem c.at_ || d == c.at_.dropLast)

/-- The same for something in the folder or below it. -/
def Scope.meets (c : Scope) (d : Path) : Bool := c.hasFolder d || d.isPrefixOf c.at_

inductive Home where
  | file (f : Path)
  | folder (d : Path)

structure Homes where
  of : String → List Home
  /-- The files and folders of a group, if it has some. -/
  group : String → Option (Option (List Path) × Option (List Path))
  /-- Folders that are here. -/
  known : Path → Bool

def Homes.inScope (h : Homes) (c : Scope) (n : String) : Bool := match h.of n with
  | [] => true
  | hs => hs.any fun | .file f => c.hasFile f | .folder d => c.hasFolder d

def Homes.region (h : Homes) (c : Scope) : Region → Bool
  | .any => true
  | .name n => h.inScope c n
  | .group g => match h.group g with
    | none => true
    | some (files, under) => files.all (·.any c.hasFile) && under.all (·.any fun d => !h.known d || c.meets d)

/-- What a reader has to say truly of places. `file n` is the file that `n` is really written in. -/
structure Homes.True (h : Homes) (file : String → Path) (real : Groups) : Prop where
  /-- One of the places of a name is the right one, or nobody knows any. -/
  name : ∀ n, h.of n = [] ∨ ∃ x ∈ h.of n, match x with | .file f => f = file n | .folder d => d = (file n).dropLast ∨ d = stem (file n)
  files : ∀ g n fs u, h.group g = some (some fs, u) → real g n = true → file n ∈ fs
  under : ∀ g n fs ds, h.group g = some (fs, some ds) → real g n = true → ∃ d ∈ ds, d <+: (file n).dropLast

theorem prefix_dropLast {a f : Path} (h : a <+: f) (hn : a ≠ f) : a <+: f.dropLast := by
  obtain ⟨t, rfl⟩ := h
  have : t ≠ [] := by rintro rfl; simp at hn
  exact ⟨t.dropLast, by rw [List.dropLast_append_of_ne_nil this]⟩

theorem dropLast_prefix_stem (f : Path) : f.dropLast <+: stem f := by
  unfold stem
  split
  · next h => simp_all
  · exact List.prefix_append ..

/-- A file of the scope is in a folder of the scope, so a name that only has a folder is not lost. -/
theorem Scope.hasFolder_of_hasFile {c : Scope} {f d : Path} (h : c.hasFile f = true) (hf : c.isFile = false → c.at_ ≠ f)
    (hd : d = f.dropLast ∨ d = stem f) : c.hasFolder d = true := by
  unfold hasFile at h
  unfold hasFolder
  cases hc : c.isFile
  · simp only [hc, Bool.false_eq_true, ite_false, List.isPrefixOf_iff_prefix, Bool.false_and, Bool.or_false] at h ⊢
    have := prefix_dropLast h (hf hc)
    rcases hd with rfl | rfl
    · exact this
    · exact this.trans (dropLast_prefix_stem f)
  · simp only [hc, ite_true, beq_iff_eq] at h
    subst h
    rcases hd with rfl | rfl <;> simp

/-- **No region of the scope is left out.** This is `hs` of `steps_of_given`, for the names whose file is in the scope. -/
theorem Homes.region_wide {h : Homes} {c : Scope} {file : String → Path} {real : Groups} (ht : h.True file real)
    (hf : ∀ n, c.isFile = false → c.at_ ≠ file n) :
    ∀ (r : Region) n, c.hasFile (file n) = true → r.has real n = true → h.region c r = true := by
  intro r n hn hr
  have folder {d} := c.hasFolder_of_hasFile (d := d) hn (hf n)
  cases r with
  | any => rfl
  | name m =>
    simp only [Region.has, beq_iff_eq] at hr
    subst hr
    simp only [region, inScope]
    split
    · rfl
    · next hs hne =>
      rcases ht.name _ with h0 | ⟨x, hx, hp⟩
      · exact absurd h0 hne
      · refine List.any_eq_true.2 ⟨x, hx, ?_⟩
        cases x with
        | file f => exact hp ▸ hn
        | folder d => exact folder hp
  | group g =>
    simp only [Region.has] at hr
    simp only [region]
    split
    · rfl
    · next fs ds hg =>
      simp only [Bool.and_eq_true]
      constructor
      · cases fs with
        | none => rfl
        | some fs => exact List.any_eq_true.2 ⟨_, ht.files g n fs ds hg hr, hn⟩
      · cases ds with
        | none => rfl
        | some ds =>
          obtain ⟨d, hd, hp⟩ := ht.under g n fs ds hg hr
          refine List.any_eq_true.2 ⟨d, hd, ?_⟩
          simp only [Bool.or_eq_true]
          refine .inr ?_
          have h1 := folder (.inl rfl)
          simp only [Scope.meets, Scope.hasFolder, Bool.or_eq_true, List.isPrefixOf_iff_prefix, Bool.and_eq_true, beq_iff_eq] at h1 ⊢
          rcases h1 with h1 | ⟨h0, h1 | h1⟩
          · rcases List.prefix_or_prefix_of_prefix hp h1 with h | h
            · exact .inr h
            · exact .inl (.inl h)
          · have h2 := h1 ▸ dropLast_prefix_stem c.at_
            unfold Scope.hasFile at hn
            simp only [h0, ite_true, beq_iff_eq] at hn
            rw [hn] at hp
            exact .inr (hp.trans (List.dropLast_prefix _))
          · exact .inr (hp.trans (h1 ▸ List.dropLast_prefix _))

/-- info: 'Cli.Proto.Homes.region_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Homes.region_wide

end Cli.Proto
