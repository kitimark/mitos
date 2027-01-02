module

public import Cli.Homes
import all Cli.Homes

public section

/-!
# No name of a folder is left out

`Mitos.Answer.steps_of_given` asks that the scope says yes for each region that has a name of the folder. Here it is proved of `Homes.region`. What is
trusted is `Homes.True`: where the readers say that a name is.
-/

namespace Cli
open Mitos Std

/-- What the readers have to say truly of places. `file n` is the file that `n` is really written in. -/
structure Homes.True (h : Homes) (file : Name → Path) (real : Groups) : Prop where
  /-- One of the places of a name is the right one, or nobody knows any. -/
  name : ∀ n, h.of n = [] ∨ ∃ x ∈ h.of n, match x with
    | .file f => pathOf f = file n
    | .folder d => pathOf d = (file n).dropLast ∨ pathOf d = (file n).stem
  /-- A name that is really in a group is in one of its files, -/
  files : ∀ g n G fs, h.read.findSome? (·.groups[g]?) = some G → real g n = true → G.files = some fs → ∃ f ∈ fs, pathOf f = file n
  /-- and below one folder of each list, or the list has the name of the module at the root, or one that no file is in, such as `api_test`. -/
  under : ∀ g n G, h.read.findSome? (·.groups[g]?) = some G → real g n = true → ∀ ds ∈ G.under, ∃ d ∈ ds, h.top = some d ∨ (h.folders.contains d || h.files.any (below d)) = false ∨ pathOf d <+: (file n).dropLast

theorem prefix_dropLast {a f : Path} (h : a <+: f) (hn : a ≠ f) : a <+: f.dropLast := by
  obtain ⟨t, rfl⟩ := h
  have : t ≠ [] := by rintro rfl; simp at hn
  exact ⟨t.dropLast, by rw [List.dropLast_append_of_ne_nil this]⟩

theorem dropLast_prefix_stem (f : Path) : f.dropLast <+: f.stem := by
  unfold Path.stem
  split
  · next h => simp_all
  · exact List.prefix_append ..

/-- A file of a folder is in it or below it, so a name that only has a folder is not lost. -/
theorem Area.hasFolder_of_file {c : Area} {f : Path} {d : String} (h : c.path <+: f) (hf : c.isFile = false → c.path ≠ f)
    (hd : pathOf d = f.dropLast ∨ pathOf d = f.stem) : c.hasFolder d = true := by
  simp only [hasFolder, Bool.or_eq_true, List.isPrefixOf_iff_prefix, Bool.and_eq_true, beq_iff_eq]
  by_cases he : c.path = f
  · subst he
    refine .inr ⟨by cases hc : c.isFile <;> simp_all, .inl ?_⟩
    exact hd.symm
  · have := prefix_dropLast h he
    rcases hd with hd | hd <;> rw [hd]
    · exact .inl this
    · exact .inl (this.trans (dropLast_prefix_stem f))

/-- No region of a folder is left out. -/
theorem Homes.regionOf_wide {h : Homes} {c : Area} {file : Name → Path} {real : Groups} (ht : h.True file real)
    (hf : ∀ n, c.isFile = false → c.path ≠ file n) :
    ∀ (r : Region) n, c.path <+: file n → r.has real n = true → h.regionOf c r = true := by
  intro r n hn hr
  have folder {d} := c.hasFolder_of_file (d := d) hn (hf n)
  cases r with
  | any => rfl
  | name m =>
    simp only [Region.has, beq_iff_eq] at hr
    subst hr
    simp only [regionOf, inArea, Bool.or_eq_true]
    refine .inr ?_
    split
    · rfl
    · next hs hne =>
      rcases ht.name _ with h0 | ⟨x, hx, hp⟩
      · exact absurd h0 hne
      · refine List.any_eq_true.2 ⟨x, hx, ?_⟩
        cases x with
        | file f => simpa [Area.hasFile, hp] using hn
        | folder d => exact folder hp
  | group g =>
    simp only [Region.has] at hr
    simp only [regionOf, Bool.or_eq_true]
    refine .inr ?_
    split
    · rfl
    · next G hg =>
      simp only [Bool.and_eq_true]
      constructor
      · cases hfs : G.files with
        | none => rfl
        | some fs =>
          obtain ⟨f, hm, hp⟩ := ht.files g n G fs hg hr hfs
          exact List.any_eq_true.2 ⟨f, HashSet.mem_toList.2 hm, by simpa [Area.hasFile, hp] using hn⟩
      · refine List.all_eq_true.2 fun ds hds => ?_
        obtain ⟨d, hd, hp⟩ := ht.under g n G hg hr ds hds
        refine List.any_eq_true.2 ⟨d, hd, ?_⟩
        simp only [Bool.or_eq_true, beq_iff_eq]
        rcases hp with hp | hp
        · exact .inl (.inr hp)
        rcases hp with hp | hp
        · exact .inl (.inl (by simpa using hp))
        · refine .inr ?_
          simp only [Area.meets, Bool.or_eq_true, List.isPrefixOf_iff_prefix]
          by_cases he : c.path = file n
          · exact .inr (he ▸ hp.trans (List.dropLast_prefix _))
          · rcases List.prefix_or_prefix_of_prefix hp (prefix_dropLast hn he) with h | h
            · exact .inr h
            · exact .inl (by simp [Area.hasFolder, h])

/-- **No region of the scope is left out.** This is what `steps_of_given` asks for, for the names whose file is in one of the folders. -/
theorem Homes.region_wide {h : Homes} {c : Scope} {file : Name → Path} {real : Groups} (ht : h.True file real)
    (hf : ∀ d ∈ c.folders, d.isFile = false → ∀ n, d.path ≠ file n) (r : Region) (n : Name) (hn : c.Has (file n)) (hr : r.has real n = true) :
    h.region c r = true :=
  let ⟨d, hd, hp⟩ := hn
  List.any_eq_true.2 ⟨d, hd, regionOf_wide ht (fun n hi => hf d hd hi n) r n hp hr⟩

/-! **Several folders have exactly what one of them has**: each file, each name and each region. So `--in a --in b` lacks nothing of `a` or `b`, and has no more. -/

/-- Of files, -/
theorem Scope.hasFile_iff {c : Scope} {f : String} : c.hasFile f = true ↔ ∃ d ∈ c.folders, d.hasFile f = true := List.any_eq_true
/-- of names, -/
theorem Homes.inScope_iff {h : Homes} {c : Scope} {n : String} : h.inScope c n = true ↔ ∃ d ∈ c.folders, h.inArea d n = true := List.any_eq_true
/-- and of regions. -/
theorem Homes.region_iff {h : Homes} {c : Scope} {r : Region} : h.region c r = true ↔ ∃ d ∈ c.folders, h.regionOf d r = true := List.any_eq_true

/-- **One folder gives what it gave alone.** What a question knows of its scope is in these three. -/
theorem Scope.one {h : Homes} {d : Area} :
    (Scope.of [d]).hasFile = d.hasFile ∧ h.inScope (.of [d]) = h.inArea d ∧ h.region (.of [d]) = h.regionOf d := by
  refine ⟨funext fun _ => ?_, funext fun _ => ?_, funext fun _ => ?_⟩ <;> simp [Scope.of, Scope.hasFile, Homes.inScope, Homes.region]

/-- info: 'Cli.Homes.region_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Homes.region_wide

end Cli
