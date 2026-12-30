module

public import Cli.Uses
import all Cli.Uses

public section

/-! # `mitos checks` passes over no hole that can lead to a change -/

namespace Cli
open Mitos

/-- **A hole that can lead from `n` to a changed name puts the file of `n` among those that may use it**, whether it names the two ends or gives a group.
A hole that can lead to everything is not in this: `usesOf` looks at those by the file. -/
theorem mem_mayUse {inside : Groups} {places : Std.HashMap String String} {seen : Std.HashSet String} {holes : List Hole} {h : Hole} {n d f : String}
    (hh : h ∈ holes) (ha : h.dst ≠ .any) (hd : h.dst.has inside d = true) (hs : d ∈ seen) (hn : h.src.has inside n = true) (hf : places[n]? = some f) :
    f ∈ mayUse inside places seen holes := by
  unfold mayUse
  refine List.mem_flatMap.2 ⟨h, List.mem_filter.2 ⟨hh, ?_⟩, ?_⟩
  · cases e : h.dst with
    | any => exact absurd e ha
    | name m => simp [Region.has, e] at hd; subst hd; simpa using hs
    | group g =>
      simp only [Region.has, e] at hd
      have hg : g ∈ holes.filterMap (groupOf ·.dst) := List.mem_filterMap.2 ⟨h, hh, by simp [e, groupOf]⟩
      simp only [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_filter, List.any_eq_true]
      exact ⟨Std.HashSet.mem_toList.2 (by simpa using hg), d, by simpa using hs, hd⟩
  · have hm : (n, f) ∈ places.toList := by simpa using hf
    cases e : h.src with
    | name m => simp [Region.has, e] at hn; subst hn; simp [Std.HashMap.getD_eq_getD_getElem?, hf]
    | any => exact List.mem_map.2 ⟨(n, f), List.mem_filter.2 ⟨hm, by simp [Region.has]⟩, rfl⟩
    | group g => exact List.mem_map.2 ⟨(n, f), List.mem_filter.2 ⟨hm, by simpa [e] using hn⟩, rfl⟩

end Cli
