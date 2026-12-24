module

public import Mitos.Core
public import Models.LeanImport

public section

/-!
# The LeanImport plugin

`run` reads the characters of the file with the model's own reader, `Models.LeanImport.entries`, and
gives the observation of each entry: the imports in file order and then the header, or one gap. The
reader is an executable definition, so the plugin has no second one.

`sound` and `complete` are the definition of `Models.LeanImport.model.Holds`. `anchored` puts together
what the model proves of its entries:

- `entries_spec`: an entry has a shape that Lean allows, and the entries start one after the other;
- `conforms`: an entry of such a shape has a declared type and shape;
- `entries_read`: every field reads its text in the file;
- `site_observation`: the site of an observation is the site of its entry.
-/

namespace LeanImport

open Models.LeanImport

def extractor : Mitos.Extractor where
  run s := (entries s.toList).map Entry.observation

theorem mem_run {s : String} {o : Mitos.Observation} : o ∈ extractor.run s ↔ model.Holds s o := by
  simp only [extractor, model, List.mem_map, eq_comm]

theorem sound : Mitos.SoundWrt model extractor := fun _ _ => mem_run.1

theorem complete : Mitos.CompleteWrt model extractor := fun _ _ => mem_run.2

theorem anchored : Mitos.Anchored model extractor := by
  intro s
  obtain ⟨spec, sorted⟩ := entries_spec (s := s.toList)
  refine ⟨fun o ho => ?_, List.pairwise_map.2 (sorted.imp_of_mem fun {a b} ha hb hab => ?_)⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    exact ⟨conforms (spec e he).1, entries_read he⟩
  · refine .of_lt fun x hx y hy => ?_
    cases (site_observation (spec a ha).1).symm.trans hx
    cases (site_observation (spec b hb).1).symm.trans hy
    exact hab

end LeanImport
