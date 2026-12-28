module

public import Mitos.Core
public import Models.GoMod

public section

open Mitos Models.GoMod

namespace GoMod

private structure Scan where
  mode : Mode
  reversed : List Observation

private def scanLine (scan : Scan) (line : Nat × List Char) : Scan :=
  match scan.mode.step line with
  | (next, reading) =>
    { mode := next, reversed := (reading.entry?.map Entry.observation).toList ++ scan.reversed }

def extractor : Extractor where
  run s :=
    ((lines s.toList).foldl scanLine { mode := .top, reversed := [] }).reversed.reverse

private theorem foldl_scanLine (ls : List (Nat × List Char)) (scan : Scan) :
    (ls.foldl scanLine scan).reversed =
      (((readingsFrom scan.mode ls).filterMap fun r => r.2.entry?).map Entry.observation).reverse ++
        scan.reversed := by
  induction ls generalizing scan with
  | nil => rfl
  | cons line rest ih =>
    rw [List.foldl_cons, ih]
    unfold scanLine
    rw [readingsFrom]
    rcases scan.mode.step line with ⟨next, reading⟩
    cases h : reading.entry? with
    | none =>
      simp only [h, Option.map_none, Option.toList_none, List.nil_append,
        List.filterMap_cons_none]
    | some entry =>
      simp only [h, Option.map_some, Option.toList_some, List.cons_append, List.nil_append,
        Option.some.injEq, List.filterMap_cons_some, List.map_cons, List.reverse_cons,
        List.append_assoc]

theorem run_eq (s : String) : extractor.run s = observations s := by
  simp only [extractor, foldl_scanLine, List.append_nil, List.reverse_reverse, observations,
    entries,
    readings]

theorem inFileOrder (s : String) : (extractor.run s).Pairwise (Before model.types) := by
  rw [run_eq, observations, List.pairwise_map]
  refine (entries_pairwise s).imp fun {a b} h => Before.of_lt fun x hx y hy => ?_
  cases Option.some.inj ((site_observation a).symm.trans hx)
  cases Option.some.inj ((site_observation b).symm.trans hy)
  exact h

theorem sound : SoundWrt model extractor := by
  intro s o ho
  rw [run_eq] at ho
  exact ho

theorem anchored : Anchored model extractor := by
  refine fun s => ⟨fun o ho => ?_, inFileOrder s⟩
  rw [run_eq] at ho
  obtain ⟨entry, -, rfl⟩ := List.mem_map.1 ho
  exact ⟨conforms entry, observations_read ho⟩

theorem complete : CompleteWrt model extractor := by
  intro s o ho
  rw [run_eq]
  exact ho

end GoMod
