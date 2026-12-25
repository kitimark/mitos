module

public import Mitos.Core
public import Models.DeployBinding

public section

/-!
# The DeployBinding extractor

`run` reads a file with the model's own `read`, which takes time linear in the file. It differs from the
model in two places:

- A file that does not hold both words reads as nothing (`holds_words`), and most files are such files. The
  search for the words runs on the file's bytes, before any list of characters is built.
- All entries of a file share one environment and one workload, so `observations` builds these two fields
  once (`observations_eq`). The model builds them again for each entry, and a long name above many items
  would take quadratic time.

`read` recurses once for each line or character at worst. The worker's main thread has a stack of 1 GiB,
the default of Lean's runtime, and a file of 1 MiB uses a small part of it.
-/

namespace DeployBinding

open Models.DeployBinding

/-! ## The words -/

theorem holds_words {s : List Char} (h : Models.DeployBinding.read s ≠ []) :
    "workload".toList <:+: s ∧ "environment".toList <:+: s := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  rcases read_eq hx with ⟨es, hf, -⟩ | hx
  · obtain ⟨l₁, l₂, l₃, body, e, w, hl, he, hw, -⟩ := form?_eq_some hf
    have found : ∀ {l p : Stretch} {lead : String} {word : List Char}, l ∈ lines s →
        scalarAfter lead l = some p → word <:+: lead.toList → word <:+: s := by
      intro l p lead word hl hp hword
      obtain ⟨pre, post, hs, -⟩ :=
        Mitos.Span.text_eq_some.1 (Mitos.mem_lines (List.mem_filter.1 hl).1)
      refine (hword.trans ?_).trans ⟨pre, post, hs.symm⟩
      rw [(scalarAfter_eq_some hp).1]
      exact (List.prefix_append _ _).isInfix
    exact ⟨found (hl ▸ by simp) hw ⟨[], ": ".toList, by decide⟩,
      found (hl ▸ by simp) he ⟨[], ": ".toList, by decide⟩⟩
  · obtain ⟨o, ho, -⟩ := fileGap?_eq_some hx
    obtain ⟨pre, post, hs, -⟩ := findWord_eq_some ho
    refine ⟨?_, pre, post, hs.symm⟩
    unfold fileGap? at hx
    split at hx
    · rename_i hw
      obtain ⟨pre, post, hs, -⟩ := (holdsWord_iff (by decide)).1 hw
      exact ⟨pre, post, hs.symm⟩
    · cases hx

/-! ## The observations -/

/-- The environment and the workload of an entry. A `fileGap` has neither and stands alone. -/
def head : Entry → Stretch × Stretch
  | .workload e w _ | .binding e w _ _ | .itemGap e w _ _ | .entryGap e w _ => (e, w)
  | .fileGap a => (a, a)

/-- The observation of an entry whose environment and workload are the fields `e` and `w`. -/
def observe (e w : Mitos.Field) : Entry → Mitos.Observation
  | .workload _ _ p => { type := "deploy.workload", fields := [e, w, field "program" p] }
  | .binding _ _ k v => { type := "deploy.binding", fields := [e, w, field "key" k, field "service" v] }
  | .itemGap _ _ k a => { type := "deploy.binding-gap", fields := [e, w, field "key" k, field "at" a] }
  | .entryGap _ _ a => { type := "deploy.binding-gap", fields := [e, w, field "at" a] }
  | .fileGap a => { type := "deploy.binding-gap", fields := [field "at" a] }

def observations : List Entry → List Mitos.Observation
  | [] => []
  | x :: xs =>
    let e := field "environment" (head x).1
    let w := field "workload" (head x).2
    (x :: xs).map (observe e w)

theorem observe_eq {a b : Entry}
    (h : a.observation.field? "environment" = b.observation.field? "environment" ∧
      a.observation.field? "workload" = b.observation.field? "workload") :
    observe (field "environment" (head a).1) (field "workload" (head a).2) b = b.observation := by
  cases a <;> cases b <;>
    simp_all [observe, head, Entry.observation, Mitos.Observation.field?, field]

theorem observations_eq (s : List Char) :
    observations (Models.DeployBinding.read s) =
      (Models.DeployBinding.read s).map Entry.observation := by
  have shares := @read_shares s
  cases h : Models.DeployBinding.read s with
  | nil => rfl
  | cons x xs =>
    rw [h] at shares
    exact List.map_congr_left fun y hy => observe_eq (shares (.head _) hy)

/-! ## The extractor -/

def extractor : Mitos.Extractor where
  run s :=
    if s.contains "workload" && s.contains "environment" then
      observations (Models.DeployBinding.read s.toList)
    else []

theorem run_eq (s : String) :
    extractor.run s = (Models.DeployBinding.read s.toList).map Entry.observation := by
  unfold extractor
  simp only [Bool.and_eq_true, String.contains_string_iff, observations_eq]
  split
  · rfl
  · rename_i h
    rw [Classical.not_not.1 fun hr => h (holds_words hr), List.map_nil]

theorem mem_run {s : String} {o : Mitos.Observation} : o ∈ extractor.run s ↔ model.Holds s o := by
  rw [run_eq, holds_iff]

theorem sound : Mitos.SoundWrt model extractor := fun _ _ => mem_run.1

theorem complete : Mitos.CompleteWrt model extractor := fun _ _ => mem_run.2

theorem anchored : Mitos.Anchored model extractor := by
  intro s
  rw [run_eq]
  constructor
  · intro o ho
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    exact ⟨conforms e, read_fields he⟩
  · refine List.pairwise_map.2 ((read_pairwise s.toList).imp fun {a b} h => ?_)
    refine .of_lt fun x hx y hy => ?_
    rw [show model.types = types from rfl, site_observation] at hx hy
    cases hx
    cases hy
    exact h

end DeployBinding
