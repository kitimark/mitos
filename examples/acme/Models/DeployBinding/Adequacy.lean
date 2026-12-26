module

public import Mitos.Core
public import Models.FieldGrouping
public import Models.GoldenExact
public import Models.DeployBinding
public import Models.DeployBinding.Examples

@[expose] public section

namespace Models.DeployBinding

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations :=
  exact_of_computed
    (fun s => (read s.toList).map Entry.observation)
    (fun _ _ => holds_iff)
    (by
      repeat' refine List.forall_mem_cons.2 ⟨?_, ?_⟩
      all_goals decide +kernel)

/-- Two occurrences in one golden file, for a field that all entries of a file share. -/
theorem grouped_of_shared {t : Mitos.ObsType} {sh : Mitos.Shape} {n : String} {g : Mitos.GoldenFile}
    {a b : Mitos.Observation} (hn : n = "environment" ∨ n = "workload")
    (hg : g ∈ model.examples.golden) (ha : a ∈ g.observations) (hb : b ∈ g.observations)
    (hat : a.type = t.name) (hbt : b.type = t.name) (han : a.names = sh.fields)
    (hbn : b.names = sh.fields)
    (h : (a.field? t.site).map (·.span.start) ≠ (b.field? t.site).map (·.span.start)) :
    Mitos.Grouped model model.examples t sh n := by
  refine .inl ⟨g, hg, a, ha, b, hb, fun e => h (by rw [e]), hat, hbt, han, hbn, .inr ?_⟩
  rintro s _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ - - - -
  rcases hn with rfl | rfl
  · exact (read_shares hx hy).1
  · exact (read_shares hx hy).2

/-- A file has at most one program. -/
theorem workload_once {s : String} {a b : Mitos.Observation} (ha : model.Holds s a)
    (hb : model.Holds s b) (hat : a.type = "deploy.workload") (hbt : b.type = "deploy.workload") :
    a = b := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  cases x <;> simp [Entry.observation] at hat
  cases y <;> simp [Entry.observation] at hbt
  obtain ⟨_, _, _, hl, he, hw, hp⟩ := workload_lines hx
  obtain ⟨_, _, _, hl', he', hw', hp'⟩ := workload_lines hy
  cases hl.symm.trans hl'
  cases he.symm.trans he'
  cases hw.symm.trans hw'
  cases hp.symm.trans hp'
  rfl

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by decide +kernel
  read := by
    intro g hg o ho
    obtain ⟨e, he, rfl⟩ := (exact g hg o).2 ho
    exact read_fields he
  conforms := by
    rintro s o ⟨e, -, rfl⟩
    exact conforms e
  siteUnique := by
    rintro s a b ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ - h
    simp only [model, site_observation, Option.map_some, Option.some.injEq] at h
    rw [read_unique he he' h]
  shown := by decide +kernel
  grouped := by
    intro t ht sh hsh n hn hne
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
    · exact .inr fun s a b ha hb hat hbt => workload_once ha hb hat hbt
    · cases hsh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      have hg : twoBindings ∈ model.examples.golden := by simp [model.examples]
      rcases hn with rfl | rfl | rfl | rfl
      · exact grouped_of_shared (.inl rfl) hg (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
          (by decide : some 58 ≠ some 99)
      · exact grouped_of_shared (.inr rfl) hg (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
          (by decide : some 58 ≠ some 99)
      · exact absurd rfl hne
      · exact grouped_of_starts hg (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
          (by decide : some 83 ≠ some 123)
    · have hi : itemGaps ∈ model.examples.golden := by simp [model.examples]
      have he : entryGaps ∈ model.examples.golden := by simp [model.examples]
      rcases hsh with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      · rcases hn with rfl | rfl | rfl | rfl
        · exact grouped_of_shared (.inl rfl) hi (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
            (by decide : some 64 ≠ some 99)
        · exact grouped_of_shared (.inr rfl) hi (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
            (by decide : some 64 ≠ some 99)
        · exact grouped_of_starts hi (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
            (by decide : some 58 ≠ some 93)
        · exact absurd rfl hne
      · rcases hn with rfl | rfl | rfl
        · exact grouped_of_shared (.inl rfl) he (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
            (by decide : some 43 ≠ some 55)
        · exact grouped_of_shared (.inr rfl) he (.head _) (.tail _ (.head _)) rfl rfl rfl rfl
            (by decide : some 43 ≠ some 55)
        · exact absurd rfl hne
      · exact absurd hn hne
  told_apart := by decide +kernel

end Models.DeployBinding
