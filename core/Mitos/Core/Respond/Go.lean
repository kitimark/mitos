module

public import Mitos.Core.Respond.View
public import Mitos.Core.Spec.Rules.Go

@[expose] public section

/-!
# The view that ships

It answers dependencies alone. The questions of a trace get their rules in #1364 and #1365.
-/

namespace Mitos.Rules

open Run (Placed)

theorem extend_length {ps : List Placed} {steps : List Step} {c d : List Placed}
    (h : d ∈ extend ps steps c) : d.length = c.length + steps.length := by
  induction steps generalizing c with
  | nil => simp_all [extend]
  | cons st rest ih =>
    simp only [extend, List.mem_flatMap] at h
    obtain ⟨p, -, hp⟩ := h
    have := ih hp
    simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega

/-- A provider ends the support of its answer, and is not the reference itself. -/
theorem dependency_ends {T : Table} (hT : T.Ok) {ps : List Placed} {s : Placed} {d : Derivation}
    (h : d ∈ derivations T ps .dependency s) :
    ∃ i, d.value = .occurrence i ∧ (ids d.chain).tail.getLast? = some i := by
  obtain ⟨-, hr, hc⟩ := mem_derivations.1 h
  obtain ⟨hv, hl⟩ := hT.dependency_value _ hr
  have hn : 2 ≤ d.chain.length := by
    cases hs : d.rule.steps with
    | nil => simp [hs] at hl
    | cons st rest =>
      simp only [chainsAt, hs] at hc
      split at hc
      · have := extend_length hc
        simp only [hs, List.length_cons, List.length_nil] at this hl
        omega
      · simp at hc
  simp only [Derivation.value, hv, lastOccurrence]
  match d.chain, hn with
  | a :: b :: r, _ => exact ⟨_, rfl, by simp [ids, List.getLast?_cons]⟩

end Mitos.Rules

namespace Mitos.Respond

open Run (Placed)
open Query (Topic InEnv)
open Rules (derivations)

/-- A view that is about dependencies alone owes nothing for a trace. -/
theorem View.Ok.of_dependencies {v : View} {s : Snapshot} (table : (v.table s).Ok)
    (none : ∀ q, q ≠ .dependency → (v.table s).rules q = [] ∧ (v.table s).debts q = [] ∧
      ∀ p, (v.table s).asks q p = false)
    (rests : (v.table s).restsOn .dependency = [])
    (subjects : ∀ p, (v.table s).asks .dependency p = true →
      p.gap = false ∧ p.obs.type ∈ v.needs)
    (needs : ∀ st ∈ ((v.table s).paths .dependency).flatten ++
      ((v.table s).debts .dependency).flatMap (·.ways.flatten),
      ∀ ty ∈ st.types ++ st.gaps, ty ∈ v.needs) : v.Ok s := by
  have only {t env q} (hq : q ∈ question t env) (ht : t ≠ .dependency) : q ≠ .dependency := by
    cases t <;> cases env <;> simp_all [question] <;> subst hq <;> simp
  have no {S t env p d} (ht : t ≠ .dependency) (h : Gives (v.table s) S t env p d) : False := by
    obtain ⟨q, hq, hd⟩ := h
    simp [derivations, (none q (only hq ht)).2.2] at hd
  have dep {env q} (hq : q ∈ question .dependency env) : q = .dependency := by
    simpa [question, eq_comm] using hq
  have silent {q} (hq : q ≠ .dependency) (h : ∃ p, (v.table s).asks q p = true) : False := by
    obtain ⟨p, h⟩ := h
    simp [(none q hq).2.2] at h
  refine
    { table
      subjects := fun t e q hq p h => ?_
      sites := fun t e ht q hq p h => (silent (only hq ht) ⟨p, h⟩).elim
      needs := fun q => by
        by_cases h : q = .dependency
        · subst h; exact needs
        · simp [Rules.Table.paths, (none q h).1, (none q h).2.1]
      rests := fun t e q hq h q' => ?_
      debts := fun e => ⟨by simp [(none .registrations nofun).2.1], fun q _ => by
        simp [(none .definitions nofun).2.1]⟩
      values := fun S _ t e p d h => ?_
      named := fun S _ t e p d ht h => (no (by rintro rfl; cases ht) h).elim
      program := fun S _ p d d' i x x' h => (no (by simp) h).elim
      contract := fun S _ p d h => (no (by simp) h).elim
      definition := fun S _ p d h => (no (by simp) h).elim
      source := fun S _ e p d g n h => (no (by simp) h).elim }
  all_goals by_cases ht : t = .dependency
  · subst ht; cases dep hq; exact subjects p h
  · exact (silent (only hq ht) ⟨p, h⟩).elim
  · subst ht; cases dep hq; simp [rests, Topic.restsOn]
  · exact (silent (only hq ht) h).elim
  · subst ht
    obtain ⟨q, hq, hd⟩ := h
    cases dep hq
    obtain ⟨i, hi, hl⟩ := Rules.dependency_ends table hd
    simp [hi, hl, Topic.takes, InEnv, Query.Value.In]
  · exact (no ht h).elim

/-- The rules of `Rules.Go`. -/
def Go.view : View where
  table _ := Rules.Go.table
  needs   := ["go.requirement", "go.import", "go.env-read", "gha.uses", "go.module"]

theorem Go.view_ok (s : Snapshot) : Go.view.Ok s := by
  refine .of_dependencies Rules.Go.table_ok (fun q hq => ?_) rfl (fun p h => ?_) ?_
  · cases q <;> first | exact absurd rfl hq | exact ⟨rfl, rfl, fun _ => rfl⟩
  · simp only [Go.view, Rules.Go.table, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1.2, ?_⟩
    have := h.2
    simp only [List.contains_eq_mem, decide_eq_true_eq] at this
    exact List.mem_append_left ["go.module"] this
  · simp only [Go.view]; decide

end Mitos.Respond
