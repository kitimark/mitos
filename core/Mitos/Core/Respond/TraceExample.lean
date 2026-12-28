module

public import Mitos.Core.Respond.View
public import Mitos.Core.Spec.Rules.Examples

@[expose] public section

/-!
# A view with a trace

The invented trace table of the rules meets `View.Ok`, so the examples can give each
topic by hand. The table of a real trace is in `Respond.Trace`. The invented one can be asked about an
unsupported form, which `View.Ok` refuses, so the view here takes that away.
-/

namespace Mitos.Respond.Examples

open Run (Placed)
open Query (Topic InEnv)
open Rules Rules.Examples

def traceView : View where
  table _ := { trace with asks := fun q p => trace.asks q p && !p.gap }
  needs := ["call", "client", "import", "wire", "rpc", "registration", "handler", "workload",
    "binding", "connection", "binding.unsupported", "registration.unsupported"]
  clients _ := [plain { types := ["import"] },
    plain { types := ["wire"], ok := fun c p => Has p "package" (field c 0 "package") }]

theorem gives_iff {s : Snapshot} {S : Scan} {t : Topic} {env : Option String} {p : Placed}
    {d : Derivation} : Gives (traceView.table s) S t env p d ↔ ∃ q ∈ question t env,
      (trace.asks q p && !p.gap) = true ∧ d.rule ∈ trace.rules q ∧
        d.chain ∈ chainsAt S.placed d.rule.steps p := by
  simp only [Gives, mem_derivations, traceView]

theorem traceView_ok (s : Snapshot) : traceView.Ok s where
  table := { trace_ok with
    dependency_ident := fun p h => by simp [traceView, trace] at h }
  subjects t env q hq p h := by
    cases t <;> cases env <;> simp [question] at hq <;> subst hq <;>
      simp_all [traceView, trace]
  sites t env ht q hq p h := by
    cases t <;> cases env <;> simp [question] at hq ht <;> subst hq <;>
      simp_all [traceView, trace]
  needs q := by
    cases q <;> simp [traceView, trace, Table.paths, regDebt, defDebt, regSteps, opSteps, destSteps,
      sourceSteps, callStep, clientStep, importStep, wireStep, rpcStep, regStep, handlerStep,
      workloadStep, bindingStep, connectionStep, plain]
  clients := by simp [traceView, plain]
  rests t env q hq h q' := by
    cases t <;> cases env <;> simp [question] at hq <;> subst hq <;>
      simp [traceView, trace, Topic.restsOn, question] at h ⊢ <;> grind
  debts env := by
    refine ⟨by simp [traceView, trace], fun q hq => ?_⟩
    cases env <;> simp [question] at hq
    subst hq
    simp [traceView, trace]
  values S _ t env p d h := by
    obtain ⟨q, hq, -, hr, hc⟩ := gives_iff.1 h
    obtain ⟨r, c⟩ := d
    cases t <;> cases env <;> simp [question] at hq <;> subst hq <;> simp [trace] at hr <;>
      subst hr <;> simp only [Derivation.value, Topic.takes, InEnv, Query.Value.In, true_and, and_self]
    all_goals
      simp only [regSteps, opSteps, List.cons_append, List.nil_append, mem_chainsAt, mem_extend_cons,
        mem_extend_nil] at hc
      obtain ⟨-, a, -, -, b, -, -, x, -, -, y, -, -, z, -, -, rfl⟩ := hc
      simp [ids]
  named S _ t e p d ht h := by
    obtain ⟨q, hq, -, hr, hc⟩ := gives_iff.1 h
    obtain ⟨r, c⟩ := d
    have env {c : List Placed} {f g : List Placed → Placed → Bool} {w : Placed}
        (h : (workloadStep e f g).takes c w = true) : envOf? w = some e := by
      simp only [Step.takes, workloadStep, plain, Has, Bool.and_eq_true] at h
      simp_all [envOf?]
    cases t <;> simp [question, Topic.takesEnv] at hq ht <;> subst hq <;> simp [trace] at hr <;>
      subst hr <;> simp only [sourceSteps, destSteps, List.cons_append, List.nil_append, mem_chainsAt,
        mem_extend_cons] at hc
    all_goals
      obtain ⟨-, a, -, -, b, -, -, x, hx, hw, -⟩ := hc
      exact ⟨by simp, x, hx, env hw⟩
  program S _ p d d' i x x' h h' hv hv' := by
    obtain ⟨q, hq, -, hr, -⟩ := gives_iff.1 h
    obtain ⟨q', hq', -, hr', -⟩ := gives_iff.1 h'
    simp [question] at hq hq'
    subst hq hq'
    simp [trace] at hr hr'
    simp [Derivation.value, hr] at hv
    simp [Derivation.value, hr'] at hv'
    rw [← hv.2, ← hv'.2]
  contract S _ p d h := by
    obtain ⟨q, hq, ha, hr, hc⟩ := gives_iff.1 h
    obtain ⟨r, c⟩ := d
    simp only [question, Option.mem_def, Option.some.injEq] at hq
    subst hq
    simp only [trace, List.mem_singleton] at hr
    subst hr
    simp only [opSteps, List.cons_append, List.nil_append, mem_chainsAt, mem_extend_cons,
      mem_extend_nil] at hc
    obtain ⟨h0, c1, m1, h1, c2, m2, h2, c3, m3, h3, c4, -, -, rfl⟩ := hc
    refine ⟨⟨_, [p, c1, c2, c3]⟩, gives_iff.2 ⟨.operation, rfl, ha, List.mem_singleton_self _, ?_⟩, rfl⟩
    simp only [opSteps, mem_chainsAt, mem_extend_cons, mem_extend_nil]
    exact ⟨h0, c1, m1, h1, c2, m2, h2, c3, m3, h3, rfl⟩
  definition S _ p d h := by
    obtain ⟨q, hq, ha, hr, hc⟩ := gives_iff.1 h
    obtain ⟨r, c⟩ := d
    simp only [question, Option.mem_def, Option.some.injEq] at hq
    subst hq
    simp only [trace, List.mem_singleton] at hr
    subst hr
    simp only [regSteps, opSteps, List.cons_append, List.nil_append, mem_chainsAt, mem_extend_cons,
      mem_extend_nil] at hc
    obtain ⟨h0, c1, m1, h1, c2, m2, h2, c3, m3, h3, c4, m4, h4, c5, m5, h5, c6, -, -, rfl⟩ := hc
    refine ⟨⟨_, [p, c1, c2, c3, c4, c5]⟩, c4.id, none,
      gives_iff.2 ⟨.registrations, rfl, ha, List.mem_singleton_self _, ?_⟩, rfl, by simp [ids]⟩
    simp only [regSteps, opSteps, List.cons_append, List.nil_append, mem_chainsAt, mem_extend_cons,
      mem_extend_nil]
    exact ⟨h0, c1, m1, h1, c2, m2, h2, c3, m3, h3, c4, m4, h4, c5, m5, h5, rfl⟩
  source S _ env p d g n h hv := by
    obtain ⟨q, hq, ha, hr, hc⟩ := gives_iff.1 h
    obtain ⟨r, c⟩ := d
    cases env with
    | none => simp [question] at hq
    | some e =>
    simp only [question, Option.map_some, Option.mem_def, Option.some.injEq] at hq
    subst hq
    simp only [trace, List.mem_singleton] at hr
    subst hr
    simp only [sourceSteps, destSteps, List.cons_append, List.nil_append, mem_chainsAt,
      mem_extend_cons, mem_extend_nil] at hc
    obtain ⟨h0, c1, m1, h1, c2, m2, h2, c3, m3, h3, c4, m4, h4, c5, m5, h5, c6, m6, h6, c7, m7, h7,
      c8, m8, h8, c9, m9, h9, c10, m10, h10, rfl⟩ := hc
    simp only [Derivation.value, Value.source.injEq] at hv
    have r8 : (regStep).takes [p, c1, c6, c7] c8 = true := by
      simp only [Step.takes, regStep, Bool.and_eq_true] at h8 ⊢
      exact ⟨⟨⟨h8.1.1.1, trivial⟩, h8.1.2⟩, h8.2⟩
    have hd : [p, c1, c6, c7, c8, c9, c10] ∈ chainsAt S.placed (regSteps ++ [handlerStep 4]) p := by
      simp only [regSteps, opSteps, List.cons_append, List.nil_append, mem_chainsAt, mem_extend_cons,
        mem_extend_nil]
      exact ⟨h0, c1, m1, h1, c6, m6, h6, c7, m7, h7, c8, m8, r8, c9, m9, h9, c10, m10, h10, rfl⟩
    have hg : [p, c1, c6, c7, c8, c9] ∈ chainsAt S.placed regSteps p := by
      simp only [regSteps, opSteps, List.cons_append, List.nil_append, mem_chainsAt, mem_extend_cons,
        mem_extend_nil]
      exact ⟨h0, c1, m1, h1, c6, m6, h6, c7, m7, h7, c8, m8, r8, c9, m9, h9, rfl⟩
    have ht : [p, c1, c2, c3, c4] ∈ chainsAt S.placed (destSteps e) p := by
      simp only [destSteps, mem_chainsAt, mem_extend_cons, mem_extend_nil]
      exact ⟨h0, c1, m1, h1, c2, m2, h2, c3, m3, h3, c4, m4, h4, rfl⟩
    refine ⟨⟨⟨_, _⟩, gives_iff.2 ⟨.definitions, rfl, ha, List.mem_singleton_self _, hd⟩, ?_⟩,
      ⟨⟨_, _⟩, c8.id, none, gives_iff.2 ⟨.registrations, rfl, ha, List.mem_singleton_self _, hg⟩, rfl,
        by simp [ids], by simp⟩,
      ⟨_, _⟩, gives_iff.2 ⟨.destination e, rfl, ha, List.mem_singleton_self _, ht⟩, by simp [ids]⟩
    simp only [Derivation.value, ← hv.2]
    rfl

end Mitos.Respond.Examples
