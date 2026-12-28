module

public import Mitos.Core.Respond.View
public import Mitos.Core.Spec.Rules.Source.Theorems

@[expose] public section

/-!
# The view of a gRPC trace

`Rules.Source.table` answers the questions of a trace. What the rules are given beside the observations
comes from the snapshot alone (`Trace.inputs`): the paths of its `go.mod` files, and what a person read of
its pins. `Trace.view_ok` proves what `View.Ok` asks for, and it holds whatever the inputs are.

This view answers no dependency, and `Go.view` answers no trace. So a scan that did not look for a type of
the trace is refused for a trace alone (`Covered`).
-/

namespace Mitos.Respond

open Rules
open Run (Placed)
open Query (Topic InEnv)

namespace Trace

/-- Every `go.mod` of the scan. One that was left out or not read has a folder of its own too. -/
def mods (s : Snapshot) : List Grpc.ModFile :=
  (s.files.filter fun f => (LeanImport.segments f.path.toList).getLast? == some "go.mod".toList).map
    fun f => ⟨f.repo, f.path⟩

/-- What a person read of the pinned commits. The first row counts, and a scan writes no second one. -/
def reviewed (s : Snapshot) : Grpc.Inputs where
  mods    := mods s
  release m := ((s.repo? m.repo).bind (·.releases.find? (·.path == m.path))).map (·.version)
  outside m target :=
    ((s.repo? m.repo).bind (·.outside.find? fun o => o.path == m.path && o.target == target)).map
      fun o => ⟨o.repo, o.mod⟩

/-- What the rules are given beside the observations. -/
def inputs (s : Snapshot) : Grpc.Inputs := (reviewed s).withLines s.placed

/-- The view for some inputs. What a view owes does not depend on them. -/
def over (I : Snapshot → Grpc.Inputs) : View where
  table s := Source.table (I s)
  needs   := ["grpc.client-call", "grpc.raw-call", "go.import", "go.module", "go.requirement",
    "go.replace", "grpc.stub-method", "grpc.stub-gap", "grpc.registration", "grpc.registration-gap",
    "grpc.stub-service", "grpc.handler", "grpc.handler-gap", "go.method", "proto.rpc", "proto.rpc-gap",
    "grpc.connection", "grpc.connection-gap", "go.main", "deploy.workload", "deploy.binding",
    "deploy.binding-gap"]
  clients s := (I s).toClient

def view : View := over inputs

/-! ## What the view owes -/

variable (I : Snapshot → Grpc.Inputs) (s : Snapshot)

theorem subjects : ∀ t env, ∀ q ∈ question t env, ∀ p, ((over I).table s).asks q p = true →
    p.gap = false ∧ p.obs.type ∈ (over I).needs := by
  intro t env q hq p h
  cases t <;> cases env <;> simp [question] at hq <;> subst hq <;>
    simp [over, Source.table, Binding.table, Grpc.table, Grpc.callTypes] at h ⊢ <;> grind

theorem sites : ∀ t env, t ≠ .dependency → ∀ q ∈ question t env, ∀ p,
    ((over I).table s).asks q p = true → ((over I).table s).asks .operation p = true := by
  intro t env ht q hq p h
  cases t <;> cases env <;> simp [question] at hq ht <;> subst hq <;> exact h

theorem rests : ∀ t env, ∀ q ∈ question t env, (∃ p, ((over I).table s).asks q p = true) →
    ∀ q', q' ∈ ((over I).table s).restsOn q ↔
      ∃ t' ∈ t.restsOn, t' ≠ .registrations ∧ t' ≠ .definitions ∧ question t' env = some q' := by
  intro t env q hq h q'
  cases t <;> cases env <;> simp [question] at hq <;> subst hq <;>
      simp [over, Source.table, Binding.table, Grpc.table, Topic.restsOn, question] at h ⊢ <;> grind

theorem debts : ∀ env, ((over I).table s).debts .registrations ⊆ ((over I).table s).debts .definitions ∧
    ∀ q ∈ question .source env, ((over I).table s).debts .definitions ⊆ ((over I).table s).debts q := by
  intro env
  refine ⟨by simp [over, Source.table, Binding.table, Grpc.table], fun q hq => ?_⟩
  cases env <;> simp [question] at hq
  subst hq
  exact List.subset_append_left ..

theorem source_values : ∀ S : Scan, ∀ env p d, Gives ((over I).table s) S .source env p d →
    Topic.source.takes d.value = true ∧ InEnv env d.value ∧ Query.Value.In (ids d.chain) d.value := by
  intro S env p d ⟨q, hq, h⟩
  cases env <;> simp [question] at hq
  subst hq
  obtain ⟨g, n, hv, -⟩ := Source.source_agrees h
  simp [hv, Topic.takes, InEnv, Query.Value.In]

theorem source_named : ∀ S : Scan, ∀ e p d, Gives ((over I).table s) S .source (some e) p d →
    e ∈ d.rule.param ∧ ∃ x ∈ S.placed, envOf? x = some e := by
  intro S e p d ⟨q, hq, h⟩
  simp [question] at hq
  subst hq
  obtain ⟨v,w',n,a,m,w,b,t,via,g,r,via',x,g',a',m',h,via'',p',hr,hc,h1,h2,h3⟩ := Source.mem_source.1 h
  exact ⟨by simp [hr, Source.sourceRule], t, h1.target.mem.1, h1.target.env⟩

theorem source : ∀ S : Scan, ∀ env p d g n, Gives ((over I).table s) S .source env p d →
    d.value = .source g n →
    (∃ d', Gives ((over I).table s) S .definitions none p d' ∧ d'.value = .definition n) ∧
    (∃ d' i x, Gives ((over I).table s) S .registrations none p d' ∧ d'.value = .registration i x ∧
      i ∈ ids d.chain ∧ ∀ y ∈ x, y = g) ∧
    ∃ d', Gives ((over I).table s) S .destination env p d' ∧ ids d'.chain ⊆ ids d.chain := by
  intro S env p d g n ⟨q, hq, h⟩ hv
  cases env <;> simp [question] at hq
  subst hq
  obtain ⟨g', n', hv', ⟨d1, h1, h1', -⟩, -, ⟨d2, h2, r, hr, h2'⟩, d3, h3, h3'⟩ :=
    Source.source_agrees h
  rw [hv] at hv'
  cases hv'
  exact ⟨⟨d3, ⟨_, rfl, h3⟩, h3'⟩, ⟨d2, r.id, none, ⟨_, rfl, h2⟩, h2', List.mem_map_of_mem hr, by simp⟩,
    d1, ⟨_, rfl, h1⟩, (h1'.sublist.map _).subset⟩

set_option maxRecDepth 20000 in
theorem needs : ∀ q, ∀ st ∈ (((over I).table s).paths q).flatten ++
      (((over I).table s).debts q).flatMap (·.ways.flatten),
    ∀ ty ∈ st.types ++ st.gaps, ty ∈ (over I).needs := by
  intro q
  cases q <;> simp [over, Source.table, Binding.table, Grpc.table, Table.paths, Grpc.ways,
    Grpc.Way.size, Source.sourceRule, Source.toTarget, Source.toBinding, Source.server,
    Source.placeDebt, Source.serverDebt, Source.libraryDebt, Source.callStep, Source.targetStep,
    Source.programStep, Binding.destinationRule, Binding.bindDebt, Binding.programDebt,
    Binding.otherDebt, Binding.toWorkload, Binding.toModule, Binding.callStep,
    Binding.connectionStep, Binding.mainStep, Binding.moduleStep, Binding.workloadStep,
    Binding.bindingStep, Binding.anyBindingStep, Binding.anyProgramStep, Binding.otherStep,
    Grpc.Inputs.operationRule, Grpc.Inputs.contractRule, Grpc.Inputs.registrationRule,
    Grpc.Inputs.definitionRule, Grpc.Inputs.regDebt, Grpc.Inputs.defDebt, Grpc.Inputs.contractDebt,
    Grpc.Inputs.toOperation, Grpc.Inputs.toRegistration, Grpc.Inputs.toDefinition,
    Grpc.Inputs.operation, Grpc.Inputs.registration, Grpc.Inputs.definition, Grpc.Inputs.serviceOf,
    Grpc.Inputs.link, Grpc.Inputs.between, Grpc.Inputs.arrive, Grpc.callStep, Grpc.importStep,
    Grpc.Inputs.lineStep, Grpc.Inputs.moduleStep, Grpc.stubMethod, Grpc.stubService, Grpc.regStep,
    Grpc.sameOperation, Grpc.handlerStep, Grpc.method, Grpc.rpcStep, Grpc.step, Grpc.callTypes]

theorem clients : ∀ st ∈ (over I).clients s, ∀ ty ∈ st.types, ty ∈ (over I).needs := by
  simp [over, Grpc.Inputs.toClient, Grpc.Inputs.lineStep, Grpc.Inputs.moduleStep, Grpc.step]

/-- The first four questions have the rules of `Grpc.table`. -/
theorem toG {S : Scan} {q p d} (h1 : ∀ env, q ≠ .source env) (h2 : ∀ env, q ≠ .destination env) :
    d ∈ derivations ((over I).table s) S.placed q p ↔ d ∈ derivations (Grpc.table (I s)) S.placed q p := by
  have a := (Source.table_binding (I := I s) (S := S) (s := p) h1).1
  have b := (Binding.table_grpc (I := I s) (S := S) (s := p) h2).1
  show d ∈ derivations (Source.table (I s)) S.placed q p ↔ _
  rw [a, b]

theorem contract : ∀ S : Scan, ∀ p d, Gives ((over I).table s) S .contract none p d →
    ∃ d', Gives ((over I).table s) S .operation none p d' ∧ d'.value = d.value := by
  rintro S p d ⟨q, hq, h⟩
  simp [question] at hq; subst hq
  rw [toG I s (by simp) (by simp)] at h
  obtain ⟨via, g, o, x, h1, h2, -, h4⟩ := Grpc.contract_iff.1 ⟨d, h, rfl⟩
  obtain ⟨d', h5, h6⟩ :=
    (Grpc.operation_iff (I := I s) (ps := S.placed) (s := p) (x := d.value)).2 (by grind)
  exact ⟨d', ⟨_, rfl, (toG I s (by simp) (by simp)).2 h5⟩, h6⟩

theorem definition : ∀ S : Scan, ∀ p d, Gives ((over I).table s) S .definitions none p d →
    ∃ d' i x, Gives ((over I).table s) S .registrations none p d' ∧ d'.value = .registration i x ∧
      i ∈ ids d.chain := by
  rintro S p d ⟨q, hq, h⟩
  simp [question] at hq; subst hq
  rw [toG I s (by simp) (by simp)] at h
  obtain ⟨v,w,via,g,r,via',x,g',h',via'',p',hr,hc,h1,h2⟩ := Grpc.mem_definitions.1 h
  obtain ⟨d', h5, h6⟩ := (Grpc.registrations_iff (I := I s) (ps := S.placed) (s := p)).2
    ⟨v, via, g, r, via', x, g', h1, rfl⟩
  exact ⟨d', _, _, ⟨_, rfl, (toG I s (by simp) (by simp)).2 h5⟩, h6, by simp [hc, ids]⟩

/-- The rules name the registration alone, never its program. -/
theorem program : ∀ S : Scan, ∀ p d i x, Gives ((over I).table s) S .registrations none p d →
    d.value = .registration i x → x = none := by
  rintro S p d i x ⟨q, hq, h⟩ hv
  simp [question] at hq; subst hq
  rw [toG I s (by simp) (by simp)] at h
  obtain ⟨v, via, g, r, via', y, g', h1, h2⟩ := Grpc.registrations_iff.1 ⟨d, h, hv⟩
  simp_all

/-- The question of a target has those of `Binding.table`. -/
theorem toB {S : Scan} {e p d} :
    d ∈ derivations ((over I).table s) S.placed (.destination e) p ↔
      d ∈ derivations (Binding.table (I s)) S.placed (.destination e) p := by
  have a := (Source.table_binding (I := I s) (S := S) (s := p) (q := .destination e) (by simp)).1
  show d ∈ derivations (Source.table (I s)) S.placed _ p ↔ _
  rw [a]

theorem values : ∀ S : Scan, ∀ t env p d, Gives ((over I).table s) S t env p d →
    t.takes d.value = true ∧ InEnv env d.value ∧ Query.Value.In (ids d.chain) d.value := by
  intro S t env p d h
  cases t with
  | dependency =>
    obtain ⟨q, hq, h⟩ := h
    simp [question] at hq; subst hq
    simp [over, derivations, Source.table, Binding.table, Grpc.table] at h
  | source => exact source_values I s S env p d h
  | destination =>
    obtain ⟨q, hq, h⟩ := h
    cases env with
    | none => simp [question] at hq
    | some e =>
      simp [question] at hq
      subst hq
      obtain ⟨-, ⟨x, hv⟩, -⟩ := Binding.destination_named ((toB I s).1 h)
      simp [hv, Topic.takes, InEnv, Query.Value.In]
  | operation =>
    obtain ⟨q, hq, h⟩ := h
    have : q = .operation := by simpa [question, eq_comm] using hq
    subst this
    rw [toG I s (by simp) (by simp)] at h
    have := (Grpc.operation_iff (I := I s) (ps := S.placed) (s := p) (x := d.value)).1 ⟨d, h, rfl⟩
    grind [Topic.takes, InEnv, Query.Value.In]
  | contract =>
    obtain ⟨q, hq, h⟩ := h
    have : q = .contract := by simpa [question, eq_comm] using hq
    subst this
    rw [toG I s (by simp) (by simp)] at h
    have := (Grpc.contract_iff (I := I s) (ps := S.placed) (s := p) (x := d.value)).1 ⟨d, h, rfl⟩
    grind [Topic.takes, InEnv, Query.Value.In]
  | definitions =>
    obtain ⟨q, hq, h⟩ := h
    have : q = .definitions := by simpa [question, eq_comm] using hq
    subst this
    rw [toG I s (by simp) (by simp)] at h
    have := (Grpc.definitions_iff (I := I s) (ps := S.placed) (s := p) (x := d.value)).1 ⟨d, h, rfl⟩
    grind [Topic.takes, InEnv, Query.Value.In]
  | registrations =>
    obtain ⟨q, hq, h⟩ := h
    have : q = .registrations := by simpa [question, eq_comm] using hq
    subst this
    rw [toG I s (by simp) (by simp)] at h
    obtain ⟨v, via, g, r, via', x, g', hc, hr, hh⟩ := Grpc.mem_registrations.1 h
    obtain ⟨d', h5, h6⟩ := (Grpc.registrations_iff (I := I s) (ps := S.placed) (s := p)).2
      ⟨v, via, g, r, via', x, g', hh, rfl⟩
    have hl := Grpc.Serves.at_registration hh
    have hv : d.value = .registration r.id none := by
      rw [Derivation.value, hr, hc]
      simp only [Grpc.Inputs.registrationRule, hl]; rfl
    simp [hv, Topic.takes, InEnv, Query.Value.In, hr, ids]

theorem named : ∀ S : Scan, ∀ t e p d, t.takesEnv = true → Gives ((over I).table s) S t (some e) p d →
    e ∈ d.rule.param ∧ ∃ x ∈ S.placed, envOf? x = some e := by
  intro S t e p d ht h
  cases t <;> simp [Topic.takesEnv] at ht
  · obtain ⟨q, hq, h⟩ := h
    simp [question] at hq; subst hq
    obtain ⟨hp, -, x, -, hx, he⟩ := Binding.destination_named ((toB I s).1 h)
    exact ⟨by have : d.rule.param = [e] := hp
              simp [this], x, hx, he⟩
  · exact source_named I s S e p d h

theorem over_ok : (over I).Ok s where
  table := Source.table_ok (I s)
  subjects := subjects I s
  sites := sites I s
  needs := needs I s
  clients := clients I s
  rests := rests I s
  debts := debts I s
  values S _ := values I s S
  named S _ := named I s S
  program S _ p d d' i x x' h h' hv hv' := by
    rw [program I s S p d i x h hv, program I s S p d' i x' h' hv']
  contract S _ := contract I s S
  definition S _ := definition I s S
  source S _ := source I s S


end Trace

/-- **The view of a trace meets what a view owes**, for every snapshot. -/
theorem Trace.view_ok (s : Snapshot) : Trace.view.Ok s := Trace.over_ok Trace.inputs s

end Mitos.Respond
