module

public import Mitos.Core.Spec.Rules.Source
public import Mitos.Core.Spec.Rules.Binding.Theorems

@[expose] public section

/-!
What the rules of `Mitos.Core.Spec.Rules.Source` say, for any observations and any `Inputs`. All of it is
about definitions of the spec, so no program owes it and `mitos-gate core` has no entry for it. What
holds of any table, such as exact withdrawal and honest status, is in `Mitos.Rules.Correct`.
-/

namespace Mitos.Rules.Source

open Run (Placed)
open Grpc (Inputs ModFile Way step text agrees modOf step_takes agrees_iff sameFile_iff Calls Serves Handles
  Candidate Registers SameOperation mem_link mem_registration mem_definition at_length at_left mem_ways)
open Binding (Client Runs Binds inEnv allows allows_of mem_snoc open_of)

/-! ## The observations of an answer -/

/-- `t` says what the service of the binding `b` runs in `env`. -/
structure Target (ps : List Placed) (env : String) (b t : Placed) : Prop where
  mem : t ∈ ps ∧ t.gap = false ∧ t.obs.type = "deploy.workload"
  env : text t "environment" = some env
  name : ∃ x, text b "service" = some x ∧ text t "workload" = some x

/-- By `a` the file of the registration `r` is in a main package, and its module is `m`. -/
structure InMain (I : Inputs) (ps : List Placed) (r a m : Placed) : Prop where
  mem : a ∈ ps ∧ m ∈ ps
  gap : a.gap = false ∧ m.gap = false
  types : a.obs.type = "go.main" ∧ m.obs.type = "go.module"
  file : a.repo = r.repo ∧ a.path = r.path
  governs : I.governs (modOf m) r.repo r.path = true

/-- The workload `t` runs the package that the file of `r` is in, for the module `m`. -/
def RunBy (I : Inputs) (t r m : Placed) : Prop := ∃ name pkg, text m "module" = some name ∧
  text t "program" = some pkg ∧ I.holds (modOf m) name pkg r.repo r.path = true

/-- The observations from the call `s` to the program of its target `t`. -/
structure Reaches (I : Inputs) (ps : List Placed) (env : String) (s n a m w b t : Placed) : Prop where
  client : Client I ps s n a m
  runs : Runs I ps env s m w
  binds : Binds ps env n w b
  target : Target ps env b t

/-! ## The steps -/

theorem targetStep_iff {ps c : List Placed} {env : String} {b t : Placed} (hb : c[5]? = some b) :
    t ∈ ps ∧ (targetStep env).takes c t = true ↔ Target ps env b t := by
  simp only [targetStep, step_takes, inEnv, Bool.and_eq_true, beq_iff_eq, agrees_iff hb, List.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, -, -, h4, h5⟩; exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨h1, h2, h3, trivial, by simp, h4, h5⟩

theorem ownTargetStep_iff {ps c : List Placed} {env : String} {b t : Placed} (hb : c[5]? = some b) :
    t ∈ ps ∧ (targetStep env ownRepo).takes c t = true ↔ Target ps env b t ∧ t.repo = b.repo := by
  rw [← targetStep_iff hb]
  simp only [targetStep, step_takes, ownRepo, hb, Option.any_some, beq_iff_eq]
  grind

theorem mem_main {I : Inputs} {ps c d : List Placed} {i : Nat} {r : Placed} (hr : c[i]? = some r) :
    d ∈ extend ps [Binding.mainStep i, Binding.moduleStep I i] c ↔
      ∃ a m, d = c ++ [a, m] ∧ InMain I ps r a m := by
  simp only [mem_extend_cons, mem_extend_nil, Binding.mainStep, Binding.moduleStep, step_takes,
    sameFile_iff hr, at_left hr, Option.any_some, List.mem_singleton]
  constructor
  · rintro ⟨a, ha, ⟨h1, h2, h3, -⟩, m, hm, ⟨h4, h5, h6, -⟩, rfl⟩
    exact ⟨a, m, by simp, ⟨ha, hm⟩, ⟨h1, h4⟩, ⟨h2, h5⟩, h3, h6⟩
  · rintro ⟨a, m, rfl, h⟩
    exact ⟨a, h.mem.1, ⟨h.gap.1, h.types.1, h.file, by simp⟩, m, h.mem.2,
      ⟨h.gap.2, h.types.2, h.governs, by simp⟩, by simp⟩

theorem mem_program {I : Inputs} {ps c d : List Placed} {i : Nat} {r t : Placed} (hr : c[i]? = some r)
    (ht : c[6]? = some t) : d ∈ extend ps [Binding.mainStep i, programStep I i] c ↔
      ∃ a m, d = c ++ [a, m] ∧ InMain I ps r a m ∧ RunBy I t r m := by
  have key {a m : Placed} : (programStep I i).takes (c ++ [a]) m = true ↔
      (Binding.moduleStep I i).takes (c ++ [a]) m = true ∧ RunBy I t r m := by
    simp only [Step.takes, programStep, Binding.moduleStep, step, Step.joins, at_left hr,
      Grpc.field_eq (at_left ht), Option.any_some, Bool.and_eq_true, Option.any_eq_true, RunBy]
    grind
  have := mem_main (I := I) (ps := ps) (c := c) (d := d) hr
  simp only [mem_extend_cons, mem_extend_nil] at this ⊢
  constructor
  · rintro ⟨a, ha, h1, m, hm, h2, rfl⟩
    obtain ⟨a', m', h3, h4⟩ := this.1 ⟨a, ha, h1, m, hm, (key.1 h2).1, rfl⟩
    obtain ⟨rfl, rfl⟩ : a = a' ∧ m = m' := by simpa using h3
    exact ⟨a, m, h3, h4, (key.1 h2).2⟩
  · rintro ⟨a, m, rfl, h1, h2⟩
    obtain ⟨a', ha, h3, m', hm, h4, h5⟩ := this.2 ⟨a, m, rfl, h1⟩
    obtain ⟨rfl, rfl⟩ : a = a' ∧ m = m' := by simpa using h5
    exact ⟨a, ha, h3, m, hm, key.2 ⟨h4, h2⟩, h5⟩

/-- The steps of a source start as those of a target, from a call by generated code. -/
theorem mem_toBinding {I : Inputs} {ps c : List Placed} {env : String} {s : Placed} :
    c ∈ chainsAt ps (toBinding I env) s ↔ s.obs.type = "grpc.client-call" ∧
      ∃ n a m w b, c = [s, n, a, m, w, b] ∧ Client I ps s n a m ∧ Runs I ps env s m w ∧
        Binds ps env n w b := by
  have e : (Binding.destinationRule I env).steps = Binding.callStep :: (toBinding I env).tail := rfl
  rw [← Binding.mem_destinationSteps, e, toBinding, List.tail_cons, mem_chainsAt, mem_chainsAt]
  simp only [callStep, Binding.callStep, step_takes, Grpc.callTypes]
  grind

theorem mem_toTarget {I : Inputs} {ps c : List Placed} {env : String} {s : Placed} :
    c ∈ chainsAt ps (toTarget I env) s ↔ s.obs.type = "grpc.client-call" ∧
      ∃ n a m w b t, c = [s, n, a, m, w, b, t] ∧ Reaches I ps env s n a m w b t := by
  rw [toTarget, mem_snoc (by simp [toBinding])]
  constructor
  · rintro ⟨_, hd, t, ht, h, rfl⟩
    obtain ⟨hs, n, a, m, w, b, rfl, h1, h2, h3⟩ := mem_toBinding.1 hd
    exact ⟨hs, n, a, m, w, b, t, rfl, h1, h2, h3,
      (targetStep_iff (c := [s, n, a, m, w, b]) rfl).1 ⟨ht, h⟩⟩
  · rintro ⟨hs, n, a, m, w, b, t, rfl, h⟩
    obtain ⟨h1, h2⟩ := (targetStep_iff (c := [s, n, a, m, w, b]) rfl).2 h.target
    exact ⟨_, mem_toBinding.2 ⟨hs, n, a, m, w, b, rfl, h.client, h.runs, h.binds⟩, t, h1, h2, rfl⟩

/-- From a call at 0, whatever stands between, to its generated method. -/
theorem mem_operationAt {I : Inputs} {ps c d : List Placed} {n : Nat} {s : Placed} (hn : c.length = n)
    (h0 : c[0]? = some s) (hs : s.gap = false ∧ s.obs.type = "grpc.client-call") :
    d ∈ extend ps (I.operation n) c ↔ ∃ via g, d = c ++ via ++ [g] ∧ Calls I ps s via g := by
  simp only [Inputs.operation, mem_link hn h0, Grpc.stubMethod, Bool.and_eq_true,
    agrees_iff (at_left h0), Option.isSome_iff_exists]
  refine exists_congr fun via => exists_congr fun g => and_congr_right fun _ => ?_
  exact ⟨fun ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩ => ⟨hs, ⟨h1, h3, h4⟩, h2, h5, h6, h7⟩,
    fun h => ⟨h.mem.1, h.via, h.mem.2.1, h.mem.2.2, ⟨h.constructor, h.method⟩, h.operation⟩⟩

/-- The registration `r` serves the call in the program that `t` runs. -/
structure Server (I : Inputs) (ps : List Placed) (v : Way) (s t : Placed) (via : List Placed) (g r : Placed)
    (via' : List Placed) (x g' a m : Placed) : Prop where
  serves : Serves I ps v s via g r via' x g'
  main : InMain I ps r a m
  run : RunBy I t r m

theorem Server.length {I : Inputs} {ps via via' : List Placed} {v : Way} {s t g r x g' a m : Placed}
    (h : Server I ps v s t via g r via' x g' a m) : via.length = 3 ∧ via'.length = v.size :=
  ⟨by simpa using h.serves.calls.length, h.serves.registers.via.length⟩

private theorem at_registration {c l : List Placed} {g r : Placed} (h : c.length = stubAt) :
    (c ++ [g] ++ r :: l)[stubAt + 1]? = some r := by
  rw [List.append_assoc]
  exact Grpc.at_length_succ h

theorem mem_server {I : Inputs} {ps d : List Placed} {v : Way} {s n a m w b t : Placed}
    (hs : s.gap = false ∧ s.obs.type = "grpc.client-call") :
    d ∈ extend ps (server I v) [s, n, a, m, w, b, t] ↔ ∃ via g r via' x g' a' m',
      d = [s, n, a, m, w, b, t] ++ via ++ [g] ++ r :: (via' ++ [x, g', a', m']) ∧
        Server I ps v s t via g r via' x g' a' m' := by
  simp only [server, mem_extend_append]
  constructor
  · rintro ⟨_, ⟨_, h1, h2⟩, h3⟩
    obtain ⟨via, g, rfl, hc⟩ := (mem_operationAt (by rfl) rfl hs).1 h1
    have hv : ([s, n, a, m, w, b, t] ++ via).length = stubAt := by
      have : via.length = 3 := by simpa using hc.length
      simp [stubAt, this]
    obtain ⟨r, via', x, g', rfl, h4, h5, h6⟩ := (mem_registration (s := s) (g := g)
      (by rw [List.length_append, hv]; rfl) rfl (at_length hv)).1 h2
    obtain ⟨a', m', rfl, h7, h8⟩ := (mem_program (r := r) (t := t)
      (by simpa using at_registration (l := via' ++ [x, g']) hv) rfl).1 h3
    exact ⟨via, g, r, via', x, g', a', m', by simp, ⟨hc, h4, h5, h6⟩, h7, h8⟩
  · rintro ⟨via, g, r, via', x, g', a', m', rfl, h⟩
    have hv : ([s, n, a, m, w, b, t] ++ via).length = stubAt := by simp [stubAt, h.length.1]
    exact ⟨[s, n, a, m, w, b, t] ++ via ++ [g] ++ r :: via' ++ [x, g'],
      ⟨_, (mem_operationAt (by rfl) rfl hs).2 ⟨via, g, rfl, h.serves.calls⟩,
        (mem_registration (s := s) (g := g) (by rw [List.length_append, hv]; rfl) rfl (at_length hv)).2
          ⟨r, via', x, g', rfl, h.serves.candidate, h.serves.registers, h.serves.operation⟩⟩,
      (mem_program (r := r) (t := t) (by simpa using at_registration (l := via' ++ [x, g']) hv)
        rfl).2 ⟨a', m', by simp, h.main, h.run⟩⟩

/-! ## The answers, both ways -/

theorem Reaches.asks {I : Inputs} {ps : List Placed} {env : String} {s n a m w b t : Placed}
    (h : Reaches I ps env s n a m w b t) (env' : String) : (table I).asks (.source env') s = true :=
  h.client.asks env

/-- The derivations, with their supports: the target, a server in its program, and the method of the
server's handler. -/
theorem mem_source {I : Inputs} {ps : List Placed} {env : String} {s : Placed} {d : Derivation} :
    d ∈ derivations (table I) ps (.source env) s ↔
      ∃ v w' n a m w b t via g r via' x g' a' m' h via'' p, d.rule = sourceRule I env v w' ∧
        d.chain = [s, n, a, m, w, b, t] ++ via ++ [g] ++ r :: (via' ++ [x, g', a', m']) ++ h :: via'' ++ [p] ∧
          Reaches I ps env s n a m w b t ∧ Server I ps v s t via g r via' x g' a' m' ∧
            Handles I ps w' s r h via'' p := by
  have key (v w' : Way) (c : List Placed) : c ∈ chainsAt ps (sourceRule I env v w').steps s ↔
      ∃ n a m w b t via g r via' x g' a' m' h via'' p,
        c = [s, n, a, m, w, b, t] ++ via ++ [g] ++ r :: (via' ++ [x, g', a', m']) ++ h :: via'' ++ [p] ∧
          Reaches I ps env s n a m w b t ∧ Server I ps v s t via g r via' x g' a' m' ∧
            Handles I ps w' s r h via'' p := by
    have hl {via via' : List Placed} {n a m w b t g r x g' a' m' : Placed}
        (h : Server I ps v s t via g r via' x g' a' m') :
        ([s, n, a, m, w, b, t] ++ via ++ [g] ++ r :: (via' ++ [x, g', a', m'])).length =
          stubAt + 5 + v.size + 1 := by
      simp [stubAt, h.length]; omega
    have hr {via via' : List Placed} {n a m w b t g r x g' a' m' : Placed}
        (h : Server I ps v s t via g r via' x g' a' m') :
        ([s, n, a, m, w, b, t] ++ via ++ [g] ++ r :: (via' ++ [x, g', a', m']))[stubAt + 1]? = some r :=
      at_registration (by simp [stubAt, h.length.1])
    rw [show (sourceRule I env v w').steps = toTarget I env ++ (server I v ++
        I.definition (stubAt + 1) (stubAt + 5 + v.size) w') by simp [sourceRule],
      mem_chainsAt_append (by simp [toTarget, toBinding])]
    simp only [mem_extend_append]
    constructor
    · rintro ⟨_, c1, _, c2, c3⟩
      obtain ⟨hs, n, a, m, w, b, t, rfl, h1⟩ := mem_toTarget.1 c1
      obtain ⟨via, g, r, via', x, g', a', m', rfl, h2⟩ := (mem_server ⟨h1.client.call.1, hs⟩).1 c2
      obtain ⟨h, via'', p, rfl, h3⟩ := (mem_definition (s := s) (hl h2) rfl (hr h2)).1 c3
      exact ⟨n, a, m, w, b, t, via, g, r, via', x, g', a', m', h, via'', p, rfl, h1, h2, h3⟩
    · rintro ⟨n, a, m, w, b, t, via, g, r, via', x, g', a', m', h, via'', p, rfl, h1, h2, h3⟩
      have hs := h2.serves.calls.call
      exact ⟨_, mem_toTarget.2 ⟨hs.2, n, a, m, w, b, t, rfl, h1⟩, _,
        (mem_server hs).2 ⟨via, g, r, via', x, g', a', m', rfl, h2⟩,
        (mem_definition (s := s) (hl h2) rfl (hr h2)).2 ⟨h, via'', p, rfl, h3⟩⟩
  simp only [mem_derivations, table, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨-, ⟨v, -, w', -, hr⟩, hc⟩
    rw [← hr] at hc
    obtain ⟨n, a, m, w, b, t, via, g, r, via', x, g', a', m', h, via'', p, hc, h1⟩ := (key v w' _).1 hc
    exact ⟨v, w', n, a, m, w, b, t, via, g, r, via', x, g', a', m', h, via'', p, hr.symm, hc, h1⟩
  · rintro ⟨v, w', n, a, m, w, b, t, via, g, r, via', x, g', a', m', h, via'', p, hr, hc, h1⟩
    refine ⟨h1.1.asks env, ⟨v, mem_ways v, w', mem_ways w', hr.symm⟩, ?_⟩
    rw [hr]
    exact (key v w' _).2 ⟨n, a, m, w, b, t, via, g, r, via', x, g', a', m', h, via'', p, hc, h1⟩

/-- What the rule says of such a chain. -/
private theorem value_eq {I : Inputs} {env : String} {v w' : Way} {c l : List Placed} {t p : Placed}
    {program : String} (ht : c[6]? = some t) (hp : text t "program" = some program) :
    (sourceRule I env v w').value (c ++ l ++ [p]) = .source program (Grpc.definitionOf p) := by
  simp only [sourceRule, Grpc.field_eq (at_left (at_left ht)), hp]
  simp

/-- **A source is a method in the program of the target**: the service of a binding that the call's
connection reads names a workload of that environment, a file of the program that this workload runs
registers the called operation, and the method is that of the handler it is given. -/
theorem source_iff {I : Inputs} {ps : List Placed} {env : String} {s : Placed} {y : Value} :
    (∃ d ∈ derivations (table I) ps (.source env) s, d.value = y) ↔
      ∃ v w' n a m w b t via g r via' x g' a' m' h via'' p program, Reaches I ps env s n a m w b t ∧
        Server I ps v s t via g r via' x g' a' m' ∧ Handles I ps w' s r h via'' p ∧
          text t "program" = some program ∧ y = .source program (Grpc.definitionOf p) := by
  have value {v w' : Way} {n a m w b t g r x g' a' m' h p : Placed} {via via' via'' : List Placed}
      {program : String} (hp : text t "program" = some program) : (sourceRule I env v w').value
        ([s, n, a, m, w, b, t] ++ via ++ [g] ++ r :: (via' ++ [x, g', a', m']) ++ h :: via'' ++ [p]) =
          .source program (Grpc.definitionOf p) := by
    have := value_eq (I := I) (env := env) (v := v) (w' := w') (c := [s, n, a, m, w, b, t])
      (l := via ++ [g] ++ r :: (via' ++ [x, g', a', m']) ++ h :: via'') (p := p) rfl hp
    simpa only [List.append_assoc] using this
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨v, w', n, a, m, w, b, t, via, g, r, via', x, g', a', m', h, via'', p, hr, hc, h1, h2, h3⟩ :=
      mem_source.1 hd
    obtain ⟨-, program, -, hp, -⟩ := h2.run
    exact ⟨v, w', n, a, m, w, b, t, via, g, r, via', x, g', a', m', h, via'', p, program, h1, h2, h3, hp,
      by rw [Derivation.value, hr, hc, value hp]⟩
  · rintro ⟨v, w', n, a, m, w, b, t, via, g, r, via', x, g', a', m', h, via'', p, program, h1, h2, h3, hp,
      rfl⟩
    exact ⟨⟨sourceRule I env v w', _⟩, mem_source.2 ⟨v, w', n, a, m, w, b, t, via, g, r, via', x, g', a',
      m', h, via'', p, rfl, rfl, h1, h2, h3⟩, value hp⟩

/-- The other five questions have the answers, stops, open items, gaps and status that they have in
`Mitos.Core.Spec.Rules.Binding`. -/
theorem table_binding {I : Inputs} {S : Scan} {q : Question} {s : Placed} (hq : ∀ env, q ≠ .source env) :
    derivations (table I) S.placed q s = derivations (Binding.table I) S.placed q s ∧
      stopsAt (table I) S.placed q s = stopsAt (Binding.table I) S.placed q s ∧
      unlinkedAt (table I) S.placed q s = unlinkedAt (Binding.table I) S.placed q s ∧
      gapsAt (table I) S q s = gapsAt (Binding.table I) S q s ∧
      (Supported (table I) S q s ↔ Supported (Binding.table I) S q s) := by
  have same {q'} (h : ∀ env, q' ≠ .source env) :
      derivations (table I) S.placed q' s = derivations (Binding.table I) S.placed q' s ∧
        stopsAt (table I) S.placed q' s = stopsAt (Binding.table I) S.placed q' s ∧
        unlinkedAt (table I) S.placed q' s = unlinkedAt (Binding.table I) S.placed q' s ∧
        gapsAt (table I) S q' s = gapsAt (Binding.table I) S q' s ∧
        (table I).restsOn q' = (Binding.table I).restsOn q' := by
    cases q' <;> first | exact absurd rfl (h _) | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := same hq
  refine ⟨h1, h2, h3, h4, ?_⟩
  simp only [Supported, Settled, Clear, h1, h3, h4, h5]
  refine and_congr_right fun _ => forall₂_congr fun q' hq' => ?_
  obtain ⟨h1, -, h3, h4, -⟩ := same (q' := q') (by
    rintro env rfl
    cases q <;> simp [Binding.table, Grpc.table] at hq')
  rw [h1, h3, h4]

/-- **Both branches meet in one source.** Its support starts with a whole support of a target, and the
workload that it runs has the name of that service. It holds a registration of the called operation, and its
definition is one of `definitions`. -/
theorem source_agrees {I : Inputs} {ps : List Placed} {env : String} {s : Placed} {d : Derivation}
    (h : d ∈ derivations (table I) ps (.source env) s) :
    ∃ program definition, d.value = .source program definition ∧
      (∃ d' ∈ derivations (table I) ps (.destination env) s, d'.chain <+: d.chain ∧
        ∃ t ∈ d.chain, ∃ service, d'.value = .destination env service ∧ text t "environment" = some env ∧
          text t "workload" = some service ∧ text t "program" = some program) ∧
      (∃ d' ∈ derivations (table I) ps .operation s, d'.chain ⊆ d.chain) ∧
      (∃ d' ∈ derivations (table I) ps .registrations s, ∃ r ∈ d.chain, d'.value = .registration r.id none) ∧
      ∃ d' ∈ derivations (table I) ps .definitions s, d'.value = .definition definition := by
  have other {q y} (hq : ∀ env, q ≠ .source env) (hq' : ∀ env, q ≠ .destination env)
      (h : ∃ d' ∈ derivations (Grpc.table I) ps q s, d'.value = y) :
      ∃ d' ∈ derivations (table I) ps q s, d'.value = y := by
    rw [(table_binding (S := ⟨ps, [], []⟩) hq).1, (Binding.table_grpc (S := ⟨ps, [], []⟩) hq').1]
    exact h
  obtain ⟨v, w', n, a, m, w, b, t, via, g, r, via', x, g', a', m', h, via'', p, hr, hc, h1, h2, h3⟩ :=
    mem_source.1 h
  obtain ⟨-, program, -, hp, -⟩ := h2.run
  obtain ⟨service, hb, ht⟩ := h1.target.name
  refine ⟨program, Grpc.definitionOf p, ?_, ?_, ?_, ?_, ?_⟩
  · have := value_eq (I := I) (env := env) (v := v) (w' := w') (c := [s, n, a, m, w, b, t])
      (l := via ++ [g] ++ r :: (via' ++ [x, g', a', m']) ++ h :: via'') (p := p) rfl hp
    rw [Derivation.value, hr, hc]
    simpa only [List.append_assoc] using this
  · refine ⟨⟨Binding.destinationRule I env, [s, n, a, m, w, b]⟩, ?_, ?_, t, by simp [hc], service, ?_,
      h1.target.env, ht, hp⟩
    · rw [(table_binding (S := ⟨ps, [], []⟩) (by simp)).1]
      exact Binding.mem_destination.2 ⟨rfl, n, a, m, w, b, rfl, h1.client, h1.runs, h1.binds⟩
    · rw [hc]
      exact ⟨t :: via ++ [g] ++ r :: (via' ++ [x, g', a', m']) ++ h :: via'' ++ [p], by simp⟩
    · simp [Derivation.value, Binding.destinationRule, Grpc.field, hb]
  · refine ⟨⟨I.operationRule, s :: via ++ [g]⟩, ?_, ?_⟩
    · rw [(table_binding (S := ⟨ps, [], []⟩) (by simp)).1, (Binding.table_grpc (S := ⟨ps, [], []⟩) (by simp)).1]
      exact Grpc.mem_operation.2 ⟨rfl, via, g, rfl, h2.serves.calls⟩
    · rw [hc]
      intro y hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
      grind
  · obtain ⟨d', hd, hv⟩ := other (by simp) (by simp)
      (Grpc.registrations_iff.2 ⟨v, via, g, r, via', x, g', h2.serves, rfl⟩)
    exact ⟨d', hd, r, by simp [hc], hv⟩
  · exact other (by simp) (by simp)
      (Grpc.definitions_iff.2 ⟨v, w', via, g, r, via', x, g', h, via'', p, h2.serves, h3, rfl⟩)

/-! ## Nothing vanishes -/

private theorem known_members {ps : List Placed} {steps : List Step} {c e : List Placed}
    (h : c ++ e ∈ extend (ps.filter (!·.origin.isAI)) steps c) : ∀ y ∈ e, y.origin.isAI = false := by
  obtain ⟨e', he, h⟩ := extend_prefix h
  obtain rfl := List.append_cancel_left he
  intro y hy
  simpa using (List.mem_filter.1 (h y hy)).2

/-- **What only another repository says of the target stays open.** So does a target whose program nothing,
or only an AI, gives. -/
theorem unplaced_target_open {I : Inputs} {ps : List Placed} {env : String} {s n a m w b : Placed}
    (hs : s.obs.type = "grpc.client-call") (h : Client I ps s n a m) (hw : Runs I ps env s m w)
    (hb : Binds ps env n w b) (ht : ∀ t, Target ps env b t → t.repo = b.repo → t.origin.isAI = true) :
    ∃ x ∈ unlinkedAt (table I) ps (.source env) s, x.support = ids [s, n, a, m, w, b] := by
  refine open_of (D := placeDebt I env) (h.asks env) (by simp [table])
    (mem_toBinding.2 ⟨hs, n, a, m, w, b, rfl, h, hw, hb⟩) fun way hway => ?_
  obtain rfl : way = [targetStep env ownRepo] := by simpa [placeDebt] using hway
  refine List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_
  obtain ⟨t, htm, htk, -⟩ := mem_extend_cons.1 hd
  obtain ⟨htm, hai⟩ := List.mem_filter.1 htm
  obtain ⟨h1, h2⟩ := (ownTargetStep_iff (c := [s, n, a, m, w, b]) rfl).1 ⟨htm, htk⟩
  simp [ht t h1 h2] at hai

/-- **A program of the target without a server stays open**, and no other server takes its place. An AI's
word does not give one. -/
theorem serverless_target_open {I : Inputs} {ps : List Placed} {env : String} {s n a m w b t : Placed}
    (hs : s.obs.type = "grpc.client-call") (h : Reaches I ps env s n a m w b t)
    (hn : ∀ v via g r via' x g' a' m', Server I ps v s t via g r via' x g' a' m' →
      ∃ y ∈ via ++ [g] ++ r :: (via' ++ [x, g', a', m']), y.origin.isAI = true) :
    ∃ x ∈ unlinkedAt (table I) ps (.source env) s, x.support = ids [s, n, a, m, w, b, t] := by
  refine open_of (D := serverDebt I env) (h.asks env) (by simp [table])
    (mem_toTarget.2 ⟨hs, n, a, m, w, b, t, rfl, h⟩) fun way hway => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hway
  refine List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_
  obtain ⟨via, g, r, via', x, g', a', m', rfl, h1⟩ :=
    (mem_server ⟨h.client.call.1, hs⟩).1 (Grpc.known_mem hd)
  obtain ⟨y, hy, hai⟩ := hn v via g r via' x g' a' m' h1
  simp only [List.append_assoc] at hd hy
  simp [known_members hd y hy] at hai

/-- **A server in production code of a library stays open**, and one in a main package whose module is not
known: the program of the target can hold it. -/
theorem library_registration_open {I : Inputs} {ps via via' : List Placed} {env : String} {v : Way}
    {s g r x g' : Placed} (h : Serves I ps v s via g r via' x g')
    (hm : ∀ a m, InMain I ps r a m → a.origin.isAI = true ∨ m.origin.isAI = true) :
    ∃ y ∈ unlinkedAt (table I) ps (.source env) s,
      y.support = ids (s :: via ++ [g, r] ++ via' ++ [x, g']) := by
  refine open_of (D := libraryDebt I v) (h.calls.asks .operation (by simp))
    (by simp [table, mem_ways]) (Grpc.mem_toRegistration.2 ⟨via, g, r, via', x, g', rfl, h⟩)
    fun way hway => ?_
  obtain rfl := by simpa [libraryDebt] using hway
  refine List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_
  obtain ⟨a, m, rfl, h1⟩ := (mem_main h.at_registration).1 (Grpc.known_mem hd)
  have := known_members hd
  rcases hm a m h1 with h2 | h2 <;> simp_all

/-- **What is open for `definitions` is open for a source**: a server that nothing links and a handler
whose method is not found, in any program. -/
theorem definitions_open {I : Inputs} {ps : List Placed} {env : String} {s : Placed} {x : Unlinked}
    (h : x ∈ unlinkedAt (table I) ps .definitions s) : x ∈ unlinkedAt (table I) ps (.source env) s := by
  by_cases ha : (table I).asks .definitions s = true
  · have hd : (table I).debts .definitions ⊆ (table I).debts (.source env) := List.subset_append_left ..
    simp only [unlinkedAt, ha, show (table I).asks (.source env) s = true from ha, ite_true,
      List.mem_flatMap] at h ⊢
    exact h.imp fun _ h => ⟨hd h.1, h.2⟩
  · simp [unlinkedAt, ha] at h

/-- **What a confirmed source rules out.** Every program that the target runs, by a file of any repository,
has a server for the call. The binding's own repository names such a program. Every server of the
operation in production code is in a main package whose module is known, so one that the target could reach
through an import is not left out. An AI's word settles none of the three. The target, the operation and its
contract are settled. No gap is reported, so nothing that a gap or an unread file hides could change this
(`gaps_sufficient` with `table_covers`). -/
theorem supported_source {I : Inputs} {S : Scan} {env : String} {s : Placed}
    (hs : Supported (table I) S (.source env) s) (hc : s.obs.type = "grpc.client-call") :
    (∃ y, ∀ d ∈ derivations (table I) S.placed (.source env) s, d.value = y) ∧
      (∀ n a m w b, Client I S.placed s n a m → Runs I S.placed env s m w → Binds S.placed env n w b →
        ∃ t, Target S.placed env b t ∧ t.repo = b.repo ∧ t.origin.isAI = false) ∧
      (∀ n a m w b t, Reaches I S.placed env s n a m w b t → ∃ v via g r via' x g' a' m',
        Server I S.placed v s t via g r via' x g' a' m' ∧
          ∀ y ∈ via ++ [g] ++ r :: (via' ++ [x, g', a', m']), y.origin.isAI = false) ∧
      (∀ v via g r via' x g', Serves I S.placed v s via g r via' x g' →
        ∃ a m, InMain I S.placed r a m ∧ a.origin.isAI = false ∧ m.origin.isAI = false) ∧
      gapsAt (table I) S (.source env) s = [] ∧
      ∀ q ∈ [.operation, .contract, .destination env], Settled (table I) S q s := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hs
  refine ⟨h1, fun n a m w b hn hw hb => ?_, fun n a m w b t h => ?_, fun v via g r via' x g' h => ?_, h2, h4⟩
  · by_contra hno
    obtain ⟨x, hx, -⟩ := unplaced_target_open hc hn hw hb fun t ht hr =>
      (Bool.eq_false_or_eq_true t.origin.isAI).resolve_right fun ho => hno ⟨t, ht, hr, ho⟩
    simp [h3] at hx
  · by_contra hno
    obtain ⟨x, hx, -⟩ := serverless_target_open hc h fun v via g r via' x g' a' m' h' => by
      by_contra hy
      exact hno ⟨v, via, g, r, via', x, g', a', m', h', fun y hm =>
        (Bool.eq_false_or_eq_true y.origin.isAI).resolve_left fun ho => hy ⟨y, hm, ho⟩⟩
    simp [h3] at hx
  · by_contra hno
    obtain ⟨y, hy, -⟩ := library_registration_open (env := env) h fun a m h' => by
      by_contra ho
      simp only [not_or, Bool.not_eq_true] at ho
      exact hno ⟨a, m, h', ho⟩
    simp [h3] at hy

/-! ## The table is well formed -/

/-- The kinds of steps behind the question of a source: those of the call's side, those of a target, and its
own. -/
inductive Part (I : Inputs) (env : String) : Step → Prop
  | grpc {st : Step} (h : Grpc.Part I st) : Part I env st
  | binding {st : Step} (h : Binding.Part I env st) : Part I env st
  | call : Part I env callStep
  | target : Part I env (targetStep env)
  | program (r : Nat) : Part I env (programStep I r)

theorem table_parts {I : Inputs} {env : String} :
    ∀ steps ∈ (table I).paths (.source env), ∀ st ∈ steps, Part I env st := by
  have bind : ∀ st ∈ toBinding I env, Part I env st := by
    simp [toBinding, Part.call, Part.binding, Binding.Part.connection, Binding.Part.main,
      Binding.Part.module_, Binding.Part.workload, Binding.Part.binding]
  have srv (v) : ∀ st ∈ server I v, Part I env st := by
    simp only [server, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro st ((h | h) | rfl | rfl)
    exacts [.grpc (Grpc.operation_parts _ h), .grpc (Grpc.registration_parts _ h), .binding (.main _),
      .program _]
  have grpc : ∀ steps ∈ (Grpc.table I).paths .definitions, ∀ st ∈ steps, Part I env st :=
    fun steps hs st h => .grpc (Grpc.table_parts _ st
      (List.mem_append_left _ (List.mem_flatten.2 ⟨steps, hs, h⟩)))
  have reg (v) : ∀ st ∈ I.toRegistration v, Part I env st :=
    grpc _ (by simp [Table.paths, Grpc.table, Inputs.defDebt, mem_ways])
  intro steps hs st hst
  simp only [Table.paths, table, List.map_append, List.mem_append, List.mem_map, List.mem_flatMap,
    List.map_cons, List.mem_cons] at hs
  rcases hs with ⟨_, ⟨v, -, w, -, rfl⟩, rfl⟩ | h | rfl | rfl | ⟨_, ⟨v, -, rfl⟩, rfl⟩
  · simp only [sourceRule, toTarget, List.mem_append, List.mem_singleton] at hst
    rcases hst with ((h | rfl) | h) | h
    exacts [bind _ h, .target, srv v _ h, .grpc (Grpc.definition_parts _ h)]
  · exact grpc steps (List.mem_append_right _ (List.mem_map.2 h)) st hst
  · exact bind _ hst
  · simp only [serverDebt, toTarget, List.mem_append, List.mem_singleton] at hst
    rcases hst with h | rfl
    exacts [bind _ h, .target]
  · exact reg v _ hst

theorem table_ok (I : Inputs) : (table I).Ok where
  rule_unique q := by
    by_cases h : ∃ env, q = .source env
    · obtain ⟨env, rfl⟩ := h
      simp [table, Grpc.ways, sourceRule, Way.name]
    · have : (table I).rules q = (Binding.table I).rules q := by
        cases q <;> first | exact absurd ⟨_, rfl⟩ h | rfl
      rw [this]
      exact (Binding.table_ok I).rule_unique q
  rule_question q q' r hr r' hr' hn hp := by
    have own {q r} (hq : ¬ ∃ env, q = .source env) (hr : r ∈ (table I).rules q) :
        r ∈ (Binding.table I).rules q ∧ r.name ≠ "trace.source" := by
      have : r ∈ (Binding.table I).rules q := by
        cases q <;> first | exact absurd ⟨_, rfl⟩ hq | exact hr
      refine ⟨this, ?_⟩
      cases q <;> simp [Binding.table, Grpc.table, Grpc.ways] at this <;>
        (first | rcases this with rfl | rfl | rfl | rfl | skip) <;>
        simp_all [Inputs.operationRule, Inputs.contractRule, Inputs.registrationRule, Inputs.definitionRule,
          Binding.destinationRule]
    have src {env r} (hr : r ∈ (table I).rules (.source env)) : r.name = "trace.source" ∧
        r.param.head? = some env := by
      simp only [table, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨v, -, w, -, rfl⟩ := hr
      exact ⟨rfl, rfl⟩
    by_cases h : ∃ env, q = .source env <;> by_cases h' : ∃ env, q' = .source env
    · obtain ⟨env, rfl⟩ := h
      obtain ⟨env', rfl⟩ := h'
      have := (src hr).2.symm.trans ((congrArg List.head? hp).trans (src hr').2)
      simpa using this
    · obtain ⟨env, rfl⟩ := h
      exact absurd (hn.symm.trans (src hr).1) (own h' hr').2
    · obtain ⟨env, rfl⟩ := h'
      exact absurd (hn.trans (src hr').1) (own h hr).2
    · exact (Binding.table_ok I).rule_question q q' r (own h hr).1 r' (own h' hr').1 hn hp
  rests_trans q := by
    cases q <;> simp [table, Binding.table, Grpc.table]
  rests_irrefl q := by cases q <;> simp [table, Binding.table, Grpc.table]
  gaps_named q steps hs st hst := by
    by_cases h : ∃ env, q = .source env
    · obtain ⟨env, rfl⟩ := h
      have h {ts near ok gs gapOk join rs} : ∀ t ∈ Grpc.gapTypes,
          t ∈ (step ts near ok gs gapOk join rs).gaps ∨ t ∈ (step ts near ok gs gapOk join rs).waived := by
        intro t ht
        by_cases hg : t ∈ gs <;> simp [step, ht, hg]
      cases table_parts steps hs st (List.mem_of_mem_tail hst) with
      | grpc h' => cases h' <;> exact h
      | binding h' => cases h' <;> exact h
      | call | target | program => exact h
    · refine (Binding.table_ok I).gaps_named q steps ?_ st hst
      cases q <;> first | exact absurd ⟨_, rfl⟩ h | exact hs
  roles_right q steps hs st hst := by
    by_cases h : ∃ env, q = .source env
    · obtain ⟨env, rfl⟩ := h
      cases table_parts steps hs st (List.mem_of_mem_tail hst) with
      | grpc h' => exact h'.roles_right
      | binding h' => intro rs hrs; cases h' <;> cases hrs
      | call | target | program => intro rs hrs; cases hrs
    · refine (Binding.table_ok I).roles_right q steps ?_ st hst
      cases q <;> first | exact absurd ⟨_, rfl⟩ h | exact hs
  dependency_ident s h := by simp [table, Binding.table, Grpc.table] at h
  dependency_value r hr := by simp [table, Binding.table, Grpc.table] at hr

/-- **No gap that can hide a step is passed over**, for a source and for the other five questions. So
`gaps_sufficient` holds of the whole table. -/
theorem table_covers (I : Inputs) : (table I).Covers fun g h => Grpc.Hides g h ∨ Binding.Hides g h := by
  intro q steps hs st hst
  by_cases h : ∃ env, q = .source env
  · obtain ⟨env, rfl⟩ := h
    cases table_parts steps hs st (List.mem_of_mem_tail hst) with
    | grpc h => exact Binding.grpc_covers h
    | binding h => exact h.covers
    | call | program => exact Binding.free_covers (by simp [Binding.moduleStep, step])
    | target =>
      intro c g h hg hh ht
      obtain ⟨-, h1, -, -, h3⟩ := step_takes.1 ht
      rw [List.mem_singleton] at h1
      simp only [inEnv, agrees, Bool.and_eq_true, beq_iff_eq] at h3
      rcases hh with ⟨-, -, hh | hh | hh | hh⟩ | ⟨-, -, ⟨-, h4, -⟩ | ⟨h4, h5 | ⟨-, h5⟩, h6⟩⟩
      iterate 4 simp [h1] at hh
      · simp [h1] at h4
      · simp [h1] at h5
      · simp [Step.gapped, targetStep, step, hg, h4, hides, h5,
          allows_of (h6 "environment" (by simp)) h3.1, allows_of (h6 "workload" (by simp)) h3.2.2]
  · refine Binding.table_covers I q steps ?_ st hst
    cases q <;> first | exact absurd ⟨_, rfl⟩ h | exact hs

/-- No chain is longer than 24 observations. -/
theorem steps_le {I : Inputs} {env : String} : ∀ r ∈ (table I).rules (.source env), r.steps.length ≤ 24 := by
  have link (w u n t) : (I.link w u n t).length = w.size + 1 := by cases w <;> rfl
  have size (w : Way) : w.size ≤ 3 := by cases w <;> simp [Way.size]
  simp only [table, List.mem_flatMap, List.mem_map]
  rintro r ⟨v, -, w, -, rfl⟩
  have := size v
  have := size w
  simp [sourceRule, toTarget, toBinding, server, Inputs.operation, Inputs.registration, Inputs.serviceOf,
    Inputs.definition, link, show Way.size .qualified = 3 from rfl]
  omega

end Mitos.Rules.Source
