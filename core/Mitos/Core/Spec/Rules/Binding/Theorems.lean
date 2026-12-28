module

public import Mitos.Core.Spec.Rules.Binding
public import Mitos.Core.Spec.Rules.Grpc.Theorems

@[expose] public section

/-!
What the rule of `Mitos.Core.Spec.Rules.Binding` says, for any observations and any `Inputs`. All of it is
about definitions of the spec, so no program owes it and `mitos-gate core` has no entry for it. What
holds of any table, such as exact withdrawal and honest status, is in `Mitos.Rules.Correct`.
-/

namespace Mitos.Rules.Binding

open Run (Placed)
open LeanImport (segments)
open Grpc (Inputs ModFile step text spanOf agrees folder modOf step_takes agrees_iff sameFile_iff)

/-! ## The observations of an answer -/

/-- The connection `n` is the one that the call `s` is made on. -/
def OnCall (s n : Placed) : Prop :=
  (s.obs.type = "grpc.raw-call" ∧ ∃ x, spanOf s "receiver" = some x ∧ spanOf n "use" = some x) ∨
    (s.obs.type ≠ "grpc.raw-call" ∧
      ∃ x, spanOf s "constructor" = some x ∧ spanOf n "constructor" = some x)

/-- The call `s` is in production code, on the connection `n`, in a file that `a` says is of a main
package and whose module is `m`. -/
structure Client (I : Inputs) (ps : List Placed) (s n a m : Placed) : Prop where
  call : s.gap = false ∧ s.obs.type ∈ Grpc.callTypes ∧ s.role = .source
  mem : n ∈ ps ∧ a ∈ ps ∧ m ∈ ps
  gap : n.gap = false ∧ a.gap = false ∧ m.gap = false
  types : n.obs.type = "grpc.connection" ∧ a.obs.type = "go.main" ∧ m.obs.type = "go.module"
  file : (n.repo = s.repo ∧ n.path = s.path) ∧ a.repo = s.repo ∧ a.path = s.path
  onCall : OnCall s n
  governs : I.governs (modOf m) s.repo s.path = true

/-- The workload `w` of `env` runs the package that the file of `s` is in. -/
structure Runs (I : Inputs) (ps : List Placed) (env : String) (s m w : Placed) : Prop where
  mem : w ∈ ps ∧ w.gap = false ∧ w.obs.type = "deploy.workload"
  env : text w "environment" = some env
  program : ∃ name pkg, text m "module" = some name ∧ text w "program" = some pkg ∧
    I.holds (modOf m) name pkg s.repo s.path = true

/-- `b` binds the variable of the connection `n` to a service, for the workload of `w`. -/
structure Binds (ps : List Placed) (env : String) (n w b : Placed) : Prop where
  mem : b ∈ ps ∧ b.gap = false ∧ b.obs.type = "deploy.binding"
  env : text b "environment" = some env
  workload : ∃ x, text w "workload" = some x ∧ text b "workload" = some x
  key : ∃ x, text n "key" = some x ∧ text b "key" = some x
  service : ∃ x, text b "service" = some x

/-- `b` binds the variable of the connection `n`, for any workload. -/
structure Names (ps : List Placed) (env : String) (n b : Placed) : Prop where
  mem : b ∈ ps ∧ b.gap = false ∧ b.obs.type = "deploy.binding"
  env : text b "environment" = some env
  key : ∃ x, text n "key" = some x ∧ text b "key" = some x

/-- `w` gives a program of the workload of `b`, whatever it is, in the same repository. -/
structure Places (ps : List Placed) (env : String) (b w : Placed) : Prop where
  mem : w ∈ ps ∧ w.gap = false ∧ w.obs.type = "deploy.workload"
  env : text w "environment" = some env
  repo : w.repo = b.repo
  workload : ∃ x, text b "workload" = some x ∧ text w "workload" = some x
  program : ∃ x, text w "program" = some x

/-- `x` says that the workload of `w`, in the same repository, runs another package than that of `s`. -/
structure Other (I : Inputs) (ps : List Placed) (env : String) (s m w x : Placed) : Prop where
  mem : x ∈ ps ∧ x.gap = false ∧ x.obs.type = "deploy.workload"
  env : text x "environment" = some env
  repo : x.repo = w.repo
  workload : ∃ t, text w "workload" = some t ∧ text x "workload" = some t
  program : ¬ ∃ name pkg, text m "module" = some name ∧ text x "program" = some pkg ∧
    I.holds (modOf m) name pkg s.repo s.path = true

/-- **A program is the import path of the folder of the file**: the path of its module, and then the
folders below the `go.mod`, which is the nearest above the file. -/
theorem holds_iff {I : Inputs} {m : ModFile} {name pkg repo path : String} :
    I.holds m name pkg repo path = true ↔ m.repo = repo ∧
      (∃ rest, segments pkg.toList = segments name.toList ++ rest ∧ folder path = folder m.path ++ rest) ∧
        I.governs m repo path = true := by
  simp only [Inputs.holds, Grpc.inside, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · rintro ⟨rest, h, h'⟩
    split at h
    · rename_i hp
      obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp
      cases h
      exact ⟨t, ht.symm, by rw [h', ← ht, List.drop_left]⟩
    · cases h
  · rintro ⟨rest, h, h'⟩
    refine ⟨rest, ?_, h'⟩
    rw [ite_eq_left (List.isPrefixOf_iff_prefix.2 ⟨rest, h.symm⟩), h, List.drop_left]

theorem onCall_iff {s n : Placed} : onCall s n = true ↔ OnCall s n := by
  unfold onCall OnCall
  split <;> rename_i h <;> simp only [h, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] <;> grind

theorem runs_iff {I : Inputs} {c : List Placed} {s m w : Placed} (hs : c[0]? = some s)
    (hm : c[3]? = some m) : runs I c w = true ↔ ∃ name pkg, text m "module" = some name ∧
      text w "program" = some pkg ∧ I.holds (modOf m) name pkg s.repo s.path = true := by
  simp [runs, hs, hm, Option.any_eq_true]

/-! ## The steps, one by one -/

theorem workloadStep_iff {I : Inputs} {ps c : List Placed} {env : String} {s m w : Placed}
    (hs : c[0]? = some s) (hm : c[3]? = some m) :
    w ∈ ps ∧ (workloadStep I env).takes c w = true ↔ Runs I ps env s m w := by
  simp only [workloadStep, step_takes, inEnv, Bool.and_eq_true, beq_iff_eq, runs_iff hs hm,
    List.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, -, -, h4, h5⟩; exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨h1, h2, h3, trivial, by simp, h4, h5⟩

theorem ownRepo_iff {c : List Placed} {w : Placed} (hw : c[4]? = some w) {repo path : String} :
    ownRepo c repo path = true ↔ repo = w.repo := by
  simp only [ownRepo, hw, Option.any_some, beq_iff_eq]
  exact eq_comm

theorem bindingStep_iff {ps c : List Placed} {env : String} {n w b : Placed}
    (hn : c[1]? = some n) (hw : c[4]? = some w) :
    b ∈ ps ∧ (bindingStep env).takes c b = true ↔ Binds ps env n w b := by
  simp only [bindingStep, step_takes, inEnv, Bool.and_eq_true, beq_iff_eq, agrees_iff hn, agrees_iff hw,
    List.mem_singleton, Option.isSome_iff_exists]
  constructor
  · rintro ⟨h1, h2, h3, -, -, ⟨⟨h4, h5⟩, h6⟩, h7⟩; exact ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, trivial, by simp, ⟨⟨h4, h5⟩, h6⟩, h7⟩

theorem ownBindingStep_iff {ps c : List Placed} {env : String} {n w b : Placed}
    (hn : c[1]? = some n) (hw : c[4]? = some w) :
    b ∈ ps ∧ (bindingStep env ownRepo).takes c b = true ↔ Binds ps env n w b ∧ b.repo = w.repo := by
  rw [← bindingStep_iff hn hw]
  simp only [bindingStep, step_takes, ownRepo_iff hw]
  grind

theorem otherStep_iff {I : Inputs} {ps c : List Placed} {env : String} {s m w x : Placed}
    (hs : c[0]? = some s) (hm : c[3]? = some m) (hw : c[4]? = some w) :
    x ∈ ps ∧ (otherStep I env).takes c x = true ↔ Other I ps env s m w x := by
  have hr : (!runs I c x) = true ↔ ¬ runs I c x = true := by simp
  simp only [otherStep, step_takes, inEnv, Bool.and_eq_true, beq_iff_eq, agrees_iff hw,
    List.mem_singleton, hr, runs_iff hs hm, ownRepo_iff hw]
  constructor
  · rintro ⟨h1, h2, h3, h7, -, ⟨h4, h5⟩, h6⟩; exact ⟨⟨h1, h2, h3⟩, h4, h7, h5, h6⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h7, h5, h6⟩
    exact ⟨h1, h2, h3, h7, by simp, ⟨h4, h5⟩, h6⟩

theorem anyBindingStep_iff {ps c : List Placed} {env : String} {n b : Placed} (hn : c[1]? = some n) :
    b ∈ ps ∧ (anyBindingStep env).takes c b = true ↔ Names ps env n b := by
  simp only [anyBindingStep, step_takes, inEnv, Bool.and_eq_true, beq_iff_eq, agrees_iff hn,
    List.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, -, -, h4, h5⟩; exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨h1, h2, h3, trivial, by simp, h4, h5⟩

theorem anyProgramStep_iff {ps c : List Placed} {env : String} {b w : Placed} (hb : c[4]? = some b) :
    w ∈ ps ∧ (anyProgramStep env).takes c w = true ↔ Places ps env b w := by
  simp only [anyProgramStep, step_takes, inEnv, Bool.and_eq_true, beq_iff_eq, agrees_iff hb,
    List.mem_singleton, ownRepo_iff hb, Option.isSome_iff_exists]
  constructor
  · rintro ⟨h1, h2, h3, h4, -, ⟨h5, h6⟩, h7⟩; exact ⟨⟨h1, h2, h3⟩, h5, h4, h6, h7⟩
  · rintro ⟨⟨h1, h2, h3⟩, h5, h4, h6, h7⟩; exact ⟨h1, h2, h3, h4, by simp, ⟨h5, h6⟩, h7⟩

theorem mem_toModule {I : Inputs} {ps c : List Placed} {s : Placed} :
    c ∈ chainsAt ps (toModule I) s ↔ ∃ n a m, c = [s, n, a, m] ∧ Client I ps s n a m := by
  simp only [toModule, mem_chainsAt, mem_extend_cons, mem_extend_nil, List.cons_append, List.nil_append]
  constructor
  · rintro ⟨h1, n, hn, h2, a, ha, h3, m, hm, h4, rfl⟩
    simp only [callStep, connectionStep, mainStep, moduleStep, step_takes, List.mem_singleton,
      beq_iff_eq, List.getElem?_cons_zero, Option.any_some, sameFile_iff (c := [s]) (i := 0) (q := s) rfl,
      onCall_iff, sameFile_iff (c := [s, n]) (i := 0) (q := s) rfl] at h1 h2 h3 h4
    exact ⟨n, a, m, rfl, ⟨h1.1, h1.2.1, h1.2.2.2.2⟩, ⟨hn, ha, hm⟩, ⟨h2.1, h3.1, h4.1⟩,
      ⟨h2.2.1, h3.2.1, h4.2.1⟩, ⟨h2.2.2.1, h3.2.2.1⟩, h2.2.2.2.2, h4.2.2.1⟩
  · rintro ⟨n, a, m, rfl, h⟩
    refine ⟨?_, n, h.mem.1, ?_, a, h.mem.2.1, ?_, m, h.mem.2.2, ?_, rfl⟩ <;>
      simp only [callStep, connectionStep, mainStep, moduleStep, step_takes, List.mem_singleton,
        beq_iff_eq, List.getElem?_cons_zero, Option.any_some,
        sameFile_iff (c := [s]) (i := 0) (q := s) rfl, onCall_iff,
        sameFile_iff (c := [s, n]) (i := 0) (q := s) rfl]
    · exact ⟨h.call.1, h.call.2.1, trivial, by simp, h.call.2.2⟩
    · exact ⟨h.gap.1, h.types.1, h.file.1, by simp, h.onCall⟩
    · exact ⟨h.gap.2.1, h.types.2.1, h.file.2, by simp, trivial⟩
    · exact ⟨h.gap.2.2, h.types.2.2, h.governs, by simp, trivial⟩

/-- A chain with one step more. -/
theorem mem_snoc {ps c : List Placed} {steps : List Step} {st : Step} {s : Placed}
    (hs : steps ≠ []) : c ∈ chainsAt ps (steps ++ [st]) s ↔
      ∃ d ∈ chainsAt ps steps s, ∃ p ∈ ps, st.takes d p = true ∧ c = d ++ [p] := by
  simp only [mem_chainsAt_append hs, mem_extend_cons, mem_extend_nil]

theorem mem_toWorkload {I : Inputs} {ps c : List Placed} {env : String} {s : Placed} :
    c ∈ chainsAt ps (toWorkload I env) s ↔ ∃ n a m w, c = [s, n, a, m, w] ∧ Client I ps s n a m ∧
      Runs I ps env s m w := by
  rw [toWorkload, mem_snoc (by simp [toModule])]
  constructor
  · rintro ⟨_, hd, w, hw, ht, rfl⟩
    obtain ⟨n, a, m, rfl, h⟩ := mem_toModule.1 hd
    exact ⟨n, a, m, w, rfl, h, (workloadStep_iff (c := [s, n, a, m]) rfl rfl).1 ⟨hw, ht⟩⟩
  · rintro ⟨n, a, m, w, rfl, h, hw⟩
    obtain ⟨hw, ht⟩ := (workloadStep_iff (c := [s, n, a, m]) rfl rfl).2 hw
    exact ⟨_, mem_toModule.2 ⟨n, a, m, rfl, h⟩, w, hw, ht, rfl⟩

/-! ## The answers, both ways -/

theorem Client.asks {I : Inputs} {ps : List Placed} {s n a m : Placed} (h : Client I ps s n a m)
    (env : String) : (table I).asks (.destination env) s = true := by
  simp [table, Grpc.table, h.call]

theorem mem_destinationSteps {I : Inputs} {ps c : List Placed} {env : String} {s : Placed} :
    c ∈ chainsAt ps (destinationRule I env).steps s ↔ ∃ n a m w b, c = [s, n, a, m, w, b] ∧
      Client I ps s n a m ∧ Runs I ps env s m w ∧ Binds ps env n w b := by
  rw [show (destinationRule I env).steps = toWorkload I env ++ [bindingStep env] from rfl,
    mem_snoc (by simp [toWorkload])]
  constructor
  · rintro ⟨_, hd, b, hb, ht, rfl⟩
    obtain ⟨n, a, m, w, rfl, h1, h2⟩ := mem_toWorkload.1 hd
    exact ⟨n, a, m, w, b, rfl, h1, h2, (bindingStep_iff (c := [s, n, a, m, w]) rfl rfl).1 ⟨hb, ht⟩⟩
  · rintro ⟨n, a, m, w, b, rfl, h1, h2, h3⟩
    obtain ⟨hb, ht⟩ := (bindingStep_iff (c := [s, n, a, m, w]) rfl rfl).2 h3
    exact ⟨_, mem_toWorkload.2 ⟨n, a, m, w, rfl, h1, h2⟩, b, hb, ht, rfl⟩

theorem mem_destination {I : Inputs} {ps : List Placed} {env : String} {s : Placed} {d : Derivation} :
    d ∈ derivations (table I) ps (.destination env) s ↔ d.rule = destinationRule I env ∧
      ∃ n a m w b, d.chain = [s, n, a, m, w, b] ∧ Client I ps s n a m ∧ Runs I ps env s m w ∧
        Binds ps env n w b := by
  simp only [mem_derivations, table, List.mem_singleton]
  constructor
  · rintro ⟨-, hr, hc⟩
    rw [hr] at hc
    exact ⟨hr, mem_destinationSteps.1 hc⟩
  · rintro ⟨hr, n, a, m, w, b, hc, h⟩
    refine ⟨h.1.asks env, hr, ?_⟩
    rw [hr]
    exact mem_destinationSteps.2 ⟨n, a, m, w, b, hc, h⟩

/-- **A target is the service of a binding**: the call is made on a connection whose variable the binding
names, in the program that the binding's workload runs in that environment. Every such binding answers, so
two services compete, whether or not anything in the scan implements them. -/
theorem destination_iff {I : Inputs} {ps : List Placed} {env : String} {s : Placed} {v : Value} :
    (∃ d ∈ derivations (table I) ps (.destination env) s, d.value = v) ↔
      ∃ n a m w b service, Client I ps s n a m ∧ Runs I ps env s m w ∧ Binds ps env n w b ∧
        text b "service" = some service ∧ v = .destination env service := by
  have value {n a m w b : Placed} {x : String} (h : text b "service" = some x) :
      (destinationRule I env).value [s, n, a, m, w, b] = .destination env x := by
    simp [destinationRule, Grpc.field, h]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hr, n, a, m, w, b, hc, h1, h2, h3⟩ := mem_destination.1 hd
    obtain ⟨x, hx⟩ := h3.service
    exact ⟨n, a, m, w, b, x, h1, h2, h3, hx, by rw [Derivation.value, hr, hc, value hx]⟩
  · rintro ⟨n, a, m, w, b, x, h1, h2, h3, hx, rfl⟩
    exact ⟨⟨destinationRule I env, [s, n, a, m, w, b]⟩,
      mem_destination.2 ⟨rfl, n, a, m, w, b, rfl, h1, h2, h3⟩, value hx⟩

/-- An answer for an environment names it, and so does an observation of its support. -/
theorem destination_named {I : Inputs} {ps : List Placed} {env : String} {s : Placed} {d : Derivation}
    (h : d ∈ derivations (table I) ps (.destination env) s) : d.key.param = [env] ∧
      (∃ service, d.value = .destination env service) ∧
        ∃ x ∈ d.chain, x ∈ ps ∧ text x "environment" = some env := by
  obtain ⟨_, _, _, _, _, x, -, -, -, -, hv⟩ := destination_iff.1 ⟨d, h, rfl⟩
  obtain ⟨hr, n, a, m, w, b, hc, -, h2, -⟩ := mem_destination.1 h
  exact ⟨by simp [Derivation.key, Rule.key, hr, destinationRule], ⟨x, hv⟩, w, by simp [hc], h2.mem.1,
    h2.env⟩

/-- The field `name` of `p` is the text `t` at a span of the file of the reading `r`. -/
def ReadsAt (r : Run.Reading) (p : Placed) (name t : String) : Prop :=
  p.repo = r.repo ∧ p.path = r.path ∧ ∃ f, p.obs.field? name = some f ∧ f.text = t ∧
    Span.text f.span r.text.toList = some t.toList

/-- **Both ends of a binding stand in one pinned file.** In an admitted scan the variable and the service
of an answer are the texts of two fields of its binding, each at a span of the one file that the binding is
from. The variable is also the text of the connection's key, at a span of the call's own file. -/
theorem destination_anchored {I : Inputs} {rs : List Run.Reading} {env : String} {s : Placed}
    {d : Derivation} (h : d ∈ derivations (table I) (Run.admit rs) (.destination env) s) :
    ∃ n b rn rb key service, n ∈ d.chain ∧ n.obs.type = "grpc.connection" ∧ n.repo = s.repo ∧
      n.path = s.path ∧ b ∈ d.chain ∧ b.obs.type = "deploy.binding" ∧ rs[n.id]? = some rn ∧
      rs[b.id]? = some rb ∧ ReadsAt rn n "key" key ∧ ReadsAt rb b "key" key ∧
      ReadsAt rb b "service" service ∧ d.value = .destination env service := by
  have read {p : Placed} {r : Run.Reading} (hf : Run.From p r) {name t : String}
      (ht : text p name = some t) : ReadsAt r p name t := by
    obtain ⟨f, hm, rfl⟩ := Option.map_eq_some_iff.1 ht
    exact ⟨hf.1, hf.2.2.1, f, hm, rfl, hf.2.2.2.2.2.2.1 f (List.mem_of_find?_eq_some hm)⟩
  obtain ⟨hr, n, a, m, w, b, hc, h1, h2, h3⟩ := mem_destination.1 h
  obtain ⟨x, hx⟩ := h3.service
  obtain ⟨k, hk, hk'⟩ := h3.key
  obtain ⟨rb, hb, fb⟩ := Run.admit_admitted rs b h3.mem.1
  obtain ⟨rn, hn, fn⟩ := Run.admit_admitted rs n h1.mem.1
  refine ⟨n, b, rn, rb, k, x, by simp [hc], h1.types.1, h1.file.1.1, h1.file.1.2, by simp [hc],
    h3.mem.2.2, hn, hb, read fn hk, read fb hk', read fb hx, ?_⟩
  simp [Derivation.value, hr, hc, destinationRule, Grpc.field, hx]

/-! ## Nothing vanishes -/

theorem open_of {T : Table} {ps : List Placed} {q : Question} {s : Placed} {D : Debt}
    {c : List Placed} (hq : T.asks q s = true) (hD : D ∈ T.debts q) (hc : c ∈ chainsAt ps D.upto s)
    (hw : ∀ w ∈ D.ways, extend (ps.filter (!·.origin.isAI)) w c = []) :
    ∃ x ∈ unlinkedAt T ps q s, x.support = ids c := by
  simp only [unlinkedAt, hq, ite_true, List.mem_flatMap]
  exact ⟨_, ⟨D, hD, List.mem_map_of_mem (List.mem_filter.2 ⟨hc, by simpa using hw⟩)⟩, rfl⟩

/-- **A workload without the binding stays open.** When a workload of the environment runs the program and
only an AI, or nothing, binds the variable for it in its repository, that workload is an open item. -/
theorem unbound_workload_open {I : Inputs} {ps : List Placed} {env : String} {s n a m w : Placed}
    (h : Client I ps s n a m) (hw : Runs I ps env s m w)
    (hb : ∀ b, Binds ps env n w b → b.repo = w.repo → b.origin.isAI = true) :
    ∃ x ∈ unlinkedAt (table I) ps (.destination env) s, x.support = ids [s, n, a, m, w] := by
  refine open_of (D := bindDebt I env) (h.asks env) (by simp [table])
    (mem_toWorkload.2 ⟨n, a, m, w, rfl, h, hw⟩) fun way hway => ?_
  obtain rfl : way = [bindingStep env ownRepo] := by simpa [bindDebt] using hway
  refine List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_
  obtain ⟨b, hbm, ht, -⟩ := mem_extend_cons.1 hd
  obtain ⟨hbm, hai⟩ := List.mem_filter.1 hbm
  obtain ⟨h1, h2⟩ := (ownBindingStep_iff (c := [s, n, a, m, w]) rfl rfl).1 ⟨hbm, ht⟩
  have := hb b h1 h2
  simp [this] at hai

/-- **A binding of a workload whose program nothing gives stays open**: it can be this program. An AI's
word does not give it. -/
theorem unplaced_binding_open {I : Inputs} {ps : List Placed} {env : String} {s n a m b : Placed}
    (h : Client I ps s n a m) (hb : Names ps env n b)
    (hw : ∀ w, Places ps env b w → w.origin.isAI = true) :
    ∃ x ∈ unlinkedAt (table I) ps (.destination env) s, x.support = ids [s, n, a, m, b] := by
  obtain ⟨hbm, hbt⟩ := (anyBindingStep_iff (c := [s, n, a, m]) rfl).2 hb
  refine open_of (D := programDebt I env) (h.asks env) (by simp [table])
    ((mem_snoc (by simp [toModule])).2 ⟨_, mem_toModule.2 ⟨n, a, m, rfl, h⟩, b, hbm, hbt, rfl⟩)
    fun way hway => ?_
  obtain rfl : way = [anyProgramStep env] := by simpa [programDebt] using hway
  refine List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_
  obtain ⟨w, hwm, ht, -⟩ := mem_extend_cons.1 hd
  obtain ⟨hwm, hai⟩ := List.mem_filter.1 hwm
  have := hw w ((anyProgramStep_iff (c := [s, n, a, m, b]) rfl).1 ⟨hwm, ht⟩)
  simp [this] at hai

/-- **A workload with two programs stays open.** -/
theorem other_program_open {I : Inputs} {ps : List Placed} {env : String} {s n a m w x : Placed}
    (h : Client I ps s n a m) (hw : Runs I ps env s m w) (hx : Other I ps env s m w x) :
    ∃ y ∈ unlinkedAt (table I) ps (.destination env) s, y.support = ids [s, n, a, m, w, x] := by
  obtain ⟨hxm, ht⟩ := (otherStep_iff (c := [s, n, a, m, w]) rfl rfl rfl).2 hx
  exact open_of (D := otherDebt I env) (h.asks env) (by simp [table])
    ((mem_snoc (by simp [toWorkload])).2 ⟨_, mem_toWorkload.2 ⟨n, a, m, w, rfl, h, hw⟩, x, hxm, ht, rfl⟩)
    (by simp [otherDebt])

/-- **What a confirmed target rules out.** Every workload of the environment that runs the program has, in its
own repository, a binding of the variable that is no AI's word. Every binding for it names the one service,
from any repository, and no file of its repository gives it another program. Every other workload with a
binding of the variable has a program in its repository that is no AI's word. No gap is reported, so nothing
that a gap or an unread file hides could change this (`gaps_sufficient` with `table_covers`). -/
theorem supported_destination {I : Inputs} {S : Scan} {env : String} {s n a m w b : Placed}
    {service : String} (hs : Supported (table I) S (.destination env) s)
    (h : Client I S.placed s n a m) (hw : Runs I S.placed env s m w) (hb : Binds S.placed env n w b)
    (hv : text b "service" = some service) :
    (∀ n' a' m' w', Client I S.placed s n' a' m' → Runs I S.placed env s m' w' →
      (∃ b', Binds S.placed env n' w' b' ∧ b'.repo = w'.repo ∧ b'.origin.isAI = false) ∧
        (∀ b', Binds S.placed env n' w' b' → text b' "service" = some service) ∧
        ∀ x, ¬ Other I S.placed env s m' w' x) ∧
      (∀ n' a' m' b', Client I S.placed s n' a' m' → Names S.placed env n' b' →
        ∃ w', Places S.placed env b' w' ∧ w'.origin.isAI = false) ∧
      gapsAt (table I) S (.destination env) s = [] := by
  obtain ⟨⟨v, h1⟩, h2, h3⟩ := hs.1
  have one {n a m w b x} (h : Client I S.placed s n a m) (hw : Runs I S.placed env s m w)
      (hb : Binds S.placed env n w b) (hx : text b "service" = some x) : .destination env x = v := by
    obtain ⟨d, hd, he⟩ := destination_iff.2 ⟨n, a, m, w, b, x, h, hw, hb, hx, rfl⟩
    exact he.symm.trans (h1 d hd)
  refine ⟨fun n' a' m' w' h' hw' => ⟨?_, fun b' hb' => ?_, fun x hx => ?_⟩,
    fun n' a' m' b' h' hb' => ?_, h2⟩
  · by_contra hn
    obtain ⟨x, hx, -⟩ := unbound_workload_open h' hw' fun b hb hr =>
      (Bool.eq_false_or_eq_true b.origin.isAI).resolve_right fun ho => hn ⟨b, hb, hr, ho⟩
    simp [h3] at hx
  · obtain ⟨x, hx⟩ := hb'.service
    have := (one h' hw' hb' hx).trans (one h hw hb hv).symm
    simp only [Value.destination.injEq, true_and] at this
    rw [hx, this]
  · obtain ⟨y, hy, -⟩ := other_program_open h' hw' hx
    simp [h3] at hy
  · by_contra hn
    obtain ⟨x, hx, -⟩ := unplaced_binding_open h' hb' fun w hw =>
      (Bool.eq_false_or_eq_true w.origin.isAI).resolve_right fun ho => hn ⟨w, hw, ho⟩
    simp [h3] at hx

/-! ## The other questions -/

/-- No question rests on a target yet. -/
theorem restsOn_ne {I : Inputs} {q q' : Question} (h : q' ∈ (table I).restsOn q) (env : String) :
    q' ≠ .destination env := by
  rintro rfl
  cases q <;> simp [table, Grpc.table] at h

/-- The four questions of `Mitos.Core.Spec.Rules.Grpc` have the answers, stops, open items, gaps and status
that they have there. -/
theorem table_grpc {I : Inputs} {S : Scan} {q : Question} {s : Placed} (hq : ∀ env, q ≠ .destination env) :
    derivations (table I) S.placed q s = derivations (Grpc.table I) S.placed q s ∧
      stopsAt (table I) S.placed q s = stopsAt (Grpc.table I) S.placed q s ∧
      unlinkedAt (table I) S.placed q s = unlinkedAt (Grpc.table I) S.placed q s ∧
      gapsAt (table I) S q s = gapsAt (Grpc.table I) S q s ∧
      (Supported (table I) S q s ↔ Supported (Grpc.table I) S q s) := by
  have same {q'} (h : ∀ env, q' ≠ .destination env) :
      derivations (table I) S.placed q' s = derivations (Grpc.table I) S.placed q' s ∧
        stopsAt (table I) S.placed q' s = stopsAt (Grpc.table I) S.placed q' s ∧
        unlinkedAt (table I) S.placed q' s = unlinkedAt (Grpc.table I) S.placed q' s ∧
        gapsAt (table I) S q' s = gapsAt (Grpc.table I) S q' s := by
    cases q' <;> first | exact absurd rfl (h _) | exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := same hq
  refine ⟨h1, h2, h3, h4, ?_⟩
  simp only [Supported, Settled, Clear, h1, h3, h4]
  refine and_congr_right fun _ => forall₂_congr fun q' hq' => ?_
  obtain ⟨h1, -, h3, h4⟩ := same (restsOn_ne hq')
  rw [h1, h3, h4]

/-- What the question of a target reads. All the types that name an environment are here, unsupported
forms too. A view with this table has to need them all (`Mitos.Respond.View.Ok`), so it refuses a scan that
nothing searched for one of them, and such a scan does not look like one without deployments. -/
def reads : List String :=
  ["grpc.client-call", "grpc.raw-call", "grpc.connection", "grpc.connection-gap", "go.main", "go.module",
    "deploy.workload", "deploy.binding", "deploy.binding-gap"]

theorem reads_iff {I : Inputs} {env type : String} :
    (table I).Reads (.destination env) type ↔ type ∈ reads := by
  simp [Table.Reads, Table.paths, table, destinationRule, bindDebt, programDebt, otherDebt, toWorkload,
    toModule, callStep, connectionStep, mainStep, moduleStep, workloadStep, bindingStep, anyBindingStep,
    anyProgramStep, otherStep, step, Grpc.callTypes, reads]
  grind

/-- **A target does not depend on the operation.** Without the generated code, the `.proto` files, the
registrations and the handlers, or whatever else it does not read, its answers, stops, open items, gaps and
status are the same. -/
theorem destination_independent {I : Inputs} {S : Scan} {env : String} {s : Placed} {k : Placed → Bool}
    (h : ∀ p ∈ S.placed, p.obs.type ∈ reads → k p = true) :
    let S' := { S with placed := S.placed.filter k }
    derivations (table I) S'.placed (.destination env) s =
        derivations (table I) S.placed (.destination env) s ∧
      stopsAt (table I) S'.placed (.destination env) s = stopsAt (table I) S.placed (.destination env) s ∧
      unlinkedAt (table I) S'.placed (.destination env) s =
        unlinkedAt (table I) S.placed (.destination env) s ∧
      (∀ g, g ∈ gapsAt (table I) S' (.destination env) s ↔ g ∈ gapsAt (table I) S (.destination env) s) ∧
      (Supported (table I) S' (.destination env) s ↔ Supported (table I) S (.destination env) s) := by
  have h' : ∀ p ∈ S.placed, (table I).Reads (.destination env) p.obs.type → k p = true :=
    fun p hp hr => h p hp (reads_iff.1 hr)
  obtain ⟨h1, h2, h3, h4⟩ := unread (s := s) h'
  exact ⟨h1, h2, h3, h4, unread_supported (by simpa [table, Grpc.table] using h')⟩

/-- The types that only the question of a target reads. -/
def ownTypes : List String :=
  ["grpc.connection", "grpc.connection-gap", "go.main", "deploy.workload", "deploy.binding",
    "deploy.binding-gap"]

/-- No step of the other questions reads one of them, wherever it stands. -/
theorem unread_part {I : Inputs} {st : Step} (part : Grpc.Part I st) :
    ∀ type ∈ st.types ++ st.gaps, type ∉ ownTypes := by
  cases part <;>
    simp [Grpc.callStep, Grpc.importStep, Inputs.lineStep, Inputs.moduleStep, Inputs.arrive,
      Grpc.stubMethod, Grpc.regStep, Grpc.stubService, Grpc.sameOperation, Grpc.handlerStep, Grpc.method,
      Grpc.rpcStep, step, ownTypes]

theorem grpc_reads {I : Inputs} : ∀ q, ∀ st ∈ ((Grpc.table I).paths q).flatten ++
    ((Grpc.table I).debts q).flatMap (·.ways.flatten), ∀ type ∈ st.types ++ st.gaps, type ∉ ownTypes :=
  fun q st h => unread_part (Grpc.table_parts q st h)

/-- **A missing binding hides no server.** Without the deployment files and the connections, the
operation, the contract, the registrations and the definitions are the same. -/
theorem registrations_unbound {I : Inputs} {S : Scan} {q : Question} {s : Placed} {k : Placed → Bool}
    (hq : ∀ env, q ≠ .destination env) (h : ∀ p ∈ S.placed, p.obs.type ∉ ownTypes → k p = true) :
    let S' := { S with placed := S.placed.filter k }
    derivations (table I) S'.placed q s = derivations (table I) S.placed q s ∧
      stopsAt (table I) S'.placed q s = stopsAt (table I) S.placed q s ∧
      unlinkedAt (table I) S'.placed q s = unlinkedAt (table I) S.placed q s ∧
      (∀ g, g ∈ gapsAt (table I) S' q s ↔ g ∈ gapsAt (table I) S q s) ∧
      (Supported (table I) S' q s ↔ Supported (table I) S q s) := by
  have own {q'} (hq' : ∀ env, q' ≠ .destination env) {type : String}
      (hr : (table I).Reads q' type) : type ∉ ownTypes := by
    obtain ⟨st, hst, ht⟩ := hr
    refine grpc_reads (I := I) q' st ?_ type ht
    cases q' <;> first | exact absurd rfl (hq' _) | exact hst
  have rests : ∀ q' ∈ q :: (table I).restsOn q, ∀ env, q' ≠ .destination env :=
    List.forall_mem_cons.2 ⟨hq, fun _ => restsOn_ne⟩
  have h' : ∀ q' ∈ q :: (table I).restsOn q, ∀ p ∈ S.placed, (table I).Reads q' p.obs.type → k p = true :=
    fun q' hq' p hp hr => h p hp (own (rests q' hq') hr)
  obtain ⟨h1, h2, h3, h4⟩ := unread (s := s) (h' q (List.mem_cons_self ..))
  exact ⟨h1, h2, h3, h4, unread_supported h'⟩

/-! ## The table is well formed -/

/-- The kinds of steps behind the question of a target. -/
inductive Part (I : Inputs) (env : String) : Step → Prop
  | call : Part I env callStep
  | connection : Part I env connectionStep
  | main (i : Nat) : Part I env (mainStep i)
  | module_ (i : Nat) : Part I env (moduleStep I i)
  | workload : Part I env (workloadStep I env)
  | binding : Part I env (bindingStep env)
  | any : Part I env (anyBindingStep env)
  | other : Part I env (otherStep I env)

theorem table_parts {I : Inputs} {env : String} :
    ∀ steps ∈ (table I).paths (.destination env), ∀ st ∈ steps, Part I env st := by
  simp [Table.paths, table, destinationRule, bindDebt, programDebt, otherDebt, toWorkload, toModule,
    Part.call, Part.connection, Part.main, Part.module_, Part.workload, Part.binding, Part.any, Part.other]

theorem rules_grpc {I : Inputs} {q : Question} (hq : ∀ env, q ≠ .destination env) :
    (table I).rules q = (Grpc.table I).rules q := by
  cases q <;> first | exact absurd rfl (hq _) | rfl

theorem table_ok (I : Inputs) : (table I).Ok where
  rule_unique q := by
    by_cases h : ∃ env, q = .destination env
    · obtain ⟨env, rfl⟩ := h
      simp [table]
    · rw [rules_grpc (by simpa using h)]
      exact (Grpc.table_ok I).rule_unique q
  rule_question q q' r hr r' hr' hn hp := by
    have own {q} (hq : ∀ env, q ≠ .destination env) {r} (hr : r ∈ (table I).rules q) :
        r ∈ (Grpc.table I).rules q ∧ r.name ≠ "trace.destination" := by
      rw [rules_grpc hq] at hr
      refine ⟨hr, ?_⟩
      cases q <;> simp [Grpc.table, Grpc.ways] at hr <;>
        (first | rcases hr with rfl | rfl | rfl | rfl | skip) <;>
        simp_all [Inputs.operationRule, Inputs.contractRule, Inputs.registrationRule, Inputs.definitionRule]
    by_cases h : ∃ env, q = .destination env
    · obtain ⟨env, rfl⟩ := h
      obtain rfl : r = destinationRule I env := by simpa [table] using hr
      by_cases h' : ∃ env', q' = .destination env'
      · obtain ⟨env', rfl⟩ := h'
        obtain rfl : r' = destinationRule I env' := by simpa [table] using hr'
        simpa [destinationRule] using hp
      · exact absurd hn.symm (own (by simpa using h') hr').2
    · by_cases h' : ∃ env', q' = .destination env'
      · obtain ⟨env', rfl⟩ := h'
        obtain rfl : r' = destinationRule I env' := by simpa [table] using hr'
        exact absurd hn (own (by simpa using h) hr).2
      · exact (Grpc.table_ok I).rule_question q q' r (own (by simpa using h) hr).1 r'
          (own (by simpa using h') hr').1 hn hp
  rests_trans := (Grpc.table_ok I).rests_trans
  rests_irrefl := (Grpc.table_ok I).rests_irrefl
  gaps_named q steps hs st hst := by
    by_cases h : ∃ env, q = .destination env
    · obtain ⟨env, rfl⟩ := h
      have h {ts near ok gs gapOk join rs} : ∀ t ∈ Grpc.gapTypes,
          t ∈ (step ts near ok gs gapOk join rs).gaps ∨ t ∈ (step ts near ok gs gapOk join rs).waived := by
        intro t ht
        by_cases hg : t ∈ gs <;> simp [step, ht, hg]
      cases table_parts steps hs st (List.mem_of_mem_tail hst) <;> exact h
    · refine (Grpc.table_ok I).gaps_named q steps ?_ st hst
      cases q <;> first | exact absurd ⟨_, rfl⟩ h | exact hs
  roles_right q steps hs st hst := by
    by_cases h : ∃ env, q = .destination env
    · obtain ⟨env, rfl⟩ := h
      intro rs hrs
      cases table_parts steps hs st (List.mem_of_mem_tail hst) <;> cases hrs
    · refine (Grpc.table_ok I).roles_right q steps ?_ st hst
      cases q <;> first | exact absurd ⟨_, rfl⟩ h | exact hs
  dependency_ident s h := by simp [table, Grpc.table] at h
  dependency_value r hr := by simp [table, Grpc.table] at hr

/-! ## The gaps are enough -/

/-- What a gap of the two models can hide, in its own file. A connection's gap hides a connection at its own
place. A deployment form that is not read hides a binding or a workload, as far as what it says of the
environment, the workload and the key allows. One that names a key hides no workload. -/
def Hides (g h : Placed) : Prop :=
  g.repo = h.repo ∧ g.path = h.path ∧
  ((g.obs.type = "grpc.connection-gap" ∧ h.obs.type = "grpc.connection" ∧
      spanOf g "use" = spanOf h "use" ∧ spanOf g "constructor" = spanOf h "constructor") ∨
    (g.obs.type = "deploy.binding-gap" ∧
      (h.obs.type = "deploy.binding" ∨ h.obs.type = "deploy.workload" ∧ text g "key" = none) ∧
      ∀ n ∈ ["environment", "workload", "key"], ∀ x, text g n = some x → text h n = some x))

theorem allows_of {g h : Placed} {n : String} {t : Option String}
    (hh : ∀ x, text g n = some x → text h n = some x) (ht : text h n = t) : allows g n t = true := by
  unfold allows
  cases hg : text g n with
  | none => rfl
  | some x => simp [← ht, hh x hg]

/-- No gap hides what a step of other types takes. -/
theorem free_covers {ts near ok gs gapOk join rs} (hts : ∀ t ∈ ts, t ∉ ["grpc.stub-method",
    "grpc.registration", "grpc.handler", "proto.rpc", "grpc.connection", "deploy.binding",
    "deploy.workload"]) : ∀ c g h, g.gap = true → Grpc.Hides g h ∨ Hides g h →
      (step ts near ok gs gapOk join rs).takes c h = true →
        (step ts near ok gs gapOk join rs).gapped c g = true := by
  intro c g h _ hh ht
  have := hts _ (step_takes.1 ht).2.1
  rcases hh with ⟨-, -, h | h | h | h⟩ | ⟨-, -, h | ⟨-, h | h, -⟩⟩ <;> simp_all

/-- **No gap that can hide a step is passed over**, wherever the step stands. -/
theorem Part.covers {I : Inputs} {env : String} {st : Step} (part : Part I env st) :
    ∀ c g h, g.gap = true → Grpc.Hides g h ∨ Hides g h → st.takes c h = true →
      st.gapped c g = true := by
  have grpc {g h : Placed} (hh : Grpc.Hides g h) : h.obs.type ∉
      ["grpc.connection", "deploy.binding", "deploy.workload"] := by
    rcases hh with ⟨-, -, h | h | h | h⟩ <;> simp [h.2.1]
  cases part
  case call | main | module_ => exact free_covers (by simp [Grpc.callTypes])
  case connection =>
    intro c g h hg hh ht
    obtain ⟨-, h1, h2, -, h3⟩ := step_takes.1 ht
    rw [List.mem_singleton] at h1
    rcases hh with hh | ⟨h5, h6, ⟨h4, -, h7, h8⟩ | ⟨-, h4 | h4, -⟩⟩
    · exact absurd h1 fun e => grpc hh (by simp [e])
    · simp only [Step.gapped, connectionStep, step, hg, h4, h5, h6, h2, List.contains_cons,
        beq_self_eq_true, Bool.true_or, Bool.true_and]
      simpa [onCall, h7, h8] using h3
    · simp [h1] at h4
    · simp [h1] at h4
  case workload =>
    intro c g h hg hh ht
    obtain ⟨-, h1, -, -, h3⟩ := step_takes.1 ht
    rw [List.mem_singleton] at h1
    simp only [inEnv, Bool.and_eq_true, beq_iff_eq] at h3
    rcases hh with hh | ⟨-, -, ⟨-, h4, -⟩ | ⟨h4, h5 | ⟨-, h5⟩, h6⟩⟩
    · exact absurd h1 fun e => grpc hh (by simp [e])
    · simp [h1] at h4
    · simp [h1] at h5
    · simp [Step.gapped, workloadStep, step, hg, h4, hides, show allows g "key" _ = true by simp [allows, h5],
        allows_of (h6 "environment" (by simp)) h3.1]
  case binding =>
    intro c g h hg hh ht
    obtain ⟨-, h1, -, -, h3⟩ := step_takes.1 ht
    rw [List.mem_singleton] at h1
    simp only [inEnv, agrees, Bool.and_eq_true, beq_iff_eq] at h3
    rcases hh with hh | ⟨-, -, ⟨-, h4, -⟩ | ⟨h4, h5 | ⟨h5, -⟩, h6⟩⟩
    · exact absurd h1 fun e => grpc hh (by simp [e])
    · simp [h1] at h4
    · simp [Step.gapped, bindingStep, step, hg, h4, hides,
        allows_of (h6 "environment" (by simp)) h3.1.1.1, allows_of (h6 "key" (by simp)) h3.1.2.2]
    · simp [h1] at h5
  case any =>
    intro c g h hg hh ht
    obtain ⟨-, h1, -, -, h3⟩ := step_takes.1 ht
    rw [List.mem_singleton] at h1
    simp only [inEnv, agrees, Bool.and_eq_true, beq_iff_eq] at h3
    rcases hh with hh | ⟨-, -, ⟨-, h4, -⟩ | ⟨h4, h5 | ⟨h5, -⟩, h6⟩⟩
    · exact absurd h1 fun e => grpc hh (by simp [e])
    · simp [h1] at h4
    · simp [Step.gapped, anyBindingStep, step, hg, h4, hides,
        allows_of (h6 "environment" (by simp)) h3.1, allows_of (h6 "key" (by simp)) h3.2.2]
    · simp [h1] at h5
  case other =>
    intro c g h hg hh ht
    obtain ⟨-, h1, h2, -, h3⟩ := step_takes.1 ht
    rw [List.mem_singleton] at h1
    simp only [inEnv, agrees, Bool.and_eq_true, beq_iff_eq] at h3
    rcases hh with hh | ⟨hr, hp, ⟨-, h4, -⟩ | ⟨h4, h5 | ⟨-, h5⟩, h6⟩⟩
    · exact absurd h1 fun e => grpc hh (by simp [e])
    · simp [h1] at h4
    · simp [h1] at h5
    · simp [Step.gapped, otherStep, step, hg, h4, hr, hp, h2, hides, show allows g "key" _ = true by simp [allows, h5],
        allows_of (h6 "environment" (by simp)) h3.1.1]

/-- The same of a step of the other questions. What these gaps hide, no such step takes. -/
theorem grpc_covers {I : Inputs} {st : Step} (part : Grpc.Part I st) :
    ∀ c g h, g.gap = true → Grpc.Hides g h ∨ Hides g h → st.takes c h = true →
      st.gapped c g = true := by
  intro c g x hg hh ht
  refine hh.elim (fun hh => part.covers c g x hg hh ht) fun hh => ?_
  have hx : x.obs.type ∈ ownTypes := by
    rcases hh with ⟨-, -, hh | ⟨-, hh | hh, -⟩⟩ <;> simp [ownTypes, hh]
  simp only [Step.takes, Bool.and_eq_true, List.contains_iff_mem] at ht
  exact absurd hx (unread_part part _ (List.mem_append_left _ ht.1.1.1.2))

/-- So `gaps_sufficient` holds of the whole table, for a target and for the other four questions. -/
theorem table_covers (I : Inputs) : (table I).Covers fun g h => Grpc.Hides g h ∨ Hides g h := by
  intro q steps hs st hst
  by_cases h : ∃ env, q = .destination env
  · obtain ⟨env, rfl⟩ := h
    exact (table_parts steps hs st (List.mem_of_mem_tail hst)).covers
  · have hs' : steps ∈ (Grpc.table I).paths q := by
      cases q <;> first | exact absurd ⟨_, rfl⟩ h | exact hs
    exact grpc_covers (Grpc.table_parts q st
      (List.mem_append_left _ (List.mem_flatten.2 ⟨steps, hs', List.mem_of_mem_tail hst⟩)))

end Mitos.Rules.Binding
