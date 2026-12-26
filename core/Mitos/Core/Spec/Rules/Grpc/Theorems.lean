module

public import Mitos.Core.Spec.Rules.Grpc
public import Mitos.Core.Spec.Rules.Theorems

@[expose] public section

/-!
What the rules of `Mitos.Core.Spec.Rules.Grpc` say, for any observations and any `Inputs`. All of it is
about definitions of the spec, so no program owes it and `mitos-gate core` has no entry for it. What
holds of any table, such as exact withdrawal and honest status, is in `Mitos.Rules.Correct`.
-/

namespace Mitos.Rules.Grpc

open Run (Placed)

/-! ## Steps and positions -/

theorem step_takes {ts : List String} {near ok gs gapOk join rs} {c : List Placed} {p : Placed} :
    (step ts near ok gs gapOk join rs).takes c p = true ↔
      p.gap = false ∧ p.obs.type ∈ ts ∧ near c p.repo p.path = true ∧
        (∀ f ∈ join, ∃ i, f c = some i ∧ p.ident = some i) ∧ ok c p = true := by
  cases join <;> simp [Step.takes, Step.joins, step, Option.any_eq_true, and_assoc]

theorem at_length {c l : List Placed} {p : Placed} {n : Nat} (h : c.length = n) :
    (c ++ p :: l)[n]? = some p := by simp [← h]

theorem at_length_succ {c l : List Placed} {p q : Placed} {n : Nat} (h : c.length = n) :
    (c ++ q :: p :: l)[n + 1]? = some p := by simp [← h]

theorem at_length_two {c l : List Placed} {p q r : Placed} {n : Nat} (h : c.length = n) :
    (c ++ q :: r :: p :: l)[n + 2]? = some p := by simp [← h]

theorem at_left {c l : List Placed} {p : Placed} {i : Nat} (h : c[i]? = some p) :
    (c ++ l)[i]? = some p := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

theorem field_eq {c : List Placed} {i : Nat} {p : Placed} (h : c[i]? = some p) (n : String) :
    field c i n = text p n := by simp [field, h]

theorem agrees_iff {c : List Placed} {i : Nat} {q p : Placed} (h : c[i]? = some q) {m n : String} :
    agrees c i m p n = true ↔ ∃ t, text q m = some t ∧ text p n = some t := by
  simp only [agrees, field_eq h, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists]
  grind

theorem sameFile_iff {c : List Placed} {i : Nat} {q : Placed} (h : c[i]? = some q)
    {repo path : String} : sameFile i c repo path = true ↔ repo = q.repo ∧ path = q.path := by
  simp only [sameFile, h, Option.any_some, Bool.and_eq_true, beq_iff_eq]
  exact and_congr eq_comm eq_comm

/-! ## Links -/

/-- **A `replace` in force** has a line, its module is required, and every line for that module is for
every version. -/
theorem mem_applied {ps : List Placed} {m : ModFile} {name : String} : name ∈ applied ps m ↔
    (∃ p ∈ ps, p.obs.type = "go.replace" ∧ modOf p = m ∧ text p "module" = some name) ∧
      (∃ p ∈ ps, p.obs.type = "go.requirement" ∧ modOf p = m ∧ text p "module" = some name) ∧
      ∀ p ∈ ps, p.obs.type = "go.replace" → modOf p = m → text p "module" = some name →
        everyVersion p = true := by
  simp only [applied, replaced, named, List.mem_filter, List.mem_filterMap, Bool.and_eq_true,
    List.contains_iff_mem, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne]
  grind

/-- **An AI does not change the inputs**, whatever it adds to a scan, and wherever. -/
theorem withLines_known {I : Inputs} {ps : List Placed} :
    I.withLines (ps.filter (!·.origin.isAI)) = I.withLines ps := by
  simp [Inputs.withLines]

/-- The import `i`, the line `l` of a `go.mod` and the module `m` lead from a qualified name in `user` to
the package that the file of `p` is in. -/
structure Route (I : Inputs) (ps : List Placed) (user i l m p : Placed) : Prop where
  mem : i ∈ ps ∧ l ∈ ps ∧ m ∈ ps
  gap : i.gap = false ∧ l.gap = false ∧ m.gap = false
  types : i.obs.type = "go.import" ∧ l.obs.type ∈ ["go.module", "go.requirement", "go.replace"] ∧
    m.obs.type = "go.module"
  file : i.repo = user.repo ∧ i.path = user.path
  /-- The import gives the qualifier, by its alias or by the package clause where it leads. -/
  qualifier : ∃ q, text user "package" = some q ∧
    (text i "alias" = some q ∨ text i "alias" = none ∧ text p "package" = some q)
  governs : I.governs (modOf l) i.repo i.path = true
  /-- The file is in the folder of the imported package, below the module that the line names. -/
  holds : ∃ name pkg, text l "module" = some name ∧ text i "package" = some pkg ∧
    I.holds (modOf m) name pkg p.repo p.path = true
  own : l.obs.type = "go.module" → modOf m = modOf l ∧ l.ident.isSome ∧ m.ident = l.ident
  /-- A required module is in the same repository, or its pin is the required release. -/
  required : l.obs.type = "go.requirement" →
    (∀ name, text l "module" = some name → name ∉ I.replaces (modOf l)) ∧ l.ident.isSome ∧
      m.ident = l.ident ∧ (l.repo = m.repo ∨ ∃ v, I.release (modOf m) = some v ∧ text l "version" = some v)
  /-- A `replace` in force leads to the module in its target folder. -/
  replaced : l.obs.type = "go.replace" →
    (∀ name, text l "module" = some name → name ∈ I.applies (modOf l)) ∧
    ∃ t, text l "target" = some t ∧ I.follows (modOf l) t (modOf m) = true

/-- The name in `user` is of the package that the file of `p` is in, by the observations `via`. -/
def Via (I : Inputs) (ps : List Placed) (w : Way) (user : Placed) (via : List Placed) (p : Placed) :
    Prop :=
  match w with
  | .unqualified => via = [] ∧ text user "package" = none ∧ p.repo = user.repo ∧
      folder p.path = folder user.path
  | .qualified => ∃ i l m, via = [i, l, m] ∧ Route I ps user i l m p

theorem importStep_iff {c : List Placed} {u : Nat} {user i : Placed} (hu : c[u]? = some user) :
    (importStep u).takes c i = true ↔ i.gap = false ∧ i.obs.type = "go.import" ∧
      (i.repo = user.repo ∧ i.path = user.path) ∧
        ∃ q, text user "package" = some q ∧ (text i "alias" = some q ∨ text i "alias" = none) := by
  simp only [importStep, step_takes, sameFile_iff hu, field_eq hu, List.mem_singleton]
  cases h : text i "alias" <;> cases h' : text user "package" <;> simp

theorem lineStep_iff {I : Inputs} {c : List Placed} {n : Nat} {i l : Placed} (hi : c[n]? = some i) :
    (I.lineStep n).takes c l = true ↔ l.gap = false ∧
      l.obs.type ∈ ["go.module", "go.requirement", "go.replace"] ∧
      I.governs (modOf l) i.repo i.path = true ∧ ∃ name pkg, text l "module" = some name ∧
        text i "package" = some pkg ∧ (inside name pkg).isSome ∧
        (l.obs.type = "go.requirement" → name ∉ I.replaces (modOf l)) ∧
        (l.obs.type = "go.replace" → name ∈ I.applies (modOf l)) := by
  simp only [Inputs.lineStep, step_takes, field_eq hi, hi, modOf, Option.any_eq_true]
  cases h : text l "module" <;> cases h' : text i "package" <;> simp
  grind

theorem moduleStep_iff {I : Inputs} {c : List Placed} {n : Nat} {l m : Placed} (hl : c[n]? = some l)
    (ht : l.obs.type ∈ ["go.module", "go.requirement", "go.replace"]) :
    (I.moduleStep n).takes c m = true ↔ m.gap = false ∧ m.obs.type = "go.module" ∧
      (l.obs.type = "go.module" → modOf m = modOf l ∧ l.ident.isSome ∧ m.ident = l.ident) ∧
      (l.obs.type = "go.requirement" → l.ident.isSome ∧ m.ident = l.ident ∧
        (l.repo = m.repo ∨ ∃ v, I.release (modOf m) = some v ∧ text l "version" = some v)) ∧
      (l.obs.type = "go.replace" → ∃ t, text l "target" = some t ∧
        I.follows (modOf l) t (modOf m) = true) := by
  simp only [Inputs.moduleStep, step_takes, hl, Inputs.leads, Option.any_some, List.mem_singleton]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | ht | ht <;> simp [ht, modOf, Option.any_eq_true] <;> grind

/-- **A link is a route.** The chains of a link are the routes that lead to its target. -/
theorem mem_link {I : Inputs} {ps c d : List Placed} {w : Way} {u n : Nat} {t : Target} {user : Placed}
    (hn : c.length = n) (hu : c[u]? = some user) : d ∈ extend ps (I.link w u n t) c ↔
      ∃ via p, d = c ++ via ++ [p] ∧ p ∈ ps ∧ Via I ps w user via p ∧ p.gap = false ∧
        p.obs.type = t.type ∧ t.ok (c ++ via) p = true := by
  have left (l : List Placed) : (c ++ l)[u]? = some user := at_left hu
  cases w with
  | unqualified =>
    simp only [Inputs.link, Inputs.arrive, Inputs.between, List.nil_append, mem_extend_cons,
      mem_extend_nil, step_takes,
      Inputs.reaches, clause, Via, sameFolder, hu, field_eq hu, List.mem_singleton, Option.any_some,
      Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]
    constructor
    · rintro ⟨p, hp, ⟨h1, h2, h3, -, h4, h5⟩, rfl⟩
      exact ⟨[], p, by simp, hp, ⟨rfl, h4, h3.1.symm, h3.2.symm⟩, h1, h2, by simpa using h5⟩
    · rintro ⟨_, p, rfl, hp, ⟨rfl, h1, h2, h3⟩, h4, h5, h6⟩
      exact ⟨p, hp, ⟨h4, h5, ⟨h2.symm, h3.symm⟩, by simp, h1, by simpa using h6⟩, by simp⟩
  | qualified =>
    have target {i l m p : Placed} : (I.arrive .qualified u n t).takes (c ++ [i, l, m]) p = true ↔
        p.gap = false ∧ p.obs.type = t.type ∧
        (∃ name pkg, text l "module" = some name ∧ text i "package" = some pkg ∧
          I.holds (modOf m) name pkg p.repo p.path = true) ∧
        ((text i "alias").isSome ∨ ∃ q, text user "package" = some q ∧ text p "package" = some q) ∧
        t.ok (c ++ [i, l, m]) p = true := by
      simp only [Inputs.arrive, step_takes, Inputs.reaches, clause, field_eq (at_length hn),
        field_eq (at_length_succ hn), at_length_two hn, agrees_iff (left _),
        List.mem_singleton, Bool.and_eq_true, Bool.or_eq_true, Option.any_some, Option.any_eq_true]
      simp
    simp only [Inputs.link, Inputs.between, List.cons_append, List.nil_append, mem_extend_cons,
      mem_extend_nil, Via, List.append_assoc]
    constructor
    · rintro ⟨i, hi, h1, l, hl, h2, m, hm, h3, p, hp, h4, rfl⟩
      obtain ⟨i1, i2, i3, q, i4, i5⟩ := (importStep_iff hu).1 h1
      obtain ⟨l1, l2, l3, name, pkg, l4, l5, -, l6, l7⟩ := (lineStep_iff (at_length hn)).1 h2
      obtain ⟨m1, m2, m3, m4, m5⟩ := (moduleStep_iff (at_length_succ hn) l2).1 h3
      obtain ⟨p1, p2, p3, p4, p5⟩ := target.1 h4
      refine ⟨[i, l, m], p, by simp, hp, ⟨i, l, m, rfl, ⟨hi, hl, hm⟩, ⟨i1, l1, m1⟩, ⟨i2, l2, m2⟩, i3,
        ⟨q, i4, ?_⟩, l3, p3, m3, fun h => ⟨?_, m4 h⟩, fun h => ⟨?_, m5 h⟩⟩, p1, p2, p5⟩
      · rcases i5 with i5 | i5
        · exact .inl i5
        · exact .inr ⟨i5, by simpa [i5, i4] using p4⟩
      · intro name' h'
        cases l4.symm.trans h'
        exact l6 h
      · intro name' h'
        cases l4.symm.trans h'
        exact l7 h
    · rintro ⟨_, p, rfl, hp, ⟨i, l, m, rfl, r⟩, p1, p2, p3⟩
      obtain ⟨name, pkg, h1, h2, h3⟩ := r.holds
      obtain ⟨q, q1, q2⟩ := r.qualifier
      have h4 : (inside name pkg).isSome := by
        simp only [Inputs.holds, Bool.and_eq_true, Option.any_eq_true] at h3
        obtain ⟨⟨-, x, hx, -⟩, -⟩ := h3
        simp [hx]
      refine ⟨i, r.mem.1, (importStep_iff hu).2 ⟨r.gap.1, r.types.1, r.file, q, q1, q2.imp_right (·.1)⟩,
        l, r.mem.2.1, (lineStep_iff (at_length hn)).2 ⟨r.gap.2.1, r.types.2.1, r.governs, name, pkg, h1,
          h2, h4, fun h => (r.required h).1 _ h1, fun h => (r.replaced h).1 _ h1⟩,
        m, r.mem.2.2, (moduleStep_iff (at_length_succ hn) r.types.2.1).2 ⟨r.gap.2.2, r.types.2.2, r.own,
          fun h => (r.required h).2, fun h => (r.replaced h).2⟩,
        p, hp, target.2 ⟨p1, p2, r.holds, ?_, p3⟩, by simp⟩
      rcases q2 with q2 | ⟨-, q2⟩
      · exact .inl (by simp [q2])
      · exact .inr ⟨q, q1, q2⟩

/-! ## Names -/

theorem stem_iff {pre post name : String} {S : List Char} :
    stem pre post name = some S ↔ name.toList = pre.toList ++ S ++ post.toList := by
  simp only [stem]
  generalize name.toList = cs
  generalize pre.toList = a
  generalize post.toList = b
  constructor
  · intro h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix,
        decide_eq_true_eq] at hc
      obtain ⟨⟨⟨x, rfl⟩, ⟨y, hy⟩⟩, hl⟩ := hc
      cases h
      simp only [List.length_append] at hl ⊢
      have h1 : y.length = a.length + (x.length - b.length) := by
        have := congrArg List.length hy
        simp at this
        omega
      have h2 : a <+: y := by
        refine List.prefix_of_prefix_length_le (l₃ := a ++ x) ⟨x, rfl⟩ ⟨b, hy⟩ (by omega)
      obtain ⟨z, rfl⟩ := h2
      obtain rfl : z ++ b = x := by simpa using hy
      simp
    · cases h
  · rintro rfl
    have h1 : a.isPrefixOf (a ++ S ++ b) = true := by simp
    have h2 : b.isSuffixOf (a ++ S ++ b) = true :=
      List.isSuffixOf_iff_suffix.2 (List.suffix_append ..)
    have h3 : a.length + b.length ≤ (a ++ S ++ b).length := by simp
    simp only [h1, h2, h3, decide_true, Bool.and_self, ite_true, Option.some.injEq]
    simp

/-- The registration `r` calls the function that belongs to the constructor of `s`: the names are
`NewSClient` and `RegisterSServer` for one `S`. -/
def Paired (s r : Placed) : Prop :=
  ∃ k f S, text s "constructor" = some k ∧ text r "register" = some f ∧
    k.toList = "New".toList ++ S ++ "Client".toList ∧ f.toList = "Register".toList ++ S ++ "Server".toList

theorem pairs_iff {c : List Placed} {s r : Placed} (h : c[0]? = some s) :
    (text r "register").any (pairs c) = true ↔ Paired s r := by
  simp only [pairs, field_eq h, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Option.isSome_iff_exists, Paired, ← stem_iff]
  constructor
  · rintro ⟨f, hf, k, hk, ⟨S, hS⟩, hfk⟩
    exact ⟨k, f, S, hk, hf, hS, hfk.trans hS⟩
  · rintro ⟨k, f, S, hk, hf, hS, hR⟩
    exact ⟨f, hf, k, hk, ⟨S, hS⟩, hR.trans hS.symm⟩

theorem serves_iff {service operation : String} : serves service operation = true ↔
    ∃ m, operation.toList = '/' :: service.toList ++ '/' :: m := by
  simp only [serves, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_append, List.append_assoc]
  constructor
  · intro h; exact ⟨_, by simpa using h.symm⟩
  · rintro ⟨m, h⟩; simp [h]

/-! ## The parts of a trace -/

/-- The call `s` leads to the generated client method `g`, which sends the wire name. -/
structure Calls (I : Inputs) (ps : List Placed) (s : Placed) (via : List Placed) (g : Placed) :
    Prop where
  call : s.gap = false ∧ s.obs.type = "grpc.client-call"
  mem : g ∈ ps ∧ g.gap = false ∧ g.obs.type = "grpc.stub-method"
  via : Via I ps .qualified s via g
  constructor : ∃ t, text s "constructor" = some t ∧ text g "constructor" = some t
  method : ∃ t, text s "method" = some t ∧ text g "method" = some t
  operation : ∃ o, text g "operation" = some o

/-- The registration `r`, of production code, can be for the service that `s` calls. -/
structure Candidate (ps : List Placed) (s r : Placed) : Prop where
  mem : r ∈ ps ∧ r.gap = false ∧ r.obs.type = "grpc.registration"
  source : r.role = .source
  paired : Paired s r

/-- The registration `r` leads to the generated function `v`, which registers a service. `called` says
whether the operation of `g` is of that service. -/
structure Registers (I : Inputs) (ps : List Placed) (w : Way) (g r : Placed) (via : List Placed)
    (v : Placed) (called : Prop) : Prop where
  mem : v ∈ ps ∧ v.gap = false ∧ v.obs.type = "grpc.stub-service"
  via : Via I ps w r via v
  register : ∃ t, text r "register" = some t ∧ text v "register" = some t
  service : (∃ x o m, text v "service" = some x ∧ text g "operation" = some o ∧
    o.toList = '/' :: x.toList ++ '/' :: m) ↔ called

/-- The file of `v` has a client method `g'` for the operation of `g`. -/
structure SameOperation (ps : List Placed) (g v g' : Placed) : Prop where
  mem : g' ∈ ps ∧ g'.gap = false ∧ g'.obs.type = "grpc.stub-method"
  file : g'.repo = v.repo ∧ g'.path = v.path
  ident : ∃ i, g.ident = some i ∧ g'.ident = some i

/-- The registration `r` is given the handler `h`, and `p` is the method of its type that serves `s`. -/
structure Handles (I : Inputs) (ps : List Placed) (w : Way) (s r h : Placed) (via : List Placed)
    (p : Placed) : Prop where
  mem : h ∈ ps ∧ h.gap = false ∧ h.obs.type = "grpc.handler"
  same : h.repo = r.repo ∧ h.path = r.path ∧
    ∃ sp, spanOf r "register" = some sp ∧ spanOf h "register" = some sp
  method_mem : p ∈ ps ∧ p.gap = false ∧ p.obs.type = "go.method"
  via : Via I ps w h via p
  role : p.role = .source ∨ p.role = .generated
  type : ∃ t, text h "type" = some t ∧ text p "type" = some t
  method : ∃ t, text s "method" = some t ∧ text p "method" = some t

theorem Via.length {I : Inputs} {ps : List Placed} {w : Way} {user p : Placed} {via : List Placed}
    (h : Via I ps w user via p) : via.length = w.size := by
  cases w with
  | unqualified => simp [h.1, Way.size]
  | qualified => obtain ⟨i, l, m, rfl, -⟩ := h; rfl

theorem mem_toOperation {I : Inputs} {ps c : List Placed} {s : Placed} :
    c ∈ chainsAt ps I.toOperation s ↔ ∃ via g, c = s :: via ++ [g] ∧ Calls I ps s via g := by
  simp only [Inputs.toOperation, Inputs.operation, mem_chainsAt, callStep, step_takes, stubMethod,
    mem_link (c := [s]) (u := 0) (n := 1) rfl rfl, List.mem_singleton, Bool.and_eq_true]
  have h (via : List Placed) : ([s] ++ via)[0]? = some s := rfl
  simp only [agrees_iff (h _), Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, via, g, rfl, h3, h4, h5, h6, ⟨h7, h8⟩, h9⟩
    exact ⟨via, g, rfl, ⟨h1, h2⟩, ⟨h3, h5, h6⟩, h4, h7, h8, h9⟩
  · rintro ⟨via, g, rfl, h⟩
    exact ⟨⟨h.call.1, h.call.2, by simp⟩, via, g, rfl, h.mem.1, h.via, h.mem.2.1, h.mem.2.2,
      ⟨h.constructor, h.method⟩, h.operation⟩

theorem regStep_iff {c : List Placed} {s r : Placed} {ps : List Placed} (h : c[0]? = some s) :
    r ∈ ps ∧ regStep.takes c r = true ↔ Candidate ps s r := by
  simp only [regStep, step_takes, List.mem_singleton, Bool.and_eq_true, pairs_iff h, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2, h3, -, -, h4, h5⟩
    exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨h1, h2, h3, trivial, by simp, h4, h5⟩

theorem mem_serviceOf {I : Inputs} {ps c d : List Placed} {w : Way} {called : Bool} {n : Nat}
    {g r : Placed} (hn : c.length = n + 2) (hg : c[n]? = some g) (hr : c[n + 1]? = some r) :
    d ∈ extend ps (I.serviceOf n w called) c ↔ ∃ via v, d = c ++ via ++ [v] ∧
      Registers I ps w g r via v (called = true) := by
  simp only [Inputs.serviceOf, mem_link hn hr, stubService, Bool.and_eq_true, agrees_iff (at_left hr),
    field_eq (at_left hg), beq_iff_eq]
  refine exists_congr fun via => exists_congr fun v => and_congr_right fun _ => ?_
  have h : (((text v "service").any fun x => (text g "operation").any (serves x)) = called) ↔
      ((∃ x o m, text v "service" = some x ∧ text g "operation" = some o ∧
        o.toList = '/' :: x.toList ++ '/' :: m) ↔ called = true) := by
    rw [Bool.eq_iff_iff]
    refine iff_congr ?_ Iff.rfl
    simp only [Option.any_eq_true, serves_iff]
    grind
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h3, h4⟩, h2, h5, h.1 h6⟩
  · intro h2
    exact ⟨h2.mem.1, h2.via, h2.mem.2.1, h2.mem.2.2, h2.register, h.2 h2.service⟩

theorem sameOperation_iff {ps c : List Placed} {s n : Nat} {g v g' : Placed} (hg : c[s]? = some g)
    (hv : c[n]? = some v) :
    g' ∈ ps ∧ (sameOperation s n).takes c g' = true ↔ SameOperation ps g v g' := by
  simp only [sameOperation, step_takes, sameFile_iff hv, hg, List.mem_singleton, Option.mem_def,
    Option.some.injEq, forall_eq', Option.bind_some]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, -⟩; exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5, trivial⟩

theorem mem_registration {I : Inputs} {ps c d : List Placed} {w : Way} {n : Nat} {s g : Placed}
    (hn : c.length = n + 1) (hs : c[0]? = some s) (hg : c[n]? = some g) :
    d ∈ extend ps (I.registration n w) c ↔ ∃ r via v g', d = c ++ r :: via ++ [v, g'] ∧
      Candidate ps s r ∧ Registers I ps w g r via v True ∧ SameOperation ps g v g' := by
  simp only [Inputs.registration, List.cons_append, mem_extend_cons, mem_extend_append, mem_extend_nil]
  have hr (r : Placed) : (c ++ [r])[n + 1]? = some r := at_length hn
  have hl (r : Placed) : (c ++ [r]).length = n + 2 := by simp [hn]
  have hv {w' : Way} {r v : Placed} {via : List Placed} (h : Via I ps w' r via v) :
      (c ++ [r] ++ via ++ [v])[n + 2 + w'.size]? = some v :=
    at_length (by simp [hn, h.length]; omega)
  constructor
  · rintro ⟨r, hrm, h1, m, hm, g', hgm, h2, rfl⟩
    obtain ⟨via, v, rfl, h3⟩ := (mem_serviceOf (hl r) (at_left hg) (hr r)).1 hm
    refine ⟨r, via, v, g', by simp, (regStep_iff hs).1 ⟨hrm, h1⟩, by simpa using h3,
      (sameOperation_iff ?_ (hv h3.via)).1 ⟨hgm, h2⟩⟩
    simpa using at_left hg
  · rintro ⟨r, via, v, g', rfl, h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := (regStep_iff hs).2 h1
    obtain ⟨h6, h7⟩ := (sameOperation_iff (c := c ++ [r] ++ via ++ [v]) (s := n)
      (by simpa using at_left hg) (hv h2.via)).2 h3
    exact ⟨r, h4, h5, _, (mem_serviceOf (hl r) (at_left hg) (hr r)).2 ⟨via, v, rfl, by simpa using h2⟩,
      g', h6, h7, by simp⟩

theorem mem_definition {I : Inputs} {ps c d : List Placed} {w : Way} {n k : Nat} {s r : Placed}
    (hn : c.length = n + 1) (hs : c[0]? = some s) (hr : c[k]? = some r) :
    d ∈ extend ps (I.definition k n w) c ↔ ∃ h via p, d = c ++ h :: via ++ [p] ∧
      Handles I ps w s r h via p := by
  have hh (h : Placed) : (c ++ [h])[n + 1]? = some h := at_length hn
  have hl (h : Placed) : (c ++ [h]).length = n + 2 := by simp [hn]
  simp only [Inputs.definition, mem_extend_cons, mem_link (hl _) (hh _), method, handlerStep, step_takes,
    sameFile_iff hr, hr, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_singleton,
    Option.bind_some, agrees_iff (at_left (hh _)), agrees_iff (at_left (at_left hs))]
  constructor
  · rintro ⟨h, h1, ⟨h2, h3, h4, -, h5⟩, via, p, rfl, h6, h7, h8, h9, ⟨h10, h11⟩, h12⟩
    refine ⟨h, via, p, by simp, ⟨h1, h2, h3⟩, ⟨h4.1, h4.2, ?_⟩, ⟨h6, h8, h9⟩, h7, h10, h11, h12⟩
    obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.1 h5.1
    exact ⟨sp, hsp, h5.2.trans hsp⟩
  · rintro ⟨h, via, p, rfl, h1⟩
    obtain ⟨sp, h2, h3⟩ := h1.same.2.2
    exact ⟨h, h1.mem.1, ⟨h1.mem.2.1, h1.mem.2.2, ⟨h1.same.1, h1.same.2.1⟩, by simp, by simp [h2, h3]⟩,
      via, p, by simp, h1.method_mem.1, h1.via, h1.method_mem.2.1, h1.method_mem.2.2,
      ⟨h1.role, h1.type⟩, h1.method⟩

/-! ## The answers, both ways

`mem_operation` to `mem_definitions` give the derivations with their supports, and the theorems after
them the values. -/

/-- The declaration `p` of the operation of `g`, in the repository of that code. -/
structure Declares (ps : List Placed) (g p : Placed) : Prop where
  mem : p ∈ ps ∧ p.gap = false ∧ p.obs.type = "proto.rpc"
  repo : p.repo = g.repo
  ident : ∃ i, g.ident = some i ∧ p.ident = some i

theorem Calls.length {I : Inputs} {ps via : List Placed} {s g : Placed} (h : Calls I ps s via g) :
    (s :: via).length = 4 := by simp [h.via.length, Way.size]

theorem Calls.at_stub {I : Inputs} {ps via : List Placed} {s g : Placed} (h : Calls I ps s via g) :
    (s :: via ++ [g])[4]? = some g := at_length h.length

theorem Calls.asks {I : Inputs} {ps via : List Placed} {s g : Placed} (h : Calls I ps s via g) :
    ∀ q ∈ [.operation, .contract, .registrations, .definitions], (table I).asks q s = true := by
  simp [table, callTypes, h.call]

theorem mem_operation {I : Inputs} {ps : List Placed} {s : Placed} {d : Derivation} :
    d ∈ derivations (table I) ps .operation s ↔ d.rule = I.operationRule ∧
      ∃ via g, d.chain = s :: via ++ [g] ∧ Calls I ps s via g := by
  simp only [mem_derivations, table, List.mem_singleton]
  constructor
  · rintro ⟨-, hr, hc⟩
    rw [hr] at hc
    exact ⟨hr, mem_toOperation.1 hc⟩
  · rintro ⟨hr, via, g, hc, h⟩
    refine ⟨by simp [callTypes, h.call], hr, ?_⟩
    rw [hr]
    exact mem_toOperation.2 ⟨via, g, hc, h⟩

theorem mem_contract {I : Inputs} {ps : List Placed} {s : Placed} {d : Derivation} :
    d ∈ derivations (table I) ps .contract s ↔ d.rule = I.contractRule ∧
      ∃ via g p, d.chain = s :: via ++ [g, p] ∧ Calls I ps s via g ∧ Declares ps g p := by
  have key (c : List Placed) : c ∈ chainsAt ps I.contractRule.steps s ↔
      ∃ via g p, c = s :: via ++ [g, p] ∧ Calls I ps s via g ∧ Declares ps g p := by
    have e : I.contractRule.steps = callStep :: (I.operation 1 ++ [rpcStep stubAt]) := rfl
    have e' : I.toOperation = callStep :: I.operation 1 := rfl
    rw [e, mem_chainsAt]
    simp only [mem_extend_append, mem_extend_cons, mem_extend_nil]
    constructor
    · rintro ⟨h0, m, hm, p, hp, ht, rfl⟩
      obtain ⟨via, g, rfl, h⟩ := mem_toOperation.1 (e' ▸ mem_chainsAt.2 ⟨h0, hm⟩)
      refine ⟨via, g, p, by simp, h, ?_⟩
      simp only [rpcStep, step_takes, stubAt, h.at_stub, List.mem_singleton, Option.any_some,
        beq_iff_eq, Option.mem_def, Option.some.injEq, forall_eq', Option.bind_some] at ht
      exact ⟨⟨hp, ht.1, ht.2.1⟩, ht.2.2.1.symm, ht.2.2.2.1⟩
    · rintro ⟨via, g, p, rfl, h, hd⟩
      obtain ⟨h0, hm⟩ := mem_chainsAt.1 (e' ▸ mem_toOperation.2 ⟨via, g, rfl, h⟩)
      refine ⟨h0, _, hm, p, hd.mem.1, ?_, by simp⟩
      simp only [rpcStep, step_takes, stubAt, h.at_stub, List.mem_singleton, Option.any_some,
        beq_iff_eq, Option.mem_def, Option.some.injEq, forall_eq', Option.bind_some]
      exact ⟨hd.mem.2.1, hd.mem.2.2, hd.repo.symm, hd.ident, trivial⟩
  simp only [mem_derivations, table, List.mem_singleton]
  constructor
  · rintro ⟨-, hr, hc⟩
    rw [hr] at hc
    exact ⟨hr, (key _).1 hc⟩
  · rintro ⟨hr, via, g, p, hc, h, hd⟩
    refine ⟨by simp [callTypes, h.call], hr, ?_⟩
    rw [hr]
    exact (key _).2 ⟨via, g, p, hc, h, hd⟩

/-- The registration `r` serves the operation that `s` calls by `g`: the observations of the whole
chain, from the call to the second look at the operation. -/
structure Serves (I : Inputs) (ps : List Placed) (v : Way) (s : Placed) (via : List Placed) (g r : Placed)
    (via' : List Placed) (x g' : Placed) : Prop where
  calls : Calls I ps s via g
  candidate : Candidate ps s r
  registers : Registers I ps v g r via' x True
  operation : SameOperation ps g x g'

theorem mem_toRegistration {I : Inputs} {ps c : List Placed} {v : Way} {s : Placed} :
    c ∈ chainsAt ps (I.toRegistration v) s ↔ ∃ via g r via' x g',
      c = s :: via ++ [g, r] ++ via' ++ [x, g'] ∧ Serves I ps v s via g r via' x g' := by
  have e : I.toRegistration v = callStep :: (I.operation 1 ++ I.registration stubAt v) := rfl
  have e' : I.toOperation = callStep :: I.operation 1 := rfl
  rw [e, mem_chainsAt, mem_extend_append]
  constructor
  · rintro ⟨h0, m, hm, hd⟩
    obtain ⟨via, g, rfl, h⟩ := mem_toOperation.1 (e' ▸ mem_chainsAt.2 ⟨h0, hm⟩)
    obtain ⟨r, via', x, g', rfl, h1, h2, h3⟩ := (mem_registration (s := s) (g := g)
      (by simpa [stubAt] using h.length) rfl h.at_stub).1 hd
    exact ⟨via, g, r, via', x, g', by simp, h, h1, h2, h3⟩
  · rintro ⟨via, g, r, via', x, g', rfl, h, h1, h2, h3⟩
    obtain ⟨h0, hm⟩ := mem_chainsAt.1 (e' ▸ mem_toOperation.2 ⟨via, g, rfl, h⟩)
    exact ⟨h0, _, hm, (mem_registration (s := s) (g := g) (by simpa [stubAt] using h.length) rfl
      h.at_stub).2 ⟨r, via', x, g', by simp, h1, h2, h3⟩⟩

theorem Serves.at_registration {I : Inputs} {ps via via' : List Placed} {v : Way} {s g r x g' : Placed}
    (h : Serves I ps v s via g r via' x g') :
    (s :: via ++ [g, r] ++ via' ++ [x, g'])[stubAt + 1]? = some r := by
  have := h.calls.length
  simp only [List.append_assoc]
  exact at_length_succ this

theorem Serves.length {I : Inputs} {ps via via' : List Placed} {v : Way} {s g r x g' : Placed}
    (h : Serves I ps v s via g r via' x g') :
    (s :: via ++ [g, r] ++ via' ++ [x, g']).length = stubAt + 3 + v.size + 1 := by
  have := h.calls.length
  simp only [List.length_append, this, h.registers.via.length, List.length_cons, List.length_nil, stubAt]
  omega

theorem mem_toDefinition {I : Inputs} {ps c : List Placed} {v w : Way} {s : Placed} :
    c ∈ chainsAt ps (I.toDefinition v w) s ↔ ∃ via g r via' x g' h via'' p,
      c = s :: via ++ [g, r] ++ via' ++ [x, g', h] ++ via'' ++ [p] ∧
        Serves I ps v s via g r via' x g' ∧ Handles I ps w s r h via'' p := by
  have e : I.toDefinition v w = callStep :: ((I.operation 1 ++ I.registration stubAt v) ++
    I.definition (stubAt + 1) (stubAt + 3 + v.size) w) := rfl
  have e' : I.toRegistration v = callStep :: (I.operation 1 ++ I.registration stubAt v) := rfl
  rw [e, mem_chainsAt, mem_extend_append]
  constructor
  · rintro ⟨h0, m, hm, hd⟩
    obtain ⟨via, g, r, via', x, g', rfl, h⟩ := mem_toRegistration.1 (e' ▸ mem_chainsAt.2 ⟨h0, hm⟩)
    obtain ⟨a, via'', p, rfl, h1⟩ := (mem_definition (s := s) h.length rfl h.at_registration).1 hd
    exact ⟨via, g, r, via', x, g', a, via'', p, by simp, h, h1⟩
  · rintro ⟨via, g, r, via', x, g', a, via'', p, rfl, h, h1⟩
    obtain ⟨h0, hm⟩ := mem_chainsAt.1 (e' ▸ mem_toRegistration.2 ⟨via, g, r, via', x, g', rfl, h⟩)
    exact ⟨h0, _, hm, (mem_definition (s := s) h.length rfl h.at_registration).2 ⟨a, via'', p, by simp, h1⟩⟩

theorem mem_ways (w : Way) : w ∈ ways := by cases w <;> simp [ways]

theorem mem_registrations {I : Inputs} {ps : List Placed} {s : Placed} {d : Derivation} :
    d ∈ derivations (table I) ps .registrations s ↔ ∃ v via g r via' x g', d.rule = I.registrationRule v ∧
      d.chain = s :: via ++ [g, r] ++ via' ++ [x, g'] ∧ Serves I ps v s via g r via' x g' := by
  simp only [mem_derivations, table, List.mem_map]
  constructor
  · rintro ⟨-, ⟨v, -, hr⟩, hc⟩
    rw [← hr] at hc
    obtain ⟨via, g, r, via', x, g', h1, h2⟩ := mem_toRegistration.1 hc
    exact ⟨v, via, g, r, via', x, g', hr.symm, h1, h2⟩
  · rintro ⟨v, via, g, r, via', x, g', hr, hc, h⟩
    refine ⟨by simp [callTypes, h.calls.call], ⟨v, mem_ways v, hr.symm⟩, ?_⟩
    rw [hr]
    exact mem_toRegistration.2 ⟨via, g, r, via', x, g', hc, h⟩

theorem mem_definitions {I : Inputs} {ps : List Placed} {s : Placed} {d : Derivation} :
    d ∈ derivations (table I) ps .definitions s ↔ ∃ v w via g r via' x g' h via'' p,
      d.rule = I.definitionRule v w ∧
      d.chain = s :: via ++ [g, r] ++ via' ++ [x, g', h] ++ via'' ++ [p] ∧
        Serves I ps v s via g r via' x g' ∧ Handles I ps w s r h via'' p := by
  simp only [mem_derivations, table, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨-, ⟨v, -, w, -, hr⟩, hc⟩
    rw [← hr] at hc
    obtain ⟨via, g, r, via', x, g', h, via'', p, h1, h2⟩ := mem_toDefinition.1 hc
    exact ⟨v, w, via, g, r, via', x, g', h, via'', p, hr.symm, h1, h2⟩
  · rintro ⟨v, w, via, g, r, via', x, g', a, via'', p, hr, hc, h⟩
    refine ⟨by simp [callTypes, h.1.calls.call], ⟨v, mem_ways v, w, mem_ways w, hr.symm⟩, ?_⟩
    rw [hr]
    exact mem_toDefinition.2 ⟨via, g, r, via', x, g', a, via'', p, hc, h⟩

theorem operationOf_eq {c : List Placed} {g : Placed} {o : String} (h : c[stubAt]? = some g)
    (ho : text g "operation" = some o) : operationOf c stubAt = .operation o := by
  rw [operationOf, field_eq h, ho]
  rfl

/-- **An operation is the wire name in generated code that the call leads to**, and nothing else. -/
theorem operation_iff {I : Inputs} {ps : List Placed} {s : Placed} {x : Value} :
    (∃ d ∈ derivations (table I) ps .operation s, d.value = x) ↔
      ∃ via g o, Calls I ps s via g ∧ text g "operation" = some o ∧ x = .operation o := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hr, via, g, hc, h⟩ := mem_operation.1 hd
    obtain ⟨o, ho⟩ := h.operation
    refine ⟨via, g, o, h, ho, ?_⟩
    rw [Derivation.value, hr, hc]
    exact operationOf_eq h.at_stub ho
  · rintro ⟨via, g, o, h, ho, rfl⟩
    refine ⟨⟨I.operationRule, s :: via ++ [g]⟩, mem_operation.2 ⟨rfl, via, g, rfl, h⟩, ?_⟩
    exact operationOf_eq h.at_stub ho

/-- **A contract is an operation that a `.proto` file declares**, in the repository of the generated
code. -/
theorem contract_iff {I : Inputs} {ps : List Placed} {s : Placed} {x : Value} :
    (∃ d ∈ derivations (table I) ps .contract s, d.value = x) ↔
      ∃ via g o p, Calls I ps s via g ∧ text g "operation" = some o ∧ Declares ps g p ∧
        x = .operation o := by
  have at_ {via g p} (h : Calls I ps s via g) : (s :: via ++ [g, p])[4]? = some g :=
    at_length h.length
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hr, via, g, p, hc, h, hp⟩ := mem_contract.1 hd
    obtain ⟨o, ho⟩ := h.operation
    refine ⟨via, g, o, p, h, ho, hp, ?_⟩
    rw [Derivation.value, hr, hc]
    exact operationOf_eq (at_ h) ho
  · rintro ⟨via, g, o, p, h, ho, hp, rfl⟩
    refine ⟨⟨I.contractRule, s :: via ++ [g, p]⟩, mem_contract.2 ⟨rfl, via, g, p, rfl, h, hp⟩, ?_⟩
    exact operationOf_eq (at_ h) ho

/-- **The registrations are those of production code that lead to the service with the operation.**
Each is one answer, so two servers of one service are two. -/
theorem registrations_iff {I : Inputs} {ps : List Placed} {s : Placed} {x : Value} :
    (∃ d ∈ derivations (table I) ps .registrations s, d.value = x) ↔
      ∃ v via g r via' y g', Serves I ps v s via g r via' y g' ∧ x = .registration r.id none := by
  have value {v via g r via' y g'} (h : Serves I ps v s via g r via' y g') :
      (I.registrationRule v).value (s :: via ++ [g, r] ++ via' ++ [y, g']) =
        .registration r.id none := by
    simp only [Inputs.registrationRule, h.at_registration]
    rfl
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨v, via, g, r, via', y, g', hr, hc, h⟩ := mem_registrations.1 hd
    exact ⟨v, via, g, r, via', y, g', h, by rw [Derivation.value, hr, hc, value h]⟩
  · rintro ⟨v, via, g, r, via', y, g', h, rfl⟩
    exact ⟨⟨I.registrationRule v, _⟩, mem_registrations.2 ⟨v, via, g, r, via', y, g', rfl, rfl, h⟩,
      value h⟩

/-- **The definitions are the methods of the handlers of those registrations**, with the name of the
call. -/
theorem definitions_iff {I : Inputs} {ps : List Placed} {s : Placed} {x : Value} :
    (∃ d ∈ derivations (table I) ps .definitions s, d.value = x) ↔
      ∃ v w via g r via' y g' h via'' p, Serves I ps v s via g r via' y g' ∧
        Handles I ps w s r h via'' p ∧ x = .definition (definitionOf p) := by
  have value (v w : Way) (c : List Placed) (p : Placed) :
      (I.definitionRule v w).value (c ++ [p]) = .definition (definitionOf p) := by
    simp [Inputs.definitionRule]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨v, w, via, g, r, via', y, g', h, via'', p, hr, hc, h1, h2⟩ := mem_definitions.1 hd
    refine ⟨v, w, via, g, r, via', y, g', h, via'', p, h1, h2, ?_⟩
    rw [Derivation.value, hr, hc, value]
  · rintro ⟨v, w, via, g, r, via', y, g', h, via'', p, h1, h2, rfl⟩
    refine ⟨⟨I.definitionRule v w, _⟩,
      mem_definitions.2 ⟨v, w, via, g, r, via', y, g', h, via'', p, rfl, rfl, h1, h2⟩, ?_⟩
    exact value v w _ p

/-! ## What the supports of an answer are like -/

/-- **Only production code registers.** A test double, an example and generated code answer nothing. -/
theorem registration_is_production {I : Inputs} {ps : List Placed} {s : Placed} {d : Derivation}
    (h : d ∈ derivations (table I) ps .registrations s ∨ d ∈ derivations (table I) ps .definitions s) :
    ∃ r ∈ d.chain, Candidate ps s r ∧ ∀ y ∈ d.chain, y.obs.type = "grpc.registration" → y = r := by
  have via_ {w user p via} (h : Via I ps w user via p) : ∀ y ∈ via, y.obs.type ≠ "grpc.registration" := by
    cases w with
    | unqualified => simp [h.1]
    | qualified =>
      obtain ⟨i, l, m, rfl, h⟩ := h
      have := h.types
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      rintro y (rfl | rfl | rfl) hy <;> simp_all
  have serves {v via g r via' x g'} (h : Serves I ps v s via g r via' x g') :
      ∀ y ∈ s :: via ++ [g, r] ++ via' ++ [x, g'], y.obs.type = "grpc.registration" → y = r := by
    have h1 := h.calls.call.2
    have h2 := via_ h.calls.via
    have h3 := h.calls.mem.2.2
    have h4 := via_ h.registers.via
    have h5 := h.registers.mem.2.2
    have h6 := h.operation.mem.2.2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    grind
  rcases h with h | h
  · obtain ⟨v, via, g, r, via', x, g', -, hc, h⟩ := mem_registrations.1 h
    rw [hc]
    exact ⟨r, by simp, h.candidate, serves h⟩
  · obtain ⟨v, w, via, g, r, via', x, g', a, via'', p, -, hc, h, h'⟩ := mem_definitions.1 h
    rw [hc]
    refine ⟨r, by simp, h.candidate, ?_⟩
    have h1 := serves h
    have h2 := h'.mem.2.2
    have h3 := via_ h'.via
    have h4 := h'.method_mem.2.2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢
    grind

theorem follows_repo {I : Inputs} {m x : ModFile} {t : String} (h : I.follows m t x = true) :
    x.repo = m.repo ∨ I.outside m t = some x := by
  simp only [Inputs.follows] at h
  split at h
  · split at h
    · exact .inl (by simp_all)
    · exact .inr (by simpa using h)
  · exact .inr (by simp_all)

/-- **A name leads to another repository in two ways**: its pin is the release that the user's `go.mod`
requires, or a `replace` there names a folder that is given as that repository's. -/
theorem Route.other_repo {I : Inputs} {ps : List Placed} {user i l m p : Placed}
    (h : Route I ps user i l m p) (hne : p.repo ≠ user.repo) : p.repo = m.repo ∧ l.repo = user.repo ∧
      ((l.obs.type = "go.requirement" ∧
          ∃ v, text l "version" = some v ∧ I.release (modOf m) = some v) ∨
        l.obs.type = "go.replace" ∧ ∃ t, text l "target" = some t ∧
          I.outside (modOf l) t = some (modOf m)) := by
  obtain ⟨name, pkg, -, -, hh⟩ := h.holds
  have h1 : m.repo = p.repo := by
    simp only [Inputs.holds, Bool.and_eq_true, beq_iff_eq] at hh
    exact hh.1.1
  have h2 : l.repo = user.repo := by
    have := h.governs
    simp only [Inputs.governs, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1.trans h.file.1
  refine ⟨h1.symm, h2, ?_⟩
  have h3 : m.repo ≠ l.repo := by rw [h1, h2]; exact hne
  have ht := h.types.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | ht | ht
  · exact absurd (congrArg ModFile.repo (h.own ht).1) h3
  · obtain ⟨-, -, -, h4 | ⟨v, h4, h5⟩⟩ := h.required ht
    · exact absurd h4.symm h3
    · exact .inl ⟨ht, v, h5, h4⟩
  · obtain ⟨-, t, h4, h5⟩ := h.replaced ht
    exact .inr ⟨ht, t, h4, (follows_repo h5).resolve_left h3⟩

/-! ## Nothing vanishes -/

/-- A chain without an AI's word is a chain. -/
theorem known_mem {ps : List Placed} {steps : List Step} {c d : List Placed}
    (h : d ∈ extend (ps.filter (!·.origin.isAI)) steps c) : d ∈ extend ps steps c := by
  induction steps generalizing c with
  | nil => exact h
  | cons st rest ih =>
    obtain ⟨p, hp, ht, h⟩ := mem_extend_cons.1 h
    exact mem_extend_cons.2 ⟨p, (List.mem_filter.1 hp).1, ht, ih h⟩

private theorem debt_or {ps : List Placed} {D : Debt} {s : Placed} {c : List Placed}
    (hc : c ∈ chainsAt ps D.upto s) :
    (∃ w ∈ D.ways, ∃ d, d ∈ extend ps w c) ∨ ∃ x ∈ D.unlinked ps s, x.support = ids c := by
  by_cases h : ∀ w ∈ D.ways, extend (ps.filter (!·.origin.isAI)) w c = []
  · refine .inr ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hc, ?_⟩), rfl⟩
    simpa using h
  · simp only [not_forall] at h
    obtain ⟨w, hw, h⟩ := h
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ h
    exact .inl ⟨w, hw, d, known_mem hd⟩

/-- **No operation goes past the contract**: a generated method that the call leads to has a declaration, or
it is an open item of `contract`. -/
theorem contract_accounted {I : Inputs} {ps via : List Placed} {s g : Placed} (h : Calls I ps s via g) :
    (∃ p, Declares ps g p) ∨ ∃ x ∈ unlinkedAt (table I) ps .contract s, x.support = ids (s :: via ++ [g]) := by
  rcases debt_or (D := I.contractDebt) (mem_toOperation.2 ⟨via, g, rfl, h⟩) with ⟨w, hw, d, hd⟩ | ⟨x, hx, hsup⟩
  · obtain rfl : w = [rpcStep stubAt] := by simpa [Inputs.contractDebt] using hw
    obtain ⟨p, hp, ht, -⟩ := mem_extend_cons.1 hd
    simp only [rpcStep, step_takes, stubAt, h.at_stub, List.mem_singleton, Option.any_some,
      beq_iff_eq, Option.mem_def, Option.some.injEq, forall_eq', Option.bind_some] at ht
    exact .inl ⟨p, ⟨hp, ht.1, ht.2.1⟩, ht.2.2.1.symm, ht.2.2.2.1⟩
  · refine .inr ⟨x, ?_, hsup⟩
    simp only [unlinkedAt, h.asks .contract (by simp), ite_true, List.mem_flatMap]
    exact ⟨I.contractDebt, by simp [table], hx⟩

/-- **A clear contract leaves one operation.** -/
theorem contract_settles {I : Inputs} {S : Scan} {s : Placed} (h : Clear (table I) S .contract s) :
    ∃ v, ∀ d ∈ derivations (table I) S.placed .operation s, d.value = v := by
  obtain ⟨⟨v, hv⟩, -, hn⟩ := h
  refine ⟨v, fun d hd => ?_⟩
  obtain ⟨via, g, o, hc, ho, hx⟩ := operation_iff.1 ⟨d, hd, rfl⟩
  rcases contract_accounted hc with ⟨p, hp⟩ | ⟨x, hx, -⟩
  · obtain ⟨d', hd', he⟩ := contract_iff.2 ⟨via, g, o, p, hc, ho, hp, rfl⟩
    rw [hx, ← he, hv d' hd']
  · rw [hn] at hx; cases hx

/-- **No registration vanishes.** Each one that can be for the called service gives an answer, leads to
generated code of another service, or is an open item of `registrations` and of `definitions`. -/
theorem registration_accounted {I : Inputs} {ps via : List Placed} {s g r : Placed}
    (h : Calls I ps s via g) (hr : Candidate ps s r) :
    (∃ v via' x g', Serves I ps v s via g r via' x g') ∨
      (∃ v via' x, Registers I ps v g r via' x False) ∨
      ∀ q ∈ [.registrations, .definitions], ∃ x ∈ unlinkedAt (table I) ps q s,
        x.support = ids (s :: via ++ [g, r]) := by
  have hl : (s :: via ++ [g]).length = stubAt + 1 := by simpa [stubAt] using h.length
  have hs : (s :: via ++ [g])[0]? = some s := rfl
  obtain ⟨hrm, hrt⟩ := (regStep_iff hs).2 hr
  have e : I.toOperation ++ [regStep] = callStep :: (I.operation 1 ++ [regStep]) := rfl
  have hc : s :: via ++ [g, r] ∈ chainsAt ps I.regDebt.upto s := by
    obtain ⟨h0, hm⟩ := mem_chainsAt.1 (mem_toOperation.2 ⟨via, g, rfl, h⟩)
    exact mem_chainsAt.2 ⟨h0, mem_extend_append.2 ⟨_, hm, mem_extend_cons.2 ⟨r, hrm, hrt,
      mem_extend_nil.2 (by simp)⟩⟩⟩
  rcases debt_or hc with ⟨w, hw, d, hd⟩ | ⟨x, hx, hsup⟩
  · simp only [Inputs.regDebt, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hg : (s :: via ++ [g, r])[stubAt]? = some g := at_length h.length
    have hr' : (s :: via ++ [g, r])[stubAt + 1]? = some r := at_length_succ h.length
    have hl' : (s :: via ++ [g, r]).length = stubAt + 2 := by simpa [stubAt] using h.length
    obtain ⟨v, -, rfl | rfl⟩ := hw
    · left
      have : d ∈ extend ps (I.registration stubAt v) (s :: via ++ [g]) :=
        mem_extend_cons.2 ⟨r, hrm, hrt, by simpa using hd⟩
      obtain ⟨r', via', x, g', hd', h1, h2, h3⟩ := (mem_registration hl hs h.at_stub).1 this
      obtain ⟨m, hm, -⟩ := mem_extend_append.1 hd
      obtain ⟨y, hy, -⟩ := extend_prefix hm
      obtain ⟨z, hz, -⟩ := extend_prefix hd
      obtain rfl : r' = r := by
        rw [hd'] at hz
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hz
        have := List.append_cancel_left (List.cons.inj hz).2
        exact (List.cons.inj (List.cons.inj this).2).1
      exact ⟨v, via', x, g', h, h1, h2, h3⟩
    · obtain ⟨via', x, -, h1⟩ := (mem_serviceOf hl' hg hr').1 hd
      exact .inr (.inl ⟨v, via', x, by simpa using h1⟩)
  · refine .inr (.inr fun q hq => ⟨x, ?_, hsup⟩)
    simp only [unlinkedAt, h.asks q (by simp_all), ite_true, List.mem_flatMap]
    refine ⟨I.regDebt, ?_, hx⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [table]

/-- **No handler vanishes** either: a registration that answers gives a definition or is an open item of
`definitions`. -/
theorem handler_accounted {I : Inputs} {ps via via' : List Placed} {v : Way} {s g r x g' : Placed}
    (h : Serves I ps v s via g r via' x g') :
    (∃ w a via'' p, Handles I ps w s r a via'' p) ∨
      ∃ y ∈ unlinkedAt (table I) ps .definitions s,
        y.support = ids (s :: via ++ [g, r] ++ via' ++ [x, g']) := by
  have hc : _ ∈ chainsAt ps (I.defDebt v).upto s := mem_toRegistration.2 ⟨via, g, r, via', x, g', rfl, h⟩
  rcases debt_or hc with ⟨w, hw, d, hd⟩ | ⟨y, hy, hsup⟩
  · simp only [Inputs.defDebt, List.mem_map] at hw
    obtain ⟨w, -, rfl⟩ := hw
    obtain ⟨a, via'', p, -, h1⟩ := (mem_definition (s := s) h.length rfl h.at_registration).1 hd
    exact .inl ⟨w, a, via'', p, h1⟩
  · refine .inr ⟨y, ?_, hsup⟩
    simp only [unlinkedAt, h.calls.asks .definitions (by simp), ite_true, List.mem_flatMap]
    exact ⟨I.defDebt v, by simp [table, mem_ways], hy⟩

/-- With an open item, no answer of the question is confirmed. -/
theorem not_supported_of_unlinked {T : Table} {S : Scan} {q : Question} {s : Placed} {x : Unlinked}
    (h : x ∈ unlinkedAt T S.placed q s) : ¬ Supported T S q s := fun hs =>
  List.eq_nil_iff_forall_not_mem.1 hs.1.2.2 x h

/-! ## The clients of a file -/

/-- **What a client of a file is**: an import, a line of its `go.mod` and a module that lead to the package
of a generated method. The import says nothing of how the file uses the package. -/
theorem mem_toClient {I : Inputs} {ps : List Placed} {i : Placed} {d : List Placed} :
    d ∈ chainsAt ps I.toClient i ↔ i.gap = false ∧ i.obs.type = "go.import" ∧
      ∃ l ∈ ps, (I.lineStep 0).takes [i] l = true ∧ ∃ m ∈ ps, (I.moduleStep 1).takes [i, l] m = true ∧
        ∃ p ∈ ps, d = [i, l, m, p] ∧ p.gap = false ∧ p.obs.type = "grpc.stub-method" ∧
          ∃ name pkg, text l "module" = some name ∧ text i "package" = some pkg ∧
            I.holds (modOf m) name pkg p.repo p.path = true := by
  simp only [Inputs.toClient, mem_chainsAt, mem_extend_cons, mem_extend_nil, List.cons_append,
    List.nil_append, step_takes, List.mem_singleton, and_true, reduceCtorEq, Option.mem_def,
    false_implies, implies_true, Inputs.reaches, field, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.any_some, Option.bind_some, Option.any_eq_true]
  grind

/-- **A call that has an operation has its method among the clients of its file.** So nothing that the rules
can follow is a call that the warning leaves out. -/
theorem client_of_operation {I : Inputs} {ps : List Placed} {c : Placed} {d : List Placed}
    (h : d ∈ chainsAt ps I.toOperation c) : ∃ i ∈ ps, i.repo = c.repo ∧ i.path = c.path ∧
      ∃ e ∈ chainsAt ps I.toClient i, d = c :: e := by
  rw [Inputs.toOperation, mem_chainsAt, Inputs.operation, mem_link (c := [c]) (user := c) (u := 0) (n := 1) rfl rfl] at h
  obtain ⟨-, via, p, rfl, hp, ⟨i, l, m, rfl, r⟩, hg, ht, -⟩ := h
  obtain ⟨name, pkg, h1, h2, h3⟩ := r.holds
  have hin : (inside name pkg).isSome := by
    simp only [Inputs.holds, Bool.and_eq_true, Option.any_eq_true] at h3
    obtain ⟨⟨-, x, hx, -⟩, -⟩ := h3
    simp [hx]
  refine ⟨i, r.mem.1, r.file.1, r.file.2, [i, l, m, p], mem_toClient.2 ⟨r.gap.1, r.types.1, l, r.mem.2.1,
    (lineStep_iff rfl).2 ⟨r.gap.2.1, r.types.2.1, r.governs, name, pkg, h1, h2, hin,
      fun h => (r.required h).1 _ h1, fun h => (r.replaced h).1 _ h1⟩, m, r.mem.2.2,
    (moduleStep_iff rfl r.types.2.1).2 ⟨r.gap.2.2, r.types.2.2, r.own, fun h => (r.required h).2,
      fun h => (r.replaced h).2⟩, p, hp, rfl, hg, ht, name, pkg, h1, h2, h3⟩, rfl⟩

/-! ## The table is well formed -/

/-- The kinds of steps in a trace, at any position. -/
inductive Part (I : Inputs) : Step → Prop
  | call : Part I callStep
  | import_ (u : Nat) : Part I (importStep u)
  | line (n : Nat) : Part I (I.lineStep n)
  | module_ (n : Nat) : Part I (I.moduleStep n)
  | stub (w : Way) (u n : Nat) : Part I (I.arrive w u n stubMethod)
  | reg : Part I regStep
  | service (w : Way) (u n s r : Nat) (b : Bool) : Part I (I.arrive w u n (stubService s r b))
  | same (s g : Nat) : Part I (sameOperation s g)
  | handler (r : Nat) : Part I (handlerStep r)
  | method_ (w : Way) (u n h : Nat) : Part I (I.arrive w u n (method h))
  | rpc (s : Nat) : Part I (rpcStep s)

theorem Part.link {I : Inputs} {w : Way} {u n : Nat} {t : Target} (h : Part I (I.arrive w u n t)) :
    ∀ st ∈ I.link w u n t, Part I st := by
  cases w <;> simp [Inputs.link, Inputs.between, h, Part.import_, Part.line, Part.module_]

theorem operation_parts {I : Inputs} {n : Nat} : ∀ st ∈ I.operation n, Part I st := .link (.stub ..)

theorem registration_parts {I : Inputs} {s : Nat} {v : Way} : ∀ st ∈ I.registration s v, Part I st := by
  simp only [Inputs.registration, Inputs.serviceOf, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false]
  rintro st ((rfl | h) | rfl)
  exacts [.reg, .link (.service ..) _ h, .same ..]

theorem definition_parts {I : Inputs} {r e : Nat} {w : Way} : ∀ st ∈ I.definition r e w, Part I st :=
  List.forall_mem_cons.2 ⟨.handler r, .link (.method_ ..)⟩

/-- Every step of the table, in its rules and in its open items, is one of them. -/
theorem table_parts {I : Inputs} :
    ∀ q, ∀ st ∈ ((table I).paths q).flatten ++ ((table I).debts q).flatMap (·.ways.flatten), Part I st := by
  have rg (v) : ∀ st ∈ I.toRegistration v, Part I st := by
    simp only [Inputs.toRegistration, Inputs.toOperation, List.mem_append, List.mem_cons]
    rintro st ((rfl | h) | h)
    exacts [.call, operation_parts _ h, registration_parts _ h]
  have svc (s w b) : ∀ st ∈ I.serviceOf s w b, Part I st := .link (.service ..)
  have df (r e w) : ∀ st ∈ I.definition r e w, Part I st := definition_parts
  have op : ∀ st ∈ I.toOperation, Part I st := List.forall_mem_cons.2 ⟨.call, operation_parts⟩
  have rp := @Part.rpc I
  have rs := @Part.reg I
  have sm := @Part.same I
  intro q st hst
  simp only [table, Table.paths] at hst
  cases q <;> simp [ways, Inputs.operationRule, Inputs.contractRule, Inputs.registrationRule,
    Inputs.definitionRule, Inputs.contractDebt, Inputs.regDebt, Inputs.defDebt, Inputs.toDefinition] at hst <;> grind

/-- A registration is taken from source, and a method from source or generated code. The other steps take
any role. -/
theorem Part.roles_right {I : Inputs} {st : Step} (part : Part I st) : ∀ rs ∈ st.roles, ∀ c p,
    st.takes c p = true ∨ st.gapped c p = true → p.role ∈ rs := by
  cases part <;> intro rs hrs c p h <;>
    simp [callStep, importStep, Inputs.lineStep, Inputs.moduleStep, Inputs.arrive, stubMethod, regStep,
      stubService, sameOperation, handlerStep, method, rpcStep, step] at hrs <;> subst hrs <;>
    simp [Step.takes, Step.gapped, Inputs.arrive, regStep, method, step] at h ⊢ <;> grind

theorem table_ok (I : Inputs) : (table I).Ok where
  rule_unique q := by
    cases q <;> simp [table, ways, Inputs.registrationRule, Inputs.definitionRule, Way.name]
  rule_question q q' r hr r' hr' hn _ := by
    cases q <;> cases q' <;> simp_all [table, ways, Inputs.operationRule, Inputs.contractRule,
      Inputs.registrationRule, Inputs.definitionRule] <;> grind
  rests_trans q := by cases q <;> simp [table]
  rests_irrefl q := by cases q <;> simp [table]
  gaps_named q steps hs st hst := by
    have h {ts near ok gs gapOk join rs} : ∀ t ∈ gapTypes,
        t ∈ (step ts near ok gs gapOk join rs).gaps ∨ t ∈ (step ts near ok gs gapOk join rs).waived := by
      intro t ht
      by_cases hg : t ∈ gs <;> simp [step, ht, hg]
    have := table_parts (I := I) q st
      (List.mem_append_left _ (List.mem_flatten.2 ⟨steps, hs, List.mem_of_mem_tail hst⟩))
    cases this <;> exact h
  roles_right q steps hs st hst := (table_parts (I := I) q st
    (List.mem_append_left _ (List.mem_flatten.2 ⟨steps, hs, List.mem_of_mem_tail hst⟩))).roles_right
  dependency_ident s h := by simp [table] at h
  dependency_value r hr := by simp [table] at hr

/-- No chain is longer than 16 observations. -/
theorem steps_le {I : Inputs} : ∀ q, ∀ r ∈ (table I).rules q, r.steps.length ≤ 16 := by
  intro q r hr
  have link (w u n t) : (I.link w u n t).length = w.size + 1 := by cases w <;> rfl
  have size (w : Way) : w.size ≤ 3 := by cases w <;> simp [Way.size]
  cases q <;> simp only [table, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatMap] at hr
  case operation =>
    subst hr; simp [Inputs.operationRule, Inputs.toOperation, Inputs.operation, link, Way.size]
  case contract =>
    subst hr; simp [Inputs.contractRule, Inputs.toOperation, Inputs.operation, link, Way.size]
  case registrations =>
    obtain ⟨v, -, rfl⟩ := hr
    have := size v
    simp [Inputs.registrationRule, Inputs.toRegistration, Inputs.toOperation, Inputs.operation,
      Inputs.registration, Inputs.serviceOf, link, Way.size] at this ⊢
    omega
  case definitions =>
    obtain ⟨v, -, w, -, rfl⟩ := hr
    have := size v
    have := size w
    simp [Inputs.definitionRule, Inputs.toDefinition, Inputs.toRegistration, Inputs.toOperation,
      Inputs.operation, Inputs.registration, Inputs.serviceOf, Inputs.definition, link, Way.size] at *
    omega

/-! ## The gaps are enough -/

/-- What a gap of the four gRPC models can hide: an observation in the same file, as far as the two are
known to agree. A `RegisterService` can hide any registration of its file. -/
def Hides (g h : Placed) : Prop :=
  g.repo = h.repo ∧ g.path = h.path ∧
    ((g.obs.type = "grpc.stub-gap" ∧ h.obs.type = "grpc.stub-method" ∧
        ∀ n ∈ ["package", "constructor", "method"], text g n = text h n) ∨
      (g.obs.type = "grpc.registration-gap" ∧ h.obs.type = "grpc.registration" ∧ g.role = h.role ∧
        (text g "register" = text h "register" ∨ text g "register" = some "RegisterService")) ∨
      (g.obs.type = "grpc.handler-gap" ∧ h.obs.type = "grpc.handler" ∧
        spanOf g "register" = spanOf h "register") ∨
      (g.obs.type = "proto.rpc-gap" ∧ h.obs.type = "proto.rpc" ∧ text g "method" = text h "method" ∧
        ∃ m i, text h "method" = some m ∧ h.ident = some i ∧ ('/' :: m.toList) <:+ i.key.toList))

/-- **No gap that can hide a step of a trace is passed over**, wherever the step stands. -/
theorem Part.covers {I : Inputs} {st : Step} (part : Part I st) : ∀ c g h, g.gap = true → Hides g h →
    st.takes c h = true → st.gapped c g = true := by
  have free {ts near ok gs gapOk join rs} (hts : ∀ t ∈ ts, t ∉
      ["grpc.stub-method", "grpc.registration", "grpc.handler", "proto.rpc"]) :
      ∀ c g h, g.gap = true → Hides g h → (step ts near ok gs gapOk join rs).takes c h = true →
        (step ts near ok gs gapOk join rs).gapped c g = true := by
    intro c g h _ hh ht
    have := hts _ (step_takes.1 ht).2.1
    rcases hh with ⟨-, -, h | h | h | h⟩ <;> simp [h.2.1] at this
  cases part
  case call | import_ | line | module_ | service | method_ => exact free (by simp [stubService, method])
  case stub w u n =>
    intro c g h hg hh ht
    obtain ⟨-, h1, h2, -, h3⟩ := step_takes.1 ht
    simp only [stubMethod, List.mem_singleton, Bool.and_eq_true] at h1 h3
    obtain ⟨hr, hp, ⟨h4, -, h5⟩ | h4 | h4 | h4⟩ := hh
    case inl =>
      have t := h5 "package" (by simp)
      have k := h5 "constructor" (by simp)
      have m := h5 "method" (by simp)
      have cl : clause u n w c g = clause u n w c h := by cases w <;> simp [clause, agrees, t]
      simp [Step.gapped, Inputs.arrive, step, stubMethod, hg, h4, hr, hp, h2, cl, h3.1, agrees, k, m]
      simpa [agrees] using h3.2.1
    all_goals simp [h4.2.1] at h1
  case reg =>
    intro c g h hg hh ht
    obtain ⟨-, h1, -, -, h3⟩ := step_takes.1 ht
    simp only [List.mem_singleton, Bool.and_eq_true] at h1 h3
    obtain ⟨-, -, h4 | ⟨h4, -, h5, h6⟩ | h4 | h4⟩ := hh
    case inr.inl =>
      simp only [Step.gapped, regStep, step, hg, h4, h5, h3.1, List.contains_cons, beq_self_eq_true,
        Bool.true_or, Bool.true_and]
      rcases h6 with h6 | h6
      · rw [h6]
        obtain ⟨f, hf, hf'⟩ := (Option.any_eq_true ..).1 h3.2
        simp [hf, hf']
      · simp [h6]
    all_goals simp [h4.2.1] at h1
  case same s n =>
    intro c g h hg hh ht
    obtain ⟨-, h1, h2, -, -⟩ := step_takes.1 ht
    simp only [List.mem_singleton] at h1
    obtain ⟨hr, hp, ⟨h4, -⟩ | h4 | h4 | h4⟩ := hh
    case inl => simp [Step.gapped, sameOperation, step, hg, h4, hr, hp, h2]
    all_goals simp [h4.2.1] at h1
  case handler r =>
    intro c g h hg hh ht
    obtain ⟨-, h1, h2, -, h3⟩ := step_takes.1 ht
    simp only [List.mem_singleton] at h1
    obtain ⟨hr, hp, h4 | h4 | ⟨h4, -, h5⟩ | h4⟩ := hh
    case inr.inr.inl =>
      simp only [Step.gapped, handlerStep, step, hg, h4, hr, hp, h2, h5, h3, List.contains_cons,
        beq_self_eq_true, Bool.true_or, Bool.true_and]
    all_goals simp [h4.2.1] at h1
  case rpc s =>
    intro c g h hg hh ht
    obtain ⟨-, h1, h2, h3, -⟩ := step_takes.1 ht
    simp only [List.mem_singleton] at h1
    obtain ⟨hr, hp, h4 | h4 | h4 | ⟨h4, -, h5, m, i, h6, h7, h8⟩⟩ := hh
    case inr.inr.inr =>
      obtain ⟨j, h9, h10⟩ := h3 _ rfl
      cases h7.symm.trans h10
      simp only [Step.gapped, rpcStep, step, hg, h4, hr, h2, h5, h6, h9, List.contains_cons,
        beq_self_eq_true, Bool.true_or, Bool.true_and, Option.any_some]
      exact List.isSuffixOf_iff_suffix.2 h8
    all_goals simp [h4.2.1] at h1

/-- So `gaps_sufficient` holds of the table: where no gap is reported, nothing that a gap hides could
change an answer or open an item. -/
theorem table_covers (I : Inputs) : (table I).Covers Hides := fun q steps hs st hst =>
  (table_parts (I := I) q st
    (List.mem_append_left _ (List.mem_flatten.2 ⟨steps, hs, List.mem_of_mem_tail hst⟩))).covers

end Mitos.Rules.Grpc
