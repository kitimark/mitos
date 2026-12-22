module

public import Lean
public import Mathlib.Logic.Relation
public import MitosGate.Imports
meta import MitosGate.Imports

@[expose] public section

namespace MitosGate.Surface

def surfaceRoot : String := "Mitos/Core.lean"

def allowed (n : Lean.Name) : Bool :=
  Imports.Layer.spec.allowed.any fun root => root.toName.isPrefixOf n

def modulePath (n : Lean.Name) : String :=
  ((System.mkFilePath (n.toString.splitOn ".")).addExtension "lean").toString

def walk (files : List (String × Array Lean.Name)) (queue : List String)
    (seen : List String) (fuel : Nat) : Except String (List String) :=
  match fuel, queue with
  | _, [] => .ok seen
  | 0, _ => .error "the import closure of Mitos/Core.lean did not finish"
  | fuel + 1, rel :: rest => do
    let some (_, imports) := files.find? (·.1 == rel)
      | throw s!"{rel} is not a file of the core"
    let mut next := rest
    let mut got := if seen.contains rel then seen else rel :: seen
    for n in imports do
      if !allowed n then
        throw s!"{rel} imports {n}; the plugin surface may import only {Imports.sayRoots Imports.Layer.spec.allowed}"
      if (`Mitos.Core).isPrefixOf n then
        let path := modulePath n
        if !files.any (·.1 == path) then
          throw s!"{rel} imports {n}, and {path} is not a file of the core"
        if !got.contains path then
          got := path :: got
          next := path :: next
    walk files next got fuel

def closureOf (files : List (String × Array Lean.Name)) : Except String (Array String) := do
  let reached ← walk files [surfaceRoot] [] (files.length + 1)
  return (files.toArray.map (·.1)).filter reached.contains

@[no_expose]
def surfaceClosure (core : Array (String × String))
    (header : String → IO (Except String (Array Lean.Name))) : IO (Except String (Array String)) := do
  let mut parsed : List (String × Array Lean.Name) := []
  for (rel, txt) in core do
    match ← header txt with
    | .error e => return .error s!"{rel}: {e}"
    | .ok ns => parsed := parsed ++ [(rel, ns)]
  return closureOf parsed

/-- The imports of a core file, as `walk` looks them up. -/
def importsOf (files : List (String × Array Lean.Name)) (rel : String) :
    Option (Array Lean.Name) :=
  (files.find? (·.1 == rel)).map (·.2)

/-- `b` is the file of a core module that the core file `a` imports. -/
def Imported (files : List (String × Array Lean.Name)) (a b : String) : Prop :=
  ∃ ns, importsOf files a = some ns ∧ ∃ n ∈ ns, (`Mitos.Core).isPrefixOf n ∧ b = modulePath n

/-- The files that `Mitos/Core.lean` reaches through imports of core modules. -/
def Reached (files : List (String × Array Lean.Name)) : String → Prop :=
  Relation.ReflTransGen (Imported files) surfaceRoot

/-- A file of the core whose every import has an allowed root. -/
def Clean (files : List (String × Array Lean.Name)) (rel : String) : Prop :=
  ∃ ns, importsOf files rel = some ns ∧ ∀ n ∈ ns, allowed n = true

private theorem any_iff_importsOf (files : List (String × Array Lean.Name)) (p : String) :
    files.any (·.1 == p) = true ↔ ∃ ns, importsOf files p = some ns := by
  simp only [importsOf, Option.map_eq_some_iff, exists_comm (α := Array Lean.Name),
    exists_eq_right', ← Option.isSome_iff_exists, List.find?_isSome, List.any_eq_true]

/-- The files not seen yet, which bound the files `walk` can still queue. -/
private def unseen (files : List (String × Array Lean.Name)) (seen : List String) : Nat :=
  files.countP fun f => !seen.contains f.1

private theorem unseen_cons_le (files : List (String × Array Lean.Name)) (p : String)
    (seen : List String) : unseen files (p :: seen) ≤ unseen files seen := by
  unfold unseen
  refine List.countP_mono_left fun f _ h => ?_
  simp_all

private theorem unseen_cons_lt {files : List (String × Array Lean.Name)} {p : String}
    {seen : List String} (hp : files.any (·.1 == p) = true) (hs : seen.contains p = false) :
    unseen files (p :: seen) < unseen files seen := by
  induction files with
  | nil => simp at hp
  | cons f fs ih =>
    have hle := unseen_cons_le fs p seen
    unfold unseen at ih hle ⊢
    simp only [List.countP_cons]
    by_cases hf : f.1 = p
    · subst hf
      simp_all
      omega
    · have := ih (by simpa [hf] using hp)
      have hc : (p :: seen).contains f.1 = seen.contains f.1 := by simp [hf]
      rw [hc]
      omega

private def Fine (files : List (String × Array Lean.Name)) (n : Lean.Name) : Prop :=
  allowed n = true ∧ ((`Mitos.Core).isPrefixOf n = true → files.any (·.1 == modulePath n) = true)

/-- What one import does to the queue and to the seen files. -/
private def push (s : List String × List String) (n : Lean.Name) : List String × List String :=
  if (`Mitos.Core).isPrefixOf n && !s.2.contains (modulePath n) then
    (modulePath n :: s.1, modulePath n :: s.2)
  else s

private theorem forIn_push {files : List (String × Array Lean.Name)}
    {step : Lean.Name → List String × List String →
      Except String (ForInStep (List String × List String))}
    (hok : ∀ n s, Fine files n → step n s = .ok (.yield (push s n)))
    (hno : ∀ n s, ¬ Fine files n → ∃ e, step n s = .error e) (ns : List Lean.Name)
    (s : List String × List String) :
    ((∀ n ∈ ns, Fine files n) ∧ forIn ns s step = .ok (ns.foldl push s)) ∨
      ((¬ ∀ n ∈ ns, Fine files n) ∧ ∃ e, forIn ns s step = .error e) := by
  induction ns generalizing s with
  | nil => exact .inl ⟨by simp, rfl⟩
  | cons n ns ih =>
    rw [List.forIn_cons]
    by_cases h : Fine files n
    · rw [hok n s h]
      simpa [h, bind, Except.bind] using ih (push s n)
    · obtain ⟨e, he⟩ := hno n s h
      exact .inr ⟨by simp [h], e, by rw [he]; rfl⟩

private theorem walk_cons (files : List (String × Array Lean.Name)) (rel : String)
    (rest seen : List String) (fuel : Nat) :
    (∃ ns, importsOf files rel = some ns ∧ (∀ n ∈ ns, Fine files n) ∧
      walk files (rel :: rest) seen (fuel + 1) =
        let s := ns.toList.foldl push (rest, if seen.contains rel then seen else rel :: seen)
        walk files s.1 s.2 fuel) ∨
    ((¬ ∃ ns, importsOf files rel = some ns ∧ ∀ n ∈ ns, Fine files n) ∧
      ∃ e, walk files (rel :: rest) seen (fuel + 1) = .error e) := by
  simp only [walk, importsOf]
  cases hf : files.find? (·.1 == rel) with
  | none => exact .inr ⟨by simp, _, rfl⟩
  | some f =>
    obtain ⟨name, ns⟩ := f
    simp only [Option.map_some, Option.some.injEq, exists_eq_left', ← Array.forIn_toList]
    generalize hstep : (fun (n : Lean.Name) (s : List String × List String) => _) = step
    have key := forIn_push (files := files) (step := step) ?_ ?_ ns.toList
      (rest, if seen.contains rel then seen else rel :: seen)
    · simp only [Array.mem_toList_iff] at key
      rcases key with ⟨hall, h⟩ | ⟨hall, e, h⟩
      · exact .inl ⟨hall, by rw [h]; rfl⟩
      · exact .inr ⟨hall, e, by rw [h]; rfl⟩
    · rintro n s ⟨ha, hc⟩
      subst hstep
      by_cases hp : (`Mitos.Core).isPrefixOf n = true
      · have hc := hc hp
        by_cases hs : s.2.contains (modulePath n) = true <;>
          (simp only [ha, hp, hc, hs, push]; rfl)
      · simp only [ha, hp, push]; rfl
    · intro n s hn
      subst hstep
      by_cases ha : allowed n = true
      · obtain ⟨hp, hc⟩ : (`Mitos.Core).isPrefixOf n = true ∧
            files.any (·.1 == modulePath n) = false := by
          simpa only [Fine, ha, true_and, Classical.not_imp, Bool.not_eq_true] using hn
        exact ⟨_, by simp only [ha, hp, hc]; rfl⟩
      · exact ⟨_, by simp only [ha]; rfl⟩

private theorem foldl_push {files : List (String × Array Lean.Name)} {ns : List Lean.Name}
    (hns : ∀ n ∈ ns, Fine files n) (s : List String × List String) :
    (∀ p ∈ s.1, p ∈ (ns.foldl push s).1) ∧ (∀ p ∈ s.2, p ∈ (ns.foldl push s).2) ∧
      (∀ n ∈ ns, (`Mitos.Core).isPrefixOf n = true → modulePath n ∈ (ns.foldl push s).2) ∧
      (∀ p ∈ (ns.foldl push s).1, p ∈ s.1 ∨
        ∃ n ∈ ns, (`Mitos.Core).isPrefixOf n = true ∧ p = modulePath n) ∧
      (∀ p ∈ (ns.foldl push s).2, p ∈ s.2 ∨ p ∈ (ns.foldl push s).1) ∧
      (ns.foldl push s).1.length + unseen files (ns.foldl push s).2 ≤
        s.1.length + unseen files s.2 := by
  induction ns generalizing s with
  | nil => simpa using fun p hp => .inl hp
  | cons n ns ih =>
    obtain ⟨hq, hseen, hnew, hfrom, hback, hlen⟩ :=
      ih (fun m hm => hns m (List.mem_cons_of_mem _ hm)) (push s n)
    rw [List.foldl_cons]
    have hn := hns n List.mem_cons_self
    by_cases hc : ((`Mitos.Core).isPrefixOf n && !s.2.contains (modulePath n)) = true
    · have hs : push s n = (modulePath n :: s.1, modulePath n :: s.2) := by simp only [push, hc, ite_true]
      rw [hs] at hq hseen hnew hfrom hback hlen ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hlt := unseen_cons_lt (hn.2 hc.1) hc.2
      refine ⟨fun p hp => hq p (List.mem_cons_of_mem _ hp),
        fun p hp => hseen p (List.mem_cons_of_mem _ hp), ?_, ?_, ?_, ?_⟩
      · intro m hm hp
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hseen _ List.mem_cons_self
        · exact hnew m hm hp
      · intro p hp
        rcases hfrom p hp with h | ⟨m, hm, h⟩
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr ⟨n, List.mem_cons_self, hc.1, rfl⟩
          · exact .inl h
        · exact .inr ⟨m, List.mem_cons_of_mem _ hm, h⟩
      · intro p hp
        rcases hback p hp with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr (hq _ List.mem_cons_self)
          · exact .inl h
        · exact .inr h
      · simp only [List.length_cons] at hlen
        omega
    · have hs : push s n = s := by simp only [push, hc]; rfl
      rw [hs] at hq hseen hnew hfrom hback hlen ⊢
      refine ⟨hq, hseen, ?_, ?_, hback, hlen⟩
      · intro m hm hp
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hseen _ (by simpa [hp] using hc)
        · exact hnew m hm hp
      · intro p hp
        rcases hfrom p hp with h | ⟨m, hm, h⟩
        · exact .inl h
        · exact .inr ⟨m, List.mem_cons_of_mem _ hm, h⟩

/-- A file that `walk` is done with: it is clean, and its imports are seen. -/
private def Done (files : List (String × Array Lean.Name)) (seen : List String) (p : String) : Prop :=
  Clean files p ∧ ∀ q, Imported files p q → q ∈ seen

private theorem walk_spec {files : List (String × Array Lean.Name)} (fuel : Nat) :
    ∀ queue seen, (∀ p ∈ queue, Reached files p) → (∀ p ∈ seen, Reached files p) →
      (∀ p ∈ seen, p ∈ queue ∨ Done files seen p) →
      (∀ r, walk files queue seen fuel = .ok r →
        (∀ p, p ∈ queue ∨ p ∈ seen → p ∈ r) ∧ ∀ p ∈ r, Reached files p ∧ Done files r p) ∧
      (queue.length + unseen files seen ≤ fuel → (∀ p, Reached files p → Clean files p) →
        ∃ r, walk files queue seen fuel = .ok r) := by
  induction fuel with
  | zero =>
    intro queue seen _ hs hd
    cases queue with
    | nil =>
      simp only [walk]
      refine ⟨?_, fun _ _ => ⟨_, rfl⟩⟩
      rintro r ⟨⟩
      exact ⟨by simp, fun p hp => ⟨hs p hp, by simpa using hd p hp⟩⟩
    | cons rel rest => simp [walk]
  | succ fuel ih =>
    intro queue seen hq hs hd
    cases queue with
    | nil =>
      simp only [walk]
      refine ⟨?_, fun _ _ => ⟨_, rfl⟩⟩
      rintro r ⟨⟩
      exact ⟨by simp, fun p hp => ⟨hs p hp, by simpa using hd p hp⟩⟩
    | cons rel rest =>
      have hrel := hq rel List.mem_cons_self
      rcases walk_cons files rel rest seen fuel with ⟨ns, hns, hfine, hw⟩ | ⟨hno, e, he⟩
      · rw [hw]
        generalize hgot : (if seen.contains rel then seen else rel :: seen) = got
        have hgotmem : ∀ p, p ∈ got ↔ p = rel ∨ p ∈ seen := by
          subst hgot
          intro p
          split <;> simp_all
        have hgotle : unseen files got ≤ unseen files seen := by
          subst hgot
          split
          · exact Nat.le_refl _
          · exact unseen_cons_le files rel seen
        obtain ⟨hq', hseen', hnew, hfrom, hback, hlen⟩ :=
          foldl_push (files := files) (ns := ns.toList) (by simpa using hfine) (rest, got)
        have hq2 : ∀ p ∈ (ns.toList.foldl push (rest, got)).1, Reached files p := by
          intro p hp
          rcases hfrom p hp with h | ⟨n, hn, hc, rfl⟩
          · exact hq p (List.mem_cons_of_mem _ h)
          · exact hrel.tail ⟨ns, hns, n, by simpa using hn, hc, rfl⟩
        have := ih _ (ns.toList.foldl push (rest, got)).2 hq2
          (fun p hp => (hback p hp).elim
            (fun h => ((hgotmem p).1 h).elim (fun h => h ▸ hrel) (hs p)) (hq2 p)) ?_
        · refine ⟨fun r hr => ⟨fun p hp => (this.1 r hr).1 p ?_, (this.1 r hr).2⟩,
            fun hf => this.2 ?_⟩
          · rcases hp with hp | hp
            · rcases List.mem_cons.1 hp with rfl | hp
              · exact .inr (hseen' _ ((hgotmem _).2 (.inl rfl)))
              · exact .inl (hq' p hp)
            · exact .inr (hseen' _ ((hgotmem _).2 (.inr hp)))
          · simp only [List.length_cons] at hf hlen
            omega
        · intro p hp
          rcases hback p hp with h | h
          · by_cases hpr : p = rel
            · subst hpr
              refine .inr ⟨⟨ns, hns, fun n hn => (hfine n hn).1⟩, ?_⟩
              rintro q ⟨ns', hns', n, hn, hc, rfl⟩
              obtain rfl : ns = ns' := Option.some.inj (hns.symm.trans hns')
              exact hnew n (by simpa using hn) hc
            · have hps := ((hgotmem p).1 h).resolve_left hpr
              rcases hd p hps with h | h
              · exact .inl (hq' p ((List.mem_cons.1 h).resolve_left hpr))
              · exact .inr ⟨h.1, fun q hq => hseen' q ((hgotmem q).2 (.inr (h.2 q hq)))⟩
          · exact .inl h
      · rw [he]
        refine ⟨by simp, fun _ hclean => absurd ?_ hno⟩
        obtain ⟨ns, hns, ha⟩ := hclean rel hrel
        refine ⟨ns, hns, fun n hn => ⟨ha n hn, fun hc => ?_⟩⟩
        obtain ⟨ms, hms, _⟩ := hclean _ (hrel.tail ⟨ns, hns, n, hn, hc, rfl⟩)
        exact (any_iff_importsOf files _).2 ⟨ms, hms⟩

private theorem walk_root (files : List (String × Array Lean.Name)) :
    (∀ r, walk files [surfaceRoot] [] (files.length + 1) = .ok r →
      ∀ p, (p ∈ r ↔ Reached files p) ∧ (p ∈ r → Clean files p)) ∧
    ((∀ p, Reached files p → Clean files p) →
      ∃ r, walk files [surfaceRoot] [] (files.length + 1) = .ok r) := by
  have h := walk_spec (files := files) (files.length + 1) [surfaceRoot] []
    (fun p hp => List.mem_singleton.1 hp ▸ Relation.ReflTransGen.refl) (by simp) (by simp)
  refine ⟨fun r hr p => ⟨⟨fun hp => ((h.1 r hr).2 p hp).1, fun hp => ?_⟩,
    fun hp => ((h.1 r hr).2 p hp).2.1⟩, h.2 ?_⟩
  · induction hp with
    | refl => exact (h.1 r hr).1 _ (by simp)
    | tail _ hstep ih => exact ((h.1 r hr).2 _ ih).2.2 _ hstep
  · have : unseen files [] ≤ files.length := List.countP_le_length
    simp only [List.length_cons, List.length_nil]
    omega

/-- The gate accepts a core exactly when every file that `Mitos/Core.lean` reaches is in the core and
imports only allowed roots. In particular the walk's fuel never runs out on such a core. -/
theorem closureOf_ok_iff (files : List (String × Array Lean.Name)) :
    (∃ paths, closureOf files = .ok paths) ↔ ∀ p, Reached files p → Clean files p := by
  have h := walk_root files
  constructor
  · rintro ⟨paths, hp⟩ p hr
    cases hw : walk files [surfaceRoot] [] (files.length + 1) with
    | error e => simp [closureOf, hw, bind, Except.bind] at hp
    | ok r => exact ((h.1 r hw) p).2 (((h.1 r hw) p).1.2 hr)
  · intro hclean
    obtain ⟨r, hr⟩ := h.2 hclean
    exact ⟨_, by simp only [closureOf, hr]; rfl⟩

/-- The closure holds the reached files and no others, in the order of the core's file list. -/
theorem closureOf_ok {files : List (String × Array Lean.Name)} {paths : Array String}
    (h : closureOf files = .ok paths) :
    (∀ p, p ∈ paths ↔ Reached files p) ∧ paths.toList.Sublist (files.map (·.1)) := by
  have hclean := (closureOf_ok_iff files).1 ⟨paths, h⟩
  cases hw : walk files [surfaceRoot] [] (files.length + 1) with
  | error e => simp [closureOf, hw, bind, Except.bind] at h
  | ok r =>
    have hr := (walk_root files).1 r hw
    simp only [closureOf, hw, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨fun p => ?_, by simp⟩
    simp only [Array.mem_filter, List.contains_iff_mem, (hr p).1]
    refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
    obtain ⟨ns, hns, _⟩ := hclean p hp
    have := (any_iff_importsOf files p).2 ⟨ns, hns⟩
    simpa [List.any_eq_true] using this

private def sameClosure (files : List (String × Array Lean.Name))
    (expect : Except String (Array String)) : Bool :=
  match closureOf files, expect with
  | .error a, .error b => a == b
  | .ok a, .ok b => a == b
  | _, _ => false

#guard sameClosure [
    ("Mitos/Core.lean", #[`Mitos.Core.Fact]),
    ("Mitos/Core/Fact.lean", #[`Lean]),
  ] (.error "Mitos/Core/Fact.lean imports Lean; the plugin surface may import only Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli and Mitos.Core")

#guard sameClosure [("Mitos/Core.lean", #[`Mitos.Core.Graph])]
  (.error "Mitos/Core.lean imports Mitos.Core.Graph, and Mitos/Core/Graph.lean is not a file of the core")

#guard sameClosure [] (.error "Mitos/Core.lean is not a file of the core")

#guard sameClosure [("Mitos/Core.lean", #[`Mathlib.Data.List.Nodup, `Cslib.Init])]
  (.ok #["Mitos/Core.lean"])

#guard sameClosure [
    ("Mitos/Core.lean", #[`Init, `Std.Data.List.Basic, `Mitos.Core.Fact, `Mitos.Core.Lines]),
    ("Mitos/Core/Fact.lean", #[]),
    ("Mitos/Core/Lines.lean", #[`Mitos.Core.Fact]),
    ("Mitos/Core/Graph.lean", #[`Init]),
  ] (.ok #["Mitos/Core.lean", "Mitos/Core/Fact.lean", "Mitos/Core/Lines.lean"])

end MitosGate.Surface
