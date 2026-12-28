module

public import Mutants.Manifest
meta import Mutants.Manifest

@[expose] public section

/-!
The text of the modules that the runner writes for a case: the refutation Challenge, the solution that
answers it with the case's own theorems, and the module of the holes run. The obligations come from
the approved Challenge as Lean built it (`Output.obligationsOf`), and the comparator judges the rest.
-/

namespace Mutants

def moduleOf (path : String) : String :=
  ".".intercalate ((String.ofList (path.toList.take (path.length - 5))).splitOn "/")

def implModules (paths : List String) : List String :=
  (paths.filter (inArea "Impl")).map moduleOf

theorem mem_implModules {paths : List String} {m : String} :
    m ∈ implModules paths ↔ ∃ p ∈ paths, inArea "Impl" p = true ∧ m = moduleOf p := by
  simp only [implModules, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hi⟩, rfl⟩; exact ⟨p, hp, hi, rfl⟩
  · rintro ⟨p, hp, hi, rfl⟩; exact ⟨p, ⟨hp, hi⟩, rfl⟩

def pubImportLine (m : String) : String := s!"public import {m}"

def exposeSection : String := "@[expose] public section"

def moduleHead (imports : List String) : String :=
  "module\n\n" ++ String.join (imports.map (pubImportLine · ++ "\n")) ++ s!"\n{exposeSection}\n"

theorem moduleHead_def (ms : List String) :
    moduleHead ms = "module\n\n" ++ String.join (ms.map (pubImportLine · ++ "\n")) ++
      "\n@[expose] public section\n" := rfl

def holesStatement (defs : List String) : String :=
  let t := s!"({", ".intercalate (defs.map ("_root_." ++ ·))})"
  s!"{t} = {t}"

def holesName : String := "Mitos.Refute.holes"

/-- An obligation of the approved Challenge: its constructor's name, as `breaks=` names it, and what the
Challenge's theorem says for it, as Lean text. -/
structure Obligation where
  name : String
  stmt : String
  deriving Repr, DecidableEq

/-- A theorem that the refutation Challenge states with `sorry`, and its proof in the solution. -/
structure Refuted where
  name  : String
  stmt  : String
  proof : String
  deriving Repr, DecidableEq

def Refuted.text (r : Refuted) (proof : String) : String :=
  s!"\ntheorem _root_.{r.name} : {r.stmt} := {proof}\n"

/-- The theorem of a case's `Refute.lean` for an obligation. It may state the negation in any form
that Lean unfolds to the obligation's, such as `¬ Rules.Sound Impl.Rules.resolve`. -/
def caseTheorem (n : String) : String := "Mitos.Refute." ++ n

/-- The theorem that the comparator compares for an obligation. -/
def refutedName (n : String) : String := "Mitos.Refute.Obligation." ++ n

def Obligation.refuted (o : Obligation) : Refuted :=
  ⟨refutedName o.name, s!"¬ ({o.stmt})", "_root_." ++ caseTheorem o.name⟩

def holesRefuted (defs : List String) : List Refuted :=
  if defs.isEmpty then [] else [⟨holesName, holesStatement defs, "_root_.rfl"⟩]

/-- What the refutation run of a case with `breaks=names` states, or the name that is no obligation. -/
def refutation (defs : List String) (os : List Obligation) (names : List String) :
    Except String (List Refuted) :=
  match names.find? fun n => !os.any (·.name == n) with
  | some n => .error s!"breaks= names {n}, which is no obligation of the approved Challenge"
  | none => .ok (holesRefuted defs ++ (names.filterMap fun n => os.find? (·.name == n)).map (·.refuted))

theorem refutation_ok_iff {defs : List String} {os : List Obligation} {names : List String} :
    (∃ rs, refutation defs os names = .ok rs) ↔ ∀ n ∈ names, ∃ o ∈ os, o.name = n := by
  unfold refutation
  split
  · rename_i n hn
    have := List.find?_some hn
    simp only [reduceCtorEq, exists_false, false_iff]
    intro hall
    obtain ⟨o, ho, rfl⟩ := hall n (List.mem_of_find?_eq_some hn)
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at this
    exact this o ho (by simp)
  · rename_i hn
    simp only [Except.ok.injEq, exists_eq', true_iff]
    intro n hm
    simpa using List.find?_eq_none.mp hn n hm

/-- The run states the negation of each obligation that `breaks=` names, in that order, and the
holes, and nothing else. -/
theorem refutation_states {defs : List String} {os : List Obligation} {names : List String}
    {rs : List Refuted} (h : refutation defs os names = .ok rs) :
    ∃ picked : List Obligation, picked.map (·.name) = names ∧ (∀ o ∈ picked, o ∈ os) ∧
      rs = holesRefuted defs ++ picked.map (·.refuted) := by
  have hall := refutation_ok_iff.mp ⟨rs, h⟩
  unfold refutation at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    refine ⟨names.filterMap fun n => os.find? (·.name == n), ?_, ?_, h.symm⟩
    · clear h
      induction names with
      | nil => rfl
      | cons n ns ih =>
        obtain ⟨o, ho, hn⟩ := hall n (by simp)
        obtain ⟨o', ho'⟩ : ∃ o', os.find? (·.name == n) = some o' :=
          Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨o, ho, by simpa using hn⟩)
        have hn' : o'.name = n := by simpa using List.find?_some ho'
        rw [List.filterMap_cons_some (f := fun n => os.find? (·.name == n)) ho', List.map_cons, hn',
          ih (fun m hm => hall m (by simp [hm]))
            (List.find?_eq_none.mpr fun m hm => by simpa using hall m (by simp [hm]))]
    · intro o ho
      obtain ⟨n, -, hf⟩ := List.mem_filterMap.mp ho
      exact List.mem_of_find?_eq_some hf

def refutationChallenge (imports : List String) (rs : List Refuted) : String :=
  moduleHead imports ++ String.join (rs.map fun r => r.text "sorry")

def outsideProofs (path : String) : Bool :=
  match path.splitOn "/" with
  | "Mitos" :: "Proofs" :: _ => false
  | _ => true

theorem outsideProofs_of_impl {p : String} (h : inArea "Impl" p = true) : outsideProofs p = true := by
  obtain ⟨rest, hr⟩ := inArea_head h
  simp [outsideProofs, hr]

def holeCore (files : List (String × String)) (m : Mutant) : Except String (List (String × String)) :=
  applyEdits (files.filter fun f => outsideProofs f.1) m.implEdits

theorem holeCore_spec {files out : List (String × String)} {m : Mutant}
    (h : holeCore files m = .ok out) :
    (∀ p ∈ out.map (·.1), outsideProofs p = true ∧ p ∈ files.map (·.1)) ∧
      ∀ p, inArea "Impl" p = false → out.lookup p = (files.filter fun f => outsideProofs f.1).lookup p := by
  unfold holeCore at h
  refine ⟨?_, fun p hp => applyEdits_lookup h ?_⟩
  · rw [applyEdits_paths h]
    intro p hp
    simp only [List.mem_map, List.mem_filter] at hp
    obtain ⟨f, ⟨hf, ho⟩, rfl⟩ := hp
    exact ⟨ho, List.mem_map_of_mem hf⟩
  · simp only [Mutant.implEdits, List.mem_map, List.mem_filter, not_exists, not_and]
    intro e he hpe
    rw [hpe] at he
    simp [hp] at he

def editsOn (p src : String) : List Edit → Option String
  | [] => some src
  | e :: es =>
    if e.file = p then (applyEdit src e.find e.replace).bind (editsOn p · es) else editsOn p src es

theorem lookup_replaceFile_self {p text : String} :
    ∀ {files : List (String × String)}, (files.lookup p).isSome →
      (replaceFile files p text).lookup p = some text
  | [], h => by simp at h
  | (q, t) :: fs, h => by
    show List.lookup p ((if q == p then (q, text) else (q, t)) :: replaceFile fs p text) = some text
    by_cases hq : q = p
    · subst hq; simp
    · have h1 : (q == p) = false := by simpa using hq
      have h2 : (p == q) = false := by simpa using Ne.symm hq
      simp only [h1, Bool.false_eq_true, ite_false, List.lookup, h2]
      simp only [List.lookup, h2] at h
      exact lookup_replaceFile_self h

theorem applyEdits_lookup_eq {p s : String} :
    ∀ {files out : List (String × String)} {es : List Edit},
      applyEdits files es = .ok out → files.lookup p = some s → out.lookup p = editsOn p s es
  | files, out, [], h, hs => by
    simp only [applyEdits, Except.ok.injEq] at h
    rw [← h, hs]; rfl
  | files, out, e :: es, h, hs => by
    simp only [applyEdits] at h
    split at h
    · simp at h
    · rename_i src hsrc
      split at h
      · simp at h
      · rename_i o ho
        by_cases he : e.file = p
        · subst he
          rw [hs] at hsrc
          cases hsrc
          rw [applyEdits_lookup_eq h (lookup_replaceFile_self (by simp [hs]))]
          simp [editsOn, ho]
        · rw [applyEdits_lookup_eq h (by rw [lookup_replaceFile_of_ne (Ne.symm he)]; exact hs)]
          simp [editsOn, he]

theorem editsOn_filter {p : String} {f : Edit → Bool} :
    ∀ {src : String} {es : List Edit}, (∀ e ∈ es, e.file = p → f e = true) →
      editsOn p src (es.filter f) = editsOn p src es
  | _, [], _ => rfl
  | src, e :: es, h => by
    have ih : ∀ s, editsOn p s (es.filter f) = editsOn p s es :=
      fun _ => editsOn_filter fun e' he' => h e' (List.mem_cons_of_mem _ he')
    by_cases hf : f e = true
    · simp only [List.filter_cons, hf, ite_true, editsOn, ih]
    · have he : e.file ≠ p := fun he => hf (h e (List.mem_cons_self ..) he)
      simp only [List.filter_cons, hf, Bool.false_eq_true, ite_false, editsOn, he, ih]

theorem lookup_filter_key {p : String} {g : String → Bool} :
    ∀ {l : List (String × String)}, (l.filter fun f => g f.1).lookup p = if g p then l.lookup p else none
  | [] => by simp
  | (q, t) :: l => by
    by_cases hq : p = q
    · subst hq
      by_cases hg : g p = true <;> simp [hg, List.lookup, lookup_filter_key]
    · have hpq : (p == q) = false := by simpa using hq
      by_cases hg : g q = true <;>
        simp [hg, List.lookup, hpq, lookup_filter_key]

theorem holeCore_impl {files hole full : List (String × String)} {m : Mutant}
    (hh : holeCore files m = .ok hole) (hf : applyEdits files m.edits = .ok full)
    {p : String} (hp : inArea "Impl" p = true) : hole.lookup p = full.lookup p := by
  unfold holeCore at hh
  cases hs : files.lookup p with
  | none =>
    have hkeys : ∀ q ∈ files.map (·.1), (p != q) = true := by
      intro q hq
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hq
      exact List.lookup_eq_none_iff.mp hs f hf'
    have hnone : ∀ {l : List (String × String)}, l.map (·.1) ⊆ files.map (·.1) → l.lookup p = none :=
      fun hsub => List.lookup_eq_none_iff.mpr fun f hf' =>
        hkeys f.1 (hsub (List.mem_map_of_mem hf'))
    rw [hnone (by rw [applyEdits_paths hh]; intro q hq; simp only [List.mem_map, List.mem_filter] at hq ⊢
                  obtain ⟨f, ⟨hf', _⟩, rfl⟩ := hq; exact ⟨f, hf', rfl⟩),
      hnone (by rw [applyEdits_paths hf]; exact List.Subset.refl _)]
  | some s =>
    have h1 : (files.filter fun f => outsideProofs f.1).lookup p = some s := by
      rw [lookup_filter_key, outsideProofs_of_impl hp, hs]; rfl
    rw [applyEdits_lookup_eq hh h1, applyEdits_lookup_eq hf hs, Mutant.implEdits]
    exact editsOn_filter fun e _ he => he ▸ hp
def caseModule : String := "Mitos.Proofs.RefuteCase"

/-- The solution of a refutation run. It imports the case's module and `spec`, the approved Challenge's
own imports, which name the obligations. It does not import the implementation, so a case that puts a
program of its own under a hole's name reaches the comparator, which compares the holes. -/
def refutationSolution (spec : List String) (rs : List Refuted) : String :=
  moduleHead (caseModule :: spec) ++ String.join (rs.map fun r => r.text r.proof)

def holesSolution (paths : List String) : String := moduleHead (implModules paths)

theorem holesSolution_def (paths : List String) : holesSolution paths = moduleHead (implModules paths) :=
  rfl

#guard holesSolution [".lake/challenge/Challenge/Core.lean", "Mitos/Core/Graph.lean",
    "Mitos/Impl/README.md", "Mitos/Impl/Rules/Impact.lean", "Mitos/Impl/Rules/Resolve.lean",
    "Mitos/Proofs/Rules.lean", ".lake/challenge/Challenge.Core.json"] =
  "module\n\npublic import Mitos.Impl.Rules.Impact\npublic import Mitos.Impl.Rules.Resolve\n\n@[expose] public section\n"
#guard (refutation ["a", "b"] [⟨"x", "P"⟩, ⟨"y", "Q"⟩] ["y"]).toOption.map (refutationChallenge ["M"]) ==
  some ("module\n\npublic import M\n\n@[expose] public section\n" ++
    "\ntheorem _root_.Mitos.Refute.holes : (_root_.a, _root_.b) = (_root_.a, _root_.b) := sorry\n" ++
    "\ntheorem _root_.Mitos.Refute.Obligation.y : ¬ (Q) := sorry\n")
#guard (refutation ["a"] [⟨"x", "P"⟩] ["x"]).toOption.map (refutationSolution ["M"]) ==
  some ("module\n\npublic import Mitos.Proofs.RefuteCase\npublic import M\n\n@[expose] public section\n" ++
    "\ntheorem _root_.Mitos.Refute.holes : (_root_.a) = (_root_.a) := _root_.rfl\n" ++
    "\ntheorem _root_.Mitos.Refute.Obligation.x : ¬ (P) := _root_.Mitos.Refute.x\n")
#guard (refutation [] [⟨"x", "P"⟩] ["x", "z"]).toOption == none

end Mutants
