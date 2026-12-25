module

public import MitosRun.Imports
public import Mitos.Impl.Modules
public import Mitos.Proofs.Modules
public import Mitos.Core.Query.Result

@[expose] public section

/-!
`mitos impact` and `mitos path`: what the Lean imports of a saved snapshot can affect, and by which routes
(#1391). `replies` works out the answers with the programs of `Mitos.Impl.Modules`, and `replies_right`
says that they are those of the spec. The words below it are glue.
-/

namespace MitosRun.Impact

open Mitos
open Mitos.LeanProvider (Loc Context)
open Mitos.Modules (Step Affected Routes Coverage Covered)

/-! ## The question -/

inductive Request where
  /-- What the file affects. -/
  | file (x : Loc)
  /-- What the repository affects. -/
  | repo (name : String)
  /-- The routes from `a` to `b` of at most `steps` steps, or the shortest ones. -/
  | path (a b : Loc) (steps : Option Nat)
  deriving DecidableEq

/-- What the context does not build of all that the request names. An answer speaks of none of these. -/
def unknown (c : Context) : Request → List String
  | .file x => if Modules.known c x then [] else [Loc.show x]
  | .repo r => if Modules.knownRepo c r then [] else [r]
  | .path a b _ => ([a, b].filter (!Modules.known c ·)).map Loc.show

/-! ## The answer -/

inductive Found where
  /-- The context does not build these. That is not the same as an answer that is empty. -/
  | unknown (what : List String)
  | file (l : List (Affected Loc))
  | repo (l : List (Affected String))
  /-- The routes of at most `n` steps. -/
  | path (n : Nat) (r : Routes Loc)

structure Reply where
  context  : Context
  steps    : List (Step Loc)
  found    : Found
  coverage : Coverage

/-- The length of the shortest route, or 0 when there is none. -/
def shortest (ss : List (Step Loc)) (a b : Loc) : Nat := (((Impl.Modules.left ss b).get []).get a).getD 0

def reply (cs : List Context) (S : Rules.Scan) (files : List Loc) (q : Request) (c : Context) : Reply :=
  let ss := Impl.Modules.steps cs S c
  let covered := Impl.Modules.coverage cs S files c
  if unknown c q ≠ [] then ⟨c, ss, .unknown (unknown c q), covered []⟩
  else match q with
    | .file x =>
      let l := Impl.Modules.impact Loc ss x
      ⟨c, ss, .file l, covered (x :: l.map (·.node))⟩
    | .repo r =>
      let l := Impl.Modules.repositories ss r
      let repos := r :: l.map (·.node)
      ⟨c, ss, .repo l, covered (c.files.filter (repos.contains ·.repo))⟩
    | .path a b steps =>
      let n := steps.getD (shortest ss a b)
      -- A file that no context builds is on no route, so there is no likely importer to name.
      ⟨c, ss, .path n (Impl.Modules.routes Loc ss a b n Modules.routeLimit), covered []⟩

/-- The types that these questions need and no extractor of the scan looks for. -/
def missing (s : Snapshot) : List String :=
  Modules.needs.filter fun ty => !s.extractors.any (·.types.any (·.name == ty))

theorem missing_eq_nil_iff {s : Snapshot} : missing s = [] ↔ Covered s := by
  simp [missing, Covered, List.filter_eq_nil_iff]

/-- The contexts that answer: the one with the given name, or each that builds all that is asked about. -/
def chosen (cs : List Context) (q : Request) : Option String → List Context
  | some name => cs.filter (·.name == name)
  | none => cs.filter fun c => (unknown c q).isEmpty

/-- `Rules.LeanImport.Valid`, whose own instance takes over a second for the files of Mathlib. -/
def valid (cs : List Context) : Bool :=
  decide (cs.map (·.name)).Nodup &&
    (cs.all fun c => decide ((Rules.LeanImport.libs c).map fun t => (t.package, t.name)).Nodup) &&
    cs.all fun c => c.files.all fun f => !f.path.isEmpty && f.path.all fun a => !a.toList.contains '/'

theorem valid_iff {cs : List Context} : valid cs = true ↔ Rules.LeanImport.Valid cs := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- One reply for each context that answers, or why the snapshot allows none. -/
def replies (s : Snapshot) (q : Request) (only : Option String) : Except Query.Failure (List Reply) :=
  let cs := contexts s
  if missing s ≠ [] then
    .error ⟨.incompleteScan, s!"No extractor of the scan looks for {", ".intercalate (missing s)}."⟩
  else if !valid cs then
    .error ⟨.malformedSnapshot,
      "The build contexts repeat a name or a library, or name a path with a slash in a part."⟩
  else if only.any fun name => cs.all (·.name != name) then
    .error ⟨.invalidRequest, s!"No such context. The snapshot has {", ".intercalate (cs.map (·.name))}."⟩
  else
    let S := s.scan
    let files := Modules.leanFiles s
    .ok ((chosen cs q only).map (reply cs S files q))

/-! ## It is the answer of the spec -/

/-- The files that the answer to `q` speaks of, whose likely importers it names. A path names none. -/
def Reply.about (q : Request) (r : Reply) : List Loc :=
  match q, r.found with
  | .file x, .file l => x :: l.map (·.node)
  | .repo n, .repo l => r.context.files.filter ((n :: l.map (·.node)).contains ·.repo)
  | _, _ => []

/-- What the spec asks of a reply to `q`. -/
def Reply.Right (s : Snapshot) (q : Request) (r : Reply) : Prop :=
  Modules.AreSteps (contexts s) s.scan r.context r.steps ∧
  Modules.IsCoverage (contexts s) s.scan (Modules.leanFiles s) r.context (r.about q) r.coverage ∧
  match q, r.found with
  | q, .unknown what => what = unknown r.context q ∧ what ≠ []
  | .file x, .file l =>
    unknown r.context (.file x) = [] ∧ Modules.IsImpact (fun _ => True) r.steps x l ∧
      Modules.StatusExact r.steps x l
  | .repo n, .repo l =>
    unknown r.context (.repo n) = [] ∧
      Modules.IsImpact (fun s => s.file ≠ s.user) (Modules.ofRepos r.steps) n l ∧
      Modules.StatusExact (Modules.ofRepos r.steps) n l
  | .path a b steps, .path n x =>
    unknown r.context (.path a b steps) = [] ∧ (∀ k ∈ steps, n = k) ∧
      (steps = none → (∀ w, Modules.IsRoute r.steps a b w → n ≤ w.length) ∧
        ((∃ w, Modules.IsRoute r.steps a b w) → ∃ w, Modules.IsRoute r.steps a b w ∧ w.length = n)) ∧
      Modules.IsListed r.steps a b n Modules.routeLimit x.listed ∧
      Modules.IsBetween r.steps a b x.between ∧ Modules.AreSole r.steps a b x.sole
  | _, _ => False

theorem shortest_least (ss : List (Step Loc)) (a b : Loc) :
    (∀ w, Modules.IsRoute ss a b w → shortest ss a b ≤ w.length) ∧
      ((∃ w, Modules.IsRoute ss a b w) → ∃ w, Modules.IsRoute ss a b w ∧ w.length = shortest ss a b) := by
  have h := Proofs.Modules.left_isLeft (ss := ss) (b := b) (seen := []) (u := a) ⟨by simp, by simp⟩
  unfold shortest
  cases hd : ((Impl.Modules.left ss b).get []).get a with
  | none =>
    rw [hd] at h
    exact ⟨fun _ _ => Nat.zero_le _, fun ⟨w, hw⟩ => (h w (Proofs.Modules.way_nil.2 hw)).elim⟩
  | some d =>
    rw [hd] at h
    obtain ⟨⟨w, hw, hl⟩, hm⟩ := h
    exact ⟨fun v hv => hm v (Proofs.Modules.way_nil.2 hv), fun _ => ⟨w, Proofs.Modules.way_nil.1 hw, hl⟩⟩

/-- **Each reply is right**, and the contexts that reply are the chosen ones. A context that is asked for is
one of the snapshot. -/
theorem replies_right {s : Snapshot} (hs : s.Ok) {q : Request} {only : Option String} {rs : List Reply}
    (h : replies s q only = .ok rs) :
    Covered s ∧ Rules.LeanImport.Valid (contexts s) ∧ (∀ n ∈ only, n ∈ (contexts s).map (·.name)) ∧
      rs.map (·.context) = chosen (contexts s) q only ∧ ∀ r ∈ rs, r.Right s q := by
  simp only [replies] at h
  split at h
  · cases h
  next hc =>
  split at h
  · cases h
  next hv =>
  split at h
  · cases h
  next ho =>
  cases h
  have hv := valid_iff.1 (by simpa using hv)
  have hr : ∀ c, (reply (contexts s) s.scan (Modules.leanFiles s) q c).context = c := fun c => by
    unfold reply; dsimp only; split
    · rfl
    · cases q <;> rfl
  have ho : ∀ n ∈ only, n ∈ (contexts s).map (·.name) := by
    rintro n rfl
    simp only [Option.any_some, Bool.not_eq_true, List.all_eq_false, bne_iff_ne, ne_eq, not_not] at ho
    obtain ⟨c, hc, rfl⟩ := ho
    exact List.mem_map_of_mem hc
  refine ⟨missing_eq_nil_iff.1 (not_not.1 hc), hv, ho, by simp [Function.comp_def, hr], fun r hm => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
  have hc : c ∈ contexts s := by
    unfold chosen at hc
    split at hc <;> exact (List.mem_filter.1 hc).1
  have hsteps := Proofs.Modules.steps_exact _ s.scan c hv (Snapshot.scan_wellFormed hs) hc
  have hcov := fun about =>
    Proofs.Modules.coverage_exact (contexts s) s.scan (Modules.leanFiles s) c about
  unfold reply Reply.Right
  dsimp only
  split
  · next hu => exact ⟨hsteps, by cases q <;> exact hcov _, rfl, hu⟩
  · next hu =>
    have hu := not_not.1 hu
    cases q with
    | file x =>
      exact ⟨hsteps, hcov _, hu, Proofs.Modules.impact_exact _ _ _,
        Proofs.Modules.impact_status _ _ _⟩
    | repo n =>
      exact ⟨hsteps, hcov _, hu, Proofs.Modules.repositories_exact _ _⟩
    | path a b steps =>
      refine ⟨hsteps, hcov _, hu, ?_, ?_, Proofs.Modules.routes_exact _ _ _ _ _ _ ?_,
        Proofs.Modules.routes_between _ _ _ _ _ _, Proofs.Modules.routes_sole _ _ _ _ _ _⟩
      · rintro k hk; cases Option.mem_def.1 hk; rfl
      · rintro rfl; exact shortest_least _ _ _
      · exact List.Nodup.of_map _ hsteps.1

end MitosRun.Impact
