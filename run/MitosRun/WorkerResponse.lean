module

public import MitosRun.Graph

@[expose] public section

/-!
Pure interpretation of gate output. Each response must match the requested files in order.
A malformed response aborts the scan. A failed worker or invalid marks stay visible in the report.
-/

namespace MitosRun

open Mitos

/-! ### What one worker line becomes -/

/-- How the runner takes one file's line of `extract run`: the file's row and, when the worker
ended ok and its marks pass `marksProblem`, the file with its marks. -/
def judgeOne (plugin : Plugin) (src : Source) (r : Ran) : FileRow × Option (Source × List Run.Mark) :=
  let row (e : FileEnd) : FileRow := { plugin := plugin.name, repo := src.repo.name, path := src.path, ends := e }
  if r.status != "ok" then (row (.ended r.status), none)
  else match marksProblem plugin.emits r.marks with
    | some p => (row (.refused p), none)
    | none => (row (.read r.marks.length), some (src, r.marks))

theorem judgeOne_fst_ends (plugin : Plugin) (src : Source) (r : Ran) :
    (judgeOne plugin src r).1.ends =
      (if r.status ≠ "ok" then .ended r.status
       else match marksProblem plugin.emits r.marks with
         | some p => .refused p
         | none => .read r.marks.length) := by
  unfold judgeOne
  by_cases hs : r.status = "ok"
  · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    split <;> rfl
  · simp [hs]

theorem judgeOne_fst_file (plugin : Plugin) (src : Source) (r : Ran) :
    ((judgeOne plugin src r).1.repo, (judgeOne plugin src r).1.path) = (src.repo.name, src.path) := by
  unfold judgeOne
  split <;> try split
  all_goals rfl

theorem judgeOne_snd_eq_some_iff {plugin : Plugin} {src src' : Source} {r : Ran}
    {ms : List Run.Mark} :
    (judgeOne plugin src r).2 = some (src', ms) ↔
      src' = src ∧ ms = r.marks ∧ r.status = "ok" ∧ marksProblem plugin.emits r.marks = none := by
  unfold judgeOne
  by_cases hs : r.status = "ok"
  · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    split
    · rename_i hp; simp [hp]
    · rename_i hp; simp only [Option.some.injEq, Prod.mk.injEq, hp, and_true]
      exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
  · simp [hs]

theorem mapError_eq_ok_iff {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

/-- The paths `extract select` named and their classes, out of a worker's answer: a refusal or an unexpected exit
aborts, and the plugin is in the message. -/
def selectStep (plugin : String) (asked : List String) (c : Called) : Except String (List Pick) :=
  match c with
  | .refused why => .error s!"plugin {plugin}: extract select: {why}"
  | .unexpected code => .error s!"plugin {plugin}: extract select: exited {code}"
  | .ok out _ => (parseSelect plugin asked out).mapError (s!"plugin {plugin}: extract select: " ++ ·)

theorem selectStep_eq_ok_iff {plugin : String} {asked : List String} {sel : List Pick} {c : Called} :
    selectStep plugin asked c = .ok sel ↔
      ∃ out code, c = .ok out code ∧ parseSelect plugin asked out = .ok sel := by
  cases c with
  | refused why => simp [selectStep]
  | unexpected code => simp [selectStep]
  | ok out code =>
    show (parseSelect plugin asked out).mapError _ = .ok sel ↔ _
    rw [mapError_eq_ok_iff]
    constructor
    · intro h; exact ⟨out, code, rfl, h⟩
    · rintro ⟨o, c', h1, h2⟩
      cases h1
      exact h2

theorem selectStep_refused (plugin : String) (asked : List String) (why : String) :
    selectStep plugin asked (.refused why) = .error s!"plugin {plugin}: extract select: {why}" := rfl

theorem selectStep_unexpected (plugin : String) (asked : List String) (code : UInt32) :
    selectStep plugin asked (.unexpected code) =
      .error s!"plugin {plugin}: extract select: exited {code}" := rfl

/-- The emissions a plugin's model declares, out of a worker's answer: as `selectStep`, but for
`extract emits`. -/
def emitsStep (plugin : String) (c : Called) : Except String (List Emission) :=
  match c with
  | .refused why => .error s!"plugin {plugin}: extract emits: {why}"
  | .unexpected code => .error s!"plugin {plugin}: extract emits: exited {code}"
  | .ok out _ => (parseEmits out).mapError (s!"plugin {plugin}: extract emits: " ++ ·)

theorem emitsStep_eq_ok_iff {plugin : String} {es : List Emission} {c : Called} :
    emitsStep plugin c = .ok es ↔ ∃ out code, c = .ok out code ∧ parseEmits out = .ok es := by
  cases c <;> simp [emitsStep]

/-- The pure step after a call of `extract run`: one row per file given, in order, from the lines
the worker printed. A refusal, an unexpected exit code, lines that do not name the files given, or
an exit code that disagrees with the lines (0 with a line not `ok`, 1 with every line `ok`) abort,
and the plugin is in the message. -/
def settle (plugin : Plugin) (srcs : List Source) (c : Called) :
    Except String (List (FileRow × Option (Source × List Run.Mark))) :=
  match c with
  | .refused why => .error s!"plugin {plugin.name}: extract run: {why}"
  | .unexpected code => .error s!"plugin {plugin.name}: extract run: exited {code}"
  | .ok out code =>
    match (parseRun (srcs.map (·.work)) out).mapError (s!"plugin {plugin.name}: extract run: " ++ ·) with
    | .error e => .error e
    | .ok rans =>
      if exitConsistent code rans then .ok (List.zipWith (judgeOne plugin) srcs rans)
      else .error s!"plugin {plugin.name}: extract run: the exit code {code} disagrees with the lines"

theorem settle_eq_ok_iff {plugin : Plugin} {srcs : List Source} {c : Called}
    {rows : List (FileRow × Option (Source × List Run.Mark))} :
    settle plugin srcs c = .ok rows ↔ ∃ out code rans, c = .ok out code ∧
      parseRun (srcs.map (·.work)) out = .ok rans ∧ exitConsistent code rans = true ∧
      rows = List.zipWith (judgeOne plugin) srcs rans := by
  cases c with
  | refused why => simp [settle]
  | unexpected code => simp [settle]
  | ok out code =>
    cases hp : parseRun (srcs.map (·.work)) out with
    | error e =>
      simp only [settle, hp, Except.mapError, reduceCtorEq, false_iff]
      rintro ⟨o, c', rans, h1, h2, -⟩
      cases h1
      rw [hp] at h2
      cases h2
    | ok rans =>
      by_cases hc : exitConsistent code rans = true
      · simp only [settle, hp, Except.mapError, hc, ↓reduceIte, Except.ok.injEq]
        constructor
        · rintro rfl; exact ⟨out, code, rans, rfl, hp, hc, rfl⟩
        · rintro ⟨o, c', rans', h1, h2, -, h4⟩
          cases h1
          rw [hp] at h2
          cases h2
          exact h4.symm
      · simp only [settle, hp, Except.mapError, hc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          false_iff]
        rintro ⟨o, c', rans', h1, h2, h3, -⟩
        cases h1
        rw [hp] at h2
        cases h2
        exact hc h3

theorem settle_refused (plugin : Plugin) (srcs : List Source) (why : String) :
    settle plugin srcs (.refused why) = .error s!"plugin {plugin.name}: extract run: {why}" := rfl

theorem settle_unexpected (plugin : Plugin) (srcs : List Source) (code : UInt32) :
    settle plugin srcs (.unexpected code) = .error s!"plugin {plugin.name}: extract run: exited {code}" :=
  rfl

theorem zipWith_judgeOne_files (plugin : Plugin) :
    ∀ (srcs : List Source) (rans : List Ran), srcs.length = rans.length →
      (List.zipWith (judgeOne plugin) srcs rans).map (fun r => (r.1.repo, r.1.path)) =
        srcs.map (fun s => (s.repo.name, s.path))
  | [], [], _ => rfl
  | s :: ss, r :: rs, h => by
    simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
    exact ⟨judgeOne_fst_file plugin s r, zipWith_judgeOne_files plugin ss rs (by simpa using h)⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem settle_files {plugin : Plugin} {srcs : List Source} {c : Called}
    {rows : List (FileRow × Option (Source × List Run.Mark))}
    (h : settle plugin srcs c = .ok rows) :
    rows.map (fun r => (r.1.repo, r.1.path)) = srcs.map (fun s => (s.repo.name, s.path)) := by
  obtain ⟨out, code, rans, -, hp, -, rfl⟩ := settle_eq_ok_iff.1 h
  have hf := parseRun_files hp
  have hlen : srcs.length = rans.length := by
    have := congrArg List.length hf
    simpa using this.symm
  exact zipWith_judgeOne_files plugin srcs rans hlen

/-- Even when the extractor is known to return no marks, an empty success
also claims that this worker finished successfully. -/
theorem judgeOne_empty_iff (plugin : Plugin) (src : Source) (r : Ran) :
    judgeOne plugin src ⟨src.work, "ok", []⟩ = judgeOne plugin src r ↔
      r.status = "ok" ∧ r.marks = [] := by
  constructor
  · intro h
    have reply : (judgeOne plugin src r).2 = some (src, []) := by rw [← h]; rfl
    obtain ⟨_, ms, ok, _⟩ := judgeOne_snd_eq_some_iff.mp reply
    exact ⟨ok, ms.symm⟩
  · rintro ⟨ok, ms⟩
    simp [judgeOne, ok, ms]

/-- For a whole batch of predicted absences, the runner reports those empty
rows exactly when the gate returned zero and supplied a successful empty
reply for every requested file, in order. This includes repeated inputs. -/
theorem settle_empty_iff (plugin : Plugin) (srcs : List Source) (c : Called) :
    settle plugin srcs c =
      .ok (srcs.map fun s => judgeOne plugin s ⟨s.work, "ok", []⟩) ↔
      ∃ out rs, c = .ok out 0 ∧ parseRun (srcs.map (·.work)) out = .ok rs ∧
        ∀ r ∈ rs, r.status = "ok" ∧ r.marks = [] := by
  have rows (rs : List Ran) (files : rs.map (·.file) = srcs.map (·.work)) :
      (srcs.map fun s => judgeOne plugin s ⟨s.work, "ok", []⟩) =
        List.zipWith (judgeOne plugin) srcs rs ↔
        ∀ r ∈ rs, r.status = "ok" ∧ r.marks = [] := by
    induction srcs generalizing rs with
    | nil => cases rs <;> simp_all
    | cons s ss ih =>
      cases rs with
      | nil => simp at files
      | cons r rs =>
        have tail := (List.cons.inj files).2
        simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq,
          judgeOne_empty_iff, ih rs tail, List.forall_mem_cons]
  rw [settle_eq_ok_iff]
  constructor
  · rintro ⟨out, code, rs, rfl, hp, hc, same⟩
    have ok := (rows rs (parseRun_files hp)).mp same
    have zero := (runExit_consistent.mp hc).mpr fun r hr => (ok r hr).1
    exact ⟨out, rs, by rw [zero], hp, ok⟩
  · rintro ⟨out, rs, rfl, hp, ok⟩
    exact ⟨out, 0, rs, rfl, hp,
      runExit_consistent.mpr ⟨fun _ r hr => (ok r hr).1, fun _ => rfl⟩,
      (rows rs (parseRun_files hp)).mpr ok⟩

/-- The position of a failed or refused worker in a finished scan does not
matter. Its row alone forces exit 1, even if no readings reach the graph. -/
theorem worker_failure_exit {plugin : Plugin} {src : Source} {r : Ran} {g : Gathered}
    (row : judgeOne plugin src r ∈ g.judged)
    (bad : r.status ≠ "ok" ∨ marksProblem plugin.emits r.marks ≠ none) :
    (Outcome.finished (assemble g)).exitCode = 1 := by
  have dirty : (assemble g).clean ≠ true := by
    intro clean
    obtain ⟨n, hn⟩ := (assemble_clean_iff.mp clean).2.1 _ (List.mem_map_of_mem row)
    rw [judgeOne_fst_ends] at hn
    split at hn
    · contradiction
    · rename_i ok
      cases h : marksProblem plugin.emits r.marks with
      | none => exact (bad.resolve_left ok) h
      | some p => simp [h] at hn
  simp [Outcome.exitCode, dirty]

end MitosRun
