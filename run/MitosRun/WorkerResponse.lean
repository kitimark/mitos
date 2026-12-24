module

public import MitosRun.Gathered

@[expose] public section

/-!
Pure interpretation of gate output. Each response must match the requested files in order.
A malformed response aborts the scan. A failed worker or invalid marks stay visible in the snapshot.
-/

namespace MitosRun

open Mitos

/-! ### What one worker line becomes -/

/-- How the runner takes one file's line of `extract run`: the marks when the worker ended ok and
`problem` finds nothing wrong with them. -/
def judgeOne (plugin : Plugin) (src : Source) (r : Ran) : Row where
  plugin := plugin.name
  src
  ends := if r.status ≠ "ok" then .failed r.status
    else match problem plugin.types src.text r.marks with
      | some why => .refused why
      | none => .read r.marks

theorem judgeOne_read_iff {plugin : Plugin} {src : Source} {r : Ran} {ms : List Run.Mark} :
    (judgeOne plugin src r).ends = .read ms ↔
      ms = r.marks ∧ r.status = "ok" ∧ problem plugin.types src.text r.marks = none := by
  by_cases hs : r.status = "ok"
  · cases hp : problem plugin.types src.text r.marks <;> simp [judgeOne, hs, hp, eq_comm]
  · simp [judgeOne, hs]

/-- A row that the runner keeps passed its checks, for a called plugin and a listed repository. -/
theorem judgeOne_checked {g : Gathered} {p : Plugin} (hp : p ∈ g.plugins) {src : Source}
    (hr : ∃ q ∈ g.repos, q.name = src.repo.name ∧ q.commit = src.repo.commit) (r : Ran) :
    (judgeOne p src r).Checked g where
  plugin := ⟨p, hp, rfl, fun _ h => by obtain ⟨rfl, -, h⟩ := judgeOne_read_iff.1 h; exact h⟩
  repo := hr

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

/-- The types a plugin's model declares, out of a worker's answer: as `selectStep`, but for
`extract types`. -/
def typesStep (plugin : String) (c : Called) : Except String (List ObsType) :=
  match c with
  | .refused why => .error s!"plugin {plugin}: extract types: {why}"
  | .unexpected code => .error s!"plugin {plugin}: extract types: exited {code}"
  | .ok out _ => (parseTypes out).mapError (s!"plugin {plugin}: extract types: " ++ ·)

theorem typesStep_eq_ok_iff {plugin : String} {ts : List ObsType} {c : Called} :
    typesStep plugin c = .ok ts ↔ ∃ out code, c = .ok out code ∧ parseTypes out = .ok ts := by
  cases c <;> simp [typesStep]

/-- The pure step after a call of `extract run`: one row per file given, in order, from the lines
the worker printed. A refusal, an unexpected exit code, lines that do not name the files given, or
an exit code that disagrees with the lines (0 with a line not `ok`, 1 with every line `ok`) abort,
and the plugin is in the message. -/
def settle (plugin : Plugin) (srcs : List Source) (c : Called) :
    Except String (List Row) :=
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
    {rows : List Row} :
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

/-- Each file asked about has its row, in order. -/
theorem settle_sources {plugin : Plugin} {srcs : List Source} {c : Called} {rows : List Row}
    (h : settle plugin srcs c = .ok rows) : rows.map (·.src) = srcs := by
  obtain ⟨out, code, rans, -, hp, -, rfl⟩ := settle_eq_ok_iff.1 h
  have hlen : srcs.length ≤ rans.length := by
    simpa using Nat.le_of_eq (congrArg List.length (parseRun_files hp)).symm
  rw [List.map_zipWith, ← List.map_uncurry_zip_eq_zipWith]
  exact List.map_fst_zip hlen

/-- Even when the extractor is known to return no marks, an empty success
also claims that this worker finished successfully. -/
theorem judgeOne_empty_iff (plugin : Plugin) (src : Source) (r : Ran) :
    judgeOne plugin src ⟨src.work, "ok", []⟩ = judgeOne plugin src r ↔
      r.status = "ok" ∧ r.marks = [] := by
  constructor
  · intro h
    obtain ⟨ms, ok, _⟩ := judgeOne_read_iff.mp ((congrArg Row.ends h).symm.trans rfl)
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

/-- The position of a failed or refused worker in a finished scan does not matter. Its row alone
forces exit 1, even if no readings reach the snapshot. -/
theorem worker_failure_exit {plugin : Plugin} {src : Source} {r : Ran} {g : Gathered}
    (row : .ran (judgeOne plugin src r) ∈ g.items)
    (bad : r.status ≠ "ok" ∨ problem plugin.types src.text r.marks ≠ none) :
    (Outcome.finished g.snapshot).exitCode = 1 := by
  refine Outcome.exitCode_eq_one_iff.2 ⟨_, rfl, ?_⟩
  obtain ⟨n, hn⟩ := file_mem (n := 0) row
  refine ⟨_, hn, ?_⟩
  have h : ∀ ms, (judgeOne plugin src r).ends ≠ .read ms := fun ms h => by
    obtain ⟨-, h1, h2⟩ := judgeOne_read_iff.1 h
    exact bad.elim (· h1) (· h2)
  cases he : (judgeOne plugin src r).ends with
  | read ms => exact absurd he (h ms)
  | failed | refused => simp [Item.file, Row.file, he, Snapshot.File.isFailed]

end MitosRun
