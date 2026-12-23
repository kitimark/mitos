module

public import Mutants.Manifest
meta import Mutants.Manifest

@[expose] public section

namespace Mutants

inductive Run where
  | accepted
  | rejected
  | failed
  deriving Repr, DecidableEq

def okMarker : String := "Your solution is okay!"

def Run.ofExit (code : UInt32) (output : String) : Run :=
  if code == 0 && (splitFirst okMarker.toList output.toList).isSome then .accepted
  else if code == 1 then .rejected
  else .failed

theorem Run.ofExit_accepted {code : UInt32} {output : String} (h : Run.ofExit code output = .accepted) :
    code = 0 ∧ ∃ pre post, output.toList = pre ++ okMarker.toList ++ post := by
  unfold Run.ofExit at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨pre, post⟩, hs⟩ := Option.isSome_iff_exists.mp hc.2
    exact ⟨hc.1, pre, post, (splitFirst_some hs).1⟩
  · split at h <;> simp at h

/-- The run of `lake comparator` under the runner's `bwrap`. A `bwrap` that cannot start its program
exits 1, as a rejection does, so a standard error that starts with its name is no judgment. -/
def Run.ofSandboxed (code : UInt32) (stdout stderr : String) : Run :=
  if "bwrap: ".toList.isPrefixOf stderr.toList then .failed else .ofExit code (stdout ++ stderr)

theorem Run.ofSandboxed_unstarted {code : UInt32} {stdout stderr : String}
    (h : "bwrap: ".toList <+: stderr.toList) : Run.ofSandboxed code stdout stderr = .failed := by
  simp only [ofSandboxed, List.isPrefixOf_iff_prefix.mpr h, ite_true]

theorem Run.ofSandboxed_started {code : UInt32} {stdout stderr : String}
    (h : ¬ "bwrap: ".toList <+: stderr.toList) :
    Run.ofSandboxed code stdout stderr = .ofExit code (stdout ++ stderr) := by
  rw [ofSandboxed, ite_eq_right (mt List.isPrefixOf_iff_prefix.mp h)]

#guard Run.ofSandboxed 1 "" "bwrap: Can't mkdir /w: Read-only file system\n" == .failed
#guard Run.ofSandboxed 1 "" "error: build failed\n" == .rejected

structure Runs where
  lint       : List String := []
  holes      : Option Run := none
  approved   : Option Run := none
  refutation : Option Run := none
  deriving Repr, DecidableEq

inductive Outcome where
  | refuted
  | rejected
  | survived
  | unbound
  | failed
  | invalid
  | refused
  deriving Repr, DecidableEq

def outcome (x : Runs) : Outcome :=
  if !x.lint.isEmpty then .refused else
  match x.holes, x.approved, x.refutation with
  | none, _, _ => .failed
  | some .failed, _, _ => .failed
  | some .rejected, _, _ => .unbound
  | some .accepted, none, _ => .failed
  | some .accepted, some .failed, _ => .failed
  | some .accepted, some .accepted, _ => .survived
  | some .accepted, some .rejected, some .accepted => .refuted
  | some .accepted, some .rejected, some .failed => .failed
  | some .accepted, some .rejected, _ => .rejected

theorem outcome_refuted_iff {x : Runs} :
    outcome x = .refuted ↔ x.lint = [] ∧
      x.holes = some .accepted ∧ x.approved = some .rejected ∧ x.refutation = some .accepted := by
  obtain ⟨l, h, a, r⟩ := x
  cases l <;> rcases h with _ | (_ | _ | _) <;> rcases a with _ | (_ | _ | _) <;>
    rcases r with _ | (_ | _ | _) <;> simp [outcome]

theorem outcome_survived_iff {x : Runs} :
    outcome x = .survived ↔ x.lint = [] ∧
      x.holes = some .accepted ∧ x.approved = some .accepted := by
  obtain ⟨l, h, a, r⟩ := x
  cases l <;> rcases h with _ | (_ | _ | _) <;> rcases a with _ | (_ | _ | _) <;>
    rcases r with _ | (_ | _ | _) <;> simp [outcome]

def Outcome.meets : Outcome → Expect → Bool
  | .refuted, .breaks _ => true
  | .survived, .survives _ => true
  | _, _ => false

def Stage.rejected : Stage → Runs → Bool
  | .lint, x => !x.lint.isEmpty && x.holes.isNone && x.approved.isNone && x.refutation.isNone
  | .holes, x => x.lint.isEmpty && x.holes == some .rejected
  | .refutation, x => x.lint.isEmpty &&
    x.holes == some .accepted && x.approved == some .rejected && x.refutation == some .rejected

theorem Stage.rejected_outcome {s : Stage} {x : Runs} (h : s.rejected x = true) :
    outcome x ≠ .refuted ∧ outcome x ≠ .survived := by
  obtain ⟨l, hl, a, r⟩ := x
  cases s <;> simp only [Stage.rejected, Bool.and_eq_true, beq_iff_eq] at h <;>
    simp only [ne_eq, outcome_refuted_iff, outcome_survived_iff] <;> cases l <;> simp_all

/-- One `lake comparator` build of a case. -/
inductive Build where
  | holes
  | approved
  | refutation
  deriving Repr, DecidableEq

def Build.all : List Build := [.holes, .approved, .refutation]

/-- Whether a build can still count, from what the case's earlier builds have said so far. `none` is
a build that has not ended, so a build may start before the ones it depends on. -/
def Build.wanted (holes approved : Option Run) : Build → Bool
  | .holes => true
  | .approved => holes == none || holes == some .accepted
  | .refutation => (holes == none || holes == some .accepted) &&
      (approved == none || approved == some .rejected)

/-- The builds that count: the approved one only after accepted holes, and the refutation only after
a rejected approved one. Builds that ran early and turned out not to matter are dropped. -/
def Runs.settle (holes approved refutation : Option Run) : Runs :=
  if holes != some .accepted then { holes }
  else if approved != some .rejected then { holes, approved }
  else { holes, approved, refutation }

/-- The runs of a case whose builds go one after another, each only when the one before calls for it:
what `--jobs 1` does, and what the verdicts are defined on. -/
def Runs.inTurn (holes approved : Run) (refutation : Option Run) : Runs :=
  match holes, approved with
  | .accepted, .rejected => { holes, approved, refutation }
  | .accepted, _ => { holes, approved }
  | _, _ => { holes }

/-- `seen` is what one build knew of another when it started: nothing yet, or its result. -/
def Seen (seen : Option Run) (r : Run) : Prop := seen = none ∨ seen = some r

/-- Whenever each build started, and so whatever it knew of the others and whether it was skipped, the
case settles to the runs of the builds in turn. `h₂` and `h₃`, `a₃` are what the approved build and the
refutation saw. -/
theorem Runs.settle_eq_inTurn (h a : Run) (r : Option Run) {h₂ h₃ a₃ : Option Run}
    (s₂ : Seen h₂ h) (s₃ : Seen h₃ h) (t₃ : Seen a₃ a) :
    Runs.settle (some h) (if Build.wanted h₂ none .approved then some a else none)
      (if Build.wanted h₃ a₃ .refutation then r else none) = Runs.inTurn h a r := by
  rcases s₂ with rfl | rfl <;> rcases s₃ with rfl | rfl <;> rcases t₃ with rfl | rfl <;>
    cases h <;> cases a <;> cases r <;> rfl

/-- Whether the settled runs hold the build, and so whether its log says something of the case. -/
def Runs.has (x : Runs) : Build → Bool
  | .holes => x.holes.isSome
  | .approved => x.approved.isSome
  | .refutation => x.refutation.isSome

inductive Judged where
  | invalid (why : String)
  | ran (expect : Expect) (rejects : Option Stage) (runs : Runs)
  deriving Repr, DecidableEq

structure Result where
  name   : String
  judged : Judged
  deriving Repr, DecidableEq

def Result.outcome (r : Result) : Outcome :=
  match r.judged with
  | .invalid _ => .invalid
  | .ran _ _ x => Mutants.outcome x

def Result.ok (r : Result) : Bool :=
  match r.judged with
  | .invalid _ => false
  | .ran _ (some s) x => s.rejected x
  | .ran e none x => (Mutants.outcome x).meets e

def passes (control : Run) (cases : List String) (rs : List Result) : Bool :=
  control == .accepted && !cases.isEmpty &&
  cases.all (fun c => rs.countP (·.name == c) == 1) &&
  rs.all (fun r => cases.contains r.name && r.ok)

theorem passes_iff {control : Run} {cases : List String} {rs : List Result} :
    passes control cases rs = true ↔
      control = .accepted ∧ cases ≠ [] ∧ (∀ c ∈ cases, rs.countP (·.name == c) = 1) ∧
        ∀ r ∈ rs, r.name ∈ cases ∧ r.ok = true := by
  simp only [passes, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.contains_iff_mem, and_assoc]

theorem passes_refuted {control : Run} {cases : List String} {rs : List Result}
    (h : passes control cases rs = true) :
    ∀ r ∈ rs, ∀ ts x, r.judged = .ran (.breaks ts) none x → x.lint = [] ∧
      x.holes = some .accepted ∧ x.approved = some .rejected ∧ x.refutation = some .accepted := by
  intro r hr ts x hj
  have hok := ((passes_iff.mp h).2.2.2 r hr).2
  simp only [Result.ok, hj] at hok
  have : outcome x = .refuted := by
    revert hok; cases outcome x <;> simp [Outcome.meets]
  exact outcome_refuted_iff.mp this

theorem passes_survived {control : Run} {cases : List String} {rs : List Result}
    (h : passes control cases rs = true) :
    ∀ r ∈ rs, ∀ g x, r.judged = .ran (.survives g) none x → x.lint = [] ∧
      x.holes = some .accepted ∧ x.approved = some .accepted := by
  intro r hr g x hj
  have hok := ((passes_iff.mp h).2.2.2 r hr).2
  simp only [Result.ok, hj] at hok
  have : outcome x = .survived := by
    revert hok; cases outcome x <;> simp [Outcome.meets]
  exact outcome_survived_iff.mp this

theorem passes_rejects {control : Run} {cases : List String} {rs : List Result}
    (h : passes control cases rs = true) :
    ∀ r ∈ rs, ∀ e s x, r.judged = .ran e (some s) x →
      s.rejected x = true ∧ outcome x ≠ .refuted ∧ outcome x ≠ .survived := by
  intro r hr e s x hj
  have hok := ((passes_iff.mp h).2.2.2 r hr).2
  simp only [Result.ok, hj] at hok
  exact ⟨hok, Stage.rejected_outcome hok⟩

theorem passes_refused {control : Run} {cases : List String} {rs : List Result}
    (h : passes control cases rs = true) :
    ∀ r ∈ rs, ∀ e s x, r.judged = .ran e s x → x.lint ≠ [] →
      s = some .lint ∧ x.holes = none ∧ x.approved = none ∧ x.refutation = none := by
  intro r hr e s x hj hl
  have hok := ((passes_iff.mp h).2.2.2 r hr).2
  obtain ⟨l, hs, a, rf⟩ := x
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ =>
    cases s with
    | none => simp [Result.ok, hj, outcome, Outcome.meets] at hok
    | some st => cases st <;> simp_all [Result.ok, Stage.rejected]

theorem passes_judged {control : Run} {cases : List String} {rs : List Result}
    (h : passes control cases rs = true) : ∀ r ∈ rs, ∃ e s x, r.judged = .ran e s x := by
  intro r hr
  have hok := ((passes_iff.mp h).2.2.2 r hr).2
  unfold Result.ok at hok
  split at hok
  · simp at hok
  · rename_i e s x hj
    exact ⟨e, some s, x, hj⟩
  · rename_i e x hj
    exact ⟨e, none, x, hj⟩

def breakers (rs : List Result) (t : String) : List String :=
  rs.filterMap fun r =>
    match r.judged with
    | .ran (.breaks ts) none x => if outcome x == .refuted && ts.contains t then some r.name else none
    | _ => none

theorem mem_breakers {rs : List Result} {t n : String} :
    n ∈ breakers rs t ↔ ∃ r ∈ rs, r.name = n ∧ ∃ ts x, r.judged = .ran (.breaks ts) none x ∧
      t ∈ ts ∧ x.lint = [] ∧ x.holes = some .accepted ∧ x.approved = some .rejected ∧
        x.refutation = some .accepted := by
  simp only [breakers, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hm⟩
    split at hm
    · rename_i ts x hj
      split at hm
      · rename_i hc
        simp only [Option.some.injEq] at hm
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
        exact ⟨r, hr, hm, ts, x, hj, hc.2, outcome_refuted_iff.mp hc.1⟩
      · simp at hm
    · simp at hm
  · rintro ⟨r, hr, rfl, ts, x, hj, ht, hx⟩
    refine ⟨r, hr, ?_⟩
    simp only [hj]
    have : outcome x = .refuted := outcome_refuted_iff.mpr hx
    simp [this, ht]

def unbroken (theorems : List String) (rs : List Result) : List String :=
  theorems.filter fun t => (breakers rs t).isEmpty

theorem mem_unbroken {theorems : List String} {rs : List Result} {t : String} :
    t ∈ unbroken theorems rs ↔ t ∈ theorems ∧ breakers rs t = [] := by
  simp [unbroken, List.mem_filter, List.isEmpty_iff]

def claimed (ms : List Mutant) : List String :=
  ms.flatMap fun m =>
    match m.expect, m.rejects with
    | .breaks ts, none => ts
    | _, _ => []

theorem mem_claimed {ms : List Mutant} {t : String} :
    t ∈ claimed ms ↔ ∃ m ∈ ms, ∃ ts, m.expect = .breaks ts ∧ m.rejects = none ∧ t ∈ ts := by
  simp only [claimed, List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, h⟩
    rcases hx : m.expect with ts | g <;> rcases hr : m.rejects with _ | s <;> simp [hx, hr] at h
    exact ⟨m, hm, ts, hx, hr, h⟩
  · rintro ⟨m, hm, ts, hx, hr, h⟩
    exact ⟨m, hm, by simp [hx, hr, h]⟩

def unclaimed (theorems : List String) (ms : List Mutant) : List String :=
  theorems.filter fun t => !(claimed ms).contains t

theorem mem_unclaimed {theorems : List String} {ms : List Mutant} {t : String} :
    t ∈ unclaimed theorems ms ↔ t ∈ theorems ∧ t ∉ claimed ms := by
  simp [unclaimed, List.mem_filter]

/-- Which cases a run judges. Only a run of the whole directory can say that every Challenge theorem
is broken by some case; a named run and a shard (one `byMod` share of the directory) cannot. -/
inductive Scope where
  | corpus
  | named
  | shard
  deriving Repr, DecidableEq

def Scope.ofNamed (named : List String) : Scope :=
  if named.isEmpty then .corpus else .named

/-- The scope of a run: named cases, else a shard if one was asked for, else the whole directory. -/
def Scope.ofRun (named : List String) (sharded : Bool) : Scope :=
  if named.isEmpty then (if sharded then .shard else .corpus) else .named

def Scope.gaps : Scope → List String → List String
  | .corpus, missing => missing
  | .named, _ => []
  | .shard, _ => []

def runPasses (scope : Scope) (control : Run) (cases : List String) (rs : List Result)
    (theorems : List String) : Bool :=
  passes control cases rs && (scope.gaps (unbroken theorems rs)).isEmpty

theorem runPasses_corpus {control : Run} {cases ts : List String} {rs : List Result} :
    runPasses .corpus control cases rs ts = true ↔
      passes control cases rs = true ∧ ∀ t ∈ ts, breakers rs t ≠ [] := by
  simp only [runPasses, Scope.gaps, Bool.and_eq_true, List.isEmpty_iff,
    List.eq_nil_iff_forall_not_mem, mem_unbroken, not_and, ne_eq]

theorem runPasses_named {control : Run} {cases ts : List String} {rs : List Result} :
    runPasses .named control cases rs ts = passes control cases rs := by
  simp [runPasses, Scope.gaps]

theorem runPasses_shard {control : Run} {cases ts : List String} {rs : List Result} :
    runPasses .shard control cases rs ts = passes control cases rs := by
  simp [runPasses, Scope.gaps]

/-- `passes` reads the results as a multiset: the order they come in does not change it. -/
theorem passes_perm {control : Run} {cases : List String} {rs rs' : List Result}
    (h : rs.Perm rs') : passes control cases rs = passes control cases rs' := by
  have hc : (fun c => rs.countP (·.name == c) == 1) = (fun c => rs'.countP (·.name == c) == 1) :=
    funext fun c => by rw [h.countP_eq]
  have ha : rs.all (fun r => cases.contains r.name && r.ok) =
      rs'.all (fun r => cases.contains r.name && r.ok) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    exact ⟨fun H r hr => H r (h.mem_iff.2 hr), fun H r hr => H r (h.mem_iff.1 hr)⟩
  simp only [passes, hc, ha]

theorem breakers_perm {rs rs' : List Result} (h : rs.Perm rs') (t : String) :
    (breakers rs t).Perm (breakers rs' t) :=
  h.filterMap _

/-- Which Challenge theorems no refuted case breaks depends on the results as a multiset only. -/
theorem unbroken_perm {theorems : List String} {rs rs' : List Result} (h : rs.Perm rs') :
    unbroken theorems rs = unbroken theorems rs' := by
  unfold unbroken
  congr 1
  funext t
  rw [(breakers_perm h t).isEmpty_eq]

/-- The verdict of a run depends on its results as a multiset only: not on the order in which the
cases finished, nor on the order in which shards hand their results over. -/
theorem runPasses_perm {scope : Scope} {control : Run} {cases ts : List String}
    {rs rs' : List Result} (h : rs.Perm rs') :
    runPasses scope control cases rs ts = runPasses scope control cases rs' ts := by
  simp only [runPasses, passes_perm h, unbroken_perm h]

inductive Prep where
  | written
  | refusedAsExpected
  | refusedUnexpectedly
  | notRefused
  deriving Repr, DecidableEq

def prep : Option Stage → List String → Prep
  | some .lint, [] => .notRefused
  | some .lint, _ :: _ => .refusedAsExpected
  | _, [] => .written
  | _, _ :: _ => .refusedUnexpectedly

def Prep.ok : Prep → Bool
  | .written | .refusedAsExpected => true
  | .refusedUnexpectedly | .notRefused => false

theorem prep_ok_iff (r : Option Stage) (l : List String) :
    (prep r l).ok = true ↔ (r = some .lint ↔ l ≠ []) := by
  rcases r with _ | (_ | _ | _) <;> cases l <;> simp [prep, Prep.ok]

theorem prep_written_iff (r : Option Stage) (l : List String) :
    prep r l = .written ↔ r ≠ some .lint ∧ l = [] := by
  rcases r with _ | (_ | _ | _) <;> cases l <;> simp [prep]

private def refutedBy (n : String) (ts : List String) : Result :=
  { name := n
    judged := .ran (.breaks ts) none
      { holes := some .accepted, approved := some .rejected, refutation := some .accepted } }

private def refusedAtLint (n : String) (ts : List String) : Result :=
  { name := n, judged := .ran (.breaks ts) (some .lint) { lint := ["a macro"] } }

#guard unbroken ["a", "b"] [refutedBy "m1" ["a"]] == ["b"]
#guard unbroken ["a"] [refusedAtLint "c1" ["a"]] == ["a"]
#guard unbroken ["a"] [refutedBy "m1" ["a"], refusedAtLint "c1" ["a"]] == []
#guard unbroken ["a"] [] == ["a"]
#guard runPasses .named .accepted ["m1"] [refutedBy "m1" ["a"]] ["a", "b"]
#guard !runPasses .corpus .accepted ["m1"] [refutedBy "m1" ["a"]] ["a", "b"]
#guard runPasses .corpus .accepted ["m1"] [refutedBy "m1" ["a"]] ["a"]
#guard Scope.ofNamed [] == .corpus
#guard Scope.ofRun [] true == .shard
#guard Scope.ofRun [] false == .corpus
#guard Scope.ofRun ["m1"] true == .named
#guard runPasses .shard .accepted ["m1"] [refutedBy "m1" ["a"]] ["a", "b"]
#guard Scope.ofNamed ["m1"] == .named
#guard (prep (some .lint) []).ok == false
#guard (prep (some .lint) ["macro"]).ok
#guard (prep none ["macro"]).ok == false
#guard (prep none []).ok
#guard (prep (some .holes) ["macro"]).ok == false

end Mutants
