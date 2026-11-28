import MitosGate.Workflow.PinNode

namespace MitosGate.Workflow.ComparatorPins

open Yaml PinNode

def command : String := "cd core && lake comparator --paranoid"

private def canaryLead : String :=
  "set -euo pipefail\n" ++
  "trap 'printf \"### canary %s: FAILED\\nEarly warning, not a failure of main: an upgrade to %s breaks a check. Schedule the bump (docs/process.md, tripwires).\\n\" \"$VERSION\" \"$VERSION\" >> \"$GITHUB_STEP_SUMMARY\"' ERR\n" ++
  ".github/scripts/sample-resources.sh during &\n" ++
  "sampler=$!\n" ++
  "trap 'kill \"$sampler\" 2>/dev/null || true' EXIT\n" ++
  "lake build\n" ++
  "(cd core && lake check)\n"

private def canaryLine : String := "(cd core && lake comparator)"

def canaryPrefix : String := canaryLead ++ canaryLine ++ "\n"

def isCommand (script : String) : Bool := script == command

def startsCanary (script : String) : Bool :=
  Base.Text.isPrefix canaryPrefix.toList script.toList

private def entryOk (accepts : String → Bool) (entry : String × Node) : Bool :=
  match entry.2 with
  | .text value =>
    entry.1 == "name" || (entry.1 == "shell" && value == "bash") ||
      (entry.1 == "run" && accepts value)
  | _ => false

def runs (accepts : String → Bool) : Node → Bool
  | .map entries => entries.any (·.1 == "run") && entries.all (entryOk accepts)
  | _ => false

def stepsPath (job : String) : List Seg := [.key "jobs", .key job, .key "steps"]

private def jobRuns (d : Doc) (job : String) (accepts : String → Bool) : Bool :=
  match seqAt? d (stepsPath job) with
  | some steps => steps.any (runs accepts)
  | none => false

def check (ci nightly : Doc) : Except String Unit :=
  if !jobRuns ci "checks" isCommand then .error "ci.comparator"
  else if !jobRuns nightly "full" isCommand then .error "nightly.comparator"
  else if !jobRuns nightly "canary" startsCanary then .error "nightly.canary"
  else .ok ()

def JobRuns (d : Doc) (job : String) (accepts : String → Bool) : Prop :=
  ∃ steps step, seqAt? d (stepsPath job) = some steps ∧ step ∈ steps ∧ runs accepts step = true

def holds (ci nightly : Doc) : Prop :=
  JobRuns ci "checks" isCommand ∧ JobRuns nightly "full" isCommand ∧
    JobRuns nightly "canary" startsCanary

private theorem jobRuns_sound (h : jobRuns d job accepts = true) : JobRuns d job accepts := by
  unfold jobRuns at h
  split at h
  · next steps hs =>
    obtain ⟨step, hm, hr⟩ := List.any_eq_true.mp h
    exact ⟨steps, step, hs, hm, hr⟩
  · simp at h

theorem check_sound (h : check ci nightly = .ok ()) : holds ci nightly := by
  unfold check at h
  repeat' split at h
  all_goals simp_all
  exact ⟨jobRuns_sound ‹_›, jobRuns_sound ‹_›, jobRuns_sound ‹_›⟩

private theorem get_key (entries : List (String × Node)) (key : String) :
    (Node.map entries).get? [.key key] = entries.lookup key := by
  have : (entries.map fun (k, n) => (Seg.key k, n)).lookup (.key key) = entries.lookup key := by
    induction entries with
    | nil => rfl
    | cons entry rest ih =>
      obtain ⟨k, n⟩ := entry
      by_cases hk : key = k
      · subst hk; simp [List.lookup]
      · have hseg : (Seg.key key == Seg.key k) = false := by simpa using hk
        have hne : (key == k) = false := by simpa using hk
        simp [List.lookup, hseg, hne, ih]
  simp [Node.get?, Node.children, this]

private theorem lookup_ok {accepts : String → Bool} {entries : List (String × Node)}
    {key : String} {value : Node} (h : entries.all (entryOk accepts) = true)
    (hl : entries.lookup key = some value) : entryOk accepts (key, value) = true := by
  induction entries with
  | nil => simp at hl
  | cons entry rest ih =>
    obtain ⟨k, n⟩ := entry
    simp only [List.all_cons, Bool.and_eq_true] at h
    by_cases hk : key = k
    · subst hk
      simp [List.lookup] at hl
      exact hl ▸ h.1
    · have hne : (key == k) = false := by simpa using hk
      simp only [List.lookup, hne] at hl
      exact ih h.2 hl

theorem runs_sound (h : runs accepts step = true) :
    (∃ script, step.get? [.key "run"] = some (.text script) ∧ accepts script = true) ∧
    (∀ value, step.get? [.key "shell"] = some value → value = .text "bash") ∧
    ∀ key, key ≠ "run" → key ≠ "shell" → key ≠ "name" → step.get? [.key key] = none := by
  cases step with
  | text _ => simp [runs] at h
  | seq _ => simp [runs] at h
  | map entries =>
    simp only [runs, Bool.and_eq_true] at h
    obtain ⟨hrun, hall⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨entry, hm, hk⟩ := List.any_eq_true.mp hrun
      have hk : entry.1 = "run" := by simpa using hk
      cases hl : entries.lookup "run" with
      | none =>
        have := List.lookup_eq_none_iff.mp hl entry hm
        simp [hk] at this
      | some value =>
        have hok := lookup_ok hall hl
        cases value with
        | text script => exact ⟨script, by rw [get_key, hl], by simpa [entryOk] using hok⟩
        | seq _ => simp [entryOk] at hok
        | map _ => simp [entryOk] at hok
    · intro value hv
      rw [get_key] at hv
      have hok := lookup_ok hall hv
      cases value with
      | text shell => simpa [entryOk] using hok
      | seq _ => simp [entryOk] at hok
      | map _ => simp [entryOk] at hok
    · intro key hr hs hn
      rw [get_key]
      cases hl : entries.lookup key with
      | none => rfl
      | some value =>
        have hok := lookup_ok hall hl
        cases value <;> simp [entryOk, hr, hs, hn] at hok

theorem check_ci (h : check ci nightly = .ok ()) :
    ∃ steps step, seqAt? ci (stepsPath "checks") = some steps ∧ step ∈ steps ∧
      step.get? [.key "run"] = some (.text command) ∧ step.get? [.key "if"] = none := by
  obtain ⟨steps, step, hs, hm, hr⟩ := (check_sound h).1
  obtain ⟨⟨script, hrun, hc⟩, _, hkeys⟩ := runs_sound hr
  have : script = command := by simpa [isCommand] using hc
  exact ⟨steps, step, hs, hm, this ▸ hrun, hkeys "if" (by decide) (by decide) (by decide)⟩

private def step (entries : List (String × String)) : Node :=
  .map (entries.map fun (key, value) => (key, .text value))

private def guarded : String :=
  "if [ -f core/Mitos/Proofs/Resolver.lean ]; then\n  cd core && lake comparator --paranoid\nelse\n  echo \"No implementation yet (core/Mitos/Proofs/Resolver.lean); Challenge not judged.\"\nfi\n"

example : runs isCommand (step [("name", "Judge"), ("run", command)]) = true := by decide +kernel
example : runs isCommand (step [("name", "Judge"), ("run", guarded)]) = false := by decide +kernel
example : runs isCommand (step [("run", command ++ " || true")]) = false := by decide +kernel
example : runs isCommand (step [("run", "cd core && lake comparator")]) = false := by
  decide +kernel
example : runs isCommand
    (step [("if", "hashFiles('core/Mitos/Proofs/Resolver.lean') != ''"), ("run", command)]) =
    false := by decide +kernel
example : runs isCommand (step [("run", command), ("continue-on-error", "true")]) = false := by
  decide +kernel
example : runs isCommand (step [("run", command), ("shell", "bash -c true {0}")]) = false := by
  decide +kernel
example : runs isCommand (step [("name", command)]) = false := by decide +kernel
example : runs isCommand (.map [("run", .map [("nested", .text command)])]) = false := by
  decide +kernel
-- `#guard`: `decide +kernel` took 31 to 39 s on each of four of these fixtures (one build).
#guard runs startsCanary (step [("shell", "bash"), ("run", canaryPrefix ++ "echo passed\n")])
#guard !runs startsCanary (step [("shell", "bash"), ("run", canaryLead ++
  "if [ -f core/Mitos/Proofs/Resolver.lean ]; then " ++ canaryLine ++ "; fi\n")])
#guard !runs startsCanary (step [("run", canaryLead ++
  "[ -f core/Mitos/Proofs/Resolver.lean ] || exit 0\n" ++ canaryLine ++ "\n")])
#guard !runs startsCanary (step [("run", canaryLead ++ canaryLine ++ " || true\n")])
#guard !runs startsCanary (step [("shell", "sh"), ("run", canaryPrefix)])
#guard !runs startsCanary
  (step [("if", "hashFiles('core/Mitos/Proofs/Resolver.lean') != ''"), ("run", canaryPrefix)])

end MitosGate.Workflow.ComparatorPins
