module
public import MitosGate.AcceptAll
public import MitosGate.Corpus
public import MitosGate.SuitesRecord

@[expose] public section

/-!
Shared acceptance partition and evidence format. Trials use pairs 1 and 2 and
compare to a serial control. Each PR shard uses slot 0 with its own residue and modulus.
A PR run skips the plugins that `main`'s ledger holds a pass of, and its manifest names them.
All expectations come from the verifier's checkout and workflow context.
-/
namespace MitosGate.AcceptanceEvidence

/-- Keep the slowest and shortest observations from #1240 together. New plugins
automatically participate on the other runner. Neither name is an inventory. -/
def onLeft (name : String) : Bool := name == "GhaUses" || name == "ToyRequire"

def left (xs : List String) := xs.filter onLeft
def right (xs : List String) := xs.filter fun name => !onLeft name

/-- PR inventories are independent of the historical timing split. -/
def validInventory (xs : List String) : Bool :=
  decide (xs.Nodup ∧ xs ≠ [] ∧ ∀ x ∈ xs, AcceptAll.isIdent x = true)

theorem validInventory_iff (xs : List String) :
    validInventory xs ↔ xs.Nodup ∧ xs ≠ [] ∧ ∀ x ∈ xs, AcceptAll.isIdent x = true := by
  simp [validInventory]

def valid (xs : List String) : Bool :=
  decide (xs.Nodup ∧ (∀ x ∈ xs, MitosGate.AcceptAll.isIdent x = true) ∧
    left xs ≠ [] ∧ right xs ≠ [])

/-- Both workers have work. Together they judge each input once, including names
that were unknown when the experiment was designed. -/
theorem coverage {xs : List String} (h : valid xs) :
    left xs ≠ [] ∧ right xs ≠ [] ∧
    (left xs ++ right xs).Perm xs ∧ (left xs ++ right xs).Nodup ∧
    ∀ x ∈ xs, MitosGate.AcceptAll.isIdent x = true := by
  unfold valid at h
  obtain ⟨unique, names, l, r⟩ := of_decide_eq_true h
  have perm := List.filter_append_perm onLeft xs
  exact ⟨l, r, perm, perm.symm.nodup unique, names⟩

inductive Check where
  | lint (count : Nat)
  | judge (plugin : String)

/-- A successful command must also have emitted the expected receipts. The gate
judges the plugin. The verifier checks the full transcript separately. -/
def markers (log : String) : List String :=
  (log.splitOn "\n").filter fun s => s.startsWith "VERDICT:"

def receipts (check : Check) (log : String) : Bool :=
  markers log == match check with
  | .lint count => List.replicate count "VERDICT: ACCEPTED"
  | .judge _ => ["VERDICT: ACCEPTED"]

theorem receipts_judge_iff (p log : String) :
    receipts (.judge p) log = true ↔ markers log = ["VERDICT: ACCEPTED"] := by
  simp [receipts]

/-- These inputs must be obtained independently on the verification runner. -/
structure Context where
  run : String
  attempt : String
  commit : String
  /-- The Git tree, which holds every input the gate judges. -/
  tree : String
  names : List String
  /-- The plugins that this run does not judge, because `main`'s ledger holds a pass of each. -/
  skipped : List String
  deriving Repr, BEq

/-- The plugins that this run judges. -/
def judged (names skipped : List String) : List String := names.filter fun p => !skipped.contains p

/-- **Each plugin is judged or is skipped by name.** -/
theorem skipped_append_judged (names skipped : List String) :
    (names.filter skipped.contains ++ judged names skipped).Perm names :=
  List.filter_append_perm skipped.contains names

def Context.judged (c : Context) : List String := AcceptanceEvidence.judged c.names c.skipped

def Context.valid (c : Context) : Bool :=
  SuitesRecord.isPosDecimal c.run && SuitesRecord.isPosDecimal c.attempt &&
  SuitesRecord.isLowerHex 40 c.commit && SuitesRecord.isLowerHex 40 c.tree &&
  validInventory c.names && c.skipped.all c.names.contains

inductive Arm where
  | serial | left | right | pr (shard : IndexMod.Shard)
  deriving DecidableEq, Repr

def Arm.label : Arm → String
  | .pr s => s!"pr-{s.residue}-of-{s.modulus}"
  | .serial => "serial"
  | .left => "left"
  | .right => "right"

def Arm.select (arm : Arm) (xs : List α) (name : α → String) : List α :=
  match arm with
  | .serial => xs
  | .pr s => IndexMod.byMod xs s.modulus s.residue
  | .left => xs.filter fun x => onLeft (name x)
  | .right => xs.filter fun x => !onLeft (name x)

/-- The shared partition covers the inventory exactly once, in order within
each shard. Timing trials never use the PR identity. -/
theorem pr_inventory (xs : List α) (name : α → String) (s : IndexMod.Shard) :
    (Arm.pr s).select xs name = IndexMod.byMod xs s.modulus s.residue ∧
    Arm.pr s ∉ [Arm.serial, Arm.left, Arm.right] := by
  simp [Arm.select]

def artifact (pair : Nat) (arm : Arm) : String :=
  s!"accept-{pair}-{arm.label}"

/-- No parsing of submitted metadata. Require byte equality with this encoding.
The full inventory (including the other worker's plugins) and the ordered
digests of the actual log files are bound to a single arm of one attempt. -/
def manifest (c : Context) (pair : Nat) (arm : Arm) (logs : List (String × String)) : String :=
  String.join ([
    s!"mitos-accept-v2 {c.run} {c.attempt} {pair} {arm.label}\n",
    s!"git {c.commit} {c.tree}\n"] ++
    c.names.map (fun p => s!"plugin {p}\n") ++
    c.skipped.map (fun p => s!"skipped {p}\n") ++
    logs.map (fun (file, h) => s!"log {file} {h}\n"))

def lintLines := ["GATE 0 provenance: PASS", "GATE 1 lint: PASS — 0 violation(s)"]
def accepted := "VERDICT: ACCEPTED"

def lintLog (count : Nat) : String :=
  String.intercalate "\n" (List.replicate count (lintLines ++ [accepted])).flatten ++ "\n"

def decimal (s : String) : Bool := s == "0" || SuitesRecord.isPosDecimal s

/-- The only variable field we erase from an otherwise successful transcript
is the duration of the built check. Check the syntax before erasing it. -/
def builtModules (s : String) : Option String := do
  let ["GATE", "2", "sandbox", "build:", "PASS", "—", "built", "check:", n, "module(s),",
    "0", "violation(s),", ms, "ms"] := s.splitOn " " | none
  guard (SuitesRecord.isPosDecimal n && decimal ms)
  return n

def corpusCase (s : String) : Option String := do
  let ["", "", "case", name, total, "observation(s),", distinct, "distinct"] := s.splitOn " " | none
  let some bare := name.dropSuffix? ":" | none
  guard (Corpus.validCase bare.toString && decimal total && decimal distinct)
  return bare.toString

def corpus (s : String) (cases : List String) : Bool := Id.run do
  let ["GATE", "7", "corpus:", "PASS", "—", n, "case(s),", rows, "row(s)", "in",
    "expected.tsv,", triage, "triage", "line(s),", "at", "most", "20", "s", "per", "case"] :=
      s.splitOn " " | return false
  let some names := cases.mapM corpusCase | return false
  return n == toString cases.length && decimal rows && decimal triage && decide names.Nodup

/-- Equality of these values compares all gate diagnostics and every case,
apart from the checked duration. A missing, failed or extra gate has no value. -/
def transcript (p log : String) : Option (String × List String) := do
  let a :: b :: built :: statements :: axioms :: kernels :: adequacy :: summary :: rest :=
    log.splitOn "\n" | none
  guard ([a, b] == lintLines)
  let modules ← builtModules built
  guard (statements == "GATE 3 statements: PASS")
  guard (axioms == "GATE 4 axioms: PASS — propext, Quot.sound, Classical.choice")
  guard (kernels == "GATE 5 kernels: PASS — nanoda, con-leche, con-ron, paranoid")
  let model := AcceptAll.modelOf p
  guard (adequacy == s!"GATE 6 model adequacy: PASS — {model}.adequate : Mitos.Model.Adequate {model} {model}.examples, examples from Models.{p}.Examples")
  let "" :: verdict :: revCases := rest.reverse | none
  guard (verdict == accepted)
  guard (corpus summary revCases)
  return (modules, summary :: revCases.reverse)

structure Slot where
  lint : String
  logs : List (String × String)
  deriving Repr, BEq

def Slot.names (s : Slot) := s.logs.map Prod.fst

def Slot.results (s : Slot) : Option (List (String × String × List String)) :=
  s.logs.mapM fun (p, raw) => do return (p, ← transcript p raw)

def agrees (serial worker : Slot) (arm : Arm) : Bool :=
  match serial.results with
  | none => false
  | some rs => worker.results == some (arm.select rs Prod.fst)

/-- Checked after exact directory, metadata and log digest verification.
Neither worker can borrow a success from the other or from a different pair. -/
def verify (names : List String) (s l r : Slot) : Bool :=
  (valid names && s.names == names && l.names == left names && r.names == right names) &&
  (s.lint == lintLog names.length && l.lint == s.lint && r.lint == s.lint) &&
  (agrees s l .left && agrees s r .right)

theorem verified_coverage {names : List String} {s l r : Slot} (h : verify names s l r) :
    s.names = names ∧ l.names ≠ [] ∧ r.names ≠ [] ∧
    (l.names ++ r.names).Perm names ∧ (l.names ++ r.names).Nodup := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨ok, hs⟩, hl⟩, hr⟩, _⟩, _⟩ := h
  obtain ⟨a, b, perm, nd, _⟩ := coverage ok
  rw [hl, hr]
  exact ⟨hs, a, b, perm, nd⟩

theorem verified_logs {names : List String} {s l r : Slot} (h : verify names s l r) :
    s.lint = lintLog names.length ∧ l.lint = s.lint ∧ r.lint = s.lint ∧
    ∃ rs, s.results = some rs ∧ l.results = some (Arm.left.select rs Prod.fst) ∧
      r.results = some (Arm.right.select rs Prod.fst) := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_, ⟨⟨hs, hl⟩, hr⟩⟩, leftOk, rightOk⟩ := h
  refine ⟨hs, hl, hr, ?_⟩
  cases e : s.results with
  | none => simp [agrees, e] at leftOk
  | some rs =>
    simp only [agrees, e, beq_iff_eq] at leftOk rightOk
    exact ⟨rs, rfl, leftOk, rightOk⟩

/-! The workflow downloads each artifact to its own directory. Files are data only.
Use fixed paths and the trusted inventory. Never take a path from an artifact. -/

open System (FilePath)

def logName (p : String) := s!"judge-{p}.log"

def Slot.files (s : Slot) : List (String × String) :=
  ("lint.log", s.lint) :: s.logs.map fun (p, body) => (logName p, body)

def Slot.header (s : Slot) (c : Context) (pair : Nat) (arm : Arm) : IO String := do
  let hashes ← s.files.mapM fun (file, body) => do return (file, ← sha256 body)
  return manifest c pair arm hashes

def save (dir : FilePath) (c : Context) (pair : Nat) (arm : Arm) (s : Slot) : IO Unit := do
  IO.FS.createDir dir
  for (file, body) in s.files do IO.FS.writeFile (dir / file) body
  IO.FS.writeFile (dir / "manifest.txt") (← s.header c pair arm)

def exactDirectory (dir : FilePath) (expected : List String) : IO Unit := do
  unless (← dir.symlinkMetadata).type == .dir do
    throw <| IO.userError s!"expected an evidence directory at {dir}"
  let names := (← dir.readDir).map (·.fileName)
  unless names.qsort (· < ·) == expected.toArray.qsort (· < ·) do
    throw <| IO.userError s!"missing or extra evidence in {dir}"

def readText (file : FilePath) : IO String := do
  let info ← file.symlinkMetadata
  unless info.type == .file && info.byteSize ≤ 1024 * 1024 do
    throw <| IO.userError s!"expected a regular file of at most 1 MiB at {file}"
  let some body := String.fromUTF8? (← IO.FS.readBinFile file)
    | throw <| IO.userError s!"expected UTF-8 at {file}"
  return body

def loadSlot (dir : FilePath) (c : Context) (pair : Nat) (arm : Arm) : IO Slot := do
  let names := arm.select c.judged id
  exactDirectory dir ("manifest.txt" :: "lint.log" :: names.map logName)
  let logs ← names.mapM fun p => do return (p, ← readText (dir / logName p))
  let slot : Slot := ⟨← readText (dir / "lint.log"), logs⟩
  unless (← readText (dir / "manifest.txt")) == (← slot.header c pair arm) do
    throw <| IO.userError s!"wrong run, revision, inventory or log digest in {dir}"
  return slot

def load (root : FilePath) (c : Context) (pair : Nat) (arm : Arm) : IO Slot :=
  loadSlot (root / artifact pair arm) c pair arm

def pairs := [1, 2]
def arms := [Arm.serial, Arm.left, Arm.right]

def verifyAll (root : FilePath) (c : Context) : IO Unit := do
  unless c.valid do throw <| IO.userError "invalid trusted acceptance inputs"
  exactDirectory root (pairs.flatMap fun i => arms.map (artifact i))
  for i in pairs do
    let s ← load root c i .serial
    let l ← load root c i .left
    let r ← load root c i .right
    unless verify c.names s l r do
      throw <| IO.userError s!"pair {i}: incomplete or inconsistent acceptance logs"

end MitosGate.AcceptanceEvidence
