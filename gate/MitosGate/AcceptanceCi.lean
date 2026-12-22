module

public import MitosGate.AcceptanceRun

@[expose] public section

/-!
One PR worker lints the inventory, then judges up to five plugins concurrently.
Each judgment writes private records. The trusted verifier runs without Lake
on another checkout and requires a single PR manifest for the current corpus.
-/
namespace MitosGate.AcceptanceCi

open AcceptanceEvidence AcceptanceRun
open System (FilePath)

/-- Reconstruct the set gate 7 checks, including triage. -/
def keysOf (cs : Corpus.Case) : List Corpus.Key :=
  ((cs.expected.filter fun k => !cs.missing.contains k) ++ cs.extra).eraseDups

theorem keysOf_accepted (cs : Corpus.Case) (keys : List Corpus.Key)
    (ok : Corpus.findings cs keys = []) (k : Corpus.Key) :
    k ∈ keysOf cs ↔ k ∈ keys := by
  rw [(Corpus.findings_eq_nil_iff.mp ok).1 k]
  simp [keysOf, List.mem_eraseDups]

/-- The number of facts is an observation. Several facts may share one key. -/
def matchesCase (cs : Corpus.Case) (line : String) : Bool :=
  let size := (keysOf cs).length
  ((line.splitOn " ")[4]?.bind String.toNat?).any fun facts =>
    facts >= size && line == s!"  case {cs.pin.case}: {facts} fact(s), {size} key(s)"

theorem matchesCase_ok {cs : Corpus.Case} {line : String} (ok : matchesCase cs line) :
    ∃ facts : Nat, facts ≥ (keysOf cs).length ∧
      line = s!"  case {cs.pin.case}: {facts} fact(s), {(keysOf cs).length} key(s)" := by
  unfold matchesCase at ok
  cases h : (line.splitOn " ")[4]?.bind String.toNat? with
  | none => simp [h] at ok
  | some facts =>
    simp only [h, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact ⟨facts, ok⟩

def summaryOf (cases : List Corpus.Case) : String :=
  let keys := cases.foldl (· + ·.expected.length) 0
  let triaged := cases.foldl (fun n c => n + c.missing.length + c.extra.length) 0
  s!"GATE 7 corpus: PASS — {cases.length} case(s), {keys} key(s) in expected.tsv, " ++
    s!"{triaged} triage line(s), at most {Worker.defaultSeconds} s per case"

def matchesCorpus (cases : List Corpus.Case) : List String → Bool
  | [] => false
  | summary :: logs =>
    summary == summaryOf cases && logs.length == cases.length &&
      (cases.zip logs).all fun (cs, line) => matchesCase cs line

theorem matchesCorpus_iff (cases : List Corpus.Case) (result : List String) :
    matchesCorpus cases result = true ↔
      ∃ logs, result = summaryOf cases :: logs ∧ logs.length = cases.length ∧
        ∀ pair ∈ cases.zip logs, matchesCase pair.1 pair.2 = true := by
  cases result <;> simp [matchesCorpus, List.all_eq_true, and_assoc]

abbrev ModelFiles := List (String × String)

def complete (data : ModelFiles) (p log : String) : Bool :=
  match transcript p log, Corpus.read (Corpus.corpusDir ("Models." ++ p)) data with
  | some (_, result), .ok cases => matchesCorpus cases result
  | _, _ => false

theorem complete_iff (data : ModelFiles) (p log : String) :
    complete data p log = true ↔ ∃ modules result cases,
      transcript p log = some (modules, result) ∧
      Corpus.read (Corpus.corpusDir ("Models." ++ p)) data = .ok cases ∧
      matchesCorpus cases result = true := by
  unfold complete
  cases transcript p log with
  | none => simp
  | some result =>
    obtain ⟨_, _⟩ := result
    cases Corpus.read (Corpus.corpusDir ("Models." ++ p)) data <;> simp

def verified (names : List String) (data : ModelFiles) (s : Slot) : Bool :=
  valid names && s.names == names && s.lint == lintLog names.length &&
    s.records.all fun entry => complete data entry.1 entry.2

/-- Exact inventory order, one complete transcript per plugin and one full lint. -/
theorem verified_coverage {names : List String} {data : ModelFiles} {s : Slot}
    (h : verified names data s) :
    s.names = names ∧ s.names.Nodup ∧ s.names ≠ [] ∧
    s.lint = lintLog names.length ∧
    ∀ entry ∈ s.records, complete data entry.1 entry.2 = true := by
  simp only [verified, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨ok, hs⟩, lint⟩, logs⟩ := h
  unfold valid at ok
  obtain ⟨unique, _, nonempty, _⟩ := of_decide_eq_true ok
  rw [hs]
  exact ⟨rfl, unique, fun h => nonempty (by simp [left, h]), lint, logs⟩

/-- Projection deletes unrelated files on a PR. Check the inputs acceptance
uses, independently of the artifact tree. A retry of failed jobs keeps the
successful build's identity. A rebuild changes the attempt. -/
def context : IO Context := do
  let status ← checked "git" #["status", "--porcelain", "--untracked-files=all", "--", "examples/acme"]
  unless status.isEmpty do throw <| IO.userError "acceptance workspace changed"
  unless (← AcceptAll.recordsCommitted) == 0 do throw <| IO.userError "dirty records"
  checkout (← IO.appPath).toString false "MITOS_BUILD_ATTEMPT"

/-- Process glue. Join every child and check all results before publishing anything. -/
def worker (dir : FilePath) : IO Unit := do
  let start ← IO.monoMsNow
  let c ← context
  IO.println s!"inventory {c.names}"
  let s ← collect "accept-ci" c .pr
  unless (← context) == c do throw <| IO.userError "acceptance inputs changed"
  save dir c 0 .pr s
  IO.println s!"accept-ci total {(← IO.monoMsNow) - start} ms"

def verifySlot (c : Context) (s : Slot) : IO Unit := do
  let data := (← Accept.modelFiles AcceptAll.workspace).toList
  let hashes ← sha256Many (data.map Prod.snd)
  let lock ← IO.FS.readFile "examples/acme/models.lock"
  unless (Accept.lockCheck lock ((data.map Prod.fst).zip hashes)).isEmpty do
    throw <| IO.userError "models.lock does not match the checkout"
  unless verified c.names data s do
    throw <| IO.userError "incomplete or invalid acceptance transcripts"

def verify (root : FilePath) : IO Unit := do
  let c ← context
  exactDirectory root ["accept-0"]
  verifySlot c (← loadSlot (root / "accept-0") c 0 .pr)
  IO.println s!"Verified acceptance for {c.names.length} plugins."

def cli (args : List String) (usage : String) : IO UInt32 := do
  try
    match args with
    | ["run", "accept-0", dir] => worker dir
    | ["verify", result, dir] =>
      unless result == "success" do throw <| IO.userError "acceptance jobs did not succeed"
      verify dir
    | _ => IO.eprintln usage; return 2
    return 0
  catch e =>
    IO.eprintln (ciLine s!"accept-ci: {e}")
    return 1

end MitosGate.AcceptanceCi
