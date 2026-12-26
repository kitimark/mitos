module

public import MitosGate.AcceptanceRun

@[expose] public section

/-!
Each PR worker lints the inventory, then judges its shard with bounded concurrency.
Each judgment leaves the checkout clean. The trusted verifier runs without Lake
on another checkout and requires one manifest per configured shard.
-/
namespace MitosGate.AcceptanceCi

open AcceptanceEvidence AcceptanceRun
open System (FilePath)
open IndexMod (Shard byMod parseCanonNat)

/-- Reconstruct the set gate 7 checks, including triage. -/
def seenIn (cs : Corpus.Case) : List Corpus.Seen :=
  ((cs.expected.filter fun k => !cs.missing.contains k) ++ cs.extra).eraseDups

theorem seenIn_accepted (cs : Corpus.Case) (os : List Corpus.Seen)
    (ok : Corpus.findings cs os = []) (k : Corpus.Seen) :
    k ∈ seenIn cs ↔ k ∈ os := by
  rw [(Corpus.findings_eq_nil_iff.mp ok).1 k]
  simp [seenIn, List.mem_eraseDups]

/-- The total is taken from the line. Several observations may have the same type and texts. -/
def matchesCase (cs : Corpus.Case) (line : String) : Bool :=
  let size := (seenIn cs).length
  ((line.splitOn " ")[4]?.bind String.toNat?).any fun total =>
    total >= size && line == s!"  case {cs.pin.case}: {total} observation(s), {size} distinct"

theorem matchesCase_ok {cs : Corpus.Case} {line : String} (ok : matchesCase cs line) :
    ∃ total : Nat, total ≥ (seenIn cs).length ∧
      line = s!"  case {cs.pin.case}: {total} observation(s), {(seenIn cs).length} distinct" := by
  unfold matchesCase at ok
  cases h : (line.splitOn " ")[4]?.bind String.toNat? with
  | none => simp [h] at ok
  | some total =>
    simp only [h, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact ⟨total, ok⟩

def summaryOf (cases : List Corpus.Case) : String :=
  let rows := cases.foldl (· + ·.expected.length) 0
  let triaged := cases.foldl (fun n c => n + c.missing.length + c.extra.length) 0
  s!"GATE 7 corpus: PASS — {cases.length} case(s), {rows} row(s) in expected.tsv, " ++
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

def verified (names skipped : List String) (data : ModelFiles) (shard : Shard) (s : Slot) : Bool :=
  validInventory names && decide (shard.modulus ≤ names.length) &&
    s.names == byMod (judged names skipped) shard.modulus shard.residue && s.lint == lintLog names.length &&
    s.logs.all fun entry => complete data entry.1 entry.2

/-- The shard judged its part of the plugins that are not skipped, and linted every plugin. -/
theorem verified_coverage {names skipped : List String} {data : ModelFiles} {shard : Shard} {s : Slot}
    (h : verified names skipped data shard s) :
    s.names = byMod (judged names skipped) shard.modulus shard.residue ∧ s.names.Nodup ∧
    (skipped = [] → s.names ≠ []) ∧
    s.lint = lintLog names.length ∧
    ∀ entry ∈ s.logs, complete data entry.1 entry.2 = true := by
  simp only [verified, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ok, len⟩, hs⟩, lint⟩, logs⟩ := h
  rw [hs]
  refine ⟨rfl, IndexMod.byMod_nodup (((validInventory_iff names).mp ok).1.filter _) _ _, ?_, lint, logs⟩
  rintro rfl
  exact IndexMod.byMod_ne_nil_of_length shard.modulus_pos shard.residue_lt (by simpa [judged] using len)

/-- The verifier requires the exact directories for 0 .. n-1. **Their verified plugin lists and the skipped
plugins together are the entire inventory**, and no plugin is in two lists. -/
theorem verified_shards {names skipped : List String} {data : ModelFiles} {n : Nat} (hn : 0 < n)
    (slots : Nat → Slot)
    (ok : ∀ k, ∀ hk : k < n, verified names skipped data ⟨n, k, hn, hk⟩ (slots k)) :
    let all := (List.range n).flatMap fun k => (slots k).names
    (names.filter skipped.contains ++ all).Perm names ∧ all.Nodup := by
  have eq : (List.range n).flatMap (fun k => (slots k).names) =
      (List.range n).flatMap (byMod (judged names skipped) n) := by
    apply List.flatMap_congr
    exact fun k hk => (verified_coverage (ok k (List.mem_range.mp hk))).1
  have unique : names.Nodup := by
    have valid := ok 0 hn
    simp only [verified, Bool.and_eq_true, validInventory_iff, and_assoc] at valid
    exact valid.1
  have perm := (List.Perm.of_eq eq).trans (IndexMod.byMod_join_perm (judged names skipped) hn)
  exact ⟨(perm.append_left _).trans (skipped_append_judged names skipped), perm.symm.nodup (unique.filter _)⟩

/-- Projection deletes unrelated files on a PR. Check the inputs acceptance
uses, independently of the artifact tree. A retry of failed jobs keeps the
successful build's identity. A rebuild changes the attempt. -/
def context (skipped : List String) : IO Context := do
  let status ← checked "git" #["status", "--porcelain", "--untracked-files=all", "--", "examples/acme"]
  unless status.isEmpty do throw <| IO.userError "acceptance workspace changed"
  checkout (← IO.appPath).toString false "MITOS_BUILD_ATTEMPT" skipped

/-- Process glue. Join every child and check all results before publishing anything. -/
def worker (skipped : List String) (shard : Shard) (jobs : Nat) (dir : FilePath) : IO Unit := do
  let start ← IO.monoMsNow
  let c ← context skipped
  unless shard.modulus ≤ c.names.length do throw <| IO.userError "empty acceptance shard"
  IO.println s!"inventory {c.names}, skipped {c.skipped}, shard {shard.render}, jobs {jobs}"
  let s ← collect "accept-ci" c (.pr shard) jobs
  unless (← context skipped) == c do throw <| IO.userError "acceptance inputs changed"
  save dir c 0 (.pr shard) s
  IO.println s!"accept-ci total {(← IO.monoMsNow) - start} ms"

def modelData : IO ModelFiles := do
  return (← Accept.modelFiles AcceptAll.workspace).toList

def verifySlot (c : Context) (data : ModelFiles) (shard : Shard) (s : Slot) : IO Unit := do
  unless verified c.names c.skipped data shard s do
    throw <| IO.userError "incomplete or invalid acceptance transcripts"

def verify (skipped : List String) (n : Nat) (root : FilePath) : IO Unit := do
  let c ← context skipped
  unless 0 < n && n ≤ c.names.length do throw <| IO.userError "invalid acceptance shard count"
  let dirs := (List.range n).map fun k => s!"accept-{k}"
  exactDirectory root dirs
  let data ← modelData
  for k in [:n] do
    let some shard := Shard.mk? n k | throw <| IO.userError "invalid shard"
    let s ← loadSlot (root / s!"accept-{k}") c 0 (.pr shard)
    verifySlot c data shard s
  IO.println s!"Verified acceptance for {c.judged.length} plugins."
  for p in c.skipped do IO.println s!"Skipped {p}, which main's ledger holds a pass of."

/-- The plugin with the file `path`. -/
def pluginAt (path : String) : Option String :=
  ((path.dropPrefix? "examples/acme/Plugins/").bind fun p => p.toString.dropSuffix? ".lean").map (·.toString)

/-- The leading `--skip <plugin file>` pairs of the arguments, as plugin names, and the other arguments. -/
def takeSkips : List String → Except String (List String × List String)
  | "--skip" :: path :: rest => do
    let some p := pluginAt path | .error s!"{path} is the file of no plugin"
    let (ps, args) ← takeSkips rest
    if ps.contains p then .error s!"{path} is skipped twice" else return (p :: ps, args)
  | args => return ([], args)

#guard (takeSkips ["--skip", "examples/acme/Plugins/A.lean", "--shards", "1"]).toOption == some (["A"], ["--shards", "1"])
#guard (takeSkips ["--skip", "eval/cheats/admit"]).toOption == none
#guard (takeSkips ["--skip", "examples/acme/Plugins/A.lean", "--skip", "examples/acme/Plugins/A.lean"]).toOption == none

/-- CLI glue. Require the shard, a positive concurrency bound and one output directory. -/
def cli (args : List String) (usage : String) : IO UInt32 := do
  try
    let verb :: rest := args | IO.eprintln usage; return 2
    let (skipped, rest) ← IO.ofExcept (takeSkips rest)
    match verb :: rest with
    | ["run", "--shard", spec, "--jobs", count, dir]
    | ["run", "--jobs", count, "--shard", spec, dir] =>
      let some shard := Shard.parse spec | IO.eprintln usage; return 2
      let some jobs := parseCanonNat count | IO.eprintln usage; return 2
      unless jobs > 0 do IO.eprintln usage; return 2
      worker skipped shard jobs dir
    | ["verify", "--shards", count, result, dir] =>
      let some n := parseCanonNat count | IO.eprintln usage; return 2
      unless result == "success" do throw <| IO.userError "acceptance jobs did not succeed"
      verify skipped n dir
    | _ => IO.eprintln usage; return 2
    return 0
  catch e =>
    IO.eprintln (ciLine s!"accept-ci: {e}")
    return 1

end MitosGate.AcceptanceCi
