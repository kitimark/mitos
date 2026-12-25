module

public import Lean.Data.Json

@[expose] public section

/-! Local advisory comparisons. The plan comes from the operator and the trusted
checkout. Clocks, Git, resources, child processes and hashing are outside this model. -/
namespace Bench.Compare

open Lean (Json toJson FromJson ToJson)

structure Plan where
  base : String
  head : String
  full : Bool
  headFirst : Bool := false
  deriving ToJson

def revision (s : String) : Bool :=
  s.length == 40 && s.toList.any (· != '0') && s.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

def parse : List String → Option (Plan × String)
  | ["compare", "--base", b, "--head", h, "--profile", p, "--out", dest] =>
    if revision b && revision h && (p == "sample" || p == "full") && !dest.isEmpty && !dest.startsWith "--" then
      some (⟨b, h, p == "full", false⟩, dest)
    else none
  | _ => none

theorem parsed_revisions {args : List String} {p : Plan} {dest : String}
    (ok : parse args = some (p, dest)) : revision p.base ∧ revision p.head := by
  unfold parse at ok
  split at ok
  · split at ok
    · cases ok
      simp_all
    · contradiction
  · contradiction

/-- The plugins that both arms run. The observer checks each arm's `Plugins/` against them. -/
def plugins : List String :=
  ["DeployBinding", "GhaUses", "GoEnv", "GoGrpcClient", "GoGrpcConn", "GoGrpcServer", "GoGrpcStub",
    "GoImport", "GoMod", "LeanImport", "ProtoRpc", "ToyRequire"]

structure Job where
  pair : Nat
  side : String
  mode : String
  deriving DecidableEq, FromJson, ToJson, Repr

def pairJobs (n : Nat) (headFirst : Bool) (mode : String) : List Job :=
  let sides := if headFirst then ["head", "base"] else ["base", "head"]
  sides.map (⟨n, ·, mode⟩)

def schedule (p : Plan) : List Job :=
  (List.range (if p.full then 1 else 5)).flatMap (fun i =>
    pairJobs (i+1) (p.headFirst != (i % 2 == 1)) "first") ++
  pairJobs 0 p.headFirst "prime" ++ pairJobs 0 (!p.headFirst) "warm"

theorem schedule_size (p : Plan) : (schedule p).length = if p.full then 6 else 14 := by
  obtain ⟨_, _, full, first⟩ := p
  cases full <;> cases first <;> rfl

/-- What a scan reports in total. -/
structure Counts where
  files : Nat
  facts : Nat
  edges : Nat
  unresolved : Nat
  skipped : Nat
  failed : Nat
  deriving DecidableEq, FromJson, ToJson

/-- One scan's snapshot and the answers derived from it. The SHA-256 of the snapshot covers every file,
span, text, type, skip and failure. That of the answers, as `mitos-run providers` prints them, covers
each edge with its evidence and each unresolved observation. No hash is pinned: a snapshot holds each
plugin's inputs digest, which any model edit changes. `agree` compares the hashes across scans. -/
structure Evidence extends Counts where
  snapshotSha256 : String
  answersSha256 : String
  deriving DecidableEq

instance : ToJson Evidence where
  toJson e := (toJson e.toCounts).mergeObj <| Json.mkObj
    [("snapshotSha256", toJson e.snapshotSha256), ("answersSha256", toJson e.answersSha256)]

instance : FromJson Evidence where
  fromJson? j := return { toCounts := ← Lean.fromJson? j
                          snapshotSha256 := ← j.getObjValAs? String "snapshotSha256"
                          answersSha256 := ← j.getObjValAs? String "answersSha256" }

/-- The counts of a correct scan, as Sample.md and README.md describe. -/
def reference (full : Bool) : Counts :=
  if full then ⟨120862, 206033, 2512, 182261, 85, 0⟩ else ⟨970, 1524, 2, 1365, 0, 0⟩

structure Row where
  job : Job
  status : Int
  programSha256 : String
  evidence : Evidence
  wallMs : Nat
  cacheHits : Nat
  launches : Nat
  deriving FromJson, ToJson

def valid (full : Bool) (r : Row) : Bool :=
  r.status == 0 && r.evidence.toCounts == reference full && r.wallMs > 0 &&
    (if r.job.mode == "warm" then r.cacheHits == r.evidence.files && r.launches == 0
     else r.cacheHits == 0 && r.launches == (if full then 119027 else 970))

/-- Every scan, of either arm and in any cache mode, gave the same snapshot and the same answers byte for byte. -/
def agree (rows : List Row) : Bool :=
  rows.all fun a => rows.all fun b => a.evidence == b.evidence

theorem agree_iff {rows : List Row} :
    agree rows ↔ ∀ a ∈ rows, ∀ b ∈ rows, a.evidence = b.evidence := by
  simp [agree]

def complete (p : Plan) (rows : List Row) : Bool :=
  rows.map (·.job) == schedule p && rows.all (valid p.full) && agree rows

structure Times where
  baseMs : Nat
  headMs : Nat
  deriving ToJson, DecidableEq, Repr

def pairs (rows : List Row) : List Times :=
  let first := rows.filter (·.job.mode == "first")
  let times := fun side => (first.filter (·.job.side == side)).map (·.wallMs)
  List.zipWith Times.mk (times "base") (times "head")

def repeatable (ts : List Times) : Bool :=
  ts.length > 1 && ts.all fun t => t.headMs < t.baseMs

/-- Commits can differ only in documentation or the harness. The first pair
must have two distinct program fingerprints, stable throughout the experiment. -/
def differentPrograms : List Row → Bool
  | a :: b :: rest =>
    a.programSha256 != b.programSha256 && rest.all fun r =>
      r.programSha256 == if r.job.side == a.job.side then a.programSha256 else b.programSha256
  | _ => false

/-- The only path to a speedup. Even a perfect single full pair is inconclusive. -/
def gain (p : Plan) (rows : List Row) : Bool :=
  complete p rows && (p.base != p.head && differentPrograms rows) && repeatable (pairs rows)

theorem gain_requires_evidence {p : Plan} {rows : List Row} (h : gain p rows) :
    rows.map (·.job) = schedule p ∧ differentPrograms rows ∧ 1 < (pairs rows).length ∧
    (∀ a ∈ rows, ∀ b ∈ rows, a.evidence = b.evidence) ∧
    ∀ r ∈ rows, r.status = 0 ∧ r.evidence.toCounts = reference p.full ∧ r.evidence.failed = 0 := by
  simp only [gain, complete, repeatable, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  refine ⟨h.1.1.1.1, h.1.2.2, h.2.1, agree_iff.1 h.1.1.2, ?_⟩
  intro r mem
  have ok := h.1.1.1.2 r mem
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨ok.1.1.1, ok.1.1.2, ?_⟩
  rw [ok.1.1.2]
  cases p.full <;> rfl

/-- The two supported profiles both have odd numbers of fresh pairs. -/
def stats (xs : List Nat) : Json :=
  let sorted := xs.mergeSort
  Json.mkObj [("minMs", toJson sorted.head?), ("medianMs", toJson sorted[xs.length / 2]?),
    ("maxMs", toJson sorted.getLast?)]

def trend (ts : List Times) : String :=
  if !ts.isEmpty && ts.all (fun t => t.baseMs < t.headMs) then "slower"
  else if !ts.isEmpty && ts.all (fun t => t.headMs < t.baseMs) then "faster"
  else if ts.all (fun t => t.headMs == t.baseMs) then "unchanged"
  else "mixed"

def summary (p : Plan) (rows : List Row) : Json :=
  if !complete p rows then Json.mkObj [("outcome", toJson "rejected")]
  else
    let ts := pairs rows
    Json.mkObj [("outcome", toJson "equivalent"), ("firstScans", toJson (trend ts)),
      ("matchingEvidence", toJson (rows.head?.map (·.evidence))),
      ("speedup", toJson (if gain p rows then "repeatable" else "inconclusive")),
      ("pairs", toJson ts), ("base", stats (ts.map (·.baseMs))), ("head", stats (ts.map (·.headMs)))]

end Bench.Compare
