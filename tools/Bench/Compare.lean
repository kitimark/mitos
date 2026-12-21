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

/-- Both reports contain these accepted-record digests. Refresh them together
with both profiles' whole-file hashes after independently checking the reports. -/
def accepted : List (String × String) := [
  ("GhaUses", "0eb0e35206de86651a98ed6c67fb82efdd2b8531eeff2b8b7a3f855597ec3047"),
  ("GoEnv", "f685725293edab956d1d7baa92e4a6841c3d3756318c51586124b211b3a70b1a"),
  ("GoImport", "46882c16f9dc957840caff355dd1e793e5e36315eba3a14f029c33db162a127b"),
  ("GoMod", "68e264e0e3f6654e781c9f1396178e6f9cad2998170319e9155c05411c14d1a7"),
  ("ToyRequire", "ce6695c2cba132da6b9a89a0f1c3dc9d202b70a35d204a49d6babaa2e12c6437")]

def plugins := accepted.map Prod.fst

theorem mem_plugins {p : String} : p ∈ plugins ↔ ∃ digest, (p, digest) ∈ accepted := by
  simp [plugins]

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

/-- Whole-file SHA-256 pins cover every ordered field, including spans, origins,
identities, unresolved rows, skips and failures. The readable counts are additional
checks. See Sample.md and README.md for the two references. -/
structure Evidence where
  jsonSha256 : String
  markdownSha256 : String
  files : Nat
  facts : Nat
  edges : Nat
  unresolved : Nat
  skipped : Nat
  failed : Nat
  deriving DecidableEq, FromJson, ToJson

def reference (full : Bool) : Evidence :=
  if full then
    ⟨"97c10caf17c507e2a38fc78c8befead7bf3b4d17bce6c6432c0e38fc2fee72e3",
     "c83aca239b6396b92e6144ac4935e8cea7f6899e9a3a1a653c9254d4c9a8b519",
     57959, 202288, 2715, 199449, 32, 0⟩
  else
    ⟨"579041aee86d52d5ef0aae666d466eb9c35dd260a33b3edd99e57b3416701e93",
     "ef59380d3d5fb3167d95bf27942e94e0ac42223ac2ed0a84538370ec820825ba",
     390, 1370, 2, 1366, 0, 0⟩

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
  r.status == 0 && r.evidence == reference full && r.wallMs > 0 &&
    (if r.job.mode == "warm" then r.cacheHits == r.evidence.files && r.launches == 0
     else r.cacheHits == 0 && r.launches == (if full then 55930 else 390))

def complete (p : Plan) (rows : List Row) : Bool :=
  rows.map (·.job) == schedule p && rows.all (valid p.full)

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
    ∀ r ∈ rows, r.status = 0 ∧ r.evidence = reference p.full ∧ r.evidence.failed = 0 := by
  simp only [gain, complete, repeatable, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  refine ⟨h.1.1.1, h.1.2.2, h.2.1, ?_⟩
  intro r mem
  have ok := h.1.1.2 r mem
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
      ("matchingEvidence", toJson (reference p.full)),
      ("speedup", toJson (if gain p rows then "repeatable" else "inconclusive")),
      ("pairs", toJson ts), ("base", stats (ts.map (·.baseMs))), ("head", stats (ts.map (·.headMs)))]

end Bench.Compare
