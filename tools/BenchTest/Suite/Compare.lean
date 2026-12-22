module

public import Bench.Compare
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import TestSupport.Offline

@[expose] public section

namespace BenchTest.Suite.Compare

open Bench.Compare MitosGateTest
open Lean (Json toJson)

def sample : Plan := ⟨String.ofList (List.replicate 40 'a'), String.ofList (List.replicate 40 'b'), false, false⟩

def fixture (p : Plan) (ts : List Times) : List Row :=
  (schedule p).map fun job =>
    let t := ts[job.pair - 1]?.getD ⟨0, 0⟩
    let ms := if job.side == "base" then t.baseMs else t.headMs
    let e : Evidence := { reference p.full with jsonSha256 := "json", markdownSha256 := "markdown" }
    let warm := job.mode == "warm"
    ⟨job, 0, job.side, e, ms, if warm then e.files else 0,
      if warm then 0 else if p.full then 47028 else 390⟩

def replay (p : Plan) (ts : List Times) : Json := summary p (fixture p ts)

/-- Synthetic observations exercise the pure model. No threshold on host speed. -/
def cases : CheckM Unit := do
  let times := List.replicate 5 (Times.mk 900 600)
  let rows := fixture sample times
  let argv := fun profile => ["compare", "--base", sample.base, "--head", sample.head,
      "--profile", profile, "--out", "comparison"]
  expect "explicit profiles and complete commit IDs"
    ((parse (argv "sample")).isSome && (parse (argv "full")).any (·.1.full) &&
     (parse (argv "other")).isNone && (parse (argv "sample" ++ ["--post"])).isNone &&
     !revision "HEAD" && !revision (String.ofList (List.replicate 40 '0')) &&
     (parse ((argv "sample").dropLast ++ ["--skip-lint"])).isNone && !revision (sample.base ++ "^")) ""
  let orders := fun p => ((schedule p).take 10).map (·.side)
  let first := ["base", "head", "head", "base", "base", "head", "head", "base", "base", "head"]
  let swapped := {sample with headFirst := true}
  expect "five alternating pairs, then cache population and a warm pair"
    (orders sample == first && orders swapped == first.reverse &&
     gain sample rows && gain swapped (fixture swapped times) && !gain swapped rows) ""
  expect "identical builds cannot establish a gain"
    (!gain {sample with head := sample.base} rows && !gain sample (fixture sample (List.replicate 5 ⟨1, 1⟩))) ""
  expect "different revisions with identical program text cannot establish a gain"
    (!gain sample (rows.map fun r => {r with programSha256 := "same"})) ""
  let r :: rest := rows | throw <| IO.userError "empty fixture"
  expect "a changed fingerprint between repetitions invalidates a gain"
    (!gain sample ({r with programSha256 := "drift"} :: rest)) ""
  for (name, bad) in [
    ("lost pair", rest.drop 1), ("interrupted warm scan", rows.dropLast),
    ("duplicate", r :: rows), ("crash", {r with status := -9} :: rest),
    ("result reuse", {r with cacheHits := 1} :: rest),
    ("missing file", {r with evidence.files := 389} :: rest),
    ("failure", {r with evidence.failed := 1} :: rest),
    ("different graph", {r with evidence.jsonSha256 := "changed"} :: rest),
    ("different Markdown", {r with evidence.markdownSha256 := "changed"} :: rest),
    ("one arm altered", rows.map fun row =>
      if row.job.side == "head" then {row with evidence.jsonSha256 := "changed"} else row),
    ("both arms altered", rows.map fun row => {row with evidence.facts := 1369})] do
    expect name (!gain sample bad && summary sample bad == Json.mkObj [("outcome", toJson "rejected")]) ""
  -- #1240 measured first scans in seconds to three places. Preserve pair orientation
  -- even when the second and fourth candidates ran before their controls.
  let historical := [Times.mk 114749 41664, ⟨26131, 41291⟩, ⟨41072, 22419⟩,
                     ⟨28649, 27780⟩, ⟨31741, 48112⟩]
  let s := replay sample historical
  let field := fun (j : Json) key => (j.getObjVal? key).toOption
  expect "#1240 mixed sample with head median 41.291s and range 22.419–48.112s"
    (field s "firstScans" == some (toJson "mixed") && field s "speedup" == some (toJson "inconclusive") &&
     field s "head" == some (Json.mkObj [("minMs", toJson 22419), ("medianMs", toJson 41291),
       ("maxMs", toJson 48112)])) s.compress
  let full := {sample with full := true}
  let f := replay full [⟨1518980, 1641655⟩]
  expect "#1240 full match, 25m19s to 27m22s is slower, speedup inconclusive"
    ((reference true).facts == 184897 && (reference true).edges == 2512 &&
     field f "firstScans" == some (toJson "slower") && field f "speedup" == some (toJson "inconclusive") &&
     field (replay full [⟨1641655, 1518980⟩]) "speedup" == some (toJson "inconclusive")) f.compress

def run (ctx : Context) : CheckM Unit := do
  cases
  TestSupport.tracked ctx.root #["tools/Bench/Compare.lean", "tools/Bench/Main.lean",
    "tools/Bench/observe.py", "tools/Bench/sample.tsv", "run/repos.tsv", "run/pinned-pairs.tsv",
    "tools/BenchTest/observer.py", "examples/acme/Plugins"]
  let lean := (← Lean.findSysroot) / "bin" / "lean"
  let invalid ← TestSupport.offline ctx.root lean.toString
    #["-DwarningAsError=true", "--run", "tools/Bench/Main.lean", "compare", "--skip-lint"]
  expect "the real CLI refuses an unrecognized argument before touching any revision"
    (invalid.exitCode == 2 && invalid.stderr.startsWith "usage: mitos-bench compare") invalid.stderr
  let result ← TestSupport.offline ctx.root "/usr/bin/python3"
    #["-IB", "tools/BenchTest/observer.py", (toJson plugins).compress]
    #["OUTSIDE=test"]
  let observed := (Json.parse result.stdout >>= Lean.fromJson? (α := Row)).toOption
  expect "a sandboxed executable emits an incomplete graph, exits and links are checked"
    (result.exitCode == 0 && observed.any fun r => r.status == 0 && r.evidence.files == 0 &&
      !complete sample (r :: (fixture sample (List.replicate 5 ⟨900, 1⟩)).drop 1))
    (result.stderr ++ result.stdout)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end BenchTest.Suite.Compare
