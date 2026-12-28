module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import TestSupport.Offline

@[expose] public section

namespace BenchTest.Suite.Hosted

open MitosGateTest
open Lean (Json toJson)

def run (ctx : Context) : CheckM Unit := do
  let tool := "tools/Bench/Hosted.lean"
  TestSupport.tracked ctx.root #[tool]
  let lean := (← Lean.findSysroot) / "bin" / "lean"
  IO.FS.withTempDir fun tmp => do
    let runFile := tmp / "run.json"
    let jobsFile := tmp / "jobs.json"
    let base := String.ofList (List.replicate 40 'a')
    let info := json% {
      "id": 53, "repository": {"full_name": "kitimark/mitos"},
      "path": ".github/workflows/bench.yml", "event": "issue_comment",
      "display_title": "Sample PR 7 request 42", "head_branch": "main", "head_sha": $base,
      "run_attempt": 1, "status": "completed", "conclusion": "success",
      "created_at": "2026-02-28T23:59:20Z"
    }
    let job (id : Nat) (name start stop : String) := json% {
      "id": $id, "name": $name, "labels": ["ubuntu-24.04"], "run_id": 53,
      "run_attempt": 1, "head_sha": $base, "status": "completed", "conclusion": "success",
      "started_at": $start, "completed_at": $stop
    }
    let m := job 1 "measure" "2026-02-28T23:59:30Z" "2026-03-01T00:00:31Z"
    let p := job 2 "publish" "2026-03-01T00:00:35Z" "2026-03-01T00:00:36Z"
    let invoke (j : Json) := do
      IO.FS.writeFile jobsFile (json% {"total_count": 2, "jobs": [$j, $m]}).compress
      TestSupport.offline ctx.root lean.toString #["-DwarningAsError=true", "--run", tool,
        "7", "42", "53", base, runFile.toString, jobsFile.toString]
    IO.FS.writeFile runFile info.compress
    let ok ← invoke p
    let expected := json% {
      "beforeMeasureSeconds": 10, "measureSeconds": 61, "betweenJobsSeconds": 4,
      "publishSeconds": 1, "elapsedSeconds": 76, "runnerSeconds": 62,
      "estimatedRunnerMinutes": 3
    }
    expect "reverse API order, UTC midnight, both gaps excluded, each job rounded up"
      (ok.exitCode == 0 && (Json.parse ok.stdout).toOption == some expected)
      (ok.stdout ++ ok.stderr)
    for (name, bad) in [
        ("another run", p.setObjVal! "run_id" (toJson 54)),
        ("a retry", p.setObjVal! "run_attempt" (toJson 2)),
        ("failed publication", p.setObjVal! "conclusion" (toJson "failure")),
        ("overlapping jobs", p.setObjVal! "started_at" (toJson "2026-03-01T00:00:30Z")),
        ("missing publisher", m)] do
      let out ← invoke bad
      expect name (out.exitCode == 1 && out.stdout.isEmpty && out.stderr.startsWith "No cost report.")
        (out.stdout ++ out.stderr)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end BenchTest.Suite.Hosted
