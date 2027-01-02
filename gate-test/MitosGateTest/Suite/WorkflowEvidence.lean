module

public import MitosGate.Workflow.Evidence
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
Independent groups for the live inventory. Enumerate all unions, reverse the selection,
and remove a member of each sharded group. Exercise JSON and argument handling through
the compiled gate as well as checking the decision itself.
-/
namespace MitosGateTest.Suite.WorkflowEvidence

open MitosGate.Workflow.Evidence

def gates := ["gate-tests-0"]
def tests := ["lean-tests-0", "lean-tests-1", "lean-tests-2", "lean-tests-3"]
def cheats := ["cheat-shard-0", "cheat-shard-1", "cheat-shard-2"]

def groups : List (List String × List String) := [
  (["core"], []), (["kernel"], []), (["eval", "eval-1"], []), (["cli", "cli-1"], []), (gates, ["gate-tests"]),
  (tests, ["lean-tests"]), (cheats, ["cheat-shard"]), (["accept"], [])]

def combinations := groups.foldr (fun g rest =>
  rest ++ rest.map fun p => (g.1 ++ p.1, g.2 ++ p.2)) [([], [])]

def success : Jobs := ⟨"success", "success", "success", 1⟩

def checkCli (ctx : Context) (name : String) (args : List String)
    (code : UInt32) (out := "") : CheckM Unit := do
  let r ← Workspace.runGate ctx.root (#["workflow", "evidence"] ++ args.toArray)
    (some ctx.root) (timeoutMs := some 20000)
  expect name (r.exitCode == code && r.stdout == out && r.stderr.isEmpty == (code == 0) &&
    !Workspace.has r.stderr "PANIC") s!"exit {r.exitCode}, stdout {repr r.stdout}, stderr {repr r.stderr}"

def run (ctx : Context) : CheckM Unit := do
  let inventory := groups.flatMap Prod.fst
  let script ← Workspace.runProc "bash" #[".github/scripts/ci-lane.sh", "--lanes"]
    (some ctx.root) (timeoutMs := some 20000)
  expect "live inventory agrees with the independent groups"
    (script.exitCode == 0 && script.stdout == String.join (inventory.map (· ++ "\n")))
  expectEq "selector inventory" MitosGate.Workflow.CiSelect.ciLanes inventory
  expectEq "all combinations" combinations.length 256
  for (xs, fs) in combinations do
    let jobs := if xs.isEmpty then { success with matrix := "skipped" } else success
    expect s!"complete selection {xs}" (plan jobs xs == some fs && confirm jobs xs.reverse fs)
    expect s!"no omissions or duplicates {xs}" (
      xs.all (fun x => !valid 1 (x :: xs)) &&
      fs.all (fun f => !confirm jobs xs (fs.erase f) && !confirm jobs xs (f :: fs)) &&
      (groups.filter fun g => g.1.length > 1).all fun g =>
        g.1.all fun x => !xs.contains x || !valid 1 (xs.erase x))
  for job in ["failure", "cancelled", "timed_out", "Success", "unknown", "skipped", ""] do
    for bad in [{ success with rules := job }, { success with build := job },
                { success with matrix := job }] do
      expect s!"failed job {repr (bad.rules, bad.build, bad.matrix)}" (plan bad inventory).isNone
  let workers ← Workspace.runProc "bash" #[".github/scripts/ci-lane.sh", "--pr-lanes"]
    (some ctx.root) (timeoutMs := some 20000)
  let lanes := workers.stdout.trimAscii.toString.splitOn "\n"
  let count := lanes.length - inventory.dropLast.length
  let pr := MitosGate.Workflow.CiSelect.prLanes count
  expect "PRs replace serial control with all configured workers"
    (workers.exitCode == 0 && workers.stdout == String.join (pr.map (· ++ "\n")))
  expect "at least one PR acceptance worker" (count > 0)
  for n in [1, 2, 3, 5] do
    let jobs := { success with acceptShards := n }
    let shards := (List.range n).map fun k => s!"accept-{k}"
    for (xs, fs) in combinations do
      if xs.contains "accept" then
        let prJobs := xs.erase "accept" ++ shards
        expect s!"the PR plan demands exactly {n} acceptance shards {xs}"
          (confirm jobs prJobs (fs ++ ["accept"]) &&
           confirm jobs prJobs.reverse (fs ++ ["accept"]) &&
           !confirm jobs prJobs fs && !valid n ("accept" :: prJobs) &&
           !valid n ("accept-0" :: prJobs) && !valid n (s!"accept-{n}" :: prJobs) &&
           shards.all fun x => !confirm jobs (prJobs.erase x) (fs ++ ["accept"]))
  let all := (Lean.toJson inventory).compress
  let request := ["success", "success", "success", all, "--accept-shards", "1"]
  let results := ["gate-tests", "lean-tests", "cheat-shard"]
  checkCli ctx "every family, in order" ("plan" :: request) 0
    "gate-tests\nlean-tests\ncheat-shard\n"
  let prRequest := ["success", "success", "success", (Lean.toJson pr).compress, "--accept-shards", toString count]
  checkCli ctx "full PR receipts" ("plan" :: prRequest) 0
    "gate-tests\nlean-tests\ncheat-shard\naccept\n"
  checkCli ctx "missing acceptance verification" ("confirm" :: prRequest ++ results) 1
  checkCli ctx "full inventory verified" ("confirm" :: prRequest ++ results ++ ["accept"]) 0
  checkCli ctx "three successful calls" ("confirm" :: request ++ results) 0
  checkCli ctx "wrong order" ("confirm" :: request ++ results.reverse) 1
  checkCli ctx "extra verification" ("confirm" :: request ++ results ++ ["eval"]) 1
  checkCli ctx "missing suite verification" ("confirm" :: request ++ results.erase "lean-tests") 1
  for n in ["0", "01", "-1", "257"] do
    checkCli ctx s!"invalid shard count {n}"
      ["plan", "success", "success", "success", all, "--accept-shards", n] 2
  checkCli ctx "missing selection" ["plan", "success", "success", "skipped"] 2
  checkCli ctx "only empty may skip" ["plan", "success", "success", "skipped", "[ ]", "--accept-shards", "1"] 0
  checkCli ctx "matrix skipped with work" ["plan", "success", "success", "skipped", all, "--accept-shards", "1"] 1
  checkCli ctx "an empty selection cannot verify a shard"
    ["confirm", "success", "success", "skipped", "[]", "--accept-shards", "1", "gate-tests"] 1
  for bad in ["", "[]", "[] []", "null", "{}", "[42]", "[[\"core\"]]", "[\"core\"] null",
              "[\"accept-0\",\"accept-1\"]", "[\"accept-1\"]", "[\"accept-0\",\"accept-1\",\"accept\"]",
              "[\"core\",\"core\"]", "[\"core-0\"]", "[\"gate-tests-10\"]",
              "[\"gate-tests-1\"]", "[\"cheat-shard-0\"]", "[\"lean-tests-0\"]", "[\"run-tests-0\"]",
              "[\"eval\"]", "[\"eval-1\"]", "[\"eval-1\",\"eval-2\"]", "[\"eval\",\"eval-1\",\"eval-2\"]", "[\"eval\",\"eval\"]",
              "[\"cli\"]", "[\"cli-1\"]", "[\"cli\",\"cli\"]",
              "[\"core\\n::error::x\"]", "[\"new-lane-0\"]"] do
    checkCli ctx s!"refuse {repr bad}" ["plan", "success", "success", "success", bad, "--accept-shards", "1"] 1

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.WorkflowEvidence
