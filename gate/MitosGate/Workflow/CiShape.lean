module

public import MitosGate.Yaml
public import MitosGate.Util
public import MitosGate.Workflow.PinNode
import all MitosGate.Workflow.PinNode

@[expose] public section

namespace MitosGate.Workflow.CiShape

open Yaml PinNode

/-!
`mitos-gate workflow ci-shape <repo-root>`: the facts of `ci.yml` that make a green `gate` mean that every
check ran and passed. This is the one check of that file's job graph:

- CI runs on every pull request and on every push to `main`.
- `gate` passes only when `prove` succeeded.
- `prove` needs every job but the reports, and reads the result of each.
- The lanes are the ones that the build job selected, before any code of the pull request ran.
- The suites that a run skips are the ones that `units-report` chose with the base commit's script. The lanes and
  `prove` get the same list, and that job runs nothing else.
- Each of these jobs runs `ci-lane.sh`, and no job hides a failure.
- The evidence that `prove` reads was written by this run.
- These jobs hold no write permission, and no checkout keeps its credentials.

What `ci-lane.sh` does with its commands is not read here. `ci-lane.test.sh` and `ci-select.test.sh` run it.
Names, timeouts, conditions that only skip a job, artifact settings and the number of steps are free:
`prove` fails when a job was skipped or its evidence is missing.
-/

/-- The jobs that check nothing: `gate` may pass when one of them failed. After a failed `units-report` every suite
runs. Any other new job goes into the
`needs` of `prove`. -/
def reports : List String := ["cancel-superseded", "mutants-warn", "units-report", "scorecard-comment"]

def text? : Node → Option String
  | .text s => some s
  | _ => none

def entries : Node → List (String × Node)
  | .map es => es
  | _ => []

def field? (n : Node) (path : List String) : Option Node := n.get? (path.map .key)

def jobs (ci : Doc) : List (String × Node) := ((field? ci.root ["jobs"]).map entries).getD []

def job (ci : Doc) (name : String) : Node := ((jobs ci).lookup name).getD (.map [])

/-- The jobs that `prove` has to wait for. -/
def checked (ci : Doc) : List String :=
  ((jobs ci).map (·.1)).filter fun j => !(["prove", "gate"] ++ reports).contains j

/-- The jobs that decide whether a pull request can merge. -/
def deciding (ci : Doc) : List (String × Node) :=
  (jobs ci).filter fun (j, _) => j == "units-report" || !reports.contains j

def needs (j : Node) : List String :=
  match field? j ["needs"] with
  | some (.text s) => [s]
  | some (.seq xs) => xs.filterMap text?
  | _ => []

def steps (j : Node) : List Node :=
  match field? j ["steps"] with
  | some (.seq xs) => xs
  | _ => []

def textAt (n : Node) (path : List String) : Option String := (field? n path).bind text?

def is (n : Node) (path : List String) (value : String) : Bool := textAt n path == some value

/-- A step without its name. -/
def bare (step : Node) : Node := .map ((entries step).filter (·.1 != "name"))

/-- The steps of a job that run a command, without their names. -/
def commands (j : Node) : List Node := ((steps j).filter fun s => (field? s ["run"]).isSome).map bare

def script (arg : String) : String × Node := ("run", .text (".github/scripts/ci-lane.sh " ++ arg))

/-- The job runs exactly these commands, in this order, each always. -/
def runs (j : Node) (expected : List Node) : Bool :=
  (commands j).length == expected.length && ((commands j).zip expected).all fun (a, b) => same a b

/-! ## The facts -/

def triggers : Node :=
  .map [("push", .map [("branches", .seq [.text "main"])]),
    ("pull_request", .map [("types", .seq [.text "opened", .text "synchronize", .text "reopened"])]),
    ("workflow_dispatch", .text "")]

def result (j : String) : String := "${{ needs." ++ j ++ ".result }}"

def gateStep : Node :=
  .map [("env", .map [("PROVE", .text (result "prove"))]), ("run", .text "test \"$PROVE\" = success")]

/-- `gate`, the only required check, always runs, and its one step passes only when `prove` succeeded. GitHub
counts a skipped required check as passed. -/
def gateReadsProve (ci : Doc) : Bool :=
  let gate := job ci "gate"
  needs gate == ["prove"] && is gate ["if"] "always()" && (steps gate).length == 1 && runs gate [gateStep]

/-- `prove` needs every job but the reports. -/
def proveNeedsAll (ci : Doc) : Bool := (checked ci).all (needs (job ci "prove")).contains

def skipped : String := "${{ needs.units-report.outputs.skip }}"

/-- The environment of the one command of `prove`: the result of each job that it needs and that is no report, the
selection, and the suites that were skipped.
A constant in place of a result is refused. `prove.test.py` fails each of these results in turn. -/
def proveReads (ci : Doc) : Bool :=
  let prove := job ci "prove"
  let wanted := "${{ needs.build.outputs.lanes }}" :: skipped ::
    ((needs prove).filter fun j => !reports.contains j).map result
  match commands prove with
  | [step] =>
    let env := ((field? step ["env"]).map entries).getD []
    same step (.map [("env", .map env), script "prove"]) &&
      env.length == wanted.length && wanted.all fun v => env.any (text? ·.2 == some v)
  | _ => false

/-- The lanes are the selection of the build job, which it makes as its first command, by `main`'s table. -/
def lanesAreSelected (ci : Doc) : Bool :=
  let build := job ci "build"
  let lane := job ci "lane"
  runs build [.map [("id", .text "select"), script "select"], .map [script "build"]] &&
    is build ["outputs", "lanes"] "${{ steps.select.outputs.lanes }}" &&
    ((field? lane ["strategy", "matrix"]).any fun m =>
      same m (.map [("lane", .text "${{ fromJSON(needs.build.outputs.lanes) }}")])) &&
    is lane ["env", "LANE"] "${{ matrix.lane }}"

/-- `units-report` leaves the pull request's files for the base commit's before it runs any file of the checkout. -/
def baseStep : Node :=
  .map [("run", .text "git worktree add --quiet --detach \"$RUNNER_TEMP/head\" HEAD\ngit checkout --quiet --detach \
    HEAD^1\n")]

def chooseStep : Node :=
  .map [("id", .text "skip"), ("env", .map [("GH_TOKEN", .text "${{ github.token }}")]),
    ("run", .text ".github/scripts/units-report.sh \"$RUNNER_TEMP/head\"")]

/-- The steps of `units-report`, and no other. -/
def choosesOnBase (report : Node) : Bool :=
  match steps report with
  | [checkout, base, setup, choose, ledger] =>
    (textAt checkout ["uses"]).any (·.startsWith "actions/checkout@") && is setup ["uses"] "./.github/actions/setup" &&
      (entries checkout ++ entries setup).all (fun (k, _) => k == "uses" || k == "with") &&
      ((field? checkout ["with"]).any (same · (.map [("fetch-depth", .text "2"), ("persist-credentials", .text "false")]))) &&
      ((field? setup ["with"]).any (same · (.map [("tree", .text "cache")]))) &&
      same (bare base) baseStep && same (bare choose) chooseStep && same (bare ledger) (.map [("run", .text "true")]) &&
      is ledger ["name"] "Ledger ${{ steps.skip.outputs.ledger || 'none' }}"
  | _ => false

/-- The base commit's script chooses the suites that the lanes skip, and the names that `unit-ledger.sh` reads say
which files the run tested and which ledger it used. -/
def skipsAreChosen (ci : Doc) : Bool :=
  let report := job ci "units-report"
  choosesOnBase report &&
    is report ["name"] "units-report (${{ github.sha }})" &&
    is report ["if"] "github.event_name == 'pull_request'" &&
    is report ["outputs", "skip"] "${{ steps.skip.outputs.skip }}" &&
    is (job ci "lane") ["env", "SKIP"] skipped

def scriptsRun (ci : Doc) : Bool :=
  runs (job ci "rules") [.map [script "rules"]] &&
    ((commands (job ci "lane")).filter (same · (.map [script "\"$LANE\""]))).length == 1

def lower (s : String) : String :=
  String.ofList (s.toList.map fun c => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c)

/-- Keys that let a job or a step go on after a failure, or run something before each shell or Node process. -/
def hooks : List String := ["continue-on-error", "bash_env", "node_options"]

/-- No step or job of the file goes on after a failure, and nothing replaces the shell or the image that a
deciding job runs in. -/
def nothingHidden (ci : Doc) : Bool :=
  (entries ci.root).all (fun (k, _) => ["name", "on", "permissions", "jobs"].contains k) &&
    (ci.leaves.all fun l => l.path.all fun | .key k => !hooks.contains (lower k) | .idx _ => true) &&
    (deciding ci).all fun (_, j) =>
      (entries j).all (fun (k, _) => ["name", "needs", "if", "runs-on", "timeout-minutes", "permissions",
        "strategy", "env", "outputs", "steps"].contains k) &&
      (steps j).all fun s => (entries s).all fun (k, _) => lower k != "shell"

/-- The lanes hand over what they wrote in this run and not what a restored tree holds, and the judgments are
of this run's build. -/
def evidenceIsFresh (ci : Doc) : Bool :=
  let uploads := (steps (job ci "lane")).filter fun s =>
    (textAt s ["uses"]).any (·.startsWith "actions/upload-artifact@")
  uploads.all (is · ["with", "path"] "${{ runner.temp }}/out") &&
    is (job ci "build") ["outputs", "attempt"] "${{ github.run_attempt }}" &&
    ["lane", "prove"].all fun j =>
      is (job ci j) ["env", "MITOS_BUILD_ATTEMPT"] "${{ needs.build.outputs.attempt }}"

def readsOnly (ci : Doc) : Bool :=
  ((field? ci.root ["permissions"]).any (same · (.map []))) &&
    ((deciding ci).all fun (_, j) => ((field? j ["permissions"]).getD (.map [])).leaves.all fun l =>
      l.value == .emptyMap || (!l.path.isEmpty && l.value == .text "read")) &&
    (jobs ci).all fun (_, j) => (steps j).all fun s =>
      !(textAt s ["uses"]).any (·.startsWith "actions/checkout@") ||
        is s ["with", "persist-credentials"] "false"

/-! ## The check -/

def rules (ci : Doc) : List (Bool × String) :=
  [ (nodeAt ci [.key "on"] triggers, "CI must run on every pull request and on every push to main"),
    (gateReadsProve ci, "gate must always run, and pass only when prove succeeded"),
    (proveNeedsAll ci, "prove must need every job that is not a report"),
    (proveReads ci, "prove must run ci-lane.sh prove on the result of each job it needs and on build's selection"),
    (lanesAreSelected ci, "the lanes must be the ones that build selects before it runs anything else"),
    (scriptsRun ci, "rules and each lane must run ci-lane.sh, unconditionally and once"),
    (nothingHidden ci, "a job or a step can hide a failure"),
    (evidenceIsFresh ci, "the evidence that prove reads must come from this run"),
    (readsOnly ci, "a deciding job must only read, and a checkout must not keep its credentials"),
    (skipsAreChosen ci, "the skipped suites must be the ones that the base commit's script chose in units-report") ]

/-- `none` when every rule holds, and otherwise the first problem. -/
def check (ci : Doc) : Option String := ((rules ci).find? (!·.1)).map (·.2)

theorem check_eq_none_iff : check ci = none ↔ ∀ r ∈ rules ci, r.1 = true := by
  simp [check]

/-- **In an accepted `ci.yml` a green `gate` needs every check.** Its one step tests that `prove` succeeded,
`prove` needs each job that is not `prove`, `gate` or a report, and the script that `prove` runs gets the
result of each. A report cannot fail it. -/
theorem check_graph (h : check ci = none) :
    needs (job ci "gate") = ["prove"] ∧ runs (job ci "gate") [gateStep] = true ∧
    ∀ j ∈ (jobs ci).map (·.1), j ≠ "prove" → j ≠ "gate" → j ∉ reports →
      j ∈ needs (job ci "prove") ∧
      ∃ step env, commands (job ci "prove") = [step] ∧
        same step (.map [("env", .map env), script "prove"]) = true ∧
        ∃ e ∈ env, text? e.2 = some (result j) := by
  have hr := check_eq_none_iff.mp h
  have hg : gateReadsProve ci = true := hr _ (.tail _ (.head _))
  have hn : proveNeedsAll ci = true := hr _ (.tail _ (.tail _ (.head _)))
  have hp : proveReads ci = true := hr _ (.tail _ (.tail _ (.tail _ (.head _))))
  simp only [gateReadsProve, Bool.and_eq_true, beq_iff_eq] at hg
  refine ⟨hg.1.1.1, hg.2, fun j hj h1 h2 h3 => ?_⟩
  have hm : j ∈ needs (job ci "prove") := by
    simp only [proveNeedsAll, List.all_eq_true, List.contains_iff_mem] at hn
    exact hn j (by simp [checked, List.mem_filter] at *; exact ⟨hj, h1, h2, h3⟩)
  refine ⟨hm, ?_⟩
  dsimp only [proveReads] at hp
  split at hp
  · next step hs =>
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hp
    exact ⟨step, _, hs, hp.1.1, hp.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨hm, by simpa using h3⟩))))⟩
  · contradiction

def run (root : System.FilePath) : IO UInt32 := do
  let source ← try IO.FS.readFile (root / ".github" / "workflows" / "ci.yml") catch _ =>
    IO.eprintln "workflow ci-shape: ci.yml cannot be read"
    return 2
  let problem := match Yaml.read source with
    | .error why => some (".github/workflows/ci.yml" ++ why.render)
    | .ok ci => check ci
  if let some problem := problem then IO.eprintln (ciLine ("workflow ci-shape: " ++ problem))
  return if problem.isNone then 0 else 1

end MitosGate.Workflow.CiShape
