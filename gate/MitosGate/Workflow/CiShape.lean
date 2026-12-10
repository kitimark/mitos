module

public import MitosGate.Yaml
public import MitosGate.Util
public import MitosGate.Workflow.PinNode
import all MitosGate.Base.Text
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic

public section

namespace MitosGate.Workflow.CiShape

open Yaml PinNode Base.Text

/-!
`mitos-gate workflow ci-shape <repo-root>`: the shape of `.github/workflows/ci.yml` that the job graph
and `prove`'s evidence rest on. The job list and its timeouts; `gate` needs exactly `prove`, runs
always and hides no failure; `prove` needs `rules`, `build` and `lane`, downloads every artifact
family it verifies and runs the one script call; the `lane` job's matrix is the build job's
selection and its steps are the bare script call and two evidence uploads; `build` and `rules` carry
their conditions. This replaces the half of `.github/scripts/cheat-shard.test.sh` that cut jobs out
of `ci.yml` with `awk` and read lines with `grep -Fx`. The half that reads `ci-lane.sh` as bash text
stays in that script.

A line-exact or job-sliced rule of the script is a rule on the YAML reader's tree here. The counts
and absences that the script took over the whole file (the checkouts, `continue-on-error`,
`gate-tests.py verify`, `cheat-partition.sh`, the event rule) stay counts and searches of the file's
text. The check prints the first problem only, as the script stopped at its
first `fail`, and the problem texts are the script's.
-/

def ciPath : String := ".github/workflows/ci.yml"

def checkoutPin : String := "uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0"
def checkoutTag : String := "uses: actions/checkout@v4"

/-- The jobs of `ci.yml`, in order, with their `timeout-minutes`. -/
def expectedTimeouts : List (String × String) :=
  [ ("cancel-superseded", "5"), ("rules", "10"), ("build", "30"), ("lane", "30"), ("prove", "10"),
    ("gate", "45"), ("scorecard-comment", "5") ]

def proveName : String :=
  "Every job succeeded, the run log holds, and every lane family build selected has its evidence"

/-- The step of `prove` that runs the script, with every variable it reads. -/
def proveStep : Node :=
  .map [ ("name", .text proveName),
    ("env", .map [ ("RULES", .text "${{ needs.rules.result }}"), ("BUILD", .text "${{ needs.build.result }}"),
      ("LANES", .text "${{ needs.lane.result }}"), ("SELECTED", .text "${{ needs.build.outputs.lanes }}"),
      ("EVENT_NAME", .text "${{ github.event_name }}"), ("BASE_REF", .text "${{ github.base_ref }}") ]),
    ("run", .text ".github/scripts/ci-lane.sh prove") ]

def laneStepName : String := "Lane ${{ matrix.lane }}"
def laneCommand : String := ".github/scripts/ci-lane.sh \"$LANE\""
def selectedEval : String := "contains(fromJSON(needs.build.outputs.lanes), 'eval')"

private def textAt (n : Node) (p : List Seg) : Option String :=
  match n.get? p with
  | some (.text t) => some t
  | _ => none

private def jobPath (job : String) (rest : List Seg) : List Seg := [.key "jobs", .key job] ++ rest

private def jobText (d : Doc) (job key : String) : Option String :=
  textAt d.root (jobPath job [.key key])

private def jobSteps (d : Doc) (job : String) : List Node :=
  match d.root.get? (jobPath job [.key "steps"]) with
  | some (.seq xs) => xs
  | _ => []

private def jobEntries (d : Doc) : List (String × Node) :=
  match d.root.get? [.key "jobs"] with
  | some (.map es) => es
  | _ => []

private def jobLeaves (d : Doc) (job : String) : List Leaf :=
  d.leaves.filter fun l => l.path.take 2 == [.key "jobs", .key job]

private def stepKeys (s : Node) : List String :=
  match s with
  | .map es => es.map (·.1)
  | _ => []

private def hidingKey (k : String) : Bool := k == "if" || k == "continue-on-error"

private def hides (s : Node) : Bool := (stepKeys s).any hidingKey

private def always (s : Node) : Bool := textAt s [.key "if"] == some "always()"

private def withIs (s : Node) (key value : String) : Bool := textAt s [.key "with", .key key] == some value

private def anyWith (d : Doc) (job key value : String) : Bool :=
  (jobSteps d job).any (withIs · key value)

private def needsIs (d : Doc) (job : String) (names : List String) : Bool :=
  nodeAt d (jobPath job [.key "needs"]) (.seq (names.map .text))

private def jobIs (d : Doc) (job key value : String) : Bool := jobText d job key == some value

/-- The decoded `timeout-minutes` of every job that has one. -/
def timeouts (d : Doc) : List (String × String) :=
  (jobEntries d).filterMap fun (j, n) => (textAt n [.key "timeout-minutes"]).map (j, ·)

/-- A key `if` or `continue-on-error` at any depth, other than the job's own `if`. -/
private def hidesFailure (l : Leaf) : Bool :=
  l.path.drop 2 != [.key "if"] && l.path.any fun
    | .key k => k == "if" || k == "continue-on-error"
    | _ => false

private def envResult (l : Leaf) : Bool :=
  match l.path.getLast? with
  | some (.key k) => k == "BUILD" || k == "LANES" || k == "RULES"
  | _ => false

private def mentions (pat : String) (l : Leaf) : Bool :=
  (match l.value with
    | .text t => hasSub pat.toList t.toList
    | _ => false) ||
  l.path.any fun
    | .key k => hasSub pat.toList k.toList
    | _ => false

/-- `prove` has no toolchain: text that builds or packs Lean. -/
private def buildsLean (l : Leaf) : Bool :=
  mentions "lake " l || mentions "elan " l || mentions "LD_LIBRARY_PATH" l ||
  (match l.value with
    | .text t => hasIdentifierCI "ldd" t
    | _ => false) ||
  l.path.any fun
    | .key k => hasIdentifierCI "ldd" k
    | _ => false

/-- The lines of the text that contain `pat`. -/
def lineCount (pat : String) (text : String) : Nat :=
  (linesOf text).countP fun l => hasSub pat.toList l.toList

/-- The lines that end in a pinned `actions/checkout` use. -/
def checkoutCount (text : String) : Nat :=
  (linesOf text).countP fun l => l.endsWith checkoutPin || l.endsWith checkoutTag

private def rootKey (d : Doc) (key : String) : Bool :=
  match d.root with
  | .map es => es.any (·.1 == key)
  | _ => false

/-- Every rule in the script's order, over the text of `ci.yml` and its decoded tree. -/
def rules (text : String) (d : Doc) (partition : Bool) : List (Bool × String) :=
  let steps := jobSteps d
  let co := checkoutCount text
  let pc := lineCount "persist-credentials: false" text
  let timeoutList := String.intercalate "\n" ((timeouts d).map fun (j, m) => j ++ " " ++ m)
  let proveStepNow := (steps "prove").find? fun s => textAt s [.key "name"] == some proveName
  let lane := steps "lane"
  let uploads := lane.countP always
  [ (!partition, "cheat-partition.sh is still in the tree"),
    (textAt d.root (jobPath "lane" [.key "strategy", .key "matrix", .key "lane"]) ==
      some "${{ fromJSON(needs.build.outputs.lanes) }}",
      "the lane matrix is not the build job's selection"),
    (!hasSub "cheat-partition.sh".toList text.toList, "CI still calls cheat-partition.sh"),
    (co == 5 && pc == 5, s!"checkout={co} persist-credentials={pc}, want 5 and 5"),
    (!rootKey d "concurrency", "ci.yml has a top-level concurrency group"),
    (timeouts d == expectedTimeouts, s!"timeouts are [{timeoutList}]"),
    ((jobEntries d).map (·.1) == expectedTimeouts.map (·.1), "CI job list differs from the pinned jobs"),
    (needsIs d "gate" ["prove"] && jobIs d "gate" "if" "always()",
      "gate must need exactly prove and run always(), so no path skips it and a skip would count as passed"),
    (!(jobLeaves d "gate").any hidesFailure, "a gate step is conditional or hides a failure"),
    (needsIs d "prove" ["rules", "build", "lane"] &&
      jobIs d "prove" "if" "always() && needs.build.result != 'skipped'",
      "prove must need rules, build and lane, run after a failed or cancelled one, and skip only with build"),
    (proveStepNow.any (same · proveStep), "prove's step is not the exact env and the one script call"),
    (((jobLeaves d "prove").countP envResult) == 3, "prove sets a job result variable other than from needs"),
    (anyWith d "prove" "pattern" "gate-tests-*", "prove does not download the gate-tests artifacts"),
    (anyWith d "prove" "pattern" "cheat-shard-*", "prove does not download the cheat shard logs"),
    (!hasSub "gate-tests.py verify".toList text.toList, "ci.yml still calls gate-tests.py verify"),
    (!(steps "prove").any hides, "a prove step is conditional or hides a failure"),
    (anyWith d "prove" "pattern" "lean-tests-*", "prove does not download the lean-tests artifacts"),
    (anyWith d "prove" "path" "lean-test-logs", "prove does not keep the lean-tests artifacts apart"),
    (anyWith d "prove" "pattern" "run-tests-*", "prove does not download the run/ record"),
    (anyWith d "prove" "path" "run-test-logs", "prove does not keep the run/ record apart"),
    (anyWith d "prove" "fetch-depth" "0", "prove lost full history, so the run log cannot find its merge base"),
    (anyWith d "prove" "name" "cheat-logs", "prove does not upload cheat-logs"),
    (!(steps "prove").any fun s => (textAt s [.key "if"]).any fun t => isPrefix "always()".toList t.toList,
      "prove uploads cheat-logs on a failed corpus"),
    (!(jobLeaves d "prove").any (mentions "cheat-partition.sh"), "prove still runs the shell script"),
    (!(jobLeaves d "prove").any buildsLean, "prove builds or packs Lean"),
    (!(jobLeaves d "lane").any (mentions "Cheat corpus is rejected"),
      "a shard step is named like the corpus step"),
    (lane.any always, "a lane's evidence upload does not keep if: always()"),
    (((lane.map fun s => (stepKeys s).countP hidingKey).sum) == 2 && uploads == 2,
      "a lane step other than the two evidence uploads is conditional or hides a failure"),
    (lane.any fun s => textAt s [.key "name"] == some laneStepName && textAt s [.key "run"] == some laneCommand &&
        (stepKeys s).length == 2,
      "the lane step is not the bare, unconditional ci-lane.sh call"),
    (anyWith d "lane" "name" "${{ matrix.lane }}", "a lane's evidence is not named after the lane"),
    (anyWith d "lane" "path" "${{ runner.temp }}/out", "lane evidence can come from the tree, and so from a cache"),
    (anyWith d "lane" "name" "run-tests-0", "the run/ record is not handed to prove as run-tests-0"),
    (anyWith d "lane" "path" "${{ runner.temp }}/run-out",
      "the run/ record can come from the tree, and so from a cache"),
    (anyWith d "lane" "retention-days" "7", "the lane evidence lost short retention-days"),
    (textAt d.root (jobPath "lane" [.key "strategy", .key "fail-fast"]) == some "false",
      "a lane stops the other lanes"),
    (anyWith d "lane" "fetch-depth" "0", "the lanes lost full history"),
    (textAt d.root (jobPath "lane" [.key "permissions", .key "contents"]) == some "read",
      "the lanes lost contents read"),
    (!(jobLeaves d "lane").any (mentions "lake build"), "a lane builds in YAML; it takes this run's tree"),
    (!hasSub "for t in gate/*-test.sh".toList text.toList, "CI still runs the serial suite loop"),
    (!hasSub "continue-on-error:".toList text.toList, "a job hides a failure"),
    ((jobText d "build" "if").any fun t => t.toList.any fun c => c != ' ' && c != '\n', "build carries no event rule"),
    (jobIs d "lane" "needs" "build" && jobIs d "lane" "if" "needs.build.outputs.lanes != '[]'",
      "lane must need build, carry no event rule of its own, and run only when build selected a lane"),
    (anyWith d "build" "fetch-depth" "2", "build lost the two commits that select diffs"),
    (needsIs d "scorecard-comment" ["build", "prove"], "the scorecard comment does not read build's selection"),
    ((jobText d "scorecard-comment" "if").any fun t => t == selectedEval || t.endsWith (" && " ++ selectedEval),
      "the scorecard comment is not posted only by a run that selected the eval lane"),
    (needsIs d "rules" ["build"] && jobIs d "rules" "if" "${{ !cancelled() && needs.build.result != 'skipped' }}",
      "rules must follow build: run after a red build too, and be skipped with it on a label event"),
    (lineCount "github.event.action != 'labeled' &&" text == 1, "the event rule was copied to another job") ]

/-- The problems of `ci.yml`, the first of which the check reports. A file the reader refuses and a
missing file are problems. -/
def problems (text : Option String) (partition : Bool) : List String :=
  match text with
  | none => [ciPath ++ " is missing"]
  | some t =>
    match Yaml.read t with
    | .error r => [ciPath ++ r.render]
    | .ok d => ((rules t d partition).filter (!·.1)).map (·.2)

/-- `none` when every rule holds, and otherwise the problem that the script's first `fail` printed. -/
def check (text : Option String) (partition : Bool) : Option String := (problems text partition).head?

example : checkoutCount ("      " ++ checkoutPin ++ "\n  " ++ checkoutTag ++ "\n      " ++ checkoutPin ++ " x\n") = 2 := by
  decide +kernel
example : lineCount "a" "ab\nb\nba\n" = 2 := by decide +kernel
example : check none false = some (ciPath ++ " is missing") := by decide +kernel

/-- The script's `[ -e ... ]`: the file exists, a symlink being followed. -/
private def partitionExists (root : System.FilePath) : IO Bool :=
  (root / ".github" / "scripts" / "cheat-partition.sh").pathExists

def run (root : System.FilePath) : IO UInt32 := do
  let ci := root / ".github" / "workflows" / "ci.yml"
  let io : IO UInt32 := do
    IO.eprintln "workflow ci-shape: workflow file IO error"
    return 2
  if !(← (root / ".github" / "workflows").isDir) then return ← io
  let partition ← partitionExists root
  let text ← if !(← ci.pathExists) then pure none else
    try pure (some (← IO.FS.readFile ci)) catch _ => return ← io
  match check text partition with
  | none => return 0
  | some problem =>
    IO.eprintln (ciLine ("workflow ci-shape: " ++ problem))
    return 1

end MitosGate.Workflow.CiShape
