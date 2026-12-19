module

public import MitosGate.Yaml
public import MitosGate.Util
public import MitosGate.Workflow.PinNode
public import MitosGate.Workflow.CiPins
public import MitosGate.Workflow.NoCache
import all Init.Data.List.SplitOn.Basic
import all MitosGate.Workflow.NoCache

public section

namespace MitosGate.Workflow.CiShape

open Yaml PinNode Base.Text

/-!
`mitos-gate workflow ci-shape <repo-root>`: the shape of `ci.yml` and of the lane script
`ci-lane.sh` that the cheat shards, `prove` and `gate` rely on. `gate` needs exactly `prove` and
always runs; `prove` needs every job, checks each job's result before it reads any evidence, and
verifies the evidence of every lane family with the build job's binary; the lanes run the selected
matrix on the build job's tree and hand over their evidence even when red; the job list and its
timeouts are the agreed ones. This replaces `.github/scripts/cheat-shard.test.sh`.

`ci.yml` is read with the YAML reader wherever the script cut a job out of it with `awk` or matched a
line of a job by its indentation: jobs, `needs`, `if`, timeouts, permissions, the strategy and the
steps are looked up by key, and a rule on a job's text reads the keys and the text values of its
leaves. Where the script searched the whole file's text, the check searches the text too: the counts
of checkouts and of `persist-credentials: false`, and the strings no line may hold.
A `ci.yml` that the reader refuses is a problem.

`ci-lane.sh` is bash, and the check reads it as text, as the script did and as
`NoCache.laneProblems` does. A function's body is what the script's `fn` cut: the lines after the
first line `name() {`, up to the first line that starts with `}`. A rule asks for a whole line
(`grep -Fx`), a part of a line (`grep -F`, or a basic regular expression whose only operator is `.`),
an order of lines (`grep -n`) or a count of lines (`grep -c`). The check parses no bash and runs none.

The check prints the first problem only, in the script's order, as the script stopped at its first
`fail`, and the problem texts are the script's.
-/

/-! ## Lines and the script's `grep` -/

/-- A pattern of the script's `grep`: `none` is the `.` of a basic regular expression, which matches
any character, and `some c` matches `c`. -/
abbrev Pat := List (Option Char)

/-- A fixed string, as `grep -F` reads one. -/
def lit (s : String) : Pat := s.toList.map some

/-- A basic regular expression of the script whose only operator is `.`; `\c` is the character `c`. -/
def bre (s : String) : Pat := go s.toList
where
  go : List Char → Pat
    | [] => []
    | '\\' :: c :: rest => some c :: go rest
    | '.' :: rest => none :: go rest
    | c :: rest => some c :: go rest

/-- The pattern matches at the start of the characters. -/
def startsWith : Pat → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, c :: cs => p.all (· == c) && startsWith ps cs

/-- The pattern matches somewhere in the line, as `grep` without `-x` reads it. -/
def holds (p : Pat) : List Char → Bool
  | [] => startsWith p []
  | c :: cs => startsWith p (c :: cs) || holds p cs

theorem startsWith_lit (p cs : List Char) : startsWith (p.map some) cs = isPrefix p cs := by
  induction p generalizing cs with
  | nil => cases cs <;> rfl
  | cons a as ih =>
    cases cs with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, startsWith, Option.all_some, isPrefix, ih]

/-- A fixed pattern matches exactly where `Base.Text.hasSub` finds it. -/
theorem holds_lit (p cs : List Char) : holds (p.map some) cs = hasSub p cs := by
  induction cs with
  | nil => cases p <;> rfl
  | cons c cs ih =>
    cases p with
    | nil => simp [holds, startsWith, hasSub]
    | cons a as =>
      simp only [holds, hasSub, startsWith_lit] at *
      rw [ih]

theorem holds_lit_iff (s : String) (cs : List Char) : holds (lit s) cs = true ↔ s.toList <:+: cs := by
  rw [lit, holds_lit, hasSub_iff]

/-- The lines of a file, split at LF. After a final LF this leaves an empty last line, which `grep`
does not see; no rule tells it apart, because no pattern of the check matches an empty line. -/
def lines (s : String) : List (List Char) := s.toList.splitOn '\n'

/-- `grep -q`: some line matches. -/
def anyLine (p : Pat) (ls : List (List Char)) : Bool := ls.any (holds p)

/-- `grep -c`: how many lines match. -/
def countLines (p : Pat) (ls : List (List Char)) : Nat := (ls.filter (holds p)).length

/-- `grep -Fx`: some line is exactly `l`. -/
def hasLine (l : String) (ls : List (List Char)) : Bool := ls.contains l.toList

/-- The line ends with `s`, as a basic regular expression `s$` reads it. -/
def endsWith (s : String) (l : List Char) : Bool := isPrefix s.toList.reverse l.reverse

/-- `grep -n | cut -d: -f1`: the numbers, from 1, of the lines that `q` accepts. -/
def lineNos (q : List Char → Bool) (ls : List (List Char)) : List Nat :=
  (ls.zipIdx.filter (q ·.1)).map (·.2 + 1)

/-- The script's `[ "$(grep -n a)" -lt "$(grep -n b)" ]`: each matches exactly one line, and `a`'s
comes first. Two numbers, or none, are no integer, and the test fails. -/
def before (a b : List Char → Bool) (ls : List (List Char)) : Bool :=
  match lineNos a ls, lineNos b ls with
  | [i], [j] => decide (i < j)
  | _, _ => false

/-- The body of the function `name`, as the script's `fn` cut it with `awk`: the lines after the
first line `name() {`, up to the first line that starts with `}`. (`awk` also skipped a second
`name() {` line inside the body; no rule reads such a line.) -/
def body (ls : List (List Char)) (name : String) : List (List Char) :=
  let header := (name ++ "() {").toList
  ((ls.dropWhile (· != header)).drop 1).takeWhile (·.head? != some '}')

/-- The script's `grep -E 'lake |elan |LD_LIBRARY_PATH|\bldd\b'` on one line. `\b` reads ASCII
letters, digits and `_` as word characters (`NoCache.word`), so a non-ASCII letter beside `ldd` only
adds a report. -/
def buildsLean (l : List Char) : Bool :=
  hasSub "lake ".toList l || hasSub "elan ".toList l || hasSub "LD_LIBRARY_PATH".toList l ||
    NoCache.search (fun prev r => prev.all (!NoCache.word ·) && isPrefix "ldd".toList r &&
      (r.drop 3).head?.all (!NoCache.word ·)) l

/-- The parts of a condition between its `&&`, without the blanks around them. -/
def conjuncts (s : List Char) : List (List Char) :=
  (split s).map fun part => ((part.dropWhile blank).reverse.dropWhile blank).reverse
where
  blank (c : Char) : Bool := c == ' ' || c == '\n'
  split : List Char → List (List Char)
    | [] => [[]]
    | '&' :: '&' :: rest => [] :: split rest
    | c :: rest =>
      match split rest with
      | [] => [[c]]
      | part :: parts => (c :: part) :: parts

example : holds (bre "cheat-partition.sh") "x cheat-partitionXsh".toList = true := by decide +kernel
example : holds (lit "cheat-partition.sh") "x cheat-partitionXsh".toList = false := by decide +kernel
example : holds (bre "for t in gate/\\*-test.sh") "for t in gate/*-test.sh; do".toList = true := by
  decide +kernel
example : holds (bre "for t in gate/\\*-test.sh") "for t in gate/x-test.sh".toList = false := by
  decide +kernel
example : lines "a\n\nb\n" = ["a".toList, [], "b".toList, []] := by decide +kernel
example : lines "a\nb" = ["a".toList, "b".toList] := by decide +kernel
example : body (lines "f() {\n  a\n  }\n  b\n}\n  c\n") "f" =
    ["  a".toList, "  }".toList, "  b".toList] := by decide +kernel
example : body (lines "g() {\n  a\n}\n") "f" = [] := by decide +kernel
example : before (endsWith "a") (endsWith "b") (lines "x a\ny b\n") = true := by decide +kernel
example : before (endsWith "a") (endsWith "b") (lines "x a\ny b\nz a\n") = false := by decide +kernel
example : before (endsWith "a") (endsWith "b") (lines "y b\nx a\n") = false := by decide +kernel
example : buildsLean "  ldd x".toList = true := by decide +kernel
example : buildsLean "  lddx".toList = false := by decide +kernel
example : buildsLean "  x_ldd".toList = false := by decide +kernel
example : buildsLean "lake".toList = false := by decide +kernel
example : conjuncts "a &&\n b&&c".toList = ["a".toList, "b".toList, "c".toList] := by decide +kernel

/-! ## The workflow -/

private def textIn (n : Node) (p : List Seg) : Option String :=
  match n.get? p with
  | some (.text t) => some t
  | _ => none

private def jobAt (ci : Doc) (job : String) : Option Node := ci.root.get? [.key "jobs", .key job]

private def stepsOf (ci : Doc) (job : String) : List Node :=
  match ci.root.get? [.key "jobs", .key job, .key "steps"] with
  | some (.seq xs) => xs
  | _ => []

private def keysOf : Node → List String
  | .map es => es.map (·.1)
  | _ => []

/-- Some step of `job` passes `value` as its input `key`. -/
def stepWith (ci : Doc) (job key value : String) : Bool :=
  (stepsOf ci job).any (textIn · [.key "with", .key key] == some value)

private def condKey (k : String) : Bool := k == "if" || k == "continue-on-error"

/-- The keys and the lines of the text values of a node's leaves: the text of a job as the script
read it, without its comments. -/
def words (n : Node) : List (List Char) :=
  n.leaves.flatMap fun l =>
    (l.path.filterMap fun | .key k => some k.toList | .idx _ => none) ++
      match l.value with
      | .text t => t.toList.splitOn '\n'
      | _ => []

private def jobWords (ci : Doc) (job : String) : List (List Char) := ((jobAt ci job).map words).getD []

/-- The `needs` and `if` of a job: what the script's `grep -E '^    (needs|if):'` compared. -/
def runsAfter (ci : Doc) (job : String) (needs : Node) (cond : String) : Bool :=
  nodeAt ci [.key "jobs", .key job, .key "needs"] needs &&
    textAt? ci [.key "jobs", .key job, .key "if"] == some cond

/-- `gate` needs exactly `prove` and runs `always()`, so no path skips it. -/
def gateRuns (ci : Doc) : Bool := runsAfter ci "gate" (.seq [.text "prove"]) "always()"

/-- `prove` needs `rules`, `build` and `lane`, runs after a red or cancelled one, and is skipped
only with `build`. -/
def proveRuns (ci : Doc) : Bool :=
  runsAfter ci "prove" (.seq [.text "rules", .text "build", .text "lane"])
    "always() && needs.build.result != 'skipped'"

/-- A key `if` or `continue-on-error` anywhere in the `gate` job but the job's own `if`. -/
def gateHides (ci : Doc) : Bool :=
  ((jobAt ci "gate").map fun n => n.leaves.any fun l =>
    l.path != [.key "if"] && l.path.any fun | .key k => condKey k | .idx _ => false).getD false

/-- The jobs of `ci.yml` and their timeouts, in order. -/
def timeouts (ci : Doc) : List (String × String) :=
  match ci.root.get? [.key "jobs"] with
  | some (.map jobs) => jobs.filterMap fun (name, job) => (textIn job [.key "timeout-minutes"]).map (name, ·)
  | _ => []

def jobNames (ci : Doc) : List String :=
  match ci.root.get? [.key "jobs"] with
  | some (.map jobs) => jobs.map (·.1)
  | _ => []

/-- The jobs of `ci.yml` and their minutes, as the script's `expect` gave them. -/
def expectedTimeouts : List (String × String) :=
  [("cancel-superseded", "5"), ("rules", "10"), ("build", "30"), ("lane", "30"), ("mutants-warn", "30"),
    ("prove", "10"),
    ("gate", "5"), ("scorecard-comment", "5")]

def proveStepName : String :=
  "Every job succeeded, and every lane family build selected has its evidence"

/-- The required check reads only the proof result from this run. -/
def gateStep : Node :=
  .map [("name", .text "Require proof from this run"),
    ("env", .map [("PROVE", .text "${{ needs.prove.result }}")]),
    ("run", .text "test \"$PROVE\" = success")]

def gateStepExact (ci : Doc) : Bool :=
  let path := [.key "jobs", .key "gate"]
  keysAt ci path ["needs", "if", "runs-on", "timeout-minutes", "permissions", "steps"] &&
  nodeAt ci (path ++ [.key "permissions"]) (.map []) &&
  match stepsOf ci "gate" with
  | [s] => same s gateStep
  | _ => false

/-- The step that runs `ci-lane.sh prove`, with the job results that `prove` checks taken from
`needs`. -/
def proveStep : Node :=
  .map [("name", .text proveStepName),
    ("env", .map [("RULES", .text "${{ needs.rules.result }}"),
      ("BUILD", .text "${{ needs.build.result }}"), ("LANES", .text "${{ needs.lane.result }}"),
      ("SELECTED", .text "${{ needs.build.outputs.lanes }}")]),
    ("run", .text ".github/scripts/ci-lane.sh prove")]

/-- The first step of `prove` named `proveStepName` is exactly `proveStep`. -/
def proveStepExact (ci : Doc) : Bool :=
  ((stepsOf ci "prove").find? (textIn · [.key "name"] == some proveStepName)).any (same · proveStep)

/-- How many leaves of `prove` are named `BUILD`, `LANES` or `RULES`. -/
def resultVars (ci : Doc) : Nat :=
  ((jobAt ci "prove").map fun n => (n.leaves.filter fun l => match l.path.getLast? with
    | some (.key k) => ["BUILD", "LANES", "RULES"].contains k
    | _ => false).length).getD 0

def laneStepName : String := "Lane ${{ matrix.lane }}"

/-- The one step of the lanes named `laneStepName` is the bare call of the lane script. -/
def laneStepBare (ci : Doc) : Bool :=
  match (stepsOf ci "lane").filter (textIn · [.key "name"] == some laneStepName) with
  | [s] => same s (.map [("name", .text laneStepName), ("run", .text CiPins.laneCommand)])
  | _ => false

/-- The `if` and `continue-on-error` keys of the steps of `job`, with their text. -/
def stepConds (ci : Doc) (job : String) : List (String × Option String) :=
  (stepsOf ci job).flatMap fun
    | .map es => (es.filter (condKey ·.1)).map fun
      | (k, .text t) => (k, some t)
      | (k, _) => (k, none)
    | _ => []

/-- Only the runner substitutes a same-run input archive for the checkout. Neither the
setup action nor the lane executor may be skipped, even when a condition moves between steps. -/
def laneInputs (ci : Doc) : Bool :=
  let runner := "matrix.lane == 'run-tests-0'"
  let others := "matrix.lane != 'run-tests-0'"
  match stepsOf ci "lane" with
  | checkout :: download :: unpack :: setup :: _ =>
    textIn checkout [.key "if"] == some others &&
    (textIn checkout [.key "uses"]).any (·.startsWith "actions/checkout@") &&
    textIn download [.key "if"] == some runner &&
    (textIn download [.key "uses"]).any (·.startsWith "actions/download-artifact@") &&
    same (download.get? [.key "with"] |>.getD (.map []))
      (.map [("name", .text "runner-inputs"), ("path", .text "${{ runner.temp }}")]) &&
    textIn unpack [.key "if"] == some runner &&
    textIn unpack [.key "run"] == some "tar -xf \"$RUNNER_TEMP/runner-inputs.tar\"" &&
    textIn setup [.key "uses"] == some "./.github/actions/setup" &&
    textIn setup [.key "with", .key "tree"] == some "artifact" &&
    stepConds ci "lane" == [("if", some others), ("if", some runner), ("if", some runner),
      ("if", some "always()")]
  | _ => false

def scorecardTerm : String := "contains(fromJSON(needs.build.outputs.lanes), 'eval')"

/-- The ERE `uses: actions/checkout@(v4|11d5960a326750d5838078e36cf38b85af677262 # v4\.4\.0)$`. -/
def checkoutLine (l : List Char) : Bool :=
  endsWith "uses: actions/checkout@v4" l ||
    endsWith "uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0" l

/-! ## The lane script -/

/-- The lines `jobs_succeeded` must have, one per job result that `prove` reads. -/
def resultLines : List String :=
  [ "  [ \"$RULES\" = success ] || { echo \"::error::rules ended $RULES\"; return 1; }",
    "  [ \"$BUILD\" = success ] || { echo \"::error::build ended $BUILD\"; return 1; }",
    "    [ \"$LANES\" = success ] || { echo \"::error::a lane ended $LANES\"; return 1; }" ]

/-- The functions that `prove` runs or reads, none of which may build or pack Lean. -/
def proveFunctions : List String :=
  ["selected_lanes", "jobs_succeeded", "unpack_gate", "shard_dirs", "verify_selected", "prove"]

def tablePat : Pat := bre "cat .lake/cheats/table.txt"

/-! ## The check -/

/-- The rules on what runs `gate` and `prove`: `gate` needs exactly `prove`, runs `always()` and has
no conditional step, and `prove` needs every job before it. -/
def graphRules (ci : Doc) : List (Bool × String) :=
  [ (gateRuns ci,
      "gate must need exactly prove and run always(), so no path skips it and a skip would count as passed"),
    (!gateHides ci, "a gate step is conditional or hides a failure"),
    (gateStepExact ci, "gate must have one step requiring actual proof success from this run"),
    (proveRuns ci,
      "prove must need rules, build and lane, run after a failed or cancelled one, and skip only with build") ]

/-- The rules before `graphRules`, in the script's order: whether each holds and the script's `fail`
text. -/
def frontRules (ciText : String) (ci : Doc) (lanes : String) : List (Bool × String) :=
  let wf := lines ciText
  let ls := lines lanes
  let cheatRun := body ls "cheat_run"
  let unpackGate := body ls "unpack_gate"
  let co := (wf.filter checkoutLine).length
  let pc := countLines (lit "persist-credentials: false") wf
  [ (nodeAt ci (CiPins.matrixPath ++ [.key "lane"]) CiPins.selectedLanes,
      "the lane matrix is not the build job's selection"),
    (hasLine "cheat_shards=3" ls, "the cheat lanes are not three shards"),
    (hasLine "gate_test_shards=3" ls, "the gate-tests lanes are not three shards"),
    (anyLine (lit "--shard \"$1/$cheat_shards\"") cheatRun, "a shard does not call mitos-gate cheats --shard"),
    (!anyLine (lit "mapfile") cheatRun, "the shard step still builds a bash name array"),
    (!anyLine (bre "cheat-partition.sh") wf && !anyLine (bre "cheat-partition.sh") ls,
      "CI still calls cheat-partition.sh"),
    (anyLine (lit "status=$?") cheatRun, "the shard step does not keep the exit status"),
    (anyLine (lit "shard-cases is empty") cheatRun, "an empty shard-cases file would not fail the shard"),
    (anyLine tablePat cheatRun, "a red shard does not print its table"),
    (countLines (lit "return \"$status\"") (cheatRun.dropWhile (!holds tablePat ·)) == 1,
      "the shard step does not end with its kept status after it hands over its logs"),
    (hasLine "  tar -I zstd -xf \"$RUNNER_TEMP/lake-tree.tar.zst\" -C gate-bin --strip-components=3 .lake/build/bin/mitos-gate" unpackGate,
      "prove is not given the build job's binary"),
    (anyLine (lit "/\\.elan/") ls, "the ldd guard does not refuse a toolchain library"),
    (co == 5 && pc == 5, s!"checkout={co} persist-credentials={pc}, want 5 and 5"),
    (!(keysOf ci.root).contains "concurrency", "ci.yml has a top-level concurrency group"),
    (timeouts ci == expectedTimeouts,
      "timeouts are [" ++ ", ".intercalate ((timeouts ci).map fun (j, m) => s!"{j} {m}") ++ "]"),
    (jobNames ci == expectedTimeouts.map (·.1), "CI job list differs from the pinned jobs") ]

/-- The rules after `graphRules`, in the script's order. -/
def backRules (ciText : String) (ci : Doc) (lanes : String) : List (Bool × String) :=
  let wf := lines ciText
  let ls := lines lanes
  let unpackGate := body ls "unpack_gate"
  let verify := body ls "verify_selected"
  let proveFn := body ls "prove"
  let leanTests := body ls "lean_tests"
  let runTests := body ls "run_tests"
  let gateTests := body ls "gate_tests"
  let svLine := holds (lit "gate-bin/mitos-gate suites verify")
  let aggLine := holds (lit "gate-bin/mitos-gate cheats aggregate")
  [ (proveStepExact ci, "prove's step is not the exact env and the one script call"),
    (resultVars ci == 3, "prove sets a job result variable other than from needs") ] ++
  resultLines.map (fun l => (hasLine l (body ls "jobs_succeeded"), s!"prove does not check every job result: {l}")) ++
  [ (before (endsWith "jobs_succeeded") (endsWith "verify_selected") proveFn,
      "prove checks the job results after aggregation"),
    (hasLine "    gate-bin/mitos-gate cheats aggregate --checks \"$BUILD\" --shards \"$LANES\" --merged merged \"${dirs[@]}\"" verify,
      "prove does not give both job results to the aggregate"),
    (hasLine "  chmod +x gate-bin/mitos-gate" unpackGate, "prove does not mark gate-bin/mitos-gate executable"),
    (hasLine "    gate-bin/mitos-gate suites verify --job \"lane=$LANES\" --shards \"$gate_test_shards\" \"${dirs[@]}\"" verify,
      "prove does not validate the gate-tests records with mitos-gate suites verify, with the lane result and every shard"),
    (hasLine "    mapfile -t dirs < <(shard_dirs gate-test-logs gate-tests \"$gate_test_shards\")" verify,
      "prove does not validate all three gate-tests artifacts"),
    (stepWith ci "prove" "pattern" "gate-tests-*", "prove does not download the gate-tests artifacts"),
    (stepWith ci "prove" "pattern" "cheat-shard-*", "prove does not download the cheat shard logs"),
    (!anyLine (bre "gate-tests.py verify") wf, "ci.yml still calls gate-tests.py verify"),
    (countLines (lit "gate-bin/mitos-gate suites verify") verify == 3,
      "prove must run suites verify exactly three times, once each for gate-tests, lean-tests and run-tests"),
    (countLines (lit "suites verify --prefix ") verify == 2,
      "prove must name a prefix only for lean-tests and run-tests, so the gate-tests call keeps its default"),
    (before (endsWith "unpack_gate") (endsWith "verify_selected") proveFn,
      "prove marks mitos-gate executable after suites verify"),
    ((match (lineNos svLine verify).getLast?, lineNos aggLine verify with
      | some i, [j] => decide (i < j)
      | _, _ => false), "prove validates gate-tests or lean-tests after aggregation"),
    (!(stepsOf ci "prove").any (fun s => (keysOf s).any condKey),
      "a prove step is conditional or hides a failure"),
    (hasLine "set -euo pipefail" ls,
      "ci-lane.sh does not set -euo pipefail, so a failed prove check would not stop prove"),
    (hasLine "    gate-bin/mitos-gate suites verify --prefix lean-tests --job \"lane=$LANES\" --shards \"$lean_test_shards\" \"${dirs[@]}\"" verify,
      "prove does not verify every lean-tests shard with mitos-gate suites verify --prefix lean-tests"),
    (hasLine "    mapfile -t dirs < <(shard_dirs lean-test-logs lean-tests \"$lean_test_shards\")" verify,
      "prove does not read the lean-tests artifacts it verifies"),
    (stepWith ci "prove" "pattern" "lean-tests-*", "prove does not download the lean-tests artifacts"),
    (stepWith ci "prove" "path" "lean-test-logs", "prove does not keep the lean-tests artifacts apart"),
    (hasLine "    gate-bin/mitos-gate suites verify --prefix run-tests --job \"lane=$LANES\" --shards 1 run-test-logs/run-tests-0" verify,
      "prove does not verify the run/ record with mitos-gate suites verify --prefix run-tests"),
    (stepWith ci "prove" "pattern" "run-tests-*", "prove does not download the run/ record"),
    (stepWith ci "prove" "path" "run-test-logs", "prove does not keep the run/ record apart"),
    (hasLine "  local -a jobs=(\"$RULES\" \"$BUILD\" \"$LANES\" \"$SELECTED\") verified=()" verify &&
      hasLine "  fams=$(gate-bin/mitos-gate workflow evidence plan \"${jobs[@]}\")" verify &&
      hasLine "  gate-bin/mitos-gate workflow evidence confirm \"${jobs[@]}\" \"${verified[@]}\"" verify &&
      before (holds (lit "workflow evidence plan ")) (holds (lit "verified+=(gate-tests)")) verify &&
      before (holds (lit "verified+=(cheat-shard)")) (holds (lit "workflow evidence confirm ")) verify,
      "prove must plan and confirm the successful checks against the same job results and selection"),
    (nodeAt ci [.key "jobs", .key "prove", .key "env", .key "MITOS_BUILD_ATTEMPT"]
      (.text "${{ needs.build.outputs.attempt }}"), "acceptance must use the build attempt"),
    (stepWith ci "prove" "pattern" "accept-*" &&
      stepWith ci "prove" "path" "${{ runner.temp }}/accept-logs",
      "prove must download the acceptance artifacts separately"),
    (hasLine "    gate-bin/mitos-gate accept-ci verify \"$LANES\" \"$RUNNER_TEMP/accept-logs\"" verify &&
      before (holds (lit "accept-ci verify ")) (holds (lit "verified+=(accept)")) verify &&
      before (holds (lit "verified+=(accept)")) (holds (lit "workflow evidence confirm ")) verify,
      "prove must verify acceptance before confirming it"),
    (stepWith ci "prove" "name" "cheat-logs", "prove does not upload cheat-logs") ] ++
  proveFunctions.map (fun f =>
    (!(body ls f).any buildsLean, s!"{f} builds or packs Lean, and prove has no toolchain")) ++
  [ (!(jobWords ci "prove").any buildsLean, "prove builds or packs Lean"),
    (!(jobWords ci "lane").any (holds (lit "Cheat corpus is rejected")) &&
      !anyLine (lit "Cheat corpus is rejected") ls, "a shard step is named like the corpus step"),
    ((stepsOf ci "lane").any (textIn · [.key "if"] == some "always()"),
      "a lane's evidence upload does not keep if: always()"),
    (laneInputs ci,
      "lane inputs must replace checkout only for the runner, with unconditional setup and execution"),
    (laneStepBare ci, "the lane step is not the bare, unconditional ci-lane.sh call"),
    (stepWith ci "lane" "name" "${{ matrix.lane }}", "a lane's evidence is not named after the lane"),
    (stepWith ci "lane" "path" "${{ runner.temp }}/out",
      "lane evidence can come from the tree, and so from a cache"),
    (stepWith ci "lane" "retention-days" "7", "the lane evidence lost short retention-days"),
    (hasLine "targets=(mitos-gate mitos-test MitosGateSuites BenchSuites PRSuites)" ls,
      "build must include the test driver and all three suite libraries"),
    (hasLine "lean_test_shards=4" ls, "the lean-tests lanes are not four shards"),
    (countLines (lit "step ") leanTests == 1, "lean-tests must run only lake test"),
    (countLines (lit "step ") runTests == 1, "run-tests must run only the run/ suites"),
    (hasLine "  step \"The run/ suites (lake --dir run test)\" lake --dir run test -- --record-dir \"$out\"" runTests,
      "run-tests does not run the run/ suites into the record that prove reads"),
    (hasLine "  step \"Lean test shard $1 of $lean_test_shards (lake test)\" lake test -- --jobs 4 --shard \"$1/$lean_test_shards\" --record-dir \"$out\"" leanTests,
      "lean-tests does not run lake test on its shard into the lane evidence"),
    (textAt? ci (CiPins.lanePath ++ [.key "strategy", .key "fail-fast"]) == some "false",
      "a lane stops the other lanes"),
    (stepWith ci "lane" "fetch-depth" "0", "the lanes lost full history"),
    (textAt? ci (CiPins.lanePath ++ [.key "permissions", .key "contents"]) == some "read",
      "the lanes lost contents read"),
    (!(jobWords ci "lane").any (holds (lit "lake build")), "a lane builds in YAML; it takes this run's tree"),
    (countLines (lit "step \"Gate suite shard ") gateTests == 1, "gate-tests runs its shard other than once"),
    (hasLine "  step \"Gate suite shard $1 of $gate_test_shards\" python3 -I .github/scripts/gate-tests.py run --shard \"$1/$gate_test_shards\" --out \"$out\"" gateTests,
      "gate-tests executor changed or can skip"),
    (hasLine "  step \"Compare direct native children with the deployed shard\" /usr/bin/time -v .lake/build/bin/mitos-test --native --compare \"$out\" --shard \"$1/$gate_test_shards\" --record-dir \"$RUNNER_TEMP/native\"" gateTests,
      "native comparison changed or can skip"),
    (countLines (bre "gate-tests.test.py") ls == 1, "CI does not test the gate-tests protocol exactly once"),
    (!anyLine (bre "for t in gate/\\*-test.sh") wf && !anyLine (bre "for t in gate/\\*-test.sh") ls,
      "CI still runs the serial suite loop"),
    (!anyLine (lit "continue-on-error:") wf &&
      !ci.leaves.any (·.path.any fun | .key k => k == "continue-on-error" | .idx _ => false),
      "a job hides a failure"),
    (textAt? ci CiPins.conditionPath == some CiPins.condition, "build carries no event rule"),
    (runsAfter ci "lane" (.text "build") CiPins.laneCondition,
      "lane must need build, carry no event rule of its own, and run only when build selected a lane"),
    (stepWith ci "build" "fetch-depth" "2", "build lost the two commits that select diffs"),
    (nodeAt ci [.key "jobs", .key "mutants-warn", .key "needs"] (.text "build"),
      "the mutants warning must need only build, so that no check waits on it"),
    (nodeAt ci [.key "jobs", .key "scorecard-comment", .key "needs"] (.seq [.text "build", .text "prove"]),
      "the scorecard comment does not read build's selection"),
    ((textAt? ci [.key "jobs", .key "scorecard-comment", .key "if"]).any
        (fun t => (conjuncts t.toList).contains scorecardTerm.toList),
      "the scorecard comment is not posted only by a run that selected the eval lane"),
    (runsAfter ci "rules" (.seq [.text "build"]) "${{ !cancelled() && needs.build.result != 'skipped' }}",
      "rules must follow build: run after a red build too and be skipped only with it") ]

/-- Every rule, in the script's order. -/
def rules (ciText : String) (ci : Doc) (lanes : String) : List (Bool × String) :=
  frontRules ciText ci lanes ++ graphRules ci ++ backRules ciText ci lanes

/-- The problems, the first of which the check reports: a partition script in the tree, a `ci.yml`
that the reader refuses, then every rule that fails. -/
def problems (ciText : String) (ci : Except String Doc) (lanes : String) (partition : Bool) :
    List String :=
  (if partition then ["cheat-partition.sh is still in the tree"] else []) ++
  match ci with
  | .error why => [".github/workflows/ci.yml" ++ why]
  | .ok doc => ((rules ciText doc lanes).filter (!·.1)).map (·.2)

/-- `none` when every rule holds, and otherwise the problem that the script's first `fail` printed. -/
def check (ciText : String) (ci : Except String Doc) (lanes : String) (partition : Bool) :
    Option String :=
  (problems ciText ci lanes partition).head?

theorem check_eq_none_iff :
    check ciText ci lanes partition = none ↔ problems ciText ci lanes partition = [] := by
  simp [check]

/-- An accepted input: no partition script, a `ci.yml` the reader read, and every rule holds. -/
theorem check_accepts (h : check ciText ci lanes partition = none) :
    partition = false ∧ ∃ doc, ci = .ok doc ∧ ∀ r ∈ rules ciText doc lanes, r.1 = true := by
  have hp := check_eq_none_iff.mp h
  simp only [problems, List.append_eq_nil_iff] at hp
  obtain ⟨h1, h2⟩ := hp
  refine ⟨by cases partition <;> simp_all, ?_⟩
  cases ci with
  | error why => simp at h2
  | ok doc =>
    refine ⟨doc, rfl, fun r hr => ?_⟩
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at h2
    simpa using h2 r hr

/-- In an accepted `ci.yml`, `gate`, the only required check, needs exactly `prove`, runs `always()`
and has no conditional step, and `prove` needs `rules`, `build` and `lane` and runs after any of them
failed or was cancelled, so no red job leaves `gate` green. -/
theorem check_graph (h : check ciText (.ok ci) lanes partition = none) :
    gateRuns ci = true ∧ gateHides ci = false ∧ gateStepExact ci = true ∧ proveRuns ci = true := by
  obtain ⟨_, doc, hd, hr⟩ := check_accepts h
  cases hd
  have hg : ∀ r ∈ graphRules ci, r.1 = true := fun r hm => hr r (by
    simp only [rules, List.mem_append, hm, true_or, or_true])
  simpa [graphRules] using hg

def run (root : System.FilePath) : IO UInt32 := do
  let read (p : System.FilePath) : IO (Option String) := try pure (some (← IO.FS.readFile p)) catch _ => pure none
  let some ciText ← read (root / ".github" / "workflows" / "ci.yml") | do
    IO.eprintln "workflow ci-shape: workflow or lane script IO error"
    return 2
  let some lanes ← read (root / ".github" / "scripts" / "ci-lane.sh") | do
    IO.eprintln "workflow ci-shape: workflow or lane script IO error"
    return 2
  let partition ← (root / ".github" / "scripts" / "cheat-partition.sh").pathExists
  match check ciText ((Yaml.read ciText).mapError Refusal.render) lanes partition with
  | none => return 0
  | some problem =>
    IO.eprintln (ciLine ("workflow ci-shape: " ++ problem))
    return 1

end MitosGate.Workflow.CiShape
