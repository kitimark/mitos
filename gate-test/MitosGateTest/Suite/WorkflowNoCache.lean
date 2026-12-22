module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate workflow no-cache` on the gate binary: the cases of the retired
`gate/lake-no-cache-test.sh` and `gate/lake-no-cache-check.py`.

The live workflows and `ci-lane.sh` are accepted. Each of the script's 41 mutations is one copy of
them with one change, rejected with exit 1 and a diagnostic that names the file, the job and the step
(or the lane script) and says what is wrong, where the script asserted only that it found a problem.
Its one accepted change, a write to `GITHUB_ENV` in a job that runs no Lake, is accepted. Every call
checks the exit code, that standard output is empty, the exact standard error and that no `PANIC` is
on it. The cases after the script's are new: the three `env` shapes that are no mapping, the
precedence of the step, job and workflow `env`, the file-name rule, the two checks of the list of Lake
jobs, and the exit-2 refusals.

`MitosGate.Workflow.NoCache` states what its matchers accept, and `Suite.Reachability` and this suite's
live case keep the pattern list and the workflows in step.
-/

namespace MitosGateTest.Suite.WorkflowNoCache

open System (FilePath)

/-- The bound on one `workflow` call, as the script gave `subprocess.run`. -/
def childMs : Nat := 30000

def noPanic (r : IO.Process.Output) : Bool := !Workspace.has r.stderr "PANIC"

/-- The first 300 characters of `s`, for a failure's detail. -/
def clip (s : String) : String := if s.length > 300 then String.ofList (s.toList.take 300) ++ "..." else s

/-- What a call must print. -/
inductive Want where
  /-- Exit 0 and nothing on either stream. -/
  | ok
  /-- Exit 1 and exactly these diagnostics, in order. -/
  | lines (ls : List String)
  /-- Exit 1 and one or more diagnostics `<job>/steps[<n>]: <tail>`, and no other. -/
  | steps (job tail : String)

/-- The first position at or after `start` where `needle` begins in `hay`. -/
def indexFrom (hay needle : List Char) (start : Nat) : Option Nat :=
  let rec go (i : Nat) : List Char → Option Nat
    | [] => none
    | c :: cs => if needle.isPrefixOf (c :: cs) then some i else go (i + 1) cs
  go start (hay.drop start)

/-- `s` with its first `pat` replaced by `new`, as Python's `replace(pat, new, 1)`. -/
def replaceOnce (s pat new : String) : String :=
  match indexFrom s.toList pat.toList 0 with
  | some i => String.ofList (s.toList.take i ++ new.toList ++ s.toList.drop (i + pat.length))
  | none => s

/-- `idx = text.index("  <job>:\n")` of the script: where the job starts, or the text is no workflow
that this suite knows. -/
def jobStart (text job : String) : IO Nat :=
  match indexFrom text.toList s!"  {job}:\n".toList 0 with
  | some i => pure i
  | none => throw <| IO.userError s!"no job {job}"

/-- The text with the `LAKE_NO_CACHE: '1'` line of `job` removed, and its `env:` line when that was
its only entry. -/
def dropEnv (job : String) (text : String) : IO String := do
  let cs := text.toList
  let line := "      LAKE_NO_CACHE: '1'\n".toList
  let head := "    env:\n".toList
  let some pos := indexFrom cs line (← jobStart text job)
    | throw <| IO.userError s!"job {job} has no LAKE_NO_CACHE line"
  let after := cs.drop (pos + line.length)
  let before := (cs.drop (pos - head.length)).take head.length
  if before == head && !("      ".toList.isPrefixOf after) then
    return String.ofList (cs.take (pos - head.length) ++ after)
  return String.ofList (cs.take pos ++ after)

/-- The text with the first `LAKE_NO_CACHE: '1'` of `job` set to `value`. -/
def setEnv (job value : String) (text : String) : IO String := do
  let some pos := indexFrom text.toList "LAKE_NO_CACHE: '1'".toList (← jobStart text job)
    | throw <| IO.userError s!"job {job} has no LAKE_NO_CACHE"
  return String.ofList (text.toList.take pos ++ s!"LAKE_NO_CACHE: {value}".toList ++
    text.toList.drop (pos + "LAKE_NO_CACHE: '1'".length))

/-- The files of one copy of the repository's workflows and lane script. -/
structure Tree where
  workflows : List (String × String)
  lanes : String

def Tree.edit (t : Tree) (file : String) (f : String → String) : Tree :=
  if t.workflows.any (·.1 == file) then
    { t with workflows := t.workflows.map fun (n, s) => if n == file then (n, f s) else (n, s) }
  else { t with workflows := t.workflows ++ [(file, f "")] }

def Tree.write (t : Tree) (dir : FilePath) : IO Unit := do
  for (name, text) in t.workflows do Workspace.writeFile dir s!".github/workflows/{name}" text
  Workspace.writeFile dir ".github/scripts/ci-lane.sh" t.lanes

def liveTree (root : FilePath) : IO Tree := do
  let dir := root / ".github" / "workflows"
  let names := ((← dir.readDir).map (·.fileName)).filter (fun n => n.endsWith ".yml" || n.endsWith ".yaml")
  let mut files := []
  for n in names.qsort (· < ·) do files := files ++ [(n, ← IO.FS.readFile (dir / n))]
  return { workflows := files, lanes := ← IO.FS.readFile (root / ".github" / "scripts" / "ci-lane.sh") }

/-- The lines of `s`, a final newline ending the last line. -/
def lineList (s : String) : List String :=
  let ls := s.splitOn "\n"
  if ls.getLast? == some "" then ls.dropLast else ls

def isStepLine (job tail line : String) : Bool :=
  let pre := s!"workflow no-cache: {job}/steps[".toList
  let post := s!"]: {tail}".toList
  let cs := line.toList
  let mid := (cs.drop pre.length).take (cs.length - pre.length - post.length)
  pre.length + post.length < cs.length && pre.isPrefixOf cs && post.isSuffixOf cs &&
    mid.all Char.isDigit

/-- Why a call on `dir` differs from `want`, or the empty string. -/
def judge (root dir : FilePath) (want : Want) : IO String := do
  let out ← Workspace.runGate root #["workflow", "no-cache", dir.toString] (some root)
    (timeoutMs := some childMs)
  let seen := s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
  if !noPanic out then return s!"PANIC: {seen}"
  if !out.stdout.isEmpty then return s!"stdout: {seen}"
  match want with
  | .ok => return if out.exitCode == 0 && out.stderr.isEmpty then "" else seen
  | .lines ls =>
    let text := String.join (ls.map fun l => s!"workflow no-cache: {l}\n")
    return if out.exitCode == 1 && out.stderr == text then "" else s!"{seen}, want {repr (clip text)}"
  | .steps job tail =>
    let got := lineList out.stderr
    return if out.exitCode == 1 && !got.isEmpty && got.all (isStepLine job tail) then ""
      else s!"{seen}, want lines of `{job}/steps[n]: {tail}`"

/-- One case: the tree, changed by nothing, written to its own folder and judged. -/
def caseOf (root tmp : FilePath) (name : String) (t : Tree) (want : Want) : CheckM Unit := do
  t.write (tmp / name)
  let why ← judge root (tmp / name) want
  expect name why.isEmpty why

/-- One mutation of the script: `file` of the live tree is changed by `f`, and the change must be one. -/
def mutate (root tmp : FilePath) (live : Tree) (name file : String) (f : String → IO String)
    (want : Want) : CheckM Unit := do
  let before := (live.workflows.lookup file).getD ""
  match ← (f before).toBaseIO with
  | .error e => expect name false s!"the change of {file} failed: {e}"
  | .ok after =>
    if after == before then expect name false s!"the change leaves {file} as it was"
    else caseOf root tmp name (live.edit file fun _ => after) want

def pure' (f : String → String) : String → IO String := fun s => pure (f s)

/-- The jobs that run Lake, as the old script listed them. -/
def jobs : List (String × String) :=
  [("accept-trial.yml", "measure"), ("accept-trial.yml", "verify"), ("bench.yml", "measure"),
    ("ci.yml", "rules"), ("ci.yml", "build"), ("ci.yml", "lane"), ("ci.yml", "prove"),
    ("main-cache.yml", "build"), ("nightly.yml", "full"), ("nightly.yml", "diff"),
    ("nightly.yml", "canary")]

def buildStep : String :=
  "      - name: Build the gate once, and pack the tree\n        run: .github/scripts/ci-lane.sh build\n"

/-- The step before the build step, which runs `ci-lane.sh` too and so is a Lake step. -/
def selectStep : String :=
  "      - name: Choose the lanes by main's table, before any code of the pull request runs\n" ++
  "        id: select\n        run: .github/scripts/ci-lane.sh select\n"

def runLine : String := "        run: .github/scripts/ci-lane.sh build\n"

/-- Commands that replace the build step's, and whether the unset check must flag them. -/
def runCases : List (String × String × Bool) :=
  [ ("run-unset", "unset LAKE_NO_CACHE && .github/scripts/ci-lane.sh build", true),
    ("run-env-u", "env -u LAKE_NO_CACHE .github/scripts/ci-lane.sh build", true),
    ("run-env-unset", "env --unset=LAKE_NO_CACHE .github/scripts/ci-lane.sh build", true),
    ("run-env-unset-space", "env --unset LAKE_NO_CACHE .github/scripts/ci-lane.sh build", true),
    ("run-assign-zero", "LAKE_NO_CACHE=0 .github/scripts/ci-lane.sh build", true),
    ("run-try-cache", ".github/scripts/ci-lane.sh build --try-cache", true),
    -- new: the forms around them
    ("run-assign-one", "LAKE_NO_CACHE=1 .github/scripts/ci-lane.sh build", false),
    ("run-assign-quoted-one", "LAKE_NO_CACHE='1' .github/scripts/ci-lane.sh build", true),
    ("run-unset-flag", "unset -v LAKE_NO_CACHE && .github/scripts/ci-lane.sh build", true),
    ("run-unset-other", "unset OTHER_VAR && .github/scripts/ci-lane.sh build", false),
    ("run-env-then-u", "env FOO=1 -u LAKE_NO_CACHE .github/scripts/ci-lane.sh build", true),
    ("run-env-other", "env FOO=1 .github/scripts/ci-lane.sh build", false),
    ("run-assign-one-closing-quote", "bash -c 'LAKE_NO_CACHE=1' .github/scripts/ci-lane.sh build", false),
    ("run-env-then-newline-u", "env FOO=1\n-u LAKE_NO_CACHE\n.github/scripts/ci-lane.sh build", false),
    ("run-env-newline-u", "env\n-u LAKE_NO_CACHE\n.github/scripts/ci-lane.sh build", true),
    ("run-try-cached", ".github/scripts/ci-lane.sh build --try-cached", false),
    ("run-prefixed-try-cache", ".github/scripts/ci-lane.sh build x--try-cache", false),
    -- the pin reviewer's: each guard of `unsets` and its helpers that a one-line change left green
    ("run-assign-one-then-quote-digit", "LAKE_NO_CACHE=1\"0\" .github/scripts/ci-lane.sh build", true),
    ("run-assign-one-at-the-end", ".github/scripts/ci-lane.sh build LAKE_NO_CACHE=1", false),
    ("run-assign-one-double-quoted", "echo \"LAKE_NO_CACHE=1\" ; .github/scripts/ci-lane.sh build", false),
    ("run-unset-lone-dash", "unset - LAKE_NO_CACHE && .github/scripts/ci-lane.sh build", false),
    ("run-github-env-prefixed", "echo $XGITHUB_ENV && .github/scripts/ci-lane.sh build", false) ]

def githubEnvCases : List (String × String) :=
  [ ("github-env-zero", "        run: echo 'LAKE_NO_CACHE=0' >> \"$GITHUB_ENV\"\n"),
    ("github-env-dynamic", "        run: echo \"LAKE_NO_CACHE=$VAL\" >> \"$GITHUB_ENV\"\n"),
    ("github-env-heredoc",
      "        run: |\n          { echo 'LAKE_NO_CACHE<<EOF'; echo 0; echo EOF; } >> \"$GITHUB_ENV\"\n"),
    ("github-env-split", "        run: echo 'LAKE_NO_'CACHE'=0' >> \"$GITHUB_ENV\"\n") ]

def extraJob (command : String) : String := s!"jobs:\n  b:\n    steps:\n      - run: {command}\n"

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let live ← liveTree root
  IO.FS.withTempDir fun tmp => do
    caseOf root tmp "the live workflows and the lane script are accepted" live .ok
    -- the old script's mutations, in its order
    for (file, job) in jobs do
      mutate root tmp live s!"drop-{file}-{job}" file (dropEnv job) (.steps s!"{file}/{job}" "LAKE_NO_CACHE is None, want '1'")
      mutate root tmp live s!"zero-{file}-{job}" file (setEnv job "'0'") (.steps s!"{file}/{job}" "LAKE_NO_CACHE is '0', want '1'")
    mutate root tmp live "step-override" "ci.yml"
      (pure' fun s => replaceOnce s buildStep ("      - name: Build the gate once, and pack the tree\n" ++
        "        env:\n          LAKE_NO_CACHE: '0'\n" ++ runLine))
      (.lines ["ci.yml/build/steps[3]: LAKE_NO_CACHE is '0', want '1'"])
    for (name, command, flagged) in runCases do
      let run := if command.contains '\n' then "|\n" ++ String.join ((command.splitOn "\n").map (s!"          {·}\n"))
        else command ++ "\n"
      mutate root tmp live name "ci.yml" (pure' fun s => replaceOnce s runLine s!"        run: {run}")
        (if flagged then .lines ["ci.yml/build/steps[3]: run script overrides or unsets LAKE_NO_CACHE"] else .ok)
    for (name, step) in githubEnvCases do
      mutate root tmp live name "ci.yml"
        (pure' fun s => replaceOnce s "      - name: Build the gate once, and pack the tree\n"
          (s!"      - name: Override cache via GITHUB_ENV\n{step}      - name: Build the gate once, and pack the tree\n"))
        (.lines ["ci.yml/build/steps[3]: run script writes GITHUB_ENV in a Lake job"])
    -- a write to `GITHUB_ENV` in a job that runs no Lake is accepted
    let cancel := "      - name: Cancel this branch's superseded runs, or only this run when the PR is closed\n"
    caseOf root tmp "github-env-non-lake-job"
      (live.edit "ci.yml" fun s => replaceOnce s cancel
        ("      - name: Non-Lake GITHUB_ENV\n        run: echo 'OTHER_VAR=0' >> \"$GITHUB_ENV\"\n" ++ cancel)) .ok
    for (name, command) in [("accept-judge-one", ".lake/build/bin/mitos-gate accept --all --judge ToyRequire"),
        ("accept-judge", ".lake/build/bin/mitos-gate accept --all --judge"),
        ("accept-ci-run", ".lake/build/bin/mitos-gate accept-ci run --shard 0/1 --jobs 5 out"),
        ("accept-lint-only", ".lake/build/bin/mitos-gate accept --all --lint-only"),
        ("run-boundary", ".github/scripts/run-boundary.sh"),
        ("test-boundary", ".github/scripts/run-boundary.test.sh"),
        ("test-run", "lake --dir run test -- --record-dir out"),
        ("test-run-script", "run/test.sh"),
        ("lane-script", ".github/scripts/ci-lane.sh core")] do
      mutate root tmp live name "extra.yml" (pure' fun _ => extraJob command)
        (.lines ["extra.yml/b/steps[0]: LAKE_NO_CACHE is None, want '1'"])
    -- the lane script
    for (name, line, want) in [
        ("unset", "unset LAKE_NO_CACHE", ["ci-lane.sh: the lane script names or overrides LAKE_NO_CACHE"]),
        ("assign", "LAKE_NO_CACHE=0", ["ci-lane.sh: the lane script names or overrides LAKE_NO_CACHE"]),
        ("mention", "echo $LAKE_NO_CACHE", ["ci-lane.sh: the lane script names or overrides LAKE_NO_CACHE"]),
        ("github-env", "echo LAKE_NO_CACHE=0 >> \"$GITHUB_ENV\"",
          ["ci-lane.sh: the lane script names or overrides LAKE_NO_CACHE",
            "ci-lane.sh: the lane script writes GITHUB_ENV"]),
        ("try-cache", "lake build --try-cache", ["ci-lane.sh: the lane script names or overrides LAKE_NO_CACHE"]),
        ("prefixed-mention", "echo $XLAKE_NO_CACHE", [])] do
      let lanes := replaceOnce live.lanes "set -euo pipefail\n" s!"set -euo pipefail\n{line}\n"
      expect s!"lanes-{name}: the change is one" (lanes != live.lanes) ""
      caseOf root tmp s!"lanes-{name}" { live with lanes } (if want.isEmpty then .ok else .lines want)
    for (name, command) in [("new-lake-build-job", "lake build"), ("new-lake-exe-job", "lake exe mitos-gate imports"),
        ("new-lake-test-job", "lake test -- --jobs 4 --shard 0/1")] do
      mutate root tmp live name "extra.yml" (pure' fun _ => extraJob command)
        (.lines ["extra.yml/b/steps[0]: LAKE_NO_CACHE is None, want '1'"])
    mutate root tmp live "reader-refusal" "extra.yml"
      (pure' fun _ => "jobs:\n  b: &job\n    steps:\n      - run: echo ok\n")
      (.lines ["extra.yml: refused at jobs.b: anchor"])

    -- new: each pattern of the old `LAKE_STEP_RE`, and what it must not match
    for (name, command) in [("step-bump-lean", "bump-lean.sh --dry"),
        ("step-app-token-test", ".github/scripts/app-token.test.sh"),
        ("step-native-run", ".lake/build/bin/mitos-test --native --shard 0/1"),
        ("step-gate-tests-run", "python3 -I .github/scripts/gate-tests.py run --shard 0/3 --out out"),
        ("step-cheats", ".lake/build/bin/mitos-gate cheats --jobs 4"), ("step-bare-lake", "lake"),
        ("step-lake-after-paren", "(lake build)")] do
      mutate root tmp live name "extra.yml" (pure' fun _ => extraJob command)
        (.lines ["extra.yml/b/steps[0]: LAKE_NO_CACHE is None, want '1'"])
    for (name, command) in [("step-lake-tree", "echo lake-tree"), ("step-lake-in-path", "./.lake/lake build"),
        ("step-lakefile", "cat lakefile.toml"), ("step-snake", "snake build"),
        ("step-accept-ci-verify", ".lake/build/bin/mitos-gate accept-ci verify --shards 1 success logs"),
        ("step-accept-list", ".lake/build/bin/mitos-gate accept --all --list"),
        ("step-cheats-aggregate", "mitos-gate cheats aggregate --merged merged")] do
      mutate root tmp live name "extra.yml" (pure' fun _ => extraJob command) .ok
    mutate root tmp live "github-env-prefix" "ci.yml"
      (pure' fun s => replaceOnce s buildStep ("      - name: Other variable\n        run: echo x >> $GITHUB_ENVIRONMENT\n" ++ buildStep))
      .ok
    -- new: an `env` that is no mapping, at each of the three levels
    for (name, text, want) in [
        ("root-env-not-a-mapping", "env: text\njobs:\n  b:\n    steps:\n      - run: lake build\n",
          "extra.yml: non-mapping env"),
        ("job-env-not-a-mapping", "jobs:\n  b:\n    env: []\n    steps:\n      - run: lake build\n",
          "extra.yml/b: non-mapping env"),
        ("step-env-not-a-mapping", "jobs:\n  b:\n    steps:\n      - run: lake build\n        env: text\n",
          "extra.yml/b/steps[0]: non-mapping env")] do
      mutate root tmp live name "extra.yml" (pure' fun _ => text) (.lines [want])
    -- new: the step's `env` beats its job's, which beats the workflow's, and a value is the text `1`
    let rootEnv (s : String) := replaceOnce s "\njobs:\n" "\nenv:\n  LAKE_NO_CACHE: '1'\njobs:\n"
    let stepEnv (s : String) :=
      replaceOnce (replaceOnce s buildStep ("      - name: Build the gate once, and pack the tree\n" ++
        "        env:\n          LAKE_NO_CACHE: '1'\n" ++ runLine)) selectStep
        ("      - name: Choose the lanes by main's table, before any code of the pull request runs\n" ++
          "        id: select\n        env:\n          LAKE_NO_CACHE: '1'\n" ++
          "        run: .github/scripts/ci-lane.sh select\n")
    mutate root tmp live "step-env-beats-job" "ci.yml" (fun s => do pure (stepEnv (← setEnv "build" "'0'" s))) .ok
    mutate root tmp live "job-env-beats-root" "ci.yml" (fun s => do pure (rootEnv (← setEnv "build" "'0'" s)))
      (.lines ["ci.yml/build/steps[2]: LAKE_NO_CACHE is '0', want '1'",
        "ci.yml/build/steps[3]: LAKE_NO_CACHE is '0', want '1'"])
    mutate root tmp live "root-env-reaches-the-step" "ci.yml" (fun s => do pure (rootEnv (← dropEnv "build" s))) .ok
    mutate root tmp live "plain-one" "ci.yml" (setEnv "rules" "1") .ok
    mutate root tmp live "empty-mapping-value" "ci.yml" (setEnv "rules" "{}")
      (.lines ["ci.yml/rules/steps[1]: LAKE_NO_CACHE is {}, want '1'"])
    -- new: the file-name rule, and the two checks of the list of Lake jobs
    caseOf root tmp "a .yaml file is read"
      (live.edit "extra.yaml" fun _ => extraJob "lake build") (.lines ["extra.yaml/b/steps[0]: LAKE_NO_CACHE is None, want '1'"])
    caseOf root tmp "a file with another suffix is not read"
      (live.edit "extra.txt" fun _ => extraJob "lake build") .ok
    caseOf root tmp "a file with no name before its suffix is not read"
      ((live.edit ".yml" fun _ => extraJob "lake build").edit "extra.yml." fun _ => extraJob "lake build") .ok
    caseOf root tmp "a directory named like a workflow is not read"
      (live.edit "folder.yml/inner.txt" fun _ => extraJob "lake build") .ok
    caseOf root tmp "a job that left the list is named"
      (live.edit "ci.yml" fun s => replaceOnce s "  rules:\n" "  rulez:\n")
      (.lines ["expected Lake jobs not checked: [('ci.yml', 'rules')]"])
    mutate root tmp live "a compliant job outside the list is named" "extra.yml"
      (pure' fun _ => "jobs:\n  b:\n    env:\n      LAKE_NO_CACHE: '1'\n    steps:\n      - run: lake build\n")
      (.lines ["Lake jobs outside the expected list: [('extra.yml', 'b')]"])
    -- new: a bad call
    for (name, args, status) in [("no root", #[], 2), ("two roots", #[tmp.toString, tmp.toString], 2)] do
      let out ← Workspace.runGate root (#["workflow", "no-cache"] ++ args) (some root) (timeoutMs := some childMs)
      expect s!"usage: {name}"
        (out.exitCode == status && out.stdout.isEmpty && Workspace.has out.stderr "usage:" && noPanic out)
        s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
    let empty := tmp / "empty-root"
    IO.FS.createDirAll empty
    let out ← Workspace.runGate root #["workflow", "no-cache", empty.toString] (some root) (timeoutMs := some childMs)
    expect "a root without .github/workflows exits 2"
      (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "directory IO error" && noPanic out)
      s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
    let noLane := tmp / "no-lane"
    live.write noLane
    IO.FS.removeFile (noLane / ".github" / "scripts" / "ci-lane.sh")
    let out ← Workspace.runGate root #["workflow", "no-cache", noLane.toString] (some root) (timeoutMs := some childMs)
    expect "a root without ci-lane.sh exits 2"
      (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "lane script IO error" && noPanic out)
      s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.WorkflowNoCache
