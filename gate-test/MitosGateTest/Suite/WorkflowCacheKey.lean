module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.WorkflowNoCache
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate workflow cache-key` on the gate binary: the cases of the retired
`.github/scripts/cache-key.test.sh`.

The live workflows and setup action are accepted. Each of the script's 27 mutations is one copy of
them with one change, rejected with exit 1 and the script's own diagnostic, where the script asserted
only that its check failed. Every call checks the exit code, that standard output is empty, the exact
standard error and that no `PANIC` is on it. The cases after the script's pin each rule of the check
that no mutation of the script reached, show what reading the YAML tree changes (a rewrite of the
writer that decodes to the same tree is accepted, a list that names `Land` beside another workflow is
refused, a name written with an escape is read), and the exit-2 refusals.
-/

namespace MitosGateTest.Suite.WorkflowCacheKey

open System (FilePath)
open MitosGateTest.Suite.WorkflowNoCache (childMs clip noPanic replaceOnce indexFrom)

/-- The files of `.github/workflows` and `.github/actions`, as paths under `.github`. -/
abbrev Tree := List (String × String)

/-- What a call must print: exit 0 and nothing, or exit 1 and exactly one diagnostic. -/
inductive Want where
  | ok
  | problem (text : String)

/-- One case: a name, the tree it writes (or why it cannot be built) and what the call must print. -/
structure Case where
  name : String
  tree : Except String Tree
  want : Want

partial def collect (dir : FilePath) (rel : String) : IO Tree := do
  let mut found : Tree := []
  for entry in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    let name := s!"{rel}/{entry.fileName}"
    if (← entry.path.metadata).type == .dir then found := found ++ (← collect entry.path name)
    else found := found ++ [(name, ← IO.FS.readFile entry.path)]
  return found

def liveTree (root : FilePath) : IO Tree := do
  return (← collect (root / ".github" / "workflows") "workflows") ++
    (← collect (root / ".github" / "actions") "actions")

def Tree.write (t : Tree) (dir : FilePath) : IO Unit := do
  IO.FS.createDirAll (dir / ".github")
  for (name, text) in t do Workspace.writeFile dir s!".github/{name}" text

/-- A step of a case: the tree changed, or the reason it could not be. -/
abbrev Step := Tree → Except String Tree

/-- `file` with the first `pat` replaced by `new`. -/
def ed (file pat new : String) : Step := fun t =>
  match t.lookup file with
  | none => .error s!"no file {file}"
  | some s =>
    if (indexFrom s.toList pat.toList 0).isNone then .error s!"{file} has no {repr pat}"
    else .ok (t.map fun (n, x) => if n == file then (n, replaceOnce x pat new) else (n, x))

/-- `file` with the first `pat` after the first `anchor` replaced by `new`. -/
def edAfter (file anchor pat new : String) : Step := fun t =>
  match t.lookup file with
  | none => .error s!"no file {file}"
  | some s =>
    match indexFrom s.toList anchor.toList 0 with
    | none => .error s!"{file} has no {repr anchor}"
    | some a =>
      match indexFrom s.toList pat.toList a with
      | none => .error s!"{file} has no {repr pat} after {repr anchor}"
      | some i =>
        let cs := s.toList
        .ok (t.map fun (n, x) => if n == file then
          (n, String.ofList (cs.take i ++ new.toList ++ cs.drop (i + pat.length))) else (n, x))

def add (file text : String) : Step := fun t => .ok (t ++ [(file, text)])

def drop (file : String) : Step := fun t => .ok (t.filter (·.1 != file))

/-- `file` moved to `new`, with its text. -/
def rename (file new : String) : Step := fun t =>
  if (t.lookup file).isNone then .error s!"no file {file}"
  else .ok (t.map fun (n, x) => if n == file then (new, x) else (n, x))

def apply (steps : List Step) (t : Tree) : Except String Tree := steps.foldlM (fun t s => s t) t

def mc : String := "workflows/main-cache.yml"
def wf : String := "workflows/ci.yml"
def nightly : String := "workflows/nightly.yml"
def act : String := "actions/setup/action.yml"

def pinned (action : String) : String := s!"actions/{action}@0057852bfaa89a56745cba8c7296529d2fc39830"

def oldMutations : List (String × String × String × String × String) :=
  [ ("save-any-ref", "workflows/main-cache.yml", "        if: github.ref == 'refs/heads/main'", "        if: always()", "main-cache.yml is not exactly the main-only writer"),
    ("writer-any-ref", "workflows/main-cache.yml", "    if: github.ref == 'refs/heads/main' && ", "    if: ", "main-cache.yml is not exactly the main-only writer"),
    ("writer-on-workflow-run", "workflows/main-cache.yml", " && github.event_name != 'workflow_run'", "", "main-cache.yml is not exactly the main-only writer"),
    ("dispatch-after-failed-land", "workflows/main-cache.yml", "      github.event.workflow_run.conclusion == 'success'", "      true", "main-cache.yml is not exactly the main-only writer"),
    ("dispatch-follows-any-land", "workflows/main-cache.yml", "      (github.event.workflow_run.event == 'issue_comment' || github.event.workflow_run.event == 'workflow_run') &&\n", "", "main-cache.yml is not exactly the main-only writer"),
    ("dispatch-other-ref", "workflows/main-cache.yml", "run: gh workflow run main-cache.yml --ref main", "run: gh workflow run main-cache.yml --ref \"${{ github.event.workflow_run.head_branch }}\"", "main-cache.yml is not exactly the main-only writer"),
    ("dispatch-more-commands", "workflows/main-cache.yml", "run: gh workflow run main-cache.yml --ref main", "run: gh workflow run main-cache.yml --ref main && gh workflow run ci.yml --ref main", "main-cache.yml is not exactly the main-only writer"),
    ("dispatch-checks-out", "workflows/main-cache.yml", "    steps:\n      - env:", "    steps:\n      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262\n      - env:", "main-cache.yml is not exactly the main-only writer"),
    ("dispatch-wider-token", "workflows/main-cache.yml", "      actions: write\n", "      actions: write\n      contents: write\n", "main-cache.yml is not exactly the main-only writer"),
    ("save-unverified", "workflows/main-cache.yml", "      - name: Fail unless main's cache now holds this key\n        uses: actions/cache/restore@0057852bfaa89a56745cba8c7296529d2fc39830 # v4.3.0\n        with:\n          path: ${{ runner.temp }}/lake-tree.tar.zst\n          key: ${{ steps.setup.outputs.key }}\n          lookup-only: true\n          fail-on-cache-miss: true\n", "", "not exactly one tree restore besides main-cache's lookup"),
    ("verify-may-fail", "workflows/main-cache.yml", "      - name: Fail unless main's cache now holds this key\n", "      - name: Fail unless main's cache now holds this key\n        continue-on-error: true\n", "main-cache.yml is not exactly the main-only writer"),
    ("verify-never-fails", "workflows/main-cache.yml", "          fail-on-cache-miss: true\n", "", "main-cache.yml is not exactly the main-only writer"),
    ("verify-prefix", "workflows/main-cache.yml", "          lookup-only: true\n", "          lookup-only: true\n          restore-keys: lake-tree-\n", "main-cache.yml is not exactly the main-only writer"),
    ("writer-unqueued", "workflows/main-cache.yml", "    concurrency:\n      group: main-cache\n", "", "main-cache.yml is not exactly the main-only writer"),
    ("save-other-key", "workflows/main-cache.yml", "key: ${{ steps.setup.outputs.key }}", "key: lake-tree-${{ github.sha }}", "main-cache.yml is not exactly the main-only writer"),
    ("writer-other-build", "workflows/main-cache.yml", "        run: .github/scripts/ci-lane.sh build", "        run: lake build && .github/scripts/ci-lane.sh build", "main-cache.yml is not exactly the main-only writer"),
    ("writer-write-token", "workflows/main-cache.yml", "      contents: read", "      contents: write", "main-cache.yml is not exactly the main-only writer"),
    ("save-in-ci", "workflows/ci.yml", "          compression-level: 0", "          compression-level: 0\n      - uses: actions/cache/save@0057852bfaa89a56745cba8c7296529d2fc39830\n        with:\n          path: x\n          key: y", "not exactly one tree save"),
    ("second-save", "workflows/nightly.yml", "      - uses: ./.github/actions/setup", "      - uses: actions/cache/save@0057852bfaa89a56745cba8c7296529d2fc39830\n      - uses: ./.github/actions/setup", "not exactly one tree save"),
    ("second-restore", "workflows/nightly.yml", "      - uses: ./.github/actions/setup", "      - uses: actions/cache/restore@0057852bfaa89a56745cba8c7296529d2fc39830\n      - uses: ./.github/actions/setup", "not exactly one tree restore besides main-cache's lookup"),
    ("nightly-reads-tree", "workflows/nightly.yml", "      - uses: ./.github/actions/setup", "      - uses: actions/download-artifact@v4\n        with:\n          name: lake-tree\n      - uses: ./.github/actions/setup", "a workflow other than ci reads or writes lake-tree"),
    ("key-one-file", "actions/setup/action.yml", "hashFiles('**/lean-toolchain', '**/lake-manifest.json')", "hashFiles('lean-toolchain')", "the key does not hash every toolchain and manifest"),
    ("key-after-unpack", "actions/setup/action.yml", "    - name: Drop restored cheat and mutant logs\n", "    - name: Key of this commit's tree, again\n      shell: bash\n      run: true\n\n    - name: Drop restored cheat and mutant logs\n", "the key is computed after a tree is restored or unpacked"),
    ("lane-from-cache", "workflows/ci.yml", "          tree: artifact", "          tree: cache", "the lanes do not take this run's tree"),
    ("retired-input", "workflows/nightly.yml", "          tree: none", "          cache: \"false\"", "a workflow passes a retired setup input"),
    ("ci-follows-land", "workflows/ci.yml", "  workflow_dispatch:\n", "  workflow_dispatch:\n  workflow_run:\n    workflows: [Land]\n    types: [completed]\n", "a workflow other than main-cache follows Land"),
    ("second-land-follower", "workflows/canary.yml", "on:", "on:\n  workflow_run:\n    workflows: [Land]\n    types: [completed]", "a workflow other than main-cache follows Land") ]

/-- The script's mutations, each as one case. -/
def oldCases (live : Tree) : List Case :=
  oldMutations.map fun (name, file, pat, new, problem) =>
    { name, tree := ed file pat new live, want := .problem problem }

def setupLine : String := "      - uses: ./.github/actions/setup\n"

/-- A step of `nightly.yml`'s that runs before the setup action. -/
def beforeSetup (step : String) : Step := ed nightly setupLine (step ++ setupLine)

def rewrites : List (String × Step × Want) :=
  [ ("main does not publish an unsandboxed workspace",
      ed mc "mitos-gate sandbox build --workspace examples/acme" "mitos-gate accept --all --lint-only",
      .problem "main-cache.yml is not exactly the main-only writer"),
    ("main publishes only the workspace build",
      ed mc "path: examples/acme/.lake/build" "path: examples/acme",
      .problem "main-cache.yml is not exactly the main-only writer"),
    ("a comment line in main-cache.yml is accepted", ed mc "permissions: {}\n" "# only a comment\npermissions: {}\n", .ok),
    ("a changed trailing comment in main-cache.yml is accepted", ed mc "# v4.3.0" "# v9", .ok),
    ("main-cache.yml with two keys swapped is accepted",
      ed mc "    runs-on: ubuntu-24.04\n    timeout-minutes: 5\n" "    timeout-minutes: 5\n    runs-on: ubuntu-24.04\n", .ok),
    ("a quoted value of main-cache.yml that decodes to the same text is accepted",
      ed mc "    timeout-minutes: 5\n" "    timeout-minutes: '5'\n", .ok),
    ("a comment inside the build job's setup step is accepted",
      ed wf "          tree: cache" "          # the tree of main\n          tree: cache", .ok),
    ("a name that is no input of a step is not counted",
      ed wf "      - name: Lane ${{ matrix.lane }}\n" "      - name: Lane ${{ matrix.lane }}\n        env:\n          name: lake-tree\n", .ok),
    ("an action file is not a workflow",
      add "actions/other/action.yml" "name: other\non:\n  workflow_run:\n    workflows: [Land]\ninputs:\n  cache: x\n", .ok),
    ("a file with another suffix is counted but not read",
      add "workflows/notes.txt" "jobs: &a\n", .ok) ]

def rules : List (String × List Step × Want) :=
  [ -- the three counts, which count text in every file
    ("a plain cache beside the bubblewrap .deb",
      [beforeSetup s!"      - uses: {pinned "cache"}\n"], .problem "a cache other than the bubblewrap .deb"),
    ("a second save named in a comment of the writer",
      [ed mc "permissions: {}\n" ("# " ++ pinned "cache/save" ++ "\npermissions: {}\n")], .problem "not exactly one tree save"),
    ("a restore in another action",
      [add "actions/other/action.yml" s!"name: other\nruns:\n  using: composite\n  steps:\n    - uses: {pinned "cache/restore"}\n"],
      .problem "not exactly one tree restore besides main-cache's lookup"),
    ("a save in an action nine directories deep",
      [add "actions/a/b/c/d/e/f/g/h/i/action.yml"
        s!"name: deep\nruns:\n  using: composite\n  steps:\n    - uses: {pinned "cache/save"}\n"],
      .problem "not exactly one tree save"),
    ("a save named in a text file",
      [add "workflows/notes.txt" s!"{pinned "cache/save"}\n"], .problem "not exactly one tree save"),
    -- the setup action's own cache
    ("the plain cache keys on another value",
      [ed act "key: ${{ steps.bwrap.outputs.key }}" "key: lake-bwrap"], .problem "the one plain cache is not the bubblewrap .deb"),
    -- ci.yml
    ("ci.yml names a cache action in a comment",
      [ed wf "name: ci\n" "# actions/cache\nname: ci\n"], .problem "ci.yml names a cache action"),
    ("ci.yml follows another workflow",
      [ed wf "  workflow_dispatch:\n" "  workflow_dispatch:\n  workflow_run:\n    workflows: [Other]\n    types: [completed]\n"],
      .problem "ci.yml follows another workflow"),
    ("the build job runs another command",
      [ed wf "        run: .github/scripts/ci-lane.sh build" "        run: lake build"],
      .problem "ci's build job does not build as main-cache does"),
    ("the build job starts from no tree",
      [ed wf "          tree: cache" "          tree: none"], .problem "ci's build job does not start from main's tree"),
    ("the build job hands over another path",
      [ed wf "          path: ${{ runner.temp }}/lake-tree.tar.zst" "          path: ${{ runner.temp }}/tree.tar.zst"],
      .problem "build does not hand over the packed tree"),
    -- the setup action's key and restore
    ("the setup action restores another path",
      [ed act "        path: ${{ runner.temp }}/lake-tree.tar.zst" "        path: ${{ runner.temp }}/tree.tar.zst"],
      .problem "setup restores another path"),
    ("the setup action has no fallback",
      [ed act "        restore-keys: ${{ steps.key.outputs.prefix }}\n" ""], .problem "setup does not fall back to main's newest tree"),
    ("the setup action has no restore step",
      [ed act "- name: Restore main's newest tree" "- name: Restore the tree"],
      .problem "the key is computed after a tree is restored or unpacked"),
    ("the restore comes after the unpack",
      [ed act "    - name: Drop restored cheat and mutant logs\n"
        "    - name: Restore main's tree again\n      shell: bash\n      run: true\n\n    - name: Drop restored cheat and mutant logs\n"],
      .problem "the key is computed after a tree is restored or unpacked"),
    -- the tree artifact
    ("a name that begins lake-tree in another workflow",
      [beforeSetup "      - uses: actions/download-artifact@v4\n        with:\n          name: lake-tree-x\n"],
      .problem "a workflow other than ci reads or writes lake-tree"),
    ("an artifact-name input of lake-tree",
      [beforeSetup "      - uses: actions/download-artifact@v4\n        with:\n          artifact-name: lake-tree\n"],
      .problem "a workflow other than ci reads or writes lake-tree"),
    ("a name key under env of another workflow",
      [beforeSetup "      - env:\n          name: lake-tree\n        run: true\n"],
      .problem "a workflow other than ci reads or writes lake-tree"),
    ("a text file under the actions that names lake-tree",
      [add "actions/setup/notes.txt" "name: lake-tree\n"], .problem "a workflow other than ci reads or writes lake-tree"),
    ("a quoted name that begins lake-tree is read",
      [beforeSetup "      - uses: actions/download-artifact@v4\n        with:\n          name: \"lake-tree-x\"\n"],
      .problem "a workflow other than ci reads or writes lake-tree"),
    ("a name written with an escape is read",
      [beforeSetup "      - uses: actions/download-artifact@v4\n        with:\n          name: \"lake-tre\\x65\"\n"],
      .problem "a workflow other than ci reads or writes lake-tree"),
    ("ci.yml renames the tree it uploads",
      [ed wf "          name: lake-tree\n" "          name: lake-tree-x\n"], .problem "ci names lake-tree outside build and prove"),
    ("ci.yml names the tree a third time",
      [ed wf "      - name: Lane ${{ matrix.lane }}\n"
        "      - uses: actions/download-artifact@v4\n        with:\n          name: lake-tree\n      - name: Lane ${{ matrix.lane }}\n"],
      .problem "ci names lake-tree outside build and prove"),
    ("prove reads another artifact",
      [ed wf "      - name: Lane ${{ matrix.lane }}\n"
        "      - uses: actions/download-artifact@v4\n        with:\n          name: lake-tree\n      - name: Lane ${{ matrix.lane }}\n",
       edAfter wf "  prove:\n" "          name: lake-tree\n" "          name: other\n"],
      .problem "prove does not read the build job's tree"),
    -- the retired inputs and the lanes
    ("a retired save input",
      [ed nightly "          tree: none" "          save: \"false\""], .problem "a workflow passes a retired setup input"),
    ("a retired input with an empty string",
      [ed nightly "          tree: none" "          cache: ''"], .problem "a workflow passes a retired setup input"),
    ("a retired input with no value, which the script accepted",
      [ed nightly "          tree: none" "          cache:"], .problem "a workflow passes a retired setup input"),
    ("a retired input with an empty mapping",
      [ed nightly "          tree: none" "          cache: {}"], .problem "a workflow passes a retired setup input"),
    ("the lanes use another action",
      [edAfter wf "  lane:\n" setupLine "      - uses: ./.github/actions/other\n"], .problem "the lanes do not take this run's tree"),
    -- what reading the tree changes
    ("a list of workflows that names Land and another",
      [ed nightly "on:\n" "on:\n  workflow_run:\n    workflows: [Land, Other]\n    types: [completed]\n"],
      .problem "a workflow other than main-cache follows Land"),
    ("a block list that names Land",
      [ed nightly "on:\n" "on:\n  workflow_run:\n    workflows:\n      - Land\n    types: [completed]\n"],
      .problem "a workflow other than main-cache follows Land"),
    ("a single workflow named Land",
      [ed nightly "on:\n" "on:\n  workflow_run:\n    workflows: Land\n    types: [completed]\n"],
      .problem "a workflow other than main-cache follows Land"),
    ("ci.yml starts on a list of events that has workflow_run",
      [ed wf "on:\n  push:\n    branches: [main]\n  pull_request:\n    types: [opened, synchronize, reopened]\n  workflow_dispatch:\n"
        "on: [push, workflow_run]\n"],
      .problem "ci.yml follows another workflow"),
    ("ci.yml starts on one event, workflow_run",
      [ed wf "on:\n  push:\n    branches: [main]\n  pull_request:\n    types: [opened, synchronize, reopened]\n  workflow_dispatch:\n"
        "on: workflow_run\n"],
      .problem "ci.yml follows another workflow"),
    ("a .yaml workflow is read",
      [add "workflows/extra.yaml" "jobs:\n  b: &job\n    steps:\n      - run: echo ok\n"],
      .problem ".github/workflows/extra.yaml: refused at jobs.b: anchor"),
    ("a trigger in flow style, which the script did not read",
      [ed nightly "  workflow_dispatch:\n\npermissions:"
        "  workflow_dispatch:\n  workflow_run: {workflows: [ Land ], types: [completed]}\n\npermissions:"],
      .problem ".github/workflows/nightly.yml: refused at on.workflow_run: unsupported flow collection"),
    ("a workflow the reader refuses",
      [add "workflows/extra.yml" "jobs:\n  b: &job\n    steps:\n      - run: echo ok\n"],
      .problem ".github/workflows/extra.yml: refused at jobs.b: anchor"),
    ("a quoted key in ci.yml",
      [ed wf "on:\n  push:" "\"on\":\n  push:"], .problem ".github/workflows/ci.yml: refused at on: non-plain key"),
    ("ci.yml is missing", [drop wf], .problem ".github/workflows/ci.yml is missing"),
    ("main-cache.yml is missing",
      [rename mc "workflows/main-cache.txt"], .problem ".github/workflows/main-cache.yml is missing"),
    ("the setup action is missing",
      [rename act "actions/setup/action.txt"], .problem ".github/actions/setup/action.yml is missing") ]

def newCases (live : Tree) : List Case :=
  rewrites.map (fun (name, step, want) => { name, tree := step live, want }) ++
  rules.map fun (name, steps, want) => { name, tree := apply steps live, want }

def cases (live : Tree) : List Case :=
  { name := "the live workflows and the setup action are accepted", tree := .ok live, want := .ok } ::
    (oldCases live ++ newCases live)

/-- Why a call on `dir` differs from `want`, or the empty string. -/
def judge (root dir : FilePath) (want : Want) : IO String := do
  let out ← Workspace.runGate root #["workflow", "cache-key", dir.toString] (some root)
    (timeoutMs := some childMs)
  let seen := s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
  if !noPanic out then return s!"PANIC: {seen}"
  if !out.stdout.isEmpty then return s!"stdout: {seen}"
  match want with
  | .ok => return if out.exitCode == 0 && out.stderr.isEmpty then "" else seen
  | .problem text =>
    let line := s!"workflow cache-key: {text}\n"
    return if out.exitCode == 1 && out.stderr == line then "" else s!"{seen}, want {repr line}"

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let live ← liveTree root
  IO.FS.withTempDir fun tmp => do
    for (c, i) in (cases live).zipIdx do
      match c.tree with
      | .error why => expect c.name false s!"the change failed: {why}"
      | .ok t =>
        if i > 0 && t == live then expect c.name false "the change leaves the tree as it was"
        else
          t.write (tmp / c.name)
          let why ← judge root (tmp / c.name) c.want
          expect c.name why.isEmpty why
    for (name, args) in [("no root", #[]), ("two roots", #[tmp.toString, tmp.toString])] do
      let out ← Workspace.runGate root (#["workflow", "cache-key"] ++ args) (some root) (timeoutMs := some childMs)
      expect s!"usage: {name}"
        (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "usage:" && noPanic out)
        s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
    let empty := tmp / "empty-root"
    IO.FS.createDirAll empty
    let out ← Workspace.runGate root #["workflow", "cache-key", empty.toString] (some root) (timeoutMs := some childMs)
    expect "a root without .github/workflows exits 2"
      (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "IO error" && noPanic out)
      s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.WorkflowCacheKey
