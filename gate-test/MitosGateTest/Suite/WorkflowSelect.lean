module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate workflow get` and `each` on the gate binary: the cases of the retired
`gate/workflow-select-test.sh` and `workflow-select-check.py`.

One workflow with two jobs, a literal block that spells `uses:`, an empty mapping and an empty
sequence is read with every kind of pick (a key, `*`, an index, `[*]`, `[name=...]`,
`[uses^=...]`), subtrees, the order of the output, and each cardinality: `get` prints one leaf and
exits 1 on none or several, `each` prints every match and none is no failure. Each selector of the
refused grammar exits 2 with nothing on standard output and a refusal on standard error. A bad
argument list, a missing file and an unparsable file are refused. A selected value that would
forge a runner command (`::error`, `::add-mask::`, `::stop-commands::`, `##[`) is refused with
exit 1 and nothing on standard output, and a key that spells one makes every selection that reads
the file refuse.

Every call checks the exit code, the exact standard output (empty on every failure), that standard
error is empty exactly when the call exits 0, and that no `PANIC` is on it.
-/

namespace MitosGateTest.Suite.WorkflowSelect

open System (FilePath)

/-- The bound on one `workflow` call, as the script gave `subprocess.run`. -/
def childMs : Nat := 20000

def wf (root : FilePath) (args : Array String) : IO IO.Process.Output :=
  Workspace.runGate root (#["workflow"] ++ args) (some root) (timeoutMs := some childMs)

def noPanic (r : IO.Process.Output) : Bool := !Workspace.has r.stderr "PANIC"

/-- The first 300 characters of `s`, for a failure's detail. -/
def clip (s : String) : String := if s.length > 300 then String.ofList (s.toList.take 300) ++ "..." else s

/-- The workflow that the selectors read. -/
def source : String :=
  "jobs:\n  first:\n    steps:\n      - name: Setup\n        uses: actions/checkout@v4\n" ++
  "      - name: Cleanup logs\n        if: always()\n        run: |\n" ++
  "          echo 'uses: literal text'\n          rm -rf logs\n" ++
  "      - name: Setup\n        uses: actions/cache@v4\n" ++
  "  second:\n    steps:\n      - name: Setup\n        uses: actions/checkout/subpath@v4\n" ++
  "values: [same, same]\nempty-map: {}\nempty-seq: []\n"

/-- A workflow whose selected step carries `marker` on a line of its block scalar. -/
def markedSteps (marker : String) : String :=
  "jobs:\n  first:\n    steps:\n      - name: Harmless\n        run: echo safe\n" ++
  "      - name: Selected\n        run: |\n          harmless preamble\n" ++
  s!"          {marker}\n"

def runChecks (root : FilePath) (tmp : FilePath) : CheckM Unit := do
  let file := tmp / "selectors.yml"
  IO.FS.writeFile file source
  /- `verb file selector` exits `status` with exactly `stdout` on standard output, and has a
  standard error exactly when it exits non-zero. -/
  let sel (name verb selector stdout : String) (status : UInt32 := 0) : CheckM Unit := do
    let out ← wf root #[verb, file.toString, selector]
    expect s!"{name}: {verb} {repr selector}"
      (out.exitCode == status && out.stdout == stdout && out.stderr.isEmpty == (status == 0) &&
        noPanic out)
      (s!"exit {out.exitCode}, want {status}; stdout {repr (clip out.stdout)}, " ++
        s!"want {repr (clip stdout)}; stderr {repr (clip out.stderr)}")
  -- a pick of a key, an index, a subtree, and a leaf that is an empty collection
  sel "get a leaf" "get" "jobs.first.steps[1].if" "always()\n"
  sel "get a literal block" "get" "jobs.first.steps[name=Cleanup logs].run"
    "echo 'uses: literal text'\nrm -rf logs\n\n"
  sel "get an empty mapping" "get" "empty-map" "{}\n"
  sel "get an empty sequence" "get" "empty-seq" "[]\n"
  -- `each`: wildcards, predicates, a subtree, and the order of the output
  sel "each wildcards" "each" "jobs.*.steps[*].uses"
    ("jobs.first.steps[0].uses\tactions/checkout@v4\n" ++
     "jobs.first.steps[2].uses\tactions/cache@v4\n" ++
     "jobs.second.steps[0].uses\tactions/checkout/subpath@v4\n")
  sel "each a uses prefix" "each" "jobs.*.steps[uses^=actions/checkout].name"
    "jobs.first.steps[0].name\tSetup\njobs.second.steps[0].name\tSetup\n"
  sel "each a subtree" "each" "jobs.first.steps[name=Cleanup logs]"
    ("jobs.first.steps[1].name\tCleanup logs\n" ++
     "jobs.first.steps[1].if\talways()\n" ++
     "jobs.first.steps[1].run\techo 'uses: literal text'\nrm -rf logs\n\n")
  -- `get` wants exactly one leaf
  for selector in ["missing", "jobs.first", "values[*]", "jobs.first.steps[name=Setup].name"] do
    sel "get without one match" "get" selector "" 1
  -- `each` prints nothing and succeeds when nothing matches
  for selector in ["missing", "jobs[*]", "values.*", "jobs.first.steps[uses^=echo].run",
      "jobs.first.steps[name=Cleanup].name", "jobs.first.steps[99].name"] do
    sel "each without a match" "each" selector ""
  -- a pick deeper than a leaf matches nothing (new: the old script left this guard unpinned)
  sel "a pick below an empty mapping" "each" "empty-map.key" ""
  sel "a pick below an empty sequence" "each" "empty-seq[0]" ""
  sel "a pick below an empty sequence" "get" "empty-seq[0]" "" 1
  -- the refused grammar
  for selector in ["", ".jobs", "jobs.", "jobs..first", "jobs[first]", "jobs[",
      "jobs[-1]", "jobs[1.0]", "jobs[+1]", "jobs[0]trailing",
      "jobs[name=]", "jobs[uses^=]", "jobs[run=echo]", "jobs[?(@.name)]",
      "jobs['first']", "jobs[\"first\"]", "jobs[name=a[b]", "jobs[name=a\nb]",
      "jobs[*].", "jobs**", "jobs.*[0:2]", " jobs"] do
    sel "refused selector" "each" selector "" 2
  -- a bad argument list
  for args in [#[], #["get"], #["each", file.toString], #["get", file.toString, "jobs", "extra"],
      #["parse", file.toString, "jobs"], #["other", file.toString, "jobs"]] do
    let out ← wf root args
    expect s!"usage: workflow {" ".intercalate args.toList}"
      (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "usage:" && noPanic out)
      s!"exit {out.exitCode}, stdout {repr (clip out.stdout)}, stderr {repr (clip out.stderr)}"
  -- a file that is missing and one that does not parse
  for verb in ["get", "each"] do
    let missing ← wf root #[verb, (tmp / "missing.yml").toString, "jobs"]
    expect s!"{verb}: a missing file exits 2 with `cannot read`"
      (missing.exitCode == 2 && missing.stdout.isEmpty && Workspace.has missing.stderr "cannot read" &&
        noPanic missing)
      s!"exit {missing.exitCode}, stdout {repr (clip missing.stdout)}, stderr {repr (clip missing.stderr)}"
    IO.FS.writeFile file "jobs: [\n"
    let bad ← wf root #[verb, file.toString, "jobs"]
    expect s!"{verb}: a file that does not parse exits 1 with `refused`"
      (bad.exitCode == 1 && bad.stdout.isEmpty && Workspace.has bad.stderr "refused" && noPanic bad)
      s!"exit {bad.exitCode}, stdout {repr (clip bad.stdout)}, stderr {repr (clip bad.stderr)}"
  -- a value or a key that would forge a runner command
  for marker in ["::error title=pwn::forged annotation", "::add-mask::secretword",
      "  ::stop-commands::forged", "##[error]forged", "text ##[warning]forged"] do
    IO.FS.writeFile file (markedSteps marker)
    sel s!"block value {repr marker}" "get" "jobs.first.steps[1].run" "" 1
    sel s!"block value {repr marker}" "each" "jobs.*.steps[*]" "" 1
    IO.FS.writeFile file s!"name: '{marker}'\n"
    sel s!"scalar {repr marker}" "get" "name" "" 1
    if Workspace.has marker "##[" then
      sel s!"scalar {repr marker}" "each" "*" "" 1
    else
      sel s!"scalar {repr marker}" "each" "*" s!"name\t{marker}\n"
  IO.FS.writeFile file "safe: value\n::add-mask::k: v\n"
  sel "a key that spells a command" "each" "*" "" 1
  IO.FS.writeFile file "run: |\n  echo '::notice::harmless'\n  :single-colon\n"
  sel "a harmless `::` in a block" "get" "run" "echo '::notice::harmless'\n:single-colon\n\n"
  sel "a harmless `::` in a block" "each" "*" "run\techo '::notice::harmless'\n:single-colon\n\n"

def run (ctx : Context) : CheckM Unit :=
  IO.FS.withTempDir fun tmp => runChecks ctx.root tmp

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.WorkflowSelect
