module

public import MitosGate.RunBoundary
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
Every tracked Lake package is on the module system: its `lakefile.toml` sets
`requiresModuleSystem = true`, and neither the package nor one of its targets sets
`allowNonModules` (#1060). Lake then warns about a file with no `module` header, and `--wfail` in
`.github/scripts/ci-lane.sh` makes that warning fail the build. Without this suite, a change that
deletes the key deletes the warning too. Each file is read with Lake's own TOML reader.
-/

namespace MitosGateTest.Suite.ModuleSystem

open MitosGate.RunBoundary (Table Value lookup loadTable)

/-- The keys of a value that is a table, or of the tables in a value that is an array. -/
def innerKeys : Value → List String
  | .table kvs => kvs.map (·.1)
  | .arr xs => xs.flatMap fun
    | .table kvs => kvs.map (·.1)
    | _ => []
  | _ => []

/-- The keys of the package and of its targets, such as each `[[lean_lib]]`. -/
def keys (t : Table) : List String := t.map (·.1) ++ t.flatMap fun kv => innerKeys kv.2

def isTrue : Option Value → Bool
  | some (.bool true) => true
  | _ => false

theorem isTrue_iff {v : Option Value} : isTrue v = true ↔ v = some (.bool true) := by
  unfold isTrue
  split <;> simp_all

def problem (t : Table) : Option String :=
  if !isTrue (lookup "requiresModuleSystem" t) then some "does not set requiresModuleSystem = true"
  else if (keys t).contains "allowNonModules" then some "sets allowNonModules"
  else none

theorem problem_eq_none {t : Table} : problem t = none ↔
    lookup "requiresModuleSystem" t = some (.bool true) ∧ "allowNonModules" ∉ keys t := by
  rw [← isTrue_iff]
  unfold problem
  split
  · simp_all
  · split <;> simp_all

/-- `problem` of the file, or why Lake's reader refuses it. -/
def fileProblem (path : System.FilePath) : IO (Option String) := do
  match ← (loadTable path.toString).run with
  | .ok t => return problem t
  | .error e => return some e

/-- The packages that must be among the tracked ones, so that an empty listing cannot pass. -/
def known : List String :=
  ["lakefile.toml", "core/lakefile.toml", "run/lakefile.toml", "examples/acme/lakefile.toml",
    "eval/diff/lakefile.toml", "eval/mutants/lakefile.toml", "eval/score/lakefile.toml", "cli/lakefile.toml",
    "cli/proofs/lakefile.toml"]

def run (ctx : Context) : CheckM Unit := do
  let out ← Workspace.runProc "git" #["ls-files", "-z"] (some ctx.root) (timeoutMs := some 60000)
  expect "git lists the tracked files" (out.exitCode == 0) out.stderr
  let named := fun name => (out.stdout.splitOn "\x00").filter fun p =>
    (p.splitOn "/").getLast? == some name
  let files := named "lakefile.toml"
  expect "every known package is tracked" (known.all files.contains) s!"{files}"
  expect "no package has a lakefile.lean, which Lake prefers and this suite cannot read"
    (named "lakefile.lean").isEmpty s!"{named "lakefile.lean"}"
  for f in files do
    let found := ← fileProblem (ctx.root / f)
    expect s!"{f} is on the module system" found.isNone (found.getD "")
  let live ← IO.FS.readFile (ctx.root / "lakefile.toml")
  let key := "requiresModuleSystem = true\n"
  let missing := some "does not set requiresModuleSystem = true"
  let allowed := some "sets allowNonModules"
  IO.FS.withTempDir fun dir => do
    for (name, text, want) in
        [("the live file", live, none),
          ("the key deleted", live.replace key "", missing),
          ("the key commented out", live.replace key ("# " ++ key), missing),
          ("the key false", live.replace key "requiresModuleSystem = false\n", missing),
          ("the key a string", live.replace key "requiresModuleSystem = \"true\"\n", missing),
          ("the key only in a library", live.replace key "" ++ key, missing),
          ("allowNonModules in the package",
            live.replace key (key ++ "allowNonModules = true\n"), allowed),
          ("allowNonModules in a library",
            live ++ "\n[[lean_lib]]\nname = \"X\"\nallowNonModules = true\n", allowed)] do
      IO.FS.writeFile (dir / "lakefile.toml") text
      let got := ← fileProblem (dir / "lakefile.toml")
      expect s!"mutation: {name}" (got == want && (want.isNone || text != live)) s!"{got}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.ModuleSystem
