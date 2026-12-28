module

/-!
The evidence that `lake --dir run test -- --record-dir DIR` leaves for CI's `prove` job, which
checks it with `mitos-gate suites verify --prefix run-tests`: one `NNN.log` per suite and
`record.tsv`, in the format of `MitosGate.SuitesRecord` with one shard. `run/` may require only
core, so this writes that format and does not import the gate.
-/

public section

namespace RunTest.Record

/-- The standard output of `cmd args`, which must exit 0. -/
def output (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"{cmd} {args} exited {out.exitCode}: {out.stderr}"
  return out.stdout

/-- The SHA-256 of the file's bytes in lowercase hex, which `suites verify` compares with the
SHA-256 of the file in Git `HEAD`. -/
def digest (file : System.FilePath) : IO String := do
  return String.ofList ((← output "sha256sum" #["--", file.toString]).toList.take 64)

/-- The log of the suite at `pos`: `000.log`, `001.log`, and so on. -/
def logName (pos : Nat) : String :=
  let s := toString pos
  String.ofList (List.replicate (3 - s.length) '0') ++ s ++ ".log"

/-- Make `dir`, which must not exist yet, and write the log of each suite and `record.tsv`. A
suite is its file relative to the repository root, whether every check passed, and its log. -/
def write (dir : System.FilePath) (suites : List (String × Bool × String)) : IO Unit := do
  let line (args : Array String) : IO String := do
    return String.ofList ((← output "git" args).toList.filter (· != '\n'))
  let run := (← IO.getEnv "GITHUB_RUN_ID").getD ""
  let (root, commit, tree) ← match ← IO.getEnv "GITHUB_WORKSPACE" with
    | some root =>
      let revision ← IO.FS.readFile (System.FilePath.mk root / "runner-revision")
      let [commit, tree] := revision.trimAscii.toString.splitOn " "
        | throw <| IO.userError "malformed runner revision"
      unless (← IO.getEnv "GITHUB_SHA") == some commit && !run.isEmpty do
        throw <| IO.userError "runner inputs do not match this run"
      pure (root, commit, tree)
    | none =>
      let root ← line #["rev-parse", "--show-toplevel"]
      let commit ← line #["-C", root, "rev-parse", "HEAD"]
      let tree ← line #["-C", root, "rev-parse", "HEAD^{tree}"]
      pure (root, commit, tree)
  IO.FS.createDir dir
  let mut rows := #[]
  for ((path, ok, log), pos) in suites.zipIdx do
    IO.FS.writeFile (dir / logName pos) log
    let sum ← digest (System.FilePath.mk root / path)
    rows := rows.push s!"{path}\t{sum}\t{if ok then 0 else 1}\t{logName pos}"
  let header := ["version=1", s!"run={run}", s!"commit={commit}", s!"tree={tree}", "shard=0/1"]
  IO.FS.writeFile (dir / "record.tsv") (String.intercalate "\n" (header ++ rows.toList) ++ "\n")

end RunTest.Record
