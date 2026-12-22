module

public import MitosGate.Accept
public import MitosGate.CheatsRun
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
Gate 0 reads the model files once and only as regular UTF-8 files. On a scratch copy of the example
workspace, `Accept.provenance` captures model modules and corpus data apart, with the corpus bytes
it read and not what the file holds later, and `mitos-gate accept` refuses at gate 0 a FIFO, a
non-UTF-8 file, a symlinked file or corpus directory, and a symlinked or dangling `Models`. A
hostile file name in that refusal prints as one workflow command with the name escaped. With a
`sha256sum` on `PATH` that counts its runs, `extract digest` hashes all the model files with one
process (#1165).

A file name that is not UTF-8 cannot be a Lean string, so a shell makes, moves and removes it.
-/

namespace MitosGateTest.Suite.ModelFiles

open MitosGate
open System (FilePath)

def corpus : String := "Models/ToyRequire/Corpus"
def casePath : String := corpus ++ "/cases/deps"
def extra : String := "Models/ToyRequire/metadata.txt"

/-- How long one gate run may take, as `timeout 60` bounded it before. -/
def gateTimeoutMs : Nat := 60000

/-- Why `Accept.provenance` on the workspace does not capture what it read as it should: the model
modules in `files`, the corpus data in `data`, and the bytes of `casePath` as they were when it
read them, though the file is overwritten afterwards. -/
def capturedInputs (root ws : FilePath) : IO (Option String) := do
  let c : Accept.Config :=
    { mitosRoot := root, workspace := ws, plugin := "ToyRequire", model := "Models.ToyRequire.model" }
  let (_, result) ← IO.FS.withIsolatedStreams (Accept.provenance c (ws / "Plugins/ToyRequire.lean")).run
  let .ok inputs := result | return some "the example workspace failed provenance"
  let files := inputs.models.files.toList
  let data := inputs.models.data.toList
  let bytes ← IO.FS.readFile (ws / casePath)
  IO.FS.writeFile (ws / casePath) "new data"
  unless files.all (Accept.isModule ·.1) && data.all (fun f => !Accept.isModule f.1) &&
      (files.lookup "Models/ToyRequire.lean").isSome && data.lookup casePath == some bytes do
    return some "model modules and captured corpus bytes differ from the workspace"
  return none

/-- Why gate 0 does not refuse the workspace as it should: exit 1, `message` in the output, and the
verdict line of gate 0 with `cause`. -/
def refusal (root ws : FilePath) (message : String) (cause : String := "") :
    IO (Option String) := do
  let out ← Workspace.runGate root #["accept", "--workspace", ws.toString, "--plugin", "ToyRequire",
    "--model", "Models.ToyRequire.model"] (some root) (timeoutMs := some gateTimeoutMs)
  let text := out.stdout ++ out.stderr
  let verdict := s!"VERDICT: REJECTED (gate 0: provenance{cause})"
  if out.exitCode == 1 && (text.splitOn message).length > 1 && (text.splitOn "\n").contains verdict then
    return none
  return some s!"exit {out.exitCode}, want 1 with {repr message} and {repr verdict}; output: {text}"

def sh (cmd : String) (args : Array String) : IO Unit := do
  let out ← Workspace.runProc cmd args
  unless out.exitCode == 0 do
    throw <| IO.userError s!"{cmd} {args} failed (exit {out.exitCode}): {out.stderr}"

/-- A `sha256sum` first on `PATH` that adds a line to `count` for each run, then runs the real one,
and the `PATH` to give a gate run. -/
def countingSha (tmp : FilePath) (count : FilePath) : IO String := do
  let real := (← Workspace.runProc "sh" #["-c", "command -v sha256sum"]).stdout.trimAscii.toString
  let bin := tmp / "bin"
  IO.FS.createDirAll bin
  IO.FS.writeFile (bin / "sha256sum") s!"#!/bin/sh\necho run >> '{count}'\nexec '{real}' \"$@\"\n"
  sh "chmod" #["+x", (bin / "sha256sum").toString]
  return s!"{bin}:{(← IO.getEnv "PATH").getD ""}"

/-- A gate run with `path` as its `PATH`, and how many times `sha256sum` ran in it. -/
def countedGate (root : FilePath) (path : String) (count : FilePath) (args : Array String) :
    IO (IO.Process.Output × Nat) := do
  IO.FS.writeFile count ""
  let out ← Workspace.runGate root args (some root) (env := #[("PATH", some path)])
    (timeoutMs := some gateTimeoutMs)
  return (out, ((← IO.FS.readFile count).splitOn "\n").length - 1)

/-- Gate 0 refuses the workspace with an I/O error that prints as one `::error::` line holding
`shown`, and no other line of the output starts a workflow command. -/
def hostile (root ws : FilePath) (name shown : String) : CheckM Unit := do
  let out ← Workspace.runGate root #["accept", "--workspace", ws.toString, "--plugin", "ToyRequire",
    "--model", "Models.ToyRequire.model"] (some root) (timeoutMs := some gateTimeoutMs)
  let lines := ((out.stdout ++ out.stderr).replace "\r" "\n").splitOn "\n"
  let commands := lines.filter (startsCommand ·)
  expect s!"gate 0 prints {name} safely"
    (out.exitCode == 1 && lines.contains "VERDICT: REJECTED (gate 0: provenance: I/O error)" &&
      commands.length ≤ 1 && lines.any (Workspace.has · shown) &&
      !lines.any (·.startsWith "::warning::"))
    s!"exit {out.exitCode}; output: {out.stdout}{out.stderr}"

def refused (name : String) (why : Option String) : CheckM Unit :=
  expect s!"gate 0 refuses {name}" why.isNone (why.getD "")

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let acme := root / "examples" / "acme"
  IO.FS.withTempDir fun tmp => do
    let ws := tmp / "workspace"
    for d in ["Models", "Plugins"] do CheatsRun.copyTree (acme / d) (ws / d)
    copyFile (acme / "lean-toolchain") (ws / "lean-toolchain")
    let captured ← capturedInputs root ws
    expect "provenance captures model modules and corpus data apart, with the corpus bytes it read"
      captured.isNone (captured.getD "")
    copyFile (acme / casePath) (ws / casePath)

    let count := tmp / "sha256sum.runs"
    let path ← countingSha tmp count
    let nFiles := (← Accept.modelFiles ws).size
    let (out, runs) ← countedGate root path count #["extract", "digest", "--workspace", ws.toString,
      "--plugin", "ToyRequire"]
    -- One run hashes core's files, one the model files, one the four fixed texts and one the list.
    expect s!"extract digest hashes the {nFiles} model files with one sha256sum"
      (out.exitCode == 0 && runs == 4 && nFiles > 4)
      s!"exit {out.exitCode}, {runs} sha256sum runs; output: {out.stdout}{out.stderr}"

    for (name, file, shown) in [
        ("a newline in a model's name", "x\n::warning::forged.lean", "x\\u{000A}::warning::forged.lean"),
        ("a % in a model's name", "x%0A.lean", "x%")] do
      IO.FS.writeBinFile (ws / "Models" / file) (ByteArray.mk #[0xff])
      hostile root ws name shown
      IO.FS.removeFile (ws / "Models" / file)
    -- The name is not UTF-8, so Lean looks for a file named with U+FFFD, and the error says it is
    -- missing.
    let raw := "\"$1/$(printf 'y\\n::error::forged\\377.lean')\""
    sh "bash" #["-c", s!"touch {raw}", "_", (ws / "Models").toString]
    hostile root ws "a name that is not UTF-8" "y\\u{000A}::error::forged\\u{FFFD}.lean"
    sh "bash" #["-c", s!"rm -- {raw}", "_", (ws / "Models").toString]

    sh "mkfifo" #[(ws / corpus / "cases" / "pipe").toString]
    refused "a FIFO" (← refusal root ws s!"{corpus}/cases/pipe is neither a regular file nor a directory" ": I/O error")
    IO.FS.removeFile (ws / corpus / "cases" / "pipe")

    IO.FS.writeBinFile (ws / corpus / "cases" / "octet") (ByteArray.mk #[0xff])
    refused "a non-UTF-8 file" (← refusal root ws s!"{corpus}/cases/octet" ": I/O error")
    IO.FS.removeFile (ws / corpus / "cases" / "octet")

    sh "ln" #["-s", "deps", (ws / corpus / "cases" / "link").toString]
    refused s!"the symlinked file {corpus}/cases/link"
      (← refusal root ws s!"{corpus}/cases/link is neither a regular file nor a directory" ": I/O error")
    IO.FS.removeFile (ws / corpus / "cases" / "link")

    IO.FS.rename (ws / corpus) (ws / "data")
    sh "ln" #["-s", "../../data", (ws / corpus).toString]
    refused s!"the symlinked directory {corpus}"
      (← refusal root ws s!"{corpus} is neither a regular file nor a directory" ": I/O error")
    IO.FS.removeFile (ws / corpus)
    IO.FS.rename (ws / "data") (ws / corpus)

    IO.FS.rename (ws / "Models") (ws / "modules")
    sh "ln" #["-s", "modules", (ws / "Models").toString]
    refused "a symlinked Models" (← refusal root ws "Models is not a directory" ": I/O error")
    IO.FS.removeFile (ws / "Models")
    sh "ln" #["-s", "absent", (ws / "Models").toString]
    refused "a dangling Models" (← refusal root ws "Models is not a directory" ": I/O error")


@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.ModelFiles
