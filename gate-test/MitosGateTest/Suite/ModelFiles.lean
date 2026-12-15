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
it read and not what the file holds later, and `mitos-gate accept` refuses at gate 0 a file the
lock does not list, a lock line with no file, a FIFO, a non-UTF-8 file, a symlinked file or corpus
directory, and a symlinked or dangling `Models`. `mitos-gate lock-models` writes an empty lock
when `Models` is absent. With a `sha256sum` on `PATH` that counts its runs, gate 0 and
`lock-models` each hash all the model files with one process (#1165), and `lock-models` writes the
example's `models.lock` byte for byte.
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

/-- Run `mitos-gate lock-models` on the workspace, and fail when it does not exit 0. -/
def lockModels (root ws : FilePath) : IO Unit := do
  let out ← Workspace.runGate root #["lock-models", "--workspace", ws.toString] (some root)
    (timeoutMs := some gateTimeoutMs)
  unless out.exitCode == 0 do
    throw <| IO.userError s!"lock-models failed (exit {out.exitCode}): {out.stdout}{out.stderr}"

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

def refused (name : String) (why : Option String) : CheckM Unit :=
  expect s!"gate 0 refuses {name}" why.isNone (why.getD "")

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let acme := root / "examples" / "acme"
  IO.FS.withTempDir fun tmp => do
    let ws := tmp / "workspace"
    for d in ["Models", "Plugins"] do CheatsRun.copyTree (acme / d) (ws / d)
    for f in ["models.lock", "lean-toolchain"] do copyFile (acme / f) (ws / f)
    let captured ← capturedInputs root ws
    expect "provenance captures model modules and corpus data apart, with the corpus bytes it read"
      captured.isNone (captured.getD "")
    copyFile (acme / casePath) (ws / casePath)

    let count := tmp / "sha256sum.runs"
    let path ← countingSha tmp count
    let nFiles := (← Accept.modelFiles ws).size
    let (lk, lkRuns) ← countedGate root path count #["lock-models", "--workspace", ws.toString]
    let same := (← IO.FS.readBinFile (ws / "models.lock")).data == (← IO.FS.readBinFile (acme / "models.lock")).data
    expect s!"lock-models hashes the {nFiles} model files with one sha256sum and writes the example's models.lock"
      (lk.exitCode == 0 && lkRuns == 1 && same && nFiles > 1)
      s!"exit {lk.exitCode}, {lkRuns} sha256sum runs, same lock: {same}"
    IO.FS.writeFile (ws / extra) "fixture\n"
    let (acc, accRuns) ← countedGate root path count #["accept", "--workspace", ws.toString,
      "--plugin", "ToyRequire", "--model", "Models.ToyRequire.model"]
    expect s!"gate 0 hashes the {nFiles + 1} model files with one sha256sum"
      (acc.exitCode == 1 && accRuns == 1)
      s!"exit {acc.exitCode}, {accRuns} sha256sum runs; output: {acc.stdout}{acc.stderr}"

    refused s!"{extra}, which models.lock does not list" (← refusal root ws s!"{extra} is not in models.lock")
    lockModels root ws
    IO.FS.removeFile (ws / extra)
    refused s!"the models.lock line for {extra}, which is not a file"
      (← refusal root ws s!"models.lock lists {extra}, which is not a file under Models/")
    copyFile (acme / "models.lock") (ws / "models.lock")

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

    IO.FS.removeFile (ws / "Models")
    lockModels root ws
    let lock := ws / "models.lock"
    let empty ← if ← lock.pathExists then pure (← IO.FS.readBinFile lock).isEmpty else pure false
    expect "lock-models writes an empty models.lock when Models is absent" empty

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.ModelFiles
