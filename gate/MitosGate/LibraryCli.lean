import MitosGate.LibraryLint
import MitosGate.Lint
import MitosGate.Util

namespace MitosGate.LibraryCli

open Lean LibraryLint

def pinScript : System.FilePath := "gate" / "LibraryPin.lean"

/-- The pin as the clean process prints it. -/
def cleanPin : IO (Except String String) := do
  let out ← runOutput "lake" #["env", "lean", "--run", pinScript.toString, "."]
  if out.exitCode != 0 then
    return .error s!"the clean process exited with {out.exitCode}: {trim (out.stdout ++ out.stderr)}"
  return .ok out.stdout

def summary (pin : Pin) : String :=
  let n (p : String) := (pin.withPrefix p).size
  let onToolchain := (pin.withPrefix "hook toolchain ").size
  s!"pin: {n "attr "} toolchain attributes, {n "option "} options, {n "derive "} derived classes; " ++
    s!"{n "hook "} hooks, {onToolchain} on toolchain kinds"

def write : IO UInt32 := do
  match ← cleanPin with
  | .error e => IO.println (ciLine s!"libraries: {e}"); return 1
  | .ok text =>
    IO.FS.writeFile pinFile text
    IO.println (ciLine s!"wrote {pinFile}")
    IO.println (ciLine (summary (Pin.parse text)))
    return 0

/-- The pin's lines that depend only on the environments, as this process computes them. The gate
loads them with gate 1's own loader, so a library entry that leaked into gate 1's tables shows. -/
def leakProblems (pin : Pin) : IO (List String) := do
  let base ← Lint.syntaxEnv
  let lib ← load libImports
  let here ← localLines ⟨base, lib⟩
  let kinds := #["modules ", "base-kinds ", "base-tokens ", "hook "]
  let pinned := pin.lines.filter fun l => kinds.any fun k => l.startsWith k
  return (diffLines pinned.toList here.toList).map
    fun l => s!"this process differs from the clean one: {l}"

def check : IO UInt32 := do
  let mut problems : List String := []
  let committed ← IO.FS.readFile pinFile
  match ← cleanPin with
  | .error e => problems := [e]
  | .ok text =>
    unless text == committed do
      for l in diffLines (Pin.parse committed).lines.toList (Pin.parse text).lines.toList do
        IO.println (ciLine l)
      problems := problems ++
        [s!"{pinFile} is not what the built packages give: run `lake exe mitos-gate libraries --write`"]
  let pin := Pin.parse committed
  IO.println (ciLine (summary pin))
  let prelude ← IO.FS.readFile Imports.preludeFile
  unless prelude == LibraryPolicy.preludeText do
    problems := problems ++
      [s!"{Imports.preludeFile} is not the policy's prelude text (LibraryPolicy.preludeText)"]
  problems := problems ++ (← leakProblems pin) ++ policyProblems LibraryPolicy.hooks pin
  let own ← Tables.read (← Lint.syntaxEnv)
  IO.println (ciLine (s!"this process: {own.attrs.size} attributes, {own.options.size} options, " ++
    s!"{own.derive.size} derived classes (the pin holds the clean process's)"))
  for p in problems do IO.println (ciLine p)
  if problems.isEmpty then
    IO.println "libraries: OK"
    return 0
  IO.println s!"libraries: {problems.length} problem(s)"
  return 1

def cli (args : List String) (usage : String) : IO UInt32 := do
  match args with
  | ["--write"] => write
  | ["--check"] => check
  | _ => IO.eprintln usage; return 2

end MitosGate.LibraryCli
