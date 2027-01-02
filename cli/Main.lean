module

public import Cli.Commands.Ask
public import Cli.Commands.At
public import Cli.Commands.Rules
public import Cli.Commands.Run
public import Cli.Commands.Show
public import Cli.Commands.Trial
public import Cli.Commands.Impact
public import Cli.Commands.Unused
public import Cli.Setup

public section

open Cli Commands

def answer (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--help"] | ["-h"] | ["help"] | [] => IO.println usage; return 0
    | ["run-worker", dir] => work (← root) dir
    | name :: as =>
      let some c := commands.find? (·.name == name) | throw (.userError (unknownCommand name))
      if as.any isHelp then IO.println c.help; return 0
      match name with
      | "checks" => checks as
      | "ask" | "uses" => askNamed name as
      | "show" => showNamed as
      | "outline" => outline as
      | "at" => atLines as
      | "rules" => rules as
      | "impact" => impact as
      | "unused" => unused as
      | "run" => run as
      | "trial" => trial as
      | "setup" =>
        let o ← options name as
        unless o.names.isEmpty do throw (.userError s!"setup takes no name. A language stands after --use")
        setup (← root) o.force o.use; tell (← root) o.agents; discard <| doctor (← root); return 0
      | "doctor" =>
        unless (← options name as).names.isEmpty do throw (.userError "doctor takes no name")
        doctor (← root)
      | _ => throw (.userError s!"nothing runs {name}")
  catch e => IO.eprintln s!"mitos: {e}"; return 1

def main (args : List String) : IO UInt32 := do
  let code ← answer args
  (← IO.getStdout).flush; (← IO.getStderr).flush
  -- A walk that nobody waits for any more can still run, and Lean would wait for its thread.
  IO.Process.exit code.toUInt8
