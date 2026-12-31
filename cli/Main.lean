module

public import Cli.Commands.Ask
public import Cli.Commands.Rules
public import Cli.Commands.Run
public import Cli.Commands.Show
public import Cli.Commands.Trial
public import Cli.Setup

public section

open Cli Commands

def usage : String := "mitos: follow the links of a project, and say when some may be missing

  mitos checks [<file>...] [--base <branch>] [--json] [--all]
      The checks that the given files can affect. Without files: all that changed since the main branch.
  mitos run ['<command>'...] [--base <branch>] [--wait <minutes>]
      Run all that `mitos checks` lists, or these commands, one at a time from the root of the repository. It shows one
      line for a pass, and for a failure the first errors and where the whole log is. What passed on these exact files
      is not run again. The run goes on without this command: after 9 minutes it stops waiting, and the same command
      again waits for the rest. `mitos run --stop` ends the run.
  mitos run --before '<command>' [--base <branch>] [--wait <minutes>]
      Whether a check also fails without the change. It runs in a copy of the files from where the change began.
  mitos setup [--use go|typescript|javascript|lean] [--force]
      Draft mitos.toml for the languages that are here, so --use is seldom needed. For Lean also with the checks of CI, and install the skills for
      agents. It never replaces a mitos.toml.
  mitos doctor
      What the tool cannot read here, which programs it misses, and which Lean files no check builds.

  mitos uses <name>... [--signature] [--in <folder>] [--use grpc] [--json] [--all]
      All that use it directly, in the project or in one folder or file. Ask this before you change it. A function of Go that uses
      it twice has one line, the first. With --signature: all that has to change with its signature, so also who uses the other
      functions and methods that need the same one.
      It is short for `mitos ask <name> --back --direct`. `missing: none` is then said of these uses and of this folder.
  mitos ask <name>... [--back] [--direct] [--in <folder>] [--use grpc] [--json] [--all]
      What a function, an operation or another named thing reaches. With --back: what reaches it.
      --direct stops after one step. --in shows only what is in a folder.
      The end of a name is enough, such as Server.Get, and several names are answered one after the other. The wiring is in mitos.toml, or --use names one:
      `grpc`, `go`, `typescript` and `javascript` are the same one, with or without gRPC. `lean` is for Lean.
  mitos ask <name>... --to <name> [--use grpc] [--json]
      Whether the first leads to the second, with each step of the surest way. It says `no` only if no link can be missing, and what
      that rests on, such as `no, unless …`. Else it says `not known`.
      A name with a * stands for all that it fits, also in a file that cannot be read.
  mitos show <name>... | <file>:<line>... [--all]
      The whole code of a function, a type or a constant, with its comment and line numbers, also from a file that does not compile.
      The end of a name is enough. With a line: the declaration around it. More than 400 lines are cut, and --all shows them.
  mitos rules [--use grpc] [--all]
      Whether the [[rule]] rows of mitos.toml hold.

  mitos trial [check <folder or file> [--run]]
      How to report a wrong answer with a small made-up project, and not with your code. `check` refuses each word that is not
      public and shows the commands. With --run it runs them, and prints the text to share. It sends nothing.

`run` exits 0 when all passed, 1 when one failed, and 3 when that is not known yet, when more checks can be needed, or when no
check builds or reads what changed.
`uses` and `ask` exit 0 for each answer and 1 on an error. The line `missing` says if a name can be missing, `wrong` how many of the names only fit.
`checks` exits 0 when the answer is complete, 3 when it is open, and 1 on an error.
`rules` exits 0 when all hold, 3 when one is not known, and 1 when one is broken or on an error."

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "checks" :: as => checks as
    | "ask" :: as => askNamed as
    | "uses" :: as => askNamed ("--back" :: "--direct" :: as)
    | "rules" :: as => rules as
    | "show" :: as => showNamed as
    | "run" :: as => run as
    | "trial" :: as => trial as
    | ["run-worker", dir] => work (← root) dir
    | "setup" :: as =>
      let o ← options ["--use", "--force"] as {}
      unless o.names.isEmpty do throw (.userError s!"setup takes no name. A language stands after --use")
      setup (← root) o.force o.use; discard <| doctor (← root); return 0
    | ["doctor"] => doctor (← root)
    | ["--help"] | ["help"] | [] => IO.println usage; return 0
    | _ => IO.eprintln usage; return 1
  catch e => IO.eprintln s!"mitos: {e}"; return 1
