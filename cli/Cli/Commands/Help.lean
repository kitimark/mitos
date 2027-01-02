module

public import Cli.Near
meta import Cli.Near

public section

/-!
# What `--help` says, and what a slip of the pen gets

This is the one place where the commands and their options are written. An option that no text here names is unknown to the program.
-/

namespace Cli.Commands

structure Command where
  name : String
  /-- What to type, and what it does. -/
  rows : List (String × String)

def commands : List Command := [
  { name := "show", rows := [("mitos show <name>... | <file>:<line>... | <file> | - [--max <lines>] [--in <folder>]... [--lang go|typescript|lean|c] [--all]",
"      The whole code of a function, a type or a constant, with its comment and line numbers. It needs no build. Several names are one call.
      The end of a name is enough, and a slip of the pen finds the nearest one. With a line: the declaration around it, and with 10-40 all that
      has one of these lines. A short file is shown whole. `-` reads names or lines from standard input.
      Of what does not fit in 400 lines, or in --max, the last line says how to get the rest.")] },
  { name := "outline", rows := [("mitos outline <file or folder>... | <file>:<function> [-o name|line|json] [--max <lines>] [--lang go|typescript|lean|c] [--all]",
"      What is in a file: each declaration with its lines, its signature and the first line of its comment, and no code. If you know the name, `show` is
      one call less. What does not fit in 400 lines is named with its size. --all also has members, tests and what has no name.
      With a function of a file: the functions right inside of it, in TypeScript and Go. So a file that is one long function opens too.")] },
  { name := "at", rows := [("mitos at [<file>:<line>... | <file>] [-o name|line|json] [--lang go|typescript|lean|c]",
"      The declaration around each of these lines, once, with the lines. Without any it reads standard input: rg -n word | mitos at
      rg writes no file name if it got one file: rg -n word a.go | mitos at a.go")] },
  { name := "uses", rows := [("mitos uses <name>... [--signature] [--in <folder>]... [--lang go|typescript|lean|c] [-o name|line|json] [--use grpc] [--json] [--all]",
"      All that use it directly, in the project or in the folders and files after each --in, with the line of each. Ask this before you change it.
      With --signature: all that has to change with its signature, so also who uses the other functions and methods that need the same one.
      --json has more, and with --all each step and each file too. `missing: none` means that no use is missing, so a search for the word adds nothing. A name can also be a place, a.go:12.
      It reads only the language that declares the name. --lang says which one.
      -o name and -o line (file:line:text) are for other programs: what can be missing is on standard error.")] },
  { name := "ask", rows := [("mitos ask <name>... [--back] [--direct [--signature]] [--in <folder>]... [--lang go|typescript|lean|c] [--use grpc] [--json] [--all]",
"      What a function, an operation or another named thing reaches, step by step. With --back: what reaches it.
      What it comes to only if a library runs what it was given stands apart: ten names at most, or how many there are. --all lists them.
      --direct stops after one step. --in shows only what is in a folder or file, and several show what is in any of them.
      If neither mitos.toml nor --use says what to read, it takes the languages that are here and says which. For --use, `grpc`, `go`, `typescript` and
      `javascript` are the same one, with or without gRPC. `lean` is for Lean."),
    ("mitos ask <name>... --to <name> [--use grpc] [--json]",
"      Whether the first leads to the second, with each step of the surest way. It says `no` only if no link can be missing, and what
      that rests on, such as `no, unless …`. Else it says `not known`.
      A name with a * stands for all that it fits, also in a file that cannot be read.")] },
  { name := "impact", rows := [("mitos impact [<range of Git>] [--json] [--all]",
"      What a change touches, and what has to be built or run again: theorems, tests, programs and checks. Without a range: what is not committed.
      It says what it does not know, and never that a test can be left out.")] },
  { name := "unused", rows := [("mitos unused <folder or file>... [--from <name>]... [--lang go|typescript|lean|c] [--json] [--all]",
"      The names that nobody was found to come to, from each main, test, theorem and exported name of Go, or from the names after --from. That can be a
      pattern, such as 'Cli.*_complete'. In Lean a theorem with a doc comment is then used too, and --all names those. The other theorems, and what only a #guard uses, stand apart. It is no proof:
      it says what it cannot see. An experiment.")] },
  { name := "checks", rows := [("mitos checks [<file>...] [--base <branch>] [--json] [--all]",
"      The checks that the given files can affect. Without files: all that changed since the main branch.")] },
  { name := "run", rows := [("mitos run ['<command>'...] [--base <branch>] [--wait <minutes>]",
"      Run all that `mitos checks` lists, or these commands, one at a time from the root of the repository. It shows one
      line for a pass, and for a failure the first errors and where the whole log is. What passed on these exact files
      is not run again. The run goes on without this command: after 9 minutes it stops waiting, and the same command
      again waits for the rest."),
    ("mitos run --stop",
"      End the run."),
    ("mitos run --before '<command>' [--base <branch>] [--wait <minutes>]",
"      Whether a check also fails without the change. It runs in a copy of the files from where the change began.")] },
  { name := "rules", rows := [("mitos rules [--use grpc] [--all]",
"      Whether the [[rule]] rows of mitos.toml hold.")] },
  { name := "setup", rows := [("mitos setup [--use go|typescript|javascript|lean] [--agents] [--force]",
"      Draft mitos.toml for the languages that are here, so --use is seldom needed. For Lean also with the checks of CI, and install the skills for
      agents. It never replaces a mitos.toml. An agent seldom uses what nobody tells it of: --agents adds a few lines to
      CLAUDE.md and AGENTS.md, at the end.")] },
  { name := "doctor", rows := [("mitos doctor",
"      What the tool cannot read here, which programs it misses, and which Lean files no check builds.")] },
  { name := "trial", rows := [("mitos trial [check <folder or file> [--run]]",
"      How to report a wrong answer with a small made-up project, and not with your code. `check` refuses each word that is not
      public and shows the commands. With --run it runs them, and prints the text to share. It sends nothing.
      `mitos trial` alone says how to make one.")] }]

/-- What the exit codes of these commands say. -/
def exits : List (List String × String) := [
  (["run"],
"`run` exits 0 when all passed, 1 when one failed, and 3 when that is not known yet, when more checks can be needed, or when no
check builds or reads what changed."),
  (["uses", "ask"],
"`uses` and `ask` exit 0 for each answer in text and 1 on an error. The line `missing` says if a name can be missing, `wrong` how many of the names only fit."),
  (["uses", "outline", "at"],
"With `-o name` and `-o line` they exit 3 if something can be missing, and standard error says what."),
  (["checks"],
"`checks` exits 0 when the answer is complete, 3 when it is open, and 1 on an error."),
  (["rules"],
"`rules` exits 0 when all hold, 3 when one is not known, and 1 when one is broken or on an error.")]

private def text (cs : List Command) : String :=
  let rows := cs.map fun c => "\n".intercalate (c.rows.map fun (type, does) => s!"  {type}\n{does}")
  let ends := (exits.filter fun e => cs.any fun c => e.1.contains c.name).map (·.2)
  "\n\n".intercalate (rows ++ if ends.isEmpty then [] else ["\n".intercalate ends])

/-- All commands. -/
def usage : String := choice ++ "\n\n" ++ text commands

where choice := "mitos: read code by its names, follow its links, and say when some may be missing

Which command:
  You know a name            mitos show <name>...          not `outline` first, and not a range of lines
  You know only the file     mitos outline <file>
  You have lines of rg       rg -n word | mitos at         also for who prints a message, then `mitos ask <name> --back`
  You change a name          mitos uses <name>             and --signature if its type changes
  What leads where           mitos ask <name> [--back]     or `ask A --to B`
  You changed code           mitos impact                  then `mitos run` for the checks"

def Command.help (c : Command) : String := text [c]

/-- The options that its text names. -/
def Command.options (c : Command) : List String :=
  (c.rows.flatMap fun (type, _) => (type.map fun ch => if "[]|".contains ch then ' ' else ch).splitOn " ").filter (fun w => w.startsWith "--" || w == "-o") |>.eraseDups

def isHelp (word : String) : Bool := ["--help", "-h"].contains word

/-- The nearest of these words: one that starts so, or that is a letter or two away. One that is only
two away has to start with the same letter. Dashes and what follows a `=` do not count. -/
def nearest (asked : String) (there : List String) : Option String :=
  let bare (s : String) := ((s.dropWhile '-').copy.splitOn "=").headD "" |>.toLower
  let far (s : String) := edits (bare asked).toList (bare s).toList
  let first (s : String) := (bare s).toList.head?
  let near := there.filter fun s => (bare s).startsWith (bare asked) || far s ≤ 1 || far s == 2 && first s == first asked
  (near.mergeSort fun a b => far a ≤ far b).head?

/-- It never sends anybody to a word that the program does not have. -/
theorem nearest_mem {asked : String} {there : List String} {s : String} (h : nearest asked there = some s) : s ∈ there :=
  (List.mem_filter.1 (List.mem_mergeSort.1 (List.mem_of_head? h))).1

/-- One line: the nearest word, or all of them if none is near. -/
def unknown (what asked has : String) (there : List String) : String :=
  s!"unknown {what} {asked}. " ++ match nearest asked there with
    | some s => s!"Did you mean {s}?"
    | none => if there.isEmpty then s!"{has} none" else s!"{has} {", ".intercalate there}"

def unknownCommand (asked : String) : String := unknown "command" asked "There are" (commands.map (·.name))

def unknownOption (command asked : String) : String :=
  unknown "option" asked s!"`mitos {command}` has" (((commands.find? (·.name == command)).map (·.options)).getD [])

private def optionsOf (name : String) := ((commands.find? (·.name == name)).map (·.options)).getD []
#guard commands.all fun c => c.rows.all (·.1.startsWith s!"mitos {c.name}") && exits.all (·.1.all (commands.map (·.name)).contains)
#guard optionsOf "uses" == ["--signature", "--in", "--lang", "-o", "--use", "--json", "--all"] && optionsOf "run" == ["--base", "--wait", "--stop", "--before"] && optionsOf "doctor" == []
#guard nearest "user" (commands.map (·.name)) == some "uses" && nearest "check" (commands.map (·.name)) == some "checks" && nearest "callers" (commands.map (·.name)) == none
#guard nearest "--sig" (optionsOf "uses") == some "--signature" && nearest "-in" (optionsOf "uses") == some "--in" && nearest "--in=a" (optionsOf "uses") == some "--in"
#guard nearest "--bakc" (optionsOf "ask") == some "--back" && nearest "--base" (optionsOf "uses") == none
#guard unknownOption "uses" "--folder" == "unknown option --folder. `mitos uses` has --signature, --in, --lang, -o, --use, --json, --all"

end Cli.Commands
