module

public import Cli.Lake
meta import Cli.Repo

public section

/-!
# The commands of Lake, and the programs built by it, on one line

`Cli.Scripts` finds these lines in the files of CI. That is the second look at the table of checks: a command that the
table lacks opens every answer.
-/

namespace Cli

/-- A `lake` command without its flags. -/
structure Command where
  dir : String
  verb : String
  args : List String
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

def Command.show (c : Command) : String :=
  " ".intercalate (["lake"] ++ (if c.dir == "" then [] else ["--dir", c.dir]) ++ c.verb :: c.args)

/-- The commands of Lake that can fail because of the code. `lake env lean A.lean` is one too. -/
private def verbs : List String := ["build", "query", "check-build", "test", "check-test", "lint", "check-lint", "exe", "exec", "check", "comparator", "shake", "lean", "run", "script"]

/-- Those that check nothing of it. Any other word after `lake` is one that nobody knows here. -/
def idleVerbs : List String := ["new", "init", "update", "upgrade", "resolve-deps", "pack", "unpack", "upload", "cache", "setup-file", "query-kind", "clean", "scripts", "serve",
  "translate-config", "reservoir-config", "version-tags", "self-check", "help"]

/-- The options of Lake whose value is the next word, but for `--dir`. -/
def valued : List String := ["-K", "-f", "-o", "--file", "--packages", "--fail-level", "--log-level", "--package", "--checks", "--linters", "--lint-only", "--only", "--config",
  "--from-export", "--challenge-from-export", "--solution-from-export"]

private def word (s : String) : String :=
  (s.dropWhile fun (c : Char) => "\"'`(".toList.contains c).dropEndWhile (fun (c : Char) => "\"'`),;.".toList.contains c) |>.copy

private def isName (s : String) : Bool :=
  s != "" && s.all fun (c : Char) => c.isAlphanum || "_-+./:@«»".toList.contains c

private partial def ofWords (dir : String) : List String → Option Command
  | "--dir" :: d :: ws | "-d" :: d :: ws => ofWords (clean (word d)) ws
  | w :: ws =>
    if w.startsWith "-" then ofWords dir (if valued.contains w then ws.drop 1 else ws) else
    let v := word w
    let args := ws.takeWhile (fun w => !["|", "||", "&&", ";", ">", ">>", "2>", "2>>", "&>", "<", "\\", "--", "--record-dir"].contains w)
    -- A name in a variable stays, so that nobody takes the command for one without a name.
    let plain (args : List String) := ((noOptions args).map word).filter fun a => isName a || a.contains '$' && a != "${{" && !a.contains '>'
    let files := (args.map word).filter fun a => isName a && a.endsWith ".lean"
    -- `lake env` starts any program. What `lean` gets says which file it compiles.
    if v == "env" then if ((args.map word).find? (!·.startsWith "-")) == some "lean" then some ⟨dir, "env", "lean" :: files⟩ else none
    else if v == "lean" then some ⟨dir, v, files⟩
    else if !verbs.contains v then none
    -- `exec` is another name for `exe`, and `run` for `script run`.
    else if v == "exe" || v == "exec" then some ⟨dir, "exe", (plain args).take 1⟩
    else if v == "run" then some ⟨dir, "run", (plain args).take 1⟩
    else if v == "script" then if (plain args).head? == some "run" then some ⟨dir, "run", ((plain args).drop 1).take 1⟩ else none
    -- Only the program matters after `exe`. The rest belongs to the program.
    else some ⟨dir, v, if ["build", "query", "lint", "shake"].contains v then plain args else []⟩
  | [] => none
where
  noOptions : List String → List String
    | [] => []
    | [a] => if a.startsWith "-" then [] else [a]
    | a :: b :: ws => if valued.contains a then noOptions ws else if a.startsWith "-" then noOptions (b :: ws) else a :: noOptions (b :: ws)

/-- A program that Lake built and CI starts by its path, as in `run/.lake/build/bin/mitos scan`. -/
private def ofPath (w : String) : Option Command :=
  match (word w).splitOn ".lake/build/bin/" with
  | [dir, exe] =>
    -- A variable before the path, such as `$PWD/`, stands for the root, and so does `$(pwd)/`.
    let dir := clean ("/".intercalate ((dir.splitOn "/").filter fun d => d == "." || d == ".." || isName d))
    if isName exe && !exe.contains '/' then some ⟨dir, "exe", [exe]⟩ else none
  | _ => none

/-- Every `lake` command on a line. `cd x &&` before it names its folder. -/
def commandsOf (line : String) : List Command :=
  let rec go (dir : String) : List String → List Command
    | [] => []
    | [a] => (ofPath a).toList
    | a :: b :: ws =>
      if word a == "cd" then go (clean (word b)) ws
      else if word a == "lake" then (ofWords dir (b :: ws)).toList ++ go dir (b :: ws)
      else (ofPath a).toList ++ go dir (b :: ws)
  let line := line.trimAsciiStart.copy
  let label := ["#", "name:", "- name:", "description:"].any fun (p : String) => line.startsWith p
  -- A sign that ends a command needs no blank around it.
  let line := ((line.replace "&&" " && ").replace "|" " | ").replace ";" " ; "
  if label then [] else go "" ((line.splitOn " ").filter (· != ""))

#guard commandsOf "- run: cd core && lake check" == [⟨"core", "check", []⟩]
#guard commandsOf "  lake --dir eval/score exe mitos-score --all eval/fixtures > x" == [⟨"eval/score", "exe", ["mitos-score"]⟩]
#guard commandsOf "step \"run it (lake test)\" lake test -- --jobs 2" == [⟨"", "test", []⟩, ⟨"", "test", []⟩]
#guard commandsOf "lake build --wfail \"${targets[@]}\" 2> $X" == [⟨"", "build", ["${targets[@]}"]⟩]
#guard commandsOf "# lake build" == []
#guard commandsOf "run/.lake/build/bin/mitos scan --repos x" == [⟨"run", "exe", ["mitos"]⟩]
#guard commandsOf "\"$PWD/.lake/build/bin/mitos-gate\" cheats" == [⟨"", "exe", ["mitos-gate"]⟩]
#guard commandsOf "gate=$(pwd)/.lake/build/bin/mitos-gate" == [⟨"", "exe", ["mitos-gate"]⟩]
#guard commandsOf "- name: lake test runs here" == []
#guard commandsOf "lake exec m a && lake -K x=y build --log-level error A" == [⟨"", "exe", ["m"]⟩, ⟨"", "build", ["A"]⟩]
#guard commandsOf "lake env lean --run a/B.lean x; lake env printenv; lake lean B.lean -- -q" == [⟨"", "env", ["lean", "a/B.lean"]⟩, ⟨"", "lean", ["B.lean"]⟩]
#guard commandsOf "lake build A&&./t.sh;lake build B|cat" == [⟨"", "build", ["A"]⟩, ⟨"", "build", ["B"]⟩]
#guard commandsOf "lake run t && lake script run t && lake script list && lake update" == [⟨"", "run", ["t"]⟩, ⟨"", "run", ["t"]⟩]

structure Use where
  command : Command
  file : String
  line : Nat
  deriving Inhabited

/-- Which names of targets a command builds. -/
def Command.targets (c : Command) : List String :=
  match c.verb with
  | "test" | "check-test" => ["@test"]
  -- The arguments are modules for the linter that comes with Lean.
  | "lint" | "check-lint" => "@lint" :: c.args
  | "exe" => if c.args.isEmpty then ["a program that only CI knows"] else c.args
  | "env" => c.args.drop 1
  | "lean" => c.args
  -- What a script of a lakefile builds is only in its code.
  | "run" => c.args.map ("the script " ++ ·)
  | _ => if c.args.isEmpty then ["@default"] else c.args

end Cli
