module

public import Cli.Lake
meta import Cli.Repo

public section

/-!
# The commands of Lake, and the programs built by it, that CI runs

This is a plain text scan of `.github/`. It is the second look at the table of checks: a command that the
table lacks opens every answer.
-/

set_option autoImplicit false

namespace Cli

/-- A `lake` command without its flags. -/
structure Command where
  dir : String
  verb : String
  args : List String
  deriving BEq, Repr, Inhabited

def Command.show (c : Command) : String :=
  " ".intercalate (["lake"] ++ (if c.dir == "" then [] else ["--dir", c.dir]) ++ c.verb :: c.args)

private def verbs : List String := ["build", "test", "exe", "check", "check-test", "lint", "comparator"]

private def word (s : String) : String :=
  (s.dropWhile fun (c : Char) => "\"'`(".toList.contains c).dropEndWhile (fun (c : Char) => "\"'`),;.".toList.contains c) |>.copy

private def isName (s : String) : Bool :=
  s != "" && s.all fun (c : Char) => c.isAlphanum || "_-+./:@«»".toList.contains c

private partial def ofWords (dir : String) : List String → Option Command
  | "--dir" :: d :: ws | "-d" :: d :: ws => ofWords (clean (word d)) ws
  | w :: ws =>
    if w.startsWith "-" then ofWords dir ws else
    let v := word w
    if !verbs.contains v then none else
    let args := ws.takeWhile (fun w => !["|", "||", "&&", ";", ">", "\\", "--", "--record-dir"].contains w)
    let args := (args.filter (!·.startsWith "-")).map word |>.filter isName
    -- Only the program matters after `exe`. The rest belongs to the program.
    some ⟨dir, v, if v == "exe" then args.take 1 else if v == "build" then args else []⟩
  | [] => none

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
  if label then [] else go "" ((line.splitOn " ").filter (· != ""))

#guard commandsOf "- run: cd core && lake check" == [⟨"core", "check", []⟩]
#guard commandsOf "  lake --dir eval/score exe mitos-score --all eval/fixtures > x" == [⟨"eval/score", "exe", ["mitos-score"]⟩]
#guard commandsOf "step \"run it (lake test)\" lake test -- --jobs 2" == [⟨"", "test", []⟩, ⟨"", "test", []⟩]
#guard commandsOf "lake build --wfail \"${targets[@]}\"" == [⟨"", "build", []⟩]
#guard commandsOf "# lake build" == []
#guard commandsOf "run/.lake/build/bin/mitos scan --repos x" == [⟨"run", "exe", ["mitos"]⟩]
#guard commandsOf "\"$PWD/.lake/build/bin/mitos-gate\" cheats" == [⟨"", "exe", ["mitos-gate"]⟩]
#guard commandsOf "gate=$(pwd)/.lake/build/bin/mitos-gate" == [⟨"", "exe", ["mitos-gate"]⟩]
#guard commandsOf "- name: lake test runs here" == []

structure Use where
  command : Command
  file : String
  line : Nat
  deriving Inhabited

/-- Tests of the CI scripts are left out, since their commands are made up. The usual action for Lean projects,
`leanprover/lean-action`, builds the root package and runs its tests without a `lake` command in the file. -/
def scanCi (root : String) (files : List String) (packages : List Package) : IO (List Use) := do
  let fs := files.filter fun f => f.startsWith ".github/" && (f.splitOn ".test.").length == 1 &&
    [".yml", ".yaml", ".sh"].any fun (e : String) => f.endsWith e
  let mut out := []
  for f in fs do
    let mut n := 0
    for l in (← IO.FS.readFile s!"{root}/{f}").splitOn "\n" do
      n := n + 1
      out := out ++ (commandsOf l).map (⟨·, f, n⟩)
      if (l.splitOn "leanprover/lean-action").length > 1 && !l.trimAsciiStart.startsWith "#" then
        let tested := packages.any fun p => p.dir == "" && p.testDriver.isSome
        out := out ++ (["build"] ++ if tested then ["test"] else []).map fun v => ⟨⟨"", v, []⟩, f, n⟩
  return out

/-- Which names of targets a command builds. -/
def Command.targets (c : Command) : List String :=
  match c.verb with
  | "test" | "check-test" => ["@test"]
  | "exe" => c.args
  | _ => if c.args.isEmpty then ["@default"] else c.args

end Cli
