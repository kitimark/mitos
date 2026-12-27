module

public import Cli.Ci
public import Cli.Config

public section

/-!
# `mitos.toml`: the checks of a project

A person writes it, or `setup` drafts it from CI. It says what no build tool knows: when a check runs, and
which files it reads at run time.
-/

set_option autoImplicit false

namespace Cli

structure Check where
  run : String
  /-- When CI runs it, in the project's own words. -/
  when_ : String := ""
  /-- Whether some pull request runs it. The answer shows the others first, since nobody else will run them. -/
  pr : Bool := true
  /-- The folder of the Lake package. -/
  package : String := ""
  targets : List String := []
  /-- Patterns of files that it compiles though no target names them. -/
  builds : List String := []
  /-- Patterns of files that it reads as text. -/
  reads : List String := []
  /-- Other commands that this check stands for. -/
  also : List String := []
  deriving Inhabited

structure Table where
  checks : List Check := []
  /-- Patterns of files that need no check. -/
  skip : List String := []
  /-- CI commands that check nothing, such as one that only fills a cache. -/
  ignore : List String := []
  /-- Whether nobody has read it yet. A draft never gives a complete answer. -/
  draft : Bool := false
  deriving Inhabited

private def known : List Lean.Name := [`run, `when, `pr, `package, `targets, `builds, `reads, `also]

def Table.parse (text : String) : IO Table := do
  match ← parseToml "mitos.toml" text with
  | .error e => throw (.userError e)
  | .ok t =>
    for k in t.keys do
      unless ([`check, `skip, `ignore, `draft] ++ Config.keys).contains k do throw (.userError s!"mitos.toml: unknown key {k}")
    let checks ← (tables t `check).mapM fun x => do
      for k in x.keys do
        unless known.contains k do throw (.userError s!"mitos.toml: unknown key {k} in a check")
      let some run := str? x `run | throw (.userError "mitos.toml: a check has no `run`")
      let list k := (strs? x k).getD []
      -- What the command itself says is the default.
      let own := (commandsOf run).head?
      let package := (str? x `package).map clean |>.getD ((own.map (·.dir)).getD "")
      let targets := (strs? x `targets).getD ((own.map (·.targets)).getD [])
      return { run, when_ := (str? x `when).getD "", pr := !(x.find? `pr matches some (.boolean _ false)), package, targets, builds := list `builds, reads := list `reads, also := list `also }
    return { checks, skip := (strs? t `skip).getD [], ignore := (strs? t `ignore).getD []
             draft := t.find? `draft matches some (.boolean _ true) }

def Table.covers (t : Table) (c : Command) : Bool :=
  (t.ignore ++ t.checks.flatMap fun k => k.run :: k.also).any fun s => (commandsOf s).contains c

/-- The CI commands that the table does not know, each with the first place that runs it. -/
def Table.missing (t : Table) (uses : List Use) : List Use :=
  uses.foldl (init := []) (fun out u =>
    if t.covers u.command || out.any (·.command == u.command) then out else u :: out) |>.reverse

/-- One check for each command of CI, and a build for each package that CI does not name. -/
def Table.drafted (ps : List Package) (uses : List Use) : Table :=
  let fromCi := (({} : Table).missing uses).map fun u =>
    let where_ := ((uses.filter (·.command == u.command)).map fun u => (u.file.splitOn "/").getLast!).eraseDups
    { run := u.command.show, when_ := "CI: " ++ ", ".intercalate where_
      package := u.command.dir, targets := u.command.targets : Check }
  let others := ps.flatMap fun p =>
    let make (verb : String) : List Check :=
      let c : Command := ⟨p.dir, verb, []⟩
      if fromCi.any (·.run == c.show) then [] else
        [{ run := c.show, when_ := "no lake command in .github/ runs it", package := p.dir, targets := c.targets }]
    make "build" ++ if p.testDriver.isSome then make "test" else []
  { checks := fromCi ++ others, draft := true }

def Table.toToml (t : Table) : String :=
  let q (s : String) := Lake.Toml.ppString s
  let list (xs : List String) := "[" ++ ", ".intercalate (xs.map q) ++ "]"
  let head := "# The checks of this project, for `mitos checks`.\n#\n" ++
    "# run      the command, from the root of the repository. `lake --dir <package> build` already says\n" ++
    "#          which package and targets it builds. `package` and `targets` say it for other commands.\n" ++
    "# when     when CI runs it, in your words\n" ++
    "# pr       `pr = false` if no pull request runs it, such as a nightly check. It is then shown first\n" ++
    "# builds   patterns of Lean files that it compiles though no Lake target names them\n" ++
    "# reads    patterns of other files that it reads, such as scripts and test data\n" ++
    "# also     other CI commands that this check stands for\n\n" ++
    "# Files that need no check, and CI commands that check nothing.\n" ++
    (if t.draft then "draft = true  # delete this line when a person has read the list. Until then no answer is complete.\n" else "") ++
    s!"skip = {list t.skip}\nignore = {list t.ignore}\n"
  head ++ String.join (t.checks.map fun c =>
    s!"\n[[check]]\nrun = {q c.run}\nwhen = {q c.when_}\n{if c.pr then "" else "pr = false\n"}")

end Cli
