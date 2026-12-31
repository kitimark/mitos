module

public import Cli.Scripts
public import Cli.Config
import all Cli.Found.Basic
import Cli.Proofs.Unique

public section

/-!
# `mitos.toml`: the checks of a project

A person writes it, or `setup` drafts it from CI. It says what no build tool knows: when a check runs, and
which files it reads at run time.
-/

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
  /-- The commands of Lake in `run` after the first one. `package` and `targets` are for the first. -/
  more : List Command := []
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
    let sure {α : Type} (x : Except String α) : IO α := match x with
      | .ok a => pure a
      | .error e => throw (.userError s!"mitos.toml: {e}")
    let checks ← (← sure (strictTables t `check)).mapM fun x => do
      for k in x.keys do
        unless known.contains k do throw (.userError s!"mitos.toml: unknown key {k} in a check")
      let some run ← sure (strictText? x `run) | throw (.userError "mitos.toml: a check has no `run`")
      let list k := do return (← sure (strictTexts? x k)).getD []
      -- What the command itself says is the default.
      let commands := commandsOf run
      let own := commands.head?
      let package := (← sure (strictText? x `package)).map clean |>.getD ((own.map (·.dir)).getD "")
      let targets := (← sure (strictTexts? x `targets)).getD ((own.map (·.targets)).getD [])
      return { run, when_ := (← sure (strictText? x `when)).getD "", pr := ← sure (strictFlag x `pr true), package, targets, more := commands.drop 1
               builds := ← list `builds, reads := ← list `reads, also := ← list `also }
    return { checks, skip := (← sure (strictTexts? t `skip)).getD [], ignore := (← sure (strictTexts? t `ignore)).getD []
             draft := ← sure (strictFlag t `draft false) }

/-- Each package that a check builds in, with the names of the targets. -/
def Check.packages (c : Check) : List (String × List String) :=
  (c.package, c.targets) :: c.more.map fun m => (m.dir, m.targets)

def Table.covers (t : Table) (c : Command) : Bool :=
  (t.ignore ++ t.checks.flatMap fun k => k.run :: k.also).any fun s => (commandsOf s).contains c

/-- The CI commands that the table does not know, each with the first place that runs it. -/
def Table.missing (t : Table) (uses : List Call) : List Call :=
  uses.foldl (init := []) (fun out u =>
    if t.covers u.command || out.any (·.command == u.command) then out else u :: out) |>.reverse

/-- The scripts that a check starts: those that its command names, and those that `reads` names without a pattern. -/
def Check.scripts (fs : Files) (c : Check) : List String :=
  unique <| ((c.run :: c.also).flatMap fun s => (fs.startedBy "" "" s).map (·.1)) ++
    (((c.run :: c.also).flatMap fun s => (pathsIn s).flatMap fun (p, part) => fs.find "" p part) ++ c.reads |>.filter fun f =>
      scriptFile f && fs.all.contains f)

/-- The scripts of CI that no check knows, each with the first place that names it. `reach` is what the scripts of the
checks name. -/
def Table.unknown (t : Table) (s : Scripts) (reach : Std.HashSet String) : List (String × Spot) :=
  s.found.filter fun (f, _) => !reach.contains f && !(t.ignore ++ t.checks.flatMap fun c => c.reads ++ c.builds).any (globMatch · f)

/-- Commands that cannot be read, without those that the table says to ignore, by how they begin. -/
def Table.unread (t : Table) (s : Scripts) : List (Spot × String) :=
  s.unread.filter fun (_, c) => !t.ignore.any fun i => c == i || c.startsWith (i ++ " ")

/-- Whether a row or `ignore` has this command of a step. -/
def Table.has (t : Table) (known : List (List String)) (words : List String) : Bool :=
  let c := (((" ".intercalate words).splitOn "\n").headD "")
  known.contains words || t.ignore.any fun i => c == i || c.startsWith (i ++ " ")

/-- The commands in the steps of CI that are not understood and that no row has, each once with its first place. Those of a tool that is
known to build or test come first. They do not open an answer. It says that it is not about them. -/
def Table.others (t : Table) (s : Scripts) : List (String × Spot) :=
  let known := (t.checks.flatMap fun c => c.run :: c.also).flatMap fun r => (withTexts 3 (shell r)).map (started ·.words)
  let all := (s.steps.filter fun x => !t.has known x.2).map fun (at_, ws) => (ws, at_)
  let tool (x : List String × Spot) := tools.contains (x.1.headD "")
  let texts := unique ((all.filter tool ++ all.filter (!tool ·)).map (·.1))
  texts.map fun ws => (((" ".intercalate ws).splitOn "\n").headD "", ((all.find? (·.1 == ws)).map (·.2)).getD default)

private theorem missing_keeps (t : Table) {c : Command} : ∀ {uses out : List Call}, (∃ v ∈ out, v.command = c) →
    ∃ v ∈ uses.foldl (init := out) (fun out u => if t.covers u.command || out.any (·.command == u.command) then out else u :: out), v.command = c
  | [], _, h => h
  | _ :: us, _, ⟨v, hv, hc⟩ => missing_keeps t (uses := us) ⟨v, by dsimp only; split <;> simp [hv], hc⟩

/-- **A command of Lake in CI is in the table, or it is among the missing ones**, which open each answer. -/
theorem Table.missing_all (t : Table) {uses : List Call} {u : Call} (hu : u ∈ uses) :
    t.covers u.command = true ∨ ∃ v ∈ t.missing uses, v.command = u.command := by
  suffices h : ∀ (uses out : List Call), u ∈ uses → t.covers u.command = true ∨
      ∃ v ∈ uses.foldl (init := out) (fun out u => if t.covers u.command || out.any (·.command == u.command) then out else u :: out), v.command = u.command by
    simpa [Table.missing] using h uses [] hu
  intro uses
  induction uses with
  | nil => simp
  | cons x xs ih =>
    intro out hu
    rcases List.mem_cons.1 hu with rfl | hu
    · by_cases hc : t.covers u.command = true
      · exact .inl hc
      · refine .inr ?_
        simp only [List.foldl_cons]
        refine missing_keeps t ?_
        split
        · next h =>
          simp only [hc, Bool.false_or, List.any_eq_true, beq_iff_eq] at h
          simpa using h
        · exact ⟨u, by simp, rfl⟩
    · exact ih _ hu

/-- **A command that is not understood is in a row, or an answer names it.** -/
theorem Table.others_all (t : Table) (s : Scripts) {at_ : Spot} {ws : List String} (h : (at_, ws) ∈ s.steps) :
    t.has ((t.checks.flatMap fun c => c.run :: c.also).flatMap fun r => (withTexts 3 (shell r)).map (started ·.words)) ws = true ∨
      ∃ o ∈ t.others s, o.1 = ((" ".intercalate ws).splitOn "\n").headD "" := by
  by_cases hh : t.has ((t.checks.flatMap fun c => c.run :: c.also).flatMap fun r => (withTexts 3 (shell r)).map (started ·.words)) ws = true
  · exact .inl hh
  · refine .inr ⟨_, List.mem_map.2 ⟨ws, mem_unique.2 ?_, rfl⟩, rfl⟩
    have hm : (ws, at_) ∈ (s.steps.filter fun x => !t.has ((t.checks.flatMap fun c => c.run :: c.also).flatMap fun r => (withTexts 3 (shell r)).map (started ·.words)) x.2).map fun (at_, ws) => (ws, at_) :=
      List.mem_map.2 ⟨(at_, ws), List.mem_filter.2 ⟨h, by simpa using hh⟩, rfl⟩
    refine List.mem_map.2 ⟨(ws, at_), ?_, rfl⟩
    by_cases hp : tools.contains (ws.headD "") = true
    · exact List.mem_append_left _ (List.mem_filter.2 ⟨hm, hp⟩)
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨hm, by simpa using hp⟩)

/-- One check for each command of CI with its options and arguments, one for each start of a script by a workflow, and a build
for each package that CI does not name. A command that is not whole is left out, and `missing` and `unknown` then name it. -/
def Table.drafted (ps : List Package) (uses : List Call) (s : Scripts) : Table :=
  let base (f : String) := (f.splitOn "/").getLast!
  let rows (xs : List (String × String × Check)) : List Check :=
    (unique (xs.map (·.1))).filterMap fun run => do
      let mine := xs.filter (·.1 == run)
      let (_, _, c) ← mine.head?
      return { c with run, when_ := "CI: " ++ ", ".intercalate (unique (mine.map (·.2.1))) }
  let fromCi := rows <| uses.filterMap fun u => u.text.map fun t =>
    (t, base u.file, { run := t, package := u.command.dir, targets := u.command.targets })
  let scripts := rows <| s.starts.map fun (_, at_, t) => (t, base at_.file, { run := t })
  let others := ps.flatMap fun p =>
    let make (verb : String) : List Check :=
      let c : Command := ⟨p.dir, verb, []⟩
      if uses.any (·.command == c) then [] else
        [{ run := c.show, when_ := "no lake command in .github/ runs it", package := p.dir, targets := c.targets }]
    make "build" ++ if p.testDriver.isSome then make "test" else []
  { checks := fromCi ++ scripts ++ others, draft := true }

def Table.toToml (t : Table) : String :=
  let q (s : String) := Lake.Toml.ppString s
  let list (xs : List String) := "[" ++ ", ".intercalate (xs.map q) ++ "]"
  let head := "# The checks of this project, for `mitos checks`.\n#\n" ++
    "# run      the command, from the root of the repository. `lake --dir <package> build` already says\n" ++
    "#          which package and targets it builds. `package` and `targets` say it for other commands.\n" ++
    "# when     when CI runs it, in your words\n" ++
    "# pr       `pr = false` if no pull request runs it, such as a nightly check. It is then shown first\n" ++
    "# builds   patterns of Lean files that it compiles though no Lake target names them\n" ++
    "# reads    patterns of other files that it reads, such as test data. A script in `run`, and what it names, is known\n" ++
    "# also     other CI commands that this check stands for\n\n" ++
    "# Files that need no check, and CI commands and scripts that check nothing.\n" ++
    (if t.draft then "draft = true  # delete this line when a person has read the list. Until then no answer is complete.\n" else "") ++
    s!"skip = {list t.skip}\nignore = {list t.ignore}\n"
  head ++ String.join (t.checks.map fun c =>
    -- What the command says by itself is not written.
    let package := if c.package == (((commandsOf c.run).head?.map (·.dir)).getD "") then "" else s!"package = {q c.package}\n"
    s!"\n[[check]]\nrun = {q c.run}\nwhen = {q c.when_}\n{if c.pr then "" else "pr = false\n"}{package}")

end Cli
