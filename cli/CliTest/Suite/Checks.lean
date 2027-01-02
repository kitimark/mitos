module

public import CliTest.Kit

public section

/-!
`mitos checks`, `run`, `setup` and `doctor`, in a repository with three Lake packages. Lake is the second tool: what
the answer says is built has to be what `lake build` writes.
-/

namespace CliTest.Suite
open Lean (Json)

private def ci := "jobs:\n  t:\n    steps:\n      - run: lake --dir a build --wfail\n      - run: cd b && lake test\n"

private def files (toolchain : String) : List (String × String) :=
  ["", "a/", "b/", "c/"].map (fun d => (d ++ "lean-toolchain", toolchain)) ++
  [("a/lakefile.toml", "name = \"a\"\ndefaultTargets = [\"A\"]\n[[lean_lib]]\nname = \"A\"\n[[lean_lib]]\nname = \"Extra\"\n"),
   ("b/lakefile.toml", "name = \"b\"\ndefaultTargets = [\"b-main\"]\ntestDriver = \"b-test\"\n[[require]]\nname = \"a\"\npath = \"../a\"\n[[lean_exe]]\nname = \"b-main\"\nroot = \"Main\"\n[[lean_exe]]\nname = \"b-test\"\nroot = \"Test\"\n"),
   ("c/lakefile.lean", "import Lake\nopen Lake DSL\npackage c\nrequire a from \"../a\"\n@[default_target] lean_lib C where globs := #[.submodules `C]\n"),
   ("a/A/Base.lean", "def a := 1\n"), ("a/A.lean", "import A.Base\n"), ("a/A/Lost.lean", "def lost := 1\n"), ("a/Extra.lean", "import A.Base\n"),
   ("b/Main.lean", "import A\ndef main : IO Unit := pure ()\n"),
   ("b/Test.lean", "/- import Extra -/\nimport A.Base\ndef main : IO Unit := pure ()\n"),
   ("c/C/One.lean", "import A\n"), ("cases/one/Case.lean", "import A.Base\n"), ("docs/x.md", "text\n"),
   (".github/workflows/ci.yml", ci), (".gitignore", ".lake/\nlake-manifest.json\n")]

private def runs (j : Json) : IO (List String) := do (← items j "checks").mapM (text · "run")

/-- The entry of one check. -/
private def check (j : Json) (run : String) : IO Json := do
  for c in ← items j "checks" do if (← text c "run") == run then return c
  throw (.userError s!"no check {run} in {← runs j}")

private def compiles (j : Json) (run file : String) : CheckM Unit := do
  let fs ← texts (← check j run) "compiles"
  expect s!"{run} compiles {file}" (fs.contains file) s!"{fs}"

private def without (table : Project) : CheckM Unit := do
  let p := table
  p.case "without a table" do
    let j ← p.answer 3 ["checks", "a/A/Base.lean"]
    openFor j "a draft"
    let rs ← runs j
    for r in ["lake --dir a build", "lake --dir b test", "lake --dir b build", "lake --dir c build"] do
      expect s!"names {r}" (rs.any (·.startsWith r)) s!"{rs}"
    let r ← p.run ["checks", "a/A/Base.lean"]
    r.says ["OPEN"]; r.silent "NO PULL REQUEST"
  p.case "setup" do
    let skill := ".claude/skills/mitos-checks/SKILL.md"
    let r ← p.run ["setup"]; r.code? 0; r.says ["written  mitos.toml", s!"written  {skill}", "mitos-ask/SKILL.md", "How to repair mitos.toml: .claude/skills/mitos-setup/SKILL.md"]
    let written ← p.read skill
    p.append skill "mine\n"
    let r ← p.run ["setup"]; r.code? 0 "again"; r.says ["kept     mitos.toml", "it differs"]
    expect "keeps what a person changed" (has (← p.read skill) "mine")
    r.says ["CLAUDE.md does not tell agents to use mitos"]; expect "and nothing is written unasked" !(← System.FilePath.pathExists (p.dir / "CLAUDE.md"))
    let mine := "# Mine\r\n\tkeep  \nno end"
    p.write "CLAUDE.md" mine; p.write "AGENTS.md" "Agents.\n"
    let r ← p.run ["setup", "--agents"]; r.code? 0 "told"; r.says ["added to CLAUDE.md", "added to AGENTS.md"]
    let told ← p.read "CLAUDE.md"
    expect "what a person wrote is still there, to the letter" (told.startsWith (mine ++ "\n\n## ") && has told "mitos uses Name") told
    let r ← p.run ["setup", "--agents"]; r.silent "added to"; expectEq "only once" (← p.read "CLAUDE.md") told
    p.write "CLAUDE.md" "@AGENTS.md\n"; p.write "AGENTS.md" "Agents.\n"
    discard <| p.run ["setup", "--agents"]; expectEq "one that only points to the other" (← p.read "CLAUDE.md") "@AGENTS.md\n"; expect "is enough" (has (← p.read "AGENTS.md") "mitos uses Name")
    p.remove "CLAUDE.md"; p.remove "AGENTS.md"
    discard <| p.run ["setup", "--agents"]; expect "a new file" ((← p.read "CLAUDE.md").startsWith "## "); p.remove "CLAUDE.md"
    let r ← p.run ["setup", "--force"]; r.code? 0 "by force"; r.says ["kept     mitos.toml"]
    expectEq "by force it is replaced" (← p.read skill) written
    openFor (← p.answer 3 ["checks", "a/A/Base.lean"]) "a draft"

private def reach (p : Project) : CheckM Unit := do
  p.case "a change reaches other packages, a test driver and a lakefile.lean" do
    let j ← p.answer 0 ["checks", "a/A/Base.lean"]
    compiles j "lake --dir b build" "b/Main.lean"; compiles j "lake --dir b test" "b/Test.lean"; compiles j "lake --dir c build" "c/C/One.lean"
    let r ← p.run ["checks", "a/A/Base.lean"]; r.code? 0; r.says ["COMPLETE", "look first at b/Main.lean"]
  p.case "without Lean it says what is missing" do
    let r ← exec p.dir "env" #["PATH=/usr/bin:/bin", p.mitos.toString, "checks", "a/A/Base.lean"]
    r.code? 1; r.says ["this needs `lean`", "Install Lean"]
  p.case "a build that another check contains is named once" do
    let row (pr : String) := s!"\n[[check]]\nrun = \"lake --dir a build A Extra --wfail\"\nwhen = \"often\"\n{pr}"
    p.append "mitos.toml" (row "")
    let r ← p.run ["checks", "a/A/Base.lean"]
    r.says ["[to run] lake --dir a build A Extra --wfail\n", "Left out, because a check above compiles the same files: [to run] lake --dir a build"]
    let rs ← runs (← p.answer 0 ["checks", "a/A/Base.lean"])
    expectEq "the JSON has both" (rs.filter (·.startsWith "lake --dir a build")).length 2
    p.edit "mitos.toml" (row "") (row "pr = false\n")
    (← p.run ["checks", "a/A/Base.lean"]).silent "Left out"
  p.case "a package without default targets builds nothing" do
    p.edit "a/lakefile.toml" "defaultTargets = [\"A\"]\n" ""
    let rs ← runs (← p.answer 0 ["checks", "a/A.lean"])
    expect "no build of a" (!rs.any (·.startsWith "lake --dir a build")) s!"{rs}"
  p.case "a file that no check builds" do
    let j ← p.answer 0 ["checks", "a/A/Lost.lean", "cases/one/Case.lean", "docs/x.md"]
    expectEq "named" ((← texts j "no_check").mergeSort) ["a/A/Lost.lean", "cases/one/Case.lean"]
    expectEq "no checks" (← runs j) []
    expectEq "one file needs none" (← IO.ofExcept (← key j "skipped").getNat?) 1
  p.case "a comment is no import" do
    let j ← p.answer 0 ["checks", "a/Extra.lean"]
    expectEq "named" (← texts j "no_check") ["a/Extra.lean"]; expectEq "no checks" (← runs j) []
  p.case "Lake compiles what the answer says" do
    for (d, t) in [("a", []), ("b", []), ("b", ["b-test"]), ("c", [])] do discard <| must (p.dir / d) "lake" ("build" :: t).toArray
    let r ← p.run ["doctor"]; r.code? 0
    let said := ((r.out.splitOn "\n").filter (·.startsWith "  ! ")).map (fun l => (l.drop 4).copy) |>.filter (!·.startsWith "cases/")
    let mut unbuilt := []
    for f in (← p.git #["ls-files", "*.lean"]).splitOn "\n" do
      let d :: rest := f.splitOn "/" | continue
      if ["a", "b", "c"].contains d && !f.endsWith "lakefile.lean" then
        let olean := (("/".intercalate rest).dropEnd 5).copy ++ ".olean"
        unless ← (p.dir / d / ".lake/build/lib/lean" / olean).pathExists do unbuilt := f :: unbuilt
    expectEq "the same files" said.mergeSort unbuilt.mergeSort
    expect "and there are some" (!unbuilt.isEmpty)

/-- Two builds of the same files. -/
private def two (a b : String) : String :=
  String.join ([a, b].map fun r => s!"[[check]]\nrun = \"{r}\"\nwhen = \"often\"\n\n")

private def options (p : Project) : CheckM Unit := do
  let base := "lake --dir a build"
  p.case "a build is left out only next to one that is as strict" do
    let left (a b : String) : IO String := do
      p.write "mitos.toml" (two a b)
      let r ← p.run ["checks", "a/A/Base.lean"]
      return ((r.out.splitOn "Left out, because a check above compiles the same files: [to run] ").getD 1 "").splitOn "\n" |>.headD ""
    let wide := s!"{base} A Extra"
    for (a, b, out) in [
      (wide, base, base), (wide, s!"{base} -q --log-level=info", s!"{base} -q --log-level=info"),
      -- The wider one does not fail on a warning.
      (wide, s!"{base} --wfail", ""), (s!"{wide} --wfail", s!"{base} --iofail", ""),
      (s!"{wide} --wfail", base, base), (s!"{wide} --iofail", s!"{base} --wfail", s!"{base} --wfail"),
      -- Of two that build the same, the stricter one stays, in each order.
      (base, s!"{base} --wfail", base), (s!"{base} --wfail", base, base),
      -- These build something else.
      (s!"{wide} -Kenv=dev", base, ""), (wide, s!"{base} -Kenv=dev", ""), (s!"{wide} -Kenv=dev", s!"{base} -K env=dev", s!"{base} -K env=dev"),
      (wide, s!"{base} -R", ""), (wide, s!"{base} A:docs", ""),
      -- An option that nobody knows here.
      (wide, s!"{base} --new", ""), (s!"{wide} --new", base, "")] do
      expectEq s!"{a} | {b}" (← left a b) out
  p.case "a stricter build is run, and its failure is no pass" do
    p.write "a/A/Base.lean" "theorem a : 1 = 2 := sorry\n"
    p.write "mitos.toml" (two s!"{base} A Extra" s!"{base} --wfail")
    let r ← p.run ["run"]; r.code? 1
    r.says [s!"[passed] {base} A Extra", s!"[FAILED] {base} --wfail"]; r.silent "PASSED"
    -- What is remembered is the whole command.
    (← p.run ["run", base]).says [s!"[passed] {base}  ("]
    (← p.run ["run", s!"{base} --wfail"]).code? 1

private def table (p : Project) : CheckM Unit := do
  p.case "a check can compile and read files that no lakefile names" do
    p.append "mitos.toml" "\n[[check]]\nrun = \"./cases.sh\"\nwhen = \"nightly only\"\npr = false\nbuilds = [\"cases/**\"]\nreads = [\"data/*.txt\"]\n"
    p.write "data/x.txt" "1\n"
    let j ← p.answer 0 ["checks", "a/A/Base.lean"]
    let c ← check j "./cases.sh"
    expect "not on a pull request" (!(← flag c "on_pull_request")); compiles j "./cases.sh" "cases/one/Case.lean"
    let r ← p.run ["checks", "a/A/Base.lean"]; r.says ["nightly only", "NO PULL REQUEST RUNS THESE"]
    expectEq "it comes first" (((r.out.splitOn "\n").filter (·.startsWith "[to run]")).head?) (some "[to run] ./cases.sh")
    let j ← p.answer 0 ["checks", "data/x.txt"]
    expectEq "a file that it reads" (← runs j) ["./cases.sh"]
    expectEq "read, not compiled" (← texts (← check j "./cases.sh") "direct") ["data/x.txt"]
  p.case "a row with more than one command of Lake" do
    p.write "mitos.toml" "[[check]]\nrun = \"lake --dir a build --wfail && lake --dir b test\"\n"
    let j ← p.answer 0 ["checks", "b/Test.lean", "b/lakefile.toml"]
    expectEq "the second one builds and reads" ((← texts (← check j "lake --dir a build --wfail && lake --dir b test") "direct").mergeSort) ["b/Test.lean", "b/lakefile.toml"]
    p.append "mitos.toml" "package = \"c\"\ntargets = [\"@default\"]\n"
    expectEq "also next to a package that the table names" (← runs (← p.answer 0 ["checks", "b/Test.lean"])).length 1
  p.case "a new CI command" do
    p.append ".github/workflows/ci.yml" "      - run: lake --dir a exe other\n"
    openFor (← p.answer 3 ["checks", "a/A.lean"]) "ci.yml:6 runs `lake --dir a exe other`"
  p.case "a program that Lake built" do
    p.append ".github/workflows/ci.yml" "      - run: b/.lake/build/bin/scan --all\n"
    openFor (← p.answer 3 ["checks", "a/A.lean"]) "ci.yml:6 runs `lake --dir b exe scan`"
  p.case "the action for Lean projects" do
    p.write ".github/workflows/action.yml" "jobs:\n  t:\n    steps:\n      - uses: leanprover/lean-action@v1\n"
    openFor (← p.answer 3 ["checks", "a/A.lean"]) "action.yml:4 runs `lake build`"
  p.case "a header that Lean cannot read" do
    p.write "a/A/Bad.lean" "import\n"
    openFor (← p.answer 3 ["checks", "a/A.lean"]) "a/A/Bad.lean"
  p.case "a lakefile that Lake cannot read" do
    p.append "b/lakefile.toml" "[[\n"
    openFor (← p.answer 3 ["checks", "a/A.lean"]) "could not read b"

private def passes (p : Project) : CheckM Unit := do
  p.case "a pass counts only for the same files" do
    let build := "lake --dir a build --wfail"
    let passed := do return ← flag (← check (← p.answer 0 ["checks", "a/A/Base.lean"]) build) "passed"
    expect "nothing passed yet" (!(← passed))
    (← p.run ["run", build]).code? 0 "a run"
    expect "a pass" (← passed)
    (← p.run ["checks", "a/A/Base.lean"]).says [s!"[passed] {build}"]
    let toml ← p.read "mitos.toml"
    p.append "mitos.toml" "# a remark\n"; expect "the table changed" (!(← passed))
    p.write "mitos.toml" toml; expect "the table is as before" (← passed)
    p.append "a/A/Base.lean" "def b := 2\n"; expect "an edit" (!(← passed))
    expectEq "the index did not change" (← p.git #["diff", "--cached", "--name-only"]) ""
  p.case "changes since main" do
    discard <| p.git #["switch", "-qc", "work"]; discard <| p.git #["mv", "a/A/Base.lean", "a/A/Core.lean"]
    let j ← p.answer 0 ["checks"]
    compiles j "lake --dir b test" "b/Test.lean"
    expectEq "a renamed file is two" (← IO.ofExcept (← key j "changed").getNat?) 2
  p.case "names of files" do
    let r ← p.run ["checks", "Main.lean", "--json"] "b"; r.code? 0 "from a folder"
    expect "from a folder" (has r.out "lake --dir b build") r.show
    let r ← p.run ["checks", "nope.lean"]; r.code? 1 "a wrong name"; r.says ["not a file of this repository"]

def checks : Suite where
  name := "Checks"
  run c := do
    let p ← c.project "repo" (files (← IO.FS.readFile (c.cli / "lean-toolchain")))
    without p
    -- From here on a person has read the draft.
    discard <| must p.dir p.mitos.toString #["setup"]
    let toml ← p.read "mitos.toml"
    p.write "mitos.toml" ("\n".intercalate ((toml.splitOn "\n").filterMap fun l =>
      if l.startsWith "draft" then none else if l.startsWith "skip = " then some "skip = [\"docs/\", \"mitos.toml\", \".claude/\"]" else some l))
    p.commit
    p.case "a change that no check can see" do
      p.append "docs/x.md" "more\n"
      let r ← p.run ["checks"]; r.code? 0; r.says ["COMPLETE.\n"]
      discard <| must p.dir "git" #["checkout", "docs/x.md"]
    reach p; options p; table p; passes p

end CliTest.Suite
