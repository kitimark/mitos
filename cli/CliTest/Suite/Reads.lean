module

public import CliTest.Kit

public section

/-! What decides how a package is built: its folder, its lakefile and its `lean-toolchain`. -/

namespace CliTest.Suite

private def files (toolchain : String) : List (String × String) := [
  (".gitignore", ".lake/\nlake-manifest.json\n"), ("lean-toolchain", toolchain),
  ("mitos.toml", "[[check]]\nrun = \"lake --dir checks build A\"\n[[check]]\nrun = \"lake --dir b build\"\n"),
  -- The folder has the name that the table of checks once had in the ledger.
  ("checks/lakefile.toml", "name = \"a\"\ndefaultTargets = [\"A\"]\n[[lean_lib]]\nname = \"A\"\n"),
  ("checks/A.lean", "import A.Base\n"), ("checks/A/Base.lean", "def a := 1\n"), ("checks/A/Other.lean", "def o := 1\n"), ("checks/X.lean", "import A.Other\n"),
  ("b/lakefile.toml", "name = \"b\"\ndefaultTargets = [\"B\"]\n[[require]]\nname = \"a\"\npath = \"../checks\"\n[[lean_lib]]\nname = \"B\"\n"),
  ("b/B.lean", "import A\n")]

def reads_ : Suite where
  name := "Reads"
  run c := do
    let p ← c.project "repo" (files (← IO.FS.readFile (c.cli / "lean-toolchain")))
    let (a, b) := ("lake --dir checks build A", "lake --dir b build")
    let named (file : String) : CheckM (List String) := do
      return (← (← items (← p.answer 0 ["checks", file]) "checks").mapM (text · "run")).mergeSort
    p.case "a package in a folder named checks" do
      expectEq "its imports are followed" (← named "checks/A/Base.lean") [b, a]
    p.case "a lakefile" do
      expectEq "of a package, also of one that needs it" (← named "checks/lakefile.toml") [b, a]
      expectEq "of the other package" (← named "b/lakefile.toml") [b]
    p.case "a lean-toolchain" do
      expectEq "above the packages" (← named "lean-toolchain") [b, a]
      p.write "b/lean-toolchain" (← p.read "lean-toolchain")
      expectEq "of one of them" (← named "b/lean-toolchain") [b]
    p.case "a Lean file that a check reads and none compiles" do
      p.append "mitos.toml" "reads = [\"checks/**\"]\n"
      expectEq "it is said" (← texts (← p.answer 0 ["checks", "checks/A/Other.lean", "checks/A/Base.lean", "checks/lakefile.toml"]) "only_read") ["checks/A/Other.lean"]
      (← p.run ["checks", "checks/A/Other.lean"]).says ["CHECKS ONLY READ 1 Lean file", "  ! checks/A/Other.lean"]
      (← p.run ["checks", "checks/A/Base.lean"]).silent "ONLY READ"
    p.case "a command of CI for another tool" do
      p.write ".github/workflows/ci.yml" "jobs:\n  a:\n    steps:\n    - run: npm ci\n    - run: |\n        go test ./...\n        make lint\n"
      let note := "CI also runs 2 commands that mitos does not follow and mitos.toml does not list, so this answer is not about them: `go test ./...` (.github/workflows/ci.yml:6), `make lint` (.github/workflows/ci.yml:7)"
      (← p.run ["checks", "checks/A.lean"]).says ["COMPLETE", note]
      p.append "mitos.toml" "[[check]]\nrun = \"go test ./...\"\n"
      p.write "mitos.toml" ("ignore = [\"make\"]\n" ++ (← p.read "mitos.toml"))
      (← p.run ["checks", "checks/A.lean"]).silent "CI also runs"
    for (text, says) in [("[[check]]\nrun = \"a\"\nreads = [\"**\", 5]\n", "each value of `reads` has to be a text in quotes"), ("[[check]]\nrun = \"a\"\npr = \"false\"\n", "`pr` has to be true or false"),
        ("skip = [{ path = \"b/B.lean\" }]\n", "each value of `skip` has to be a text in quotes"), ("[check]\nrun = \"a\"\n", "`check` has to be a list of tables, as in [[check]]"), ("draft = \"true\"\n", "`draft` has to be true or false")] do
      p.case s!"a value of the wrong kind: {says}" do
        p.write "mitos.toml" text
        let r ← p.run ["checks", "b/B.lean"]; r.code? 1; r.says [s!"mitos.toml: {says}"]; r.silent "COMPLETE"
    p.case "a value of the wrong kind in a lakefile" do
      p.edit "b/lakefile.toml" "[\"B\"]" "[\"B\", 5]"
      openFor (← p.answer 3 ["checks", "b/B.lean"]) "Lake could not read b: each value of `defaultTargets` has to be a text in quotes"
    for (options, where_) in [("package a where\n  extraDepTargets := #[`f.o]", "of the package"), ("package a", "of a program")] do
      p.case s!"a target in Lean code, {where_}" do
        p.remove "checks/lakefile.toml"; p.write "checks/c/f.c" "int f(void) { return 0; }\n"; p.write "checks/Main.lean" "def main : IO Unit := pure ()\n"
        p.write "checks/lakefile.lean" ("import Lake\nopen Lake DSL System\n" ++ options ++ "\ntarget f.o pkg : FilePath := do\n  buildO (pkg.buildDir / \"f.o\") (← inputTextFile (pkg.dir / \"c/f.c\"))\n" ++
          "lean_lib A\n@[default_target] lean_exe m where\n  root := `Main\n" ++ if where_ == "of a program" then "  moreLinkObjs := #[f.o]\n" else "")
        p.write "mitos.toml" "[[check]]\nrun = \"lake --dir checks build\"\n"
        openFor (← p.answer 3 ["checks", "checks/c/f.c"]) "names f.o, which no lakefile defines, or only in Lean code"
        discard <| must p.dir "lake" #["--dir", "checks", "build"]
        expect "and Lake builds it" (← (p.dir / "checks/.lake/build/f.o").pathExists)
        p.write "mitos.toml" ("ignore = [\"f.o\"]\n" ++ (← p.read "mitos.toml") ++ "reads = [\"checks/c/*\"]\n")
        expectEq "a person can say what it reads" (← named "checks/c/f.c") ["lake --dir checks build"]
    p.case "a lakefile.lean next to a lakefile.toml" do
      p.write "checks/lakefile.lean" "import Lake\nopen Lake DSL\npackage a\n@[default_target] lean_lib X\nlean_lib A\n"
      p.write "mitos.toml" "[[check]]\nrun = \"lake --dir checks build\"\n"
      expectEq "the answer says" (← named "checks/A/Other.lean") ["lake --dir checks build"]
      discard <| must p.dir "lake" #["--dir", "checks", "build"]
      expect "what Lake builds" (← (p.dir / "checks/.lake/build/lib/lean/A/Other.olean").pathExists)

end CliTest.Suite
