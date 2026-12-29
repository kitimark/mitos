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
      let note := "CI also runs 2 commands for other tools that mitos.toml does not list, and this answer does not cover: `go test ./...` (.github/workflows/ci.yml:6), `make lint` (.github/workflows/ci.yml:7)"
      (← p.run ["checks", "checks/A.lean"]).says ["COMPLETE", note]
      p.append "mitos.toml" "[[check]]\nrun = \"go test ./...\"\n"
      p.write "mitos.toml" ("ignore = [\"make\"]\n" ++ (← p.read "mitos.toml"))
      (← p.run ["checks", "checks/A.lean"]).silent "CI also runs"
    p.case "a lakefile.lean next to a lakefile.toml" do
      p.write "checks/lakefile.lean" "import Lake\nopen Lake DSL\npackage a\n@[default_target] lean_lib X\nlean_lib A\n"
      p.write "mitos.toml" "[[check]]\nrun = \"lake --dir checks build\"\n"
      expectEq "the answer says" (← named "checks/A/Other.lean") ["lake --dir checks build"]
      discard <| must p.dir "lake" #["--dir", "checks", "build"]
      expect "what Lake builds" (← (p.dir / "checks/.lake/build/lib/lean/A/Other.olean").pathExists)

end CliTest.Suite
