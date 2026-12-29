module

public import CliTest.Kit

public section

/-! `mitos run` leaves out a build only if another check says all that it says. Each change here breaks a build, so a run that
left out the wrong one would say `PASSED`. -/

namespace CliTest.Suite

private def files (toolchain : String) : List (String × String) := [
  (".gitignore", ".lake/\nlake-manifest.json\n"), ("a/lean-toolchain", toolchain), ("b/lean-toolchain", toolchain), ("mitos.toml", ""),
  ("a/lakefile.toml", "name = \"a\"\ndefaultTargets = [\"A\"]\nlintDriver = \"l\"\n[[lean_lib]]\nname = \"A\"\n[[lean_exe]]\nname = \"l\"\nroot = \"Lint\"\n"),
  ("a/A/Base.lean", "def a := 1\n"), ("a/A.lean", "import A.Base\n"), ("a/Lint.lean", "def main : IO Unit := pure ()\n"),
  ("b/lakefile.toml", "name = \"b\"\n[[require]]\nname = \"a\"\npath = \"../a\"\n"), ("t.sh", "exit 1\n")]

private def table (p : Project) (rows : List String) : IO Unit :=
  p.write "mitos.toml" ("skip = [\"mitos.toml\"]\n" ++ String.join (rows.map fun r => s!"[[check]]\nrun = \"{r}\"\nwhen = \"often\"\n"))

def standsIn : Suite where
  name := "StandsIn"
  run c := do
    let p ← c.project "repo" (files (← IO.FS.readFile (c.cli / "lean-toolchain")))
    let build := "lake --dir a build"
    for row in ["lake --dir a lint", "lake --dir a check-test", s!"{build} A || true", s!"{build} A | cat"] do
      p.case s!"{row} is no build that passed" do
        p.write "a/A/Base.lean" "def a : Nat := \"x\"\n"; table p [row, build]
        let r ← p.run ["run"]; r.code? 1; r.says [s!"[FAILED] {build}  ("]
    for more in ["; bash t.sh", " $(bash t.sh)"] do
      p.case s!"a row with `{more}` is more than a build" do
        p.write "a/A/Base.lean" "def a := 2\n"; table p [build, s!"{build} A{more}"]
        let r ← p.run ["checks"]; r.says [s!"[to run] {build} A{more}\n"]; r.silent "Left out"
    p.case "a changed lakefile that only one of two builds reads" do
      p.append "b/lakefile.toml" "[[require]]\nname = \"z\"\npath = \"../z\"\n"; p.write "a/A/Base.lean" "def a := 2\n"
      table p [s!"{build} --wfail", "lake --dir b build A"]
      let r ← p.run ["run"]; r.code? 1; r.says [s!"[passed] {build} --wfail", "[FAILED] lake --dir b build A"]

end CliTest.Suite
