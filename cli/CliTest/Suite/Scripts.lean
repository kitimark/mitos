module

public import CliTest.Kit

public section

/-! `mitos checks` through the scripts that CI runs: what they build, what they name, and what nobody can read. -/

set_option autoImplicit false

namespace CliTest.Suite
open Lean (Json)

private def files (toolchain : String) : List (String × String) := [
  ("lean-toolchain", toolchain),
  ("lakefile.toml", "name = \"p\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\n[[lean_exe]]\nname = \"scan\"\nroot = \"Scan\"\n"),
  ("P.lean", "def p := 1\n"), ("Scan.lean", "def main : IO Unit := pure ()\n"),
  ("data/list.txt", "1\n"), ("docs/how.md", "Edit `data/list.txt` by hand.\n"),
  (".github/workflows/ci.yml", "jobs:\n  t:\n    outputs:\n      run: ${{ steps.x.outputs.y }}\n    steps:\n      - run: lake build\n      - name: more\n        run: |\n          set -e\n          tools/check.sh --all\n"),
  ("tools/check.sh", "#!/bin/bash\nhere=$(dirname \"$0\")\nbash \"$here/inner.sh\" \\\n  \"$@\"\n"),
  ("tools/inner.sh", "# lake build Nothing\nlake exe scan < data/list.txt\n"),
  ("mitos.toml", "[[check]]\nrun = \"lake build\"\n[[check]]\nrun = \"tools/check.sh --all\"\nwhen = \"nightly\"\npr = false\nalso = [\"lake exe scan\"]\npackage = \".\"\ntargets = [\"scan\"]\n"),
  (".gitignore", ".lake/\nlake-manifest.json\n")]

private def runs (j : Json) : IO (List String) := do (← items j "checks").mapM (text · "run")

def scripts : Suite where
  name := "Scripts"
  run c := do
    let p ← c.project "scripts" (files (← IO.FS.readFile (c.cli / "lean-toolchain")))
    p.case "a file that a script of a script names" do
      let j ← p.answer 0 ["checks", "data/list.txt"]
      expectEq "leads to the check" (← runs j) ["tools/check.sh --all"]
      expectEq "a document is apart" (← (← items j "documents").mapM (text · "at")) ["docs/how.md:1"]
      (← p.run ["checks", "data/list.txt"]).says ["compiles or reads data/list.txt", "Documents name it too, and nothing checks them: docs/how.md:1"]
    p.case "the inner script itself" do
      expectEq "leads to the check" (← runs (← p.answer 0 ["checks", "tools/inner.sh"])) ["tools/check.sh --all"]
    p.case "a script that the table lacks" do
      p.edit "mitos.toml" "run = \"tools/check.sh --all\"" "run = \"lake exe scan\""
      let j ← p.answer 3 ["checks", "P.lean"]
      openFor j "ci.yml:10 names the script tools/check.sh, which no check in mitos.toml runs or reads"
      openFor j "tools/check.sh:3 names the script tools/inner.sh"
    p.case "a program that a script of a script runs" do
      p.edit "mitos.toml" "also = [\"lake exe scan\"]\n" ""
      openFor (← p.answer 3 ["checks", "P.lean"]) "tools/inner.sh:2 runs `lake exe scan`, which mitos.toml does not list"
    p.case "a command in a variable" do
      p.append "tools/inner.sh" "tool=$(mktemp)\n\"$tool\" --check P.lean\n"
      openFor (← p.answer 3 ["checks", "data/list.txt"]) "tools/inner.sh:4 runs `$tool --check P.lean`, which cannot be read"
      p.edit "mitos.toml" "[[check]]\nrun = \"lake build\"" "ignore = [\"$tool\"]\n[[check]]\nrun = \"lake build\""
      discard <| p.answer 0 ["checks", "data/list.txt"]
    p.case "a step in a variable" do
      p.append ".github/workflows/ci.yml" "      - run: ${{ matrix.command }}\n"
      openFor (← p.answer 3 ["checks", "P.lean"]) "ci.yml:11 runs `${{ matrix.command }}`, which cannot be read"
    p.case "a script in another language that starts Lake" do
      p.write "tools/x.py" "import subprocess\nsubprocess.run([\"lake\", \"build\"])\n"
      p.append "tools/inner.sh" "python3 tools/x.py\n"
      openFor (← p.answer 3 ["checks", "P.lean"]) "tools/x.py:2 runs"
    p.case "the draft has the scripts" do
      p.remove "mitos.toml"
      expectEq "with what they read" (← runs (← p.answer 3 ["checks", "data/list.txt"])) ["tools/check.sh"]

end CliTest.Suite
