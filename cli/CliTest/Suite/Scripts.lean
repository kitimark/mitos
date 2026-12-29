module

public import CliTest.Kit

public section

/-! `mitos checks` through the scripts that CI runs: what they build, what they name, and what nobody can read. -/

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

/-- What `mitos setup` drafts for a workflow. -/
private def drafts (p : Project) (steps : String) (before : String := "") : IO (List String) := do
  p.write ".github/workflows/ci.yml" s!"{before}jobs:\n  t:\n    steps:\n{steps}"
  if ← (p.dir / "mitos.toml").pathExists then p.remove "mitos.toml"
  discard <| p.run ["setup"]
  return ((← p.read "mitos.toml").splitOn "\n").filterMap fun l => (l.dropPrefix? "run = \"").map fun r => ((r.dropEnd 1).copy.replace "\\\"" "\"")

private def draft (p : Project) : CheckM Unit := do
  p.case "the draft keeps options and arguments" do
    p.write "tools/inner.sh" "cat data/list.txt\n"
    expectEq "in one line" (← drafts p "      - run: lake build --wfail\n      - run: lake exe scan --check > out.txt\n      - run: tools/check.sh --dry-run\n")
      ["lake build --wfail", "lake exe scan --check", "tools/check.sh --dry-run"]
    expectEq "in more lines" (← drafts p "      - run: >\n          lake exe scan\n          --check\n      - run: |\n          lake -R build \\\n            --log-level error P\n")
      ["lake exe scan --check", "lake -R build --log-level=error P", "lake build"]
    expectEq "the same command twice" (← drafts p "      - run: lake build\n      - run: lake build --wfail\n      - run: lake build\n") ["lake build", "lake build --wfail"]
    -- The variable can be what keeps the program from writing.
    let steps := "      - run: lake build\n      - run: lake exe scan $MODE\n      - run: tools/check.sh ${{ inputs.mode }}\n"
    expectEq "a value that only CI knows" (← drafts p steps) ["lake build"]
    let r ← p.run ["doctor"]; r.code? 1
    r.says ["ci.yml:5 runs `lake exe scan`, which mitos.toml does not list", "ci.yml:6 names the script tools/check.sh"]
    discard <| drafts p "      - run: lake exe scan --check\n      - run: lake exe scan $MODE\n"
    (← p.run ["doctor"]).says ["ci.yml:5 runs `lake exe scan` in a way that `mitos setup` cannot draft"]
  p.case "the draft keeps the folder of a step" do
    p.write "docs/lakefile.toml" "name = \"docs\"\n[[require]]\nname = \"p\"\npath = \"..\"\n[[lean_exe]]\nname = \"page\"\n"; p.write "docs/page.lean" "import P\ndef main : IO Unit := pure ()\n"
    p.write "docs/lean-toolchain" (← p.read "lean-toolchain"); p.write "docs/make.sh" "echo\n"
    let inDocs := ["lake --dir docs build -q P:docs", "cd docs && lake exe page a.txt", "cd docs && ./make.sh --check"]
    let all := inDocs ++ ["lake --dir docs build", "lake build"]
    let step (run : String) := s!"      - run: {run}\n        working-directory: ./docs\n"
    expectEq "of a step" (← drafts p (step "lake build -q P:docs" ++ step "lake exe page a.txt" ++ step "./make.sh --check")) all
    expectEq "a target of a package that it requires is known" ((← p.run ["doctor"]).out.splitOn "which no lakefile defines").length 1
    let plain := "      - run: lake build -q P:docs\n      - run: lake exe page a.txt\n      - run: ./make.sh --check\n"
    expectEq "of a workflow" (← drafts p plain "defaults:\n  run:\n    working-directory: docs\n") all
    expectEq "after cd" (← drafts p "      - run: |\n          cd docs\n          lake build -q P:docs\n          lake exe page a.txt\n          ./make.sh --check\n") all
    let steps := "      - run: lake build\n        working-directory: ${{ matrix.dir }}\n      - run: lake build -R\n        working-directory: ${{ github.workspace }}/docs\n"
    expectEq "a folder that only CI knows" ((← drafts p steps).filter (·.contains 'R')) ["lake --dir docs build -R"]
    (← p.run ["doctor"]).says ["ci.yml:4 runs `lake --dir ${{ matrix.dir }} build`, which mitos.toml does not list"]
    discard <| drafts p "      - run: |\n          cd docs\n          lake build -q P:docs\n          lake exe page a.txt\n          ./make.sh --check\n"
    -- The second look at a table that a person wrote needs the folder too.
    p.write "mitos.toml" "ignore = [\"docs/make.sh\"]\n[[check]]\nrun = \"lake --dir docs build P:docs\"\n[[check]]\nrun = \"lake --dir docs exe page\"\n"
    discard <| p.answer 0 ["checks", "P.lean"]
  p.case "what the action for Lean projects gets" do
    p.edit "lakefile.toml" "defaultTargets" "testDriver = \"scan\"\nlintDriver = \"scan\"\ndefaultTargets"
    let action (inputs : List String) := "      - uses: leanprover/lean-action@v1\n        with:\n" ++ String.join (inputs.map fun i => s!"          {i}\n")
    expectEq "options" (← drafts p (action ["build-args: '--wfail'", "test-args: \"-- --all\"", "mk_all-check: true"]))
      ["lake exe mk_all --check", "lake build --wfail", "lake test -- --all", "lake lint"]
    expectEq "what it leaves out" (← drafts p (action ["test: false", "lint: 'false'"])) ["lake build", "lake test"]
    expectEq "and that nobody else runs it" (has (← p.read "mitos.toml") "run = \"lake test\"\nwhen = \"no lake command in .github/ runs it\"") true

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
    p.case "a name that two scripts have" do
      p.write "x/go.sh" "echo\n"; p.write "tools/inner.sh" "cd \"$1\"\nbash go.sh\n"
      expectEq "one of them" (← runs (← p.answer 0 ["checks", "x/go.sh"])) ["tools/check.sh --all"]
      p.write "y/go.sh" "echo\n"
      for f in ["x/go.sh", "y/go.sh"] do expectEq s!"{f} can be the one" (← runs (← p.answer 0 ["checks", f])) ["tools/check.sh --all"]
      p.append ".github/workflows/ci.yml" "      - run: cd $X && bash go.sh\n"; p.edit "mitos.toml" "tools/check.sh --all" "lake exe scan"
      let j ← p.answer 3 ["checks", "P.lean"]
      for f in ["x/go.sh", "y/go.sh"] do openFor j s!"names the script {f}"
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
    for (step, why) in [("run: tools/$X.sh", "tools/$X.sh"), ("run: timeout -k 5 60 $X run", "$X run"), ("run: env -i A=1 $X run", "$X run"), ("run: eval \"$X\"", "eval $X"),
        ("{ run: tools/other.sh }", "{ run: tools/other.sh }"), ("run: function f { $X run; }", "$X run")] do
      p.case s!"a step that hides what it runs: {step}" do
        p.append ".github/workflows/ci.yml" s!"      - {step}\n"
        openFor (← p.answer 3 ["checks", "P.lean"]) s!"ci.yml:11 runs `{why}`, which cannot be read"
    for (text, line) in [("a=${b#\"{\"}\n$X run", 4), ("a=$'it\\'s'\n$X run", 4), ("a=`$X run`", 3), ("cat <<E\n$($X run)\nE", 4), ("bash <<E\n$X run\nE", 4)] do
      p.case s!"a script that hides what it runs: {text}" do
        p.append "tools/inner.sh" (text ++ "\n")
        openFor (← p.answer 3 ["checks", "P.lean"]) s!"tools/inner.sh:{line} runs `$X run`, which cannot be read"
    p.case "a script that nobody can read to its end" do
      p.append "tools/inner.sh" "a=$((b; c) | d)\n"
      openFor (← p.answer 3 ["checks", "P.lean"]) "tools/inner.sh:3 runs `"
    p.case "a step with its key in quotes" do
      p.write "tools/other.sh" "echo\n"; p.append ".github/workflows/ci.yml" "      - \"run\": tools/other.sh\n"
      openFor (← p.answer 3 ["checks", "P.lean"]) "ci.yml:11 names the script tools/other.sh"
    p.case "a command that only looks for a program, and one with a value in its arguments" do
      p.append ".github/workflows/ci.yml" "      - run: command -v \"$X\" && timeout 60 echo $X '$X'\n"
      discard <| p.answer 0 ["checks", "P.lean"]
    p.case "a script in another language that starts Lake in one text" do
      p.write "tools/x.py" "import os\nos.system(\"lake test\")\n"
      p.append "tools/inner.sh" "python3 tools/x.py\n"
      openFor (← p.answer 3 ["checks", "P.lean"]) "tools/x.py:2 runs"
    p.case "a script in another language that starts Lake" do
      p.write "tools/x.py" "import subprocess\nsubprocess.run([\"lake\", \"build\"])\n"
      p.append "tools/inner.sh" "python3 tools/x.py\n"
      openFor (← p.answer 3 ["checks", "P.lean"]) "tools/x.py:2 runs"
    p.case "the draft has the scripts" do
      p.remove "mitos.toml"
      expectEq "with their arguments and what they read" (← runs (← p.answer 3 ["checks", "data/list.txt"])) ["tools/check.sh --all"]
    draft p

end CliTest.Suite
