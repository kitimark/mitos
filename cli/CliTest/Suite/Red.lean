module

public import CliTest.Suite.StandsIn

public section

/-! CI is green. Then a change makes one of its commands red, and `mitos run` with the draft of `mitos setup` has to name that one and end
with 1. The test runs the command itself, so it does not take the word of `mitos` for it. -/

namespace CliTest.Suite

private def fails (file : String) (p : Project) : IO Unit := p.append file "exit 1\n"

private def scriptForms (p : Project) : CheckM Unit := do
  let lake := small "M"
  p.write "ci/check" "#!/bin/bash\ntrue\n"; p.write "ci/a b.sh" "true\n"; p.write "ci/prüf.sh" "true\n"; p.write "ci/inner" "true\n"
  p.write "ci/outer" "#!/usr/bin/env bash\nhere=$(dirname \"$0\")\n\"$here/inner\"\n"
  p.write "ci/act/action.yml" "runs:\n  using: composite\n  steps:\n    - run: lake exe m\n      shell: bash\n    - run: bash ci/prüf.sh\n      shell: bash\n"
  p.commit
  red p "a script without an ending" lake ["lake build", "./ci/check"] (fails "ci/check") "./ci/check"
  red p "a script with a blank in its name" lake ["lake build", "bash 'ci/a b.sh'"] (fails "ci/a b.sh") "bash 'ci/a b.sh'"
  red p "a script with a letter that is not ASCII" lake ["lake build", "bash ci/prüf.sh"] (fails "ci/prüf.sh") "bash ci/prüf.sh"
  red p "a script that a script without an ending starts" lake ["lake build", "ci/outer --all"] (fails "ci/inner") "ci/outer --all"
  red p "after a cd" lake ["lake build", "cd ci && ./check"] (fails "ci/check") "cd ci && ./check"

private def action (p : Project) : CheckM Unit :=
  p.case "an action outside of .github" do
    p.write "ci/act/action.yml" "runs:\n  using: composite\n  steps:\n    - run: lake exe m\n      shell: bash\n    - uses: ./ci/more\n"
    p.write "ci/more/action.yaml" "runs:\n  using: composite\n  steps:\n    - run: ./ci/check\n      shell: bash\n"
    p.write "mitos.toml" "skip = [\"mitos.toml\"]\n[[check]]\nrun = \"lake build\"\n"
    p.write ".github/workflows/ci.yml" "jobs:\n  t:\n    steps:\n      - run: lake build\n      - uses: ./ci/act\n"
    let j ← p.answer 3 ["checks", "M.lean"]
    openFor j "ci/act/action.yml:4 runs `lake exe m`"; openFor j "ci/more/action.yaml:4 names the script ci/check"
    p.append "mitos.toml" "[[check]]\nrun = \"lake exe m\"\n[[check]]\nrun = \"./ci/check\"\n"
    (← p.run ["checks", "M.lean"]).says ["COMPLETE", "[to run] lake exe m"]
    (← p.run ["checks", "ci/check"]).says ["COMPLETE", "[to run] ./ci/check"]

def redChecks : Suite where
  name := "Red"
  run c := do
    let p ← c.project "one" (one (← IO.FS.readFile (c.cli / "lean-toolchain")))
    scriptForms p; action p

end CliTest.Suite
