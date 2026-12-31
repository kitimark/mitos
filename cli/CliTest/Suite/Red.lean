module

public import CliTest.Suite.StandsIn

public section

/-! CI is green. Then a change makes one of its commands red, and `mitos run` with the draft of `mitos setup` has to name that one and end
with 1. The test runs the command itself, so it does not take the word of `mitos` for it. -/

namespace CliTest.Suite
open Lean (Json)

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

/-- What nobody follows is named, or it opens the answer. -/
private def notUnderstood (p : Project) : CheckM Unit := do
  let ci (steps : String) := p.write ".github/workflows/ci.yml" s!"jobs:\n  t:\n    steps:\n      - run: lake build\n{steps}"
  let table := "skip = [\"mitos.toml\"]\n[[check]]\nrun = \"lake build\"\n"
  for (step, name) in [("run: docker run x make", "docker run x make"), ("run: ./made/here --all", "./made/here --all"), ("run: bash made.sh", "bash made.sh"), ("run: \"! grep -rn sorry A.lean\"", "grep -rn sorry A.lean"),
      ("run: git diff --exit-code", "git diff --exit-code"), ("run: bash -c 'make x'", "make x"), ("uses: a/docs-action@v1", "uses: a/docs-action@v1"), ("uses: ./gone", "uses: ./gone"),
      ("run: print(1)\n        shell: python", "a step in python"), ("run: lake env ./made/here", "lake env ./made/here"), ("run: find . -name '*.sh' -exec shellcheck {} +", "find . -name"),
      ("run: f() { make x; }; f", "make x"), ("run: elan run v4.1.0 lean A.lean", "lean A.lean"), ("run: trap 'lean A.lean' EXIT", "lean A.lean"), ("run: sha256sum -c sums", "sha256sum -c sums"),
      ("run: awk '/sorry/{exit 1}' A.lean", "awk '/sorry/"), ("run: cat A.lean | grep sorry", "grep sorry"), ("run: grep sorry < A.lean", "grep sorry < A.lean"), ("run: test -z \"$(git diff --name-only)\"", "test -z"),
      ("run: |\n          n=$(git diff --name-only)\n          [ -z \"$n\" ]", "[ -z $n ]"), ("run: make ci", "make ci"), ("run: git -C . diff --exit-code", "git -C . diff")] do
    p.case s!"it names what it does not follow: {step}" do
      ci s!"      - {step}\n"; p.write "mitos.toml" table
      let j ← p.answer 0 ["checks", "A.lean"]
      let names ← (← items j "not_about").mapM (text · "run")
      expect s!"{name} and nothing else" (names.length == 1 && names.all (·.startsWith name)) s!"{names}"
  for (step, name) in [("run: lake samply m", "lake samply m"), ("run: /opt/lean/bin/lake test", "/opt/lean/bin/lake test"), ("run: bash -c '$X run'", "$X run")] do
    p.case s!"it cannot read: {step}" do
      ci s!"      - {step}\n"; p.write "mitos.toml" table
      openFor (← p.answer 3 ["checks", "A.lean"]) s!"ci.yml:5 runs `{name}`, which cannot be read"
  for (step, why) in [("run: for t in A m; do lake build $t; done", "`lake build $t` names $t, which no lakefile defines"), ("run: echo m | xargs lake exe", "runs `xargs lake exe`, which cannot be read"),
      ("run: lake run t", "`lake run t` names the script t")] do
    p.case s!"the draft cannot know what it builds: {step}" do
      ci s!"      - {step}\n"; p.remove "mitos.toml"
      discard <| p.run ["setup"]; p.edit "mitos.toml" "draft = true" "# draft = true"
      let j ← p.answer 3 ["checks", "A.lean"]
      expect why ((← texts j "open_because").any (has · why)) s!"{← texts j "open_because"}"
  for (step, name) in [("test \"$(lake exe m)\" = 1", "test $() = 1"), ("[[ $(lake exe m) == 1 ]]", "[[ $() == 1 ]]"), ("lake exe m | grep 1", "grep 1"), ("lake exe m | diff - A.lean", "diff - A.lean")] do
    p.case s!"what a program prints is judged: {step}" do
      ci s!"      - run: |\n          {step}\n"; p.write "mitos.toml" (table ++ "[[check]]\nrun = \"lake exe m\"\n")
      expectEq "it is named" (← (← items (← p.answer 0 ["checks", "A.lean"]) "not_about").mapM (text · "run")) [name]
  p.case "what checks nothing of the code is not named" do
    ci "      - run: |\n          test \"$CI\" = true\n          n=$(git rev-parse HEAD); [ -n \"$n\" ]\n          curl x | grep y\n          cat A.lean > b; trap - EXIT; elan show; sha256sum A.lean\n"; p.write "mitos.toml" table
    expectEq "nothing" (← items (← p.answer 0 ["checks", "A.lean"]) "not_about").length 0
  p.case "another system for CI" do
    ci ""; p.write ".gitlab-ci.yml" "t:\n  script:\n    - lake exe m\n"; p.write "mitos.toml" table
    expectEq "it is named" (← (← items (← p.answer 0 ["checks", "A.lean"]) "not_about").mapM (text · "at")) [".gitlab-ci.yml:1"]
  p.case "links in the repository" do
    discard <| must p.dir "bash" #["-c", "echo true > ci/real; ln -s real ci/link; ln -s ../A.lean ci/L.lean"]
    p.write "mitos.toml" (table ++ "[[check]]\nrun = \"bash ci/link\"\n[[check]]\nrun = \"./x\"\nbuilds = [\"ci/*.lean\"]\n"); p.commit
    (← p.run ["checks", "ci/real"]).says ["[to run] bash ci/link"]
    (← p.run ["checks", "A.lean"]).says ["[to run] ./x"]
    p.remove "ci/link"; p.remove "ci/real"; p.remove "ci/L.lean"; p.commit
  p.case "pushd and popd on lines of their own" do
    p.write "sub/lakefile.toml" "name = \"s\"\n[[lean_lib]]\nname = \"S\"\n"; p.write "sub/S.lean" "def s := 1\n"; p.write "sub/lean-toolchain" (← p.read "lean-toolchain")
    ci "      - run: |\n          pushd sub\n          lake build S\n          popd\n          lake exe m\n"; p.write "mitos.toml" table
    let j ← p.answer 3 ["checks", "A.lean"]
    openFor j "ci.yml:7 runs `lake --dir sub build S`"; openFor j "ci.yml:9 runs `lake exe m`"
  p.case "what checks nothing is not named" do
    ci "      - uses: actions/checkout@v4\n      - run: |\n          set -e\n          case $X in\n            a|b) echo 1;;\n          esac\n          for f in a b; do cp $f x; done\n          git fetch && cat y | grep -q z\n          lake update && lake cache get\n          if [ -f x ]; then mkdir y; fi\n"
    p.write "mitos.toml" table
    expectEq "none" (← items (← p.answer 0 ["checks", "A.lean"]) "not_about").length 0

def redChecks : Suite where
  name := "Red"
  run c := do
    let p ← c.project "one" (one (← IO.FS.readFile (c.cli / "lean-toolchain")))
    scriptForms p; action p; notUnderstood p

end CliTest.Suite
