module

public import Cli.Steps
public import CliTest.Kit

public section

/-!
The steps that `mitos checks` reads from a workflow, with PyYAML as the second tool. What the reader does not follow has to be
said (`Entry.closed`), and never be left out.
-/

namespace CliTest.Suite
open Lean (Json)

/-- For each file on the command line: the text of each `run` in a list `steps`, as PyYAML has it. -/
private def oracle := "
import json, sys, yaml
def go(n):
    if isinstance(n, yaml.MappingNode):
        for k, v in n.value:
            if k.value == 'steps' and isinstance(v, yaml.SequenceNode):
                for s in v.value:
                    if isinstance(s, yaml.MappingNode): out.extend(b.value for a, b in s.value if a.value == 'run')
            go(v)
    elif isinstance(n, yaml.SequenceNode):
        for v in n.value: go(v)
all = []
for f in sys.argv[1:]:
    out = []
    go(yaml.compose(open(f, encoding='utf-8').read(), Loader=yaml.SafeLoader))
    all.append(out)
print(json.dumps(all))
"

/-- The words, line by line, since a block has the spaces before its lines here. -/
private def norm (s : String) : List (List String) :=
  ((s.splitOn "\n").map fun l => ((l.replace "\t" " ").splitOn " ").filter (· != "")).filter (· != [])

private def odd : List (String × String) := [
  ("plain.yml", "jobs:\n  a:\n    steps:\n    - run: one two  # why\n    - name: x\n      run: \"three: 'four'\"\n    - run: 'it is'\n"),
  ("blocks.yml", "jobs:\n  a:\n    steps:\n      - run: |\n          a\n\n            b # stays\n      - run: >-\n          c\n          d\n\n          e\n      - run: |-\n          f\n"),
  ("keys.yml", "\"jobs\":\n  a:\n    \"steps\":\n    - \"run\": a\n    - 'run' : b\n    -   name: x\n        run: c\n    -\n      run: d\n"),
  ("others.yml", "on: [push]\nenv: {run: x}\njobs:\n  a:\n    outputs:\n      run: no\n    steps:\n    - uses: a/b@v1\n      with:\n        run: no\n    - run: yes\n      env:\n        run: no\n")]

def yaml_ : Suite where
  name := "Yaml"
  run c := do
    for (f, t) in odd do IO.FS.writeFile (c.tmp / f) t
    let root := c.cli / ".."
    let tracked := ((← must root "git" #["ls-files", "-z", ".github/*.yml", ".github/*.yaml"]).splitOn "\x00").filter (· != "")
    let files := odd.map (fun (f, _) => (c.tmp / f).toString) ++ tracked.map fun (f : String) => (root / f).toString
    unless (← exec c.tmp "python3" #["-I", "-c", "import yaml"]).code == 0 do throw (.userError "this suite needs python3 with PyYAML")
    let r ← exec c.tmp "python3" (#["-I", "-c", oracle] ++ files.toArray)
    r.code? 0 "PyYAML reads each file"
    let want ← IO.ofExcept (Lean.fromJson? (← IO.ofExcept (Json.parse r.out)) : Except String (List (List String)))
    expectEq "each file has an answer" want.length files.length
    expect "there are steps" ((want.map (·.length)).sum ≥ 50) s!"{(want.map (·.length)).sum}"
    for (f, runs) in files.zip want do
      let es := Cli.yaml (← IO.FS.readFile f)
      let got := (Cli.runsOf es).map fun s => norm s.run
      unless es.any (·.closed) do expectEq f got (runs.map norm)
    let es := Cli.yaml "jobs:\n  a:\n    steps: [{ run: a }]\n  b:\n    steps:\n    - { run: b }\n"
    expectEq "a step in brackets is said" (es.filter (·.closed)).length 2

end CliTest.Suite
