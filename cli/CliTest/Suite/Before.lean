module

public import CliTest.Running

public section

/-! `mitos run --before`: whether a check also fails on the files from where the change began. -/

namespace CliTest.Suite
open Running

/-- The copy is gone, and what the user has is as it was. -/
private def clean (p : Project) : CheckM Unit := do
  expectEq "no copy is left" ((← p.git #["worktree", "list"]).trimAscii.copy.splitOn "\n").length 1

private def cases (p : Project) : CheckM Unit := do
  case_ p "before: the change breaks it" do
    p.write "one.sh" "#!/bin/bash\necho 'error: new'\nexit 1\n"; p.write "new.txt" "mine\n"
    (← p.run ["run", "./one.sh"]).code? 1
    let r ← p.run ["run", "--before", "./one.sh"]; r.code? 0
    r.says ["Before the change, at ", "[passed] ./one.sh", "It passes without your change. If it fails with it, then the change breaks it."]
    expect "the user's files stay" (has (← p.read "one.sh") "new" && (← p.read "new.txt") == "mine\n")
    clean p
    (← p.run ["run", "./two.sh"]).code? 0
    (← p.run ["run", "--before", "./two.sh"]).says ["It passes without your change, and with it."]
  case_ p "before: it was broken already" do
    p.write "a.txt" "changed\n"
    let r ← p.run ["run", "--before", "./bad.sh"]; r.code? 1
    r.says ["[FAILED] ./bad.sh  (exit 7", "It fails without your change too."]; r.silent "the change breaks it"
    clean p
  case_ p "before: a commit on a branch is a part of the change" do
    discard <| p.git #["switch", "-qc", "work"]
    p.write "one.sh" "exit 1\n"; p.commit
    (← p.run ["run", "--before", "./one.sh"]).code? 0
    -- Only what is not committed.
    (← p.run ["run", "--before", "./one.sh", "--base", "HEAD"]).code? 1
    discard <| p.git #["switch", "-q", "main"]
  case_ p "before: a base that does not exist" do
    p.write "a.txt" "changed\n"
    let r ← p.run ["run", "--before", "./one.sh", "--base", "mian"]; r.code? 1
    r.says ["mian is no commit that shares its history with this one"]; r.silent "Before the change"
    clean p
  case_ p "before: an earlier command changed the copy" do
    p.write "a.txt" "changed\n"
    (← p.run ["run", "--before", "echo broken > a.txt; touch new.txt", "--wait", "0"]).code? 3
    until_ "it ends" (return (← (← (p.dir / ".git/mitos-run").readDir).anyM fun e => (e.path / "0.end").pathExists))
    (← p.run ["run", "--before", "grep -q '^a$' a.txt && test ! -e new.txt"]).code? 0
    clean p
  case_ p "before: a call that ends early, and a run on the user's files meanwhile" do
    p.write "a.txt" "changed\n"
    let slow := s!"until [ -e {p.dir}/.git/go ]; do sleep 0.05; done; grep -q '^a$' a.txt"
    let r ← p.run ["run", "--before", slow, "--wait", "0"]; r.code? 3; r.says ["NOT DONE"]; r.silent "It passes"
    let r ← p.run ["run", "./one.sh", "--wait", "0"]; r.code? 3; r.silent "Stopped"
    p.write ".git/go" ""
    (← p.run ["run", "--before", slow]).code? 0
    (← p.run ["run", "./one.sh"]).code? 0
    clean p
  case_ p "before: what Lake built is there, and the packages stay with the user" do
    p.write ".gitignore" ".lake/\n"; p.write "lake-manifest.json" "1\n"; p.write "lean-toolchain" "v1\n"; p.commit
    p.write ".lake/packages/dep/file" "dep\n"; p.write ".lake/build/out" "built\n"
    let shared := "test -L .lake/packages && test -f .lake/packages/dep/file && test -f .lake/build/out && echo more >> .lake/build/out"
    (← p.run ["run", "--before", shared]).code? 0 "shared"
    expectEq "the packages are there" (← p.read ".lake/packages/dep/file") "dep\n"
    expectEq "the build is a copy" (← p.read ".lake/build/out") "built\n"
    let apart := "test ! -e .lake/packages"
    p.write "lake-manifest.json" "2\n"
    (← p.run ["run", "--before", apart]).code? 0 "another version of a package"
    p.write "lake-manifest.json" "1\n"; p.write "lean-toolchain" "v2\n"
    (← p.run ["run", "--before", apart]).code? 0 "another Lean"
    clean p
    IO.FS.removeDirAll (p.dir / ".lake")
  case_ p "before: stop leaves nothing" do
    (← p.run ["run", "--before", "sleep 60", "--wait", "0"]).code? 3
    (← p.run ["run", "--stop"]).says ["Stopped."]
    clean p

def before : Suite where
  name := "Before"
  run c := do cases (← Running.project c)

end CliTest.Suite
