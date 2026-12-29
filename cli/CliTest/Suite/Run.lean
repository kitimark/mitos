module

public import CliTest.Kit

public section

/-! `mitos run`: a short result, a run that goes on without its caller, and no failure that looks like a pass. -/

namespace CliTest.Suite

private def toml := "[[check]]\nrun = \"./one.sh\"\nwhen = \"every pull request\"\nreads = [\"a.txt\"]\n
[[check]]\nrun = \"./two.sh\"\nwhen = \"every pull request\"\nreads = [\"a.txt\", \"b.txt\"]\n
[[check]]\nrun = \"./night.sh\"\nwhen = \"nightly\"\npr = false\nreads = [\"a.txt\"]\n"

/-- Each script writes its name down, so a test can see what really ran. -/
private def script (name body : String) : String × String :=
  (s!"{name}.sh", s!"#!/bin/bash\necho {name} >> .git/ran\n{body}\n")

private def files : List (String × String) := [("mitos.toml", toml), ("a.txt", "a\n"), ("b.txt", "b\n"),
  script "one" "echo fine", script "two" "echo fine", script "night" "echo fine",
  -- It waits for the test.
  script "slow" "until [ -e .git/go ]; do sleep 0.05; done",
  script "bad" "echo start; echo 'x.lean:1:2: error: it is wrong'; echo '  because'; echo 'error: build failed'; exit 7"]

private def ran (p : Project) : IO (List String) := do
  try return ((← p.read ".git/ran").splitOn "\n").filter (· != "") catch _ => return []

/-- Until something is there, and not longer than ten seconds. -/
private def until_ (what : String) (test : IO Bool) : CheckM Unit := do
  for _ in [0:200] do
    if ← test then return
    IO.sleep 50
  expect s!"{what} in time" false

private def case_ (p : Project) (name : String) (act : CheckM Unit) : CheckM Unit := p.case name do
  for f in [".git/ran", ".git/go", ".git/mitos-passed"] do if ← (p.dir / f).pathExists then IO.FS.removeFile (p.dir / f)
  if ← (p.dir / ".git/mitos-run").pathExists then IO.FS.removeDirAll (p.dir / ".git/mitos-run")
  try act finally discard <| p.run ["run", "--stop"]

/-- The copy is gone, and what the user has is as it was. -/
private def clean (p : Project) : CheckM Unit := do
  expectEq "no copy is left" ((← p.git #["worktree", "list"]).trimAscii.copy.splitOn "\n").length 1

private def before (p : Project) : CheckM Unit := do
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

def runs : Suite where
  name := "Run"
  run c := do
    let p ← c.project "run" files
    discard <| must p.dir "bash" #["-c", "chmod +x *.sh"]
    p.commit
    case_ p "all that `checks` lists, and the nightly first" do
      p.write "a.txt" "changed\n"
      let r ← p.run ["run"]; r.code? 0
      r.says ["[passed] ./night.sh", "[passed] ./one.sh", "[passed] ./two.sh", "PASSED on exactly these files: 3 of 3."]
      expectEq "one at a time, in this order" (← ran p) ["night", "one", "two"]
      expect "a pass is one line" ((r.out.splitOn "\n").length ≤ 5) r.show
      let r ← p.run ["run"]; r.code? 0 "again"; r.says ["[passed] ./one.sh  (before, on these files, apart from what Git ignores)"]
      expectEq "nothing ran twice" (← ran p) ["night", "one", "two"]
      p.write "b.txt" "changed too\n"
      (← p.run ["run"]).code? 0 "after an edit"
      expectEq "an edit makes each pass old" (← ran p).length 6
    case_ p "an edit of the same size in the second of the last `git add`" do
      p.write "same.sh" "exit 0\n"; p.commit
      -- Until the index is older than this second, so that the pass is kept with a tree that Git is sure of.
      IO.sleep 1100
      (← p.run ["run", "bash same.sh"]).code? 0
      -- Both writes and the `git add` between them have to be in one second.
      discard <| must p.dir "bash" #["-c", "while :; do a=$(date +%s); touch same.sh; git add -A; echo 'exit 1' > same.sh; [ $(date +%s) = $a ] && break; echo 'exit 0' > same.sh; done"]
      IO.sleep 1100
      let r ← p.run ["run", "bash same.sh"]; r.code? 1; r.silent "PASSED"
      expectEq "the real index is as it was" (← p.git #["diff", "--name-only"]) "same.sh\n"
      expectEq "nothing is left next to it" ((← (p.dir / ".git").readDir).toList.map (·.fileName) |>.filter (·.startsWith "index")) ["index"]
    case_ p "a command of two lines is no pass of the first one" do
      (← p.run ["run", "./bad.sh\ntrue"]).code? 0
      let r ← p.run ["run", "./bad.sh"]; r.code? 1; r.silent "PASSED"
    case_ p "a change in a submodule" do
      let lib := s!"{p.dir}/.git/lib"
      discard <| must p.dir "bash" #["-c", s!"git init -q '{lib}' && cd '{lib}' && echo 1 > x && git add x && git -c user.name=t -c user.email=t@example.invalid commit -qm x"]
      discard <| p.git #["-c", "protocol.file.allow=always", "submodule", "--quiet", "add", lib, "sub"]
      (← p.run ["run", "grep -q 1 sub/x"]).code? 0
      (← p.run ["run", "grep -q 1 sub/x"]).says ["(before, on these files"]
      p.write "sub/x" "2\n"
      let r ← p.run ["run", "grep -q 1 sub/x"]; r.code? 1; r.silent "PASSED"
      discard <| p.git #["rm", "-qf", "sub"]
    case_ p "only what the change needs" do
      p.write "b.txt" "changed\n"
      (← p.run ["run"]).code? 0
      expectEq "one check" (← ran p) ["two"]
    case_ p "a failure" do
      let r ← p.run ["run", "./bad.sh", "./one.sh"]; r.code? 1
      r.says ["[FAILED] ./bad.sh  (exit 7", "    x.lean:1:2: error: it is wrong\n      because\n", "[passed] ./one.sh"]
      r.silent "PASSED"; r.silent "build failed"; r.silent "[passed] ./bad.sh"
      let log := ((((r.out.splitOn "whole log: ").getD 1 "").splitOn "\n").headD "")
      expect "the whole log is there" (has (← p.read log) "start\nx.lean") log
      let r ← p.run ["run", "./bad.sh", "./one.sh"]; r.code? 1 "again"; r.says ["[FAILED] ./bad.sh"]
      expectEq "only the failed one ran again" (← ran p) ["bad", "one", "bad"]
    case_ p "a call that ends before the checks do" do
      let r ← p.run ["run", "./slow.sh", "./one.sh", "--wait", "0"]; r.code? 3
      r.says ["NOT DONE"]; r.silent "PASSED"; r.silent "[passed]"
      until_ "it runs" (return (← ran p) == ["slow"])
      (← p.run ["run", "./slow.sh", "./one.sh", "--wait", "0"]).says ["[running] ./slow.sh", "[waiting] ./one.sh"]
      p.write ".git/go" ""
      let r ← p.run ["run", "./slow.sh", "./one.sh"]; r.code? 0 "the second call waits for the same run"
      r.says ["[passed] ./slow.sh", "2 of 2"]
      expectEq "each ran once" (← ran p) ["slow", "one"]
    case_ p "a call that is killed" do
      let c ← IO.Process.spawn { cmd := p.mitos.toString, args := #["run", "./slow.sh"], cwd := some p.dir, stdout := .null, setsid := true }
      until_ "it runs" (return (← ran p) == ["slow"])
      c.kill; discard <| c.wait
      p.write ".git/go" ""
      (← p.run ["run", "./slow.sh"]).code? 0
      expectEq "the run went on" (← ran p) ["slow"]
    case_ p "the process that runs the checks is killed" do
      (← p.run ["run", "./slow.sh", "--wait", "0"]).code? 3
      until_ "it runs" (return (← ran p) == ["slow"])
      let [job] ← (← (p.dir / ".git/mitos-run").readDir).toList.filterM fun e => (e.path / "pid").pathExists | throw (.userError "not one run")
      let pid ← IO.FS.readFile (job.path / "pid")
      discard <| must p.dir "kill" #["-KILL", "--", s!"-{pid}"]
      p.write ".git/go" ""
      (← p.run ["run", "./slow.sh"]).code? 0
      expectEq "the check ran again" (← ran p) ["slow", "slow"]
    case_ p "it is killed while a call watches" do
      let c ← IO.Process.spawn { cmd := p.mitos.toString, args := #["run", "./slow.sh"], cwd := some p.dir, stdout := .null }
      until_ "it runs" (return (← ran p) == ["slow"])
      let [job] ← (← (p.dir / ".git/mitos-run").readDir).toList.filterM fun e => (e.path / "pid").pathExists | throw (.userError "not one run")
      discard <| must p.dir "kill" #["-KILL", "--", s!"-{← IO.FS.readFile (job.path / "pid")}"]
      until_ "it runs again" (return (← ran p) == ["slow", "slow"])
      p.write ".git/go" ""
      expectEq "the call gets the result" (← c.wait) 0
    case_ p "files that change while a check runs" do
      (← p.run ["run", "./slow.sh", "./one.sh", "--wait", "0"]).code? 3
      until_ "it runs" (return (← ran p) == ["slow"])
      p.write "a.txt" "in between\n"; p.write ".git/go" ""
      until_ "the run stops" (do return !(← (← (p.dir / ".git/mitos-run").readDir).filterM fun e => (e.path / "stopped").pathExists).isEmpty)
      p.write "a.txt" "a\n"
      let r ← p.run ["run", "./slow.sh", "./one.sh"]; r.code? 3
      r.says ["[does not count] ./slow.sh", "[not run] ./one.sh"]; r.silent "PASSED"
      IO.sleep 700
      expectEq "the rest did not start" (← ran p) ["slow"]
      expectEq "no pass is kept" (← (p.dir / ".git/mitos-passed").pathExists) false
      (← p.run ["run", "./slow.sh", "./one.sh"]).code? 0 "a new run"
    case_ p "a run on older files is stopped" do
      (← p.run ["run", "./slow.sh", "--wait", "0"]).code? 3
      until_ "it runs" (return (← ran p) == ["slow"])
      p.write "a.txt" "newer\n"
      let r ← p.run ["run", "./one.sh"]; r.code? 0; r.says ["Stopped an earlier run"]
    case_ p "another run on the same files waits for its turn" do
      (← p.run ["run", "./slow.sh", "--wait", "0"]).code? 3
      until_ "it runs" (return (← ran p) == ["slow"])
      let r ← p.run ["run", "./one.sh", "--wait", "0"]; r.code? 3; r.says ["[waiting] ./one.sh"]
      expectEq "one at a time" (← ran p) ["slow"]
      p.write ".git/go" ""
      (← p.run ["run", "./one.sh"]).code? 0
    case_ p "stop" do
      (← p.run ["run", "./slow.sh", "--wait", "0"]).code? 3
      until_ "it runs" (return (← ran p) == ["slow"])
      (← p.run ["run", "--stop"]).says ["Stopped."]
      (← p.run ["run", "--stop"]).says ["Nothing runs."]
    case_ p "stop at once, and one that waits for its turn" do
      (← p.run ["run", "./slow.sh", "--wait", "0"]).code? 3
      (← p.run ["run", "./one.sh", "--wait", "0"]).code? 3
      (← p.run ["run", "--stop"]).says ["Stopped."]
      p.write ".git/go" ""
      IO.sleep 1000
      expect "nothing starts after it" (!(← ran p).contains "one") s!"{← ran p}"
    case_ p "all pass, and the list of checks is open" do
      p.write "mitos.toml" ("draft = true\n" ++ toml)
      let r ← p.run ["run"]; r.code? 3; r.says ["OPEN: there can be more checks than these."]
    case_ p "a file that no check reads" do
      p.write "c.txt" "new\n"; p.write "a.txt" "changed\n"
      (← p.run ["run"]).says ["NO CHECK BUILDS OR READS 1 file:"]
    case_ p "a run of nothing is no pass" do
      p.write "c.txt" "new\n"
      let r ← p.run ["run"]; r.code? 3
      r.says ["NOTHING RAN", "NO CHECK BUILDS OR READS 1 file:", "c.txt"]; r.silent "PASSED"
      p.write "mitos.toml" ("skip = [\"c.txt\", \"mitos.toml\"]\n" ++ toml)
      let r ← p.run ["run"]; r.code? 0 "a file that needs no check"; r.says ["Nothing ran"]; r.silent "PASSED"
    before p
    case_ p "nothing changed" do
      let r ← p.run ["run"]; r.code? 0; r.says ["Nothing changed."]

end CliTest.Suite
