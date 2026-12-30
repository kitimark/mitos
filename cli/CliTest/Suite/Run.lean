module

public import CliTest.Running

public section

/-! `mitos run`: a short result, a run that goes on without its caller, and no failure that looks like a pass. -/

namespace CliTest.Suite
open Running

def runs : Suite where
  name := "Run"
  run c := do
    let p ← Running.project c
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
    case_ p "no copy of a file stays in the repository" do
      let has (dir hash : String) := return (← exec (p.dir / dir) "git" #["cat-file", "-e", hash.trimAscii.copy]).code == 0
      p.write "private.txt" "a secret of its own\n"
      let hash ← p.git #["hash-object", "private.txt"]
      (← p.run ["run", "true"]).code? 0
      expect "of a new file" (!(← has "." hash))
      (← p.run ["run", "true"]).says ["(before, on these files"]
      p.remove "private.txt"
      -- A linked worktree of a clone that has the objects of another repository.
      let (clone, tree) := (s!"{p.dir}/.git/clone", s!"{p.dir}/.git/tree: \"a\"")
      discard <| must p.dir "git" #["clone", "-q", "--shared", p.dir.toString, clone]
      discard <| must clone "git" #["worktree", "add", "-q", "--detach", tree]
      IO.FS.writeFile (tree ++ "/private.txt") "a secret of its own\n"
      (← exec tree p.mitos.toString #["run", "true"]).code? 0 "in a worktree"
      expect "of a new file in a worktree" (!(← has ".git/clone" hash))
      IO.FS.removeDirAll tree; IO.FS.removeDirAll clone
    case_ p "a command of two lines is no pass of the first one" do
      (← p.run ["run", "./bad.sh\ntrue"]).code? 0
      let r ← p.run ["run", "./bad.sh"]; r.code? 1; r.silent "PASSED"
    case_ p "a pass with other variables" do
      let with_ (env : Array (String × Option String)) (command : String) := p.runWith env ["run", command]
      let foo := "test \"$MITOS_FOO\" = 1"
      (← with_ #[("MITOS_FOO", some "1")] foo).code? 0 "with it"
      (← with_ #[("MITOS_FOO", some "1")] foo).says ["(before, on these files"]
      for v in [none, some "2"] do
        let r ← with_ #[("MITOS_FOO", v)] foo; r.code? 1 s!"{v}"; r.silent "PASSED"
      -- A program that the command only names reads it, and Git does not know that file yet.
      p.write "far.py" "import os\nassert os.environ['MITOS_BAR'] == '1'\n"; p.write "near.sh" "python3 far.py\n"
      (← with_ #[("MITOS_BAR", some "1")] "bash near.sh").code? 0
      let r ← with_ #[("MITOS_BAR", some "3")] "bash near.sh"; r.code? 1 "read by a file"; r.silent "PASSED"
      (← with_ #[("GOFLAGS", some "-v")] "true").code? 0
      (← with_ #[("GOFLAGS", some "-x")] "true").silent "before, on these files"
      (← with_ #[("GOFLAGS", some "-x"), ("MITOS_OTHER", some "a"), ("SHLVL", some "7")] "true").says ["(before, on these files"]
      let kept ← IO.FS.readFile (p.dir / ".git/mitos-passed")
      expect "no value is written down" (!has kept "GOFLAGS" && !has kept "-x") kept
      p.remove "far.py"; p.remove "near.sh"
    case_ p "a run that goes on with other variables" do
      let slow (v : String) := p.runWith #[("GOFLAGS", some v)] ["run", "./slow.sh", "--wait", "0"]
      (← slow "a").code? 3
      until_ "it runs" (return (← ran p) == ["slow"])
      let r ← slow "b"; r.code? 3 "it is not the same run"; r.says ["[waiting] ./slow.sh"]
      p.write ".git/go" ""
      discard <| p.run ["run", "--stop"]
    case_ p "a command that runs nothing" do
      for c in ["", "# lake build", "A=1", "bash -c ''"] do
        let r ← p.run ["run", c]; r.code? 3 c; r.says [s!"NOTHING RAN for `{c}`, because it has no command."]; r.silent "PASSED"; r.silent "[passed]"
      let r ← p.run ["run", "true", "# x"]; r.code? 3 "next to one that passes"; r.says ["[passed] true", "NOTHING RAN for `# x`"]; r.silent "PASSED"
      let r ← p.run ["run", "./bad.sh", "# x"]; r.code? 1 "next to one that fails"
      let r ← p.run ["run", "--before", "# x"]; r.code? 3 "before the change"; r.silent "passes"
    case_ p "a failure in front of a `|`" do
      let r ← p.run ["run", "./bad.sh | tail -1"]; r.code? 1; r.says ["[FAILED] ./bad.sh | tail -1  (exit 7"]; r.silent "PASSED"
      (← p.run ["run", "./one.sh | tail -1"]).code? 0
    case_ p "a command of CI that nobody follows" do
      p.write ".github/workflows/ci.yml" "jobs:\n  t:\n    steps:\n      - run: make x\n"; p.commit
      p.write "b.txt" "changed\n"
      let r ← p.run ["run", "--base", "HEAD"]; r.code? 0; r.says ["PASSED", "so this answer is not about them: `make x` (.github/workflows/ci.yml:4)"]
      p.remove ".github/workflows/ci.yml"; p.write "b.txt" "b\n"; p.commit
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
    case_ p "nothing changed" do
      let r ← p.run ["run"]; r.code? 0; r.says ["Nothing changed. This compared the files with main."]
    case_ p "a main branch with another name, and no remote" do
      discard <| p.git #["branch", "-m", "trunk"]
      discard <| p.git #["switch", "-qc", "feature"]
      p.write "one.sh" "exit 1\n"; p.write "a.txt" "changed\n"; p.commit
      for as in [["checks"], ["run"], ["run", "--before", "./one.sh"]] do
        let r ← p.run as; r.code? 1 s!"{as}"; r.says ["found no main branch", "`--base trunk`"]; r.silent "Nothing changed"
      -- A tag is a commit, and a tag of a file is none.
      discard <| p.git #["tag", "main", "HEAD:a.txt"]
      (← p.run ["run"]).code? 1 "a name that is no commit"
      let r ← p.run ["run", "--base", "trunk"]; r.code? 1 "with a base"; r.says ["[FAILED] ./one.sh"]
      let r ← p.run ["checks", "a.txt"]; r.code? 0 "one file needs no base"; r.says ["./one.sh"]
      discard <| p.git #["tag", "-d", "main"]
      discard <| p.git #["switch", "-q", "trunk"]
      discard <| p.git #["branch", "-m", "main"]

end CliTest.Suite
