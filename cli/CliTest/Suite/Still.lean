module

public import CliTest.Running

public section

/-! `mitos run` says `PASSED` only about files that stood still while the check ran, and that are now what the check read. -/

namespace CliTest.Suite
open Running

/-- The files are other ones while a check runs, and as before when it ends. -/
private def meanwhile (p : Project) (name : String) (away back : IO Unit) (says : String) : CheckM Unit :=
  case_ p s!"files that change and change back while a check runs: {name}" do
    (← p.run ["run", "./slow.sh", "--wait", "0"]).code? 3
    until_ "it runs" (return (← ran p) == ["slow"])
    away; back; p.write ".git/go" ""
    let r ← p.run ["run", "./slow.sh"]; r.code? 3; r.says ["[does not count] ./slow.sh", says]; r.silent "PASSED"
    expectEq "no pass is kept" (← (p.dir / ".git/mitos-passed").pathExists) false
    (← p.run ["run", "./slow.sh"]).code? 0 "a run in peace"

/-- After a pass, a change that Git does not see makes the check fail. -/
private def unseen (p : Project) (name check : String) (first change : IO Unit) (last : CheckM Unit := pure ()) : CheckM Unit :=
  case_ p s!"a change that Git does not see: {name}" do
    first
    (← p.run ["run", check]).code? 0
    (← p.run ["run", check]).says ["(before, on these files"]
    let diff := do return ((← p.git #["diff"]).splitOn "\n").filter fun l => l.startsWith "+" || l.startsWith "-" || l.startsWith "old mode"
    let before ← diff
    change
    expectEq "Git sees nothing" (← diff) before
    let r ← p.run ["run", check]; r.code? 1; r.silent "PASSED"
    last

private def cases (p : Project) : CheckM Unit := do
  let text ← p.read "a.txt"
  meanwhile p "a file" (p.write "a.txt" "x\n") (p.write "a.txt" text) "Somebody wrote a.txt while it ran"
  meanwhile p "a file with its old time" (do discard <| must p.dir "cp" #["-p", "a.txt", ".git/kept"]; p.write "a.txt" "b\n")
    (discard <| must p.dir "cp" #["-p", ".git/kept", "a.txt"]) "Somebody wrote a.txt while it ran"
  meanwhile p "a file that goes away" (IO.FS.rename (p.dir / "a.txt") (p.dir / ".git/kept")) (IO.FS.rename (p.dir / ".git/kept") (p.dir / "a.txt")) "wrote a.txt while"
  meanwhile p "a new file of another branch" (discard <| must p.dir "bash" #["-c", "git switch -qc more && echo 1 > new.txt && git add new.txt && git -c user.name=t -c user.email=t@example.invalid commit -qm new"])
    (do discard <| p.git #["switch", "-q", "main"]; discard <| p.git #["branch", "-qD", "more"]) "wrote the branch while"
  let out := s!"{p.dir}/.git/out"
  meanwhile p "behind a link" (do IO.FS.createDirAll out; IO.FS.writeFile s!"{out}/x" "1\n"; p.write "a.txt" "x\n") (p.write "a.txt" text) "wrote"
  unseen p "a file behind a link to outside" "grep -q 1 link" (do IO.FS.createDirAll out; IO.FS.writeFile s!"{out}/x" "1\n"; discard <| must p.dir "ln" #["-s", s!"{out}/x", "link"])
    (IO.FS.writeFile s!"{out}/x" "2\n")
  unseen p "a file in a folder behind two links" "grep -q 1 dir/sub/x" (do
      IO.FS.createDirAll s!"{out}/real"; IO.FS.writeFile s!"{out}/real/x" "1\n"
      discard <| must p.dir "bash" #["-c", s!"ln -s '{out}/real' '{out}/sub'; ln -s '{out}' dir"])
    (IO.FS.writeFile s!"{out}/real/x" "2\n")
  unseen p "a link that gets its target later" "test ! -e link" (discard <| must p.dir "ln" #["-s", s!"{out}/late", "link"]) (IO.FS.writeFile s!"{out}/late" "")
  for flag in ["assume-unchanged", "skip-worktree"] do
    unseen p s!"--{flag}" "grep -q a a.txt" (discard <| p.git #["update-index", s!"--{flag}", "a.txt"]) (p.write "a.txt" "x\n") do
      let r ← p.run ["checks"]; r.code? 0; r.says ["[to run] ./one.sh"]
      expectEq "the mark stays" ((← p.git #["ls-files", "-v", "a.txt"]).take 1 |>.copy) (if flag == "skip-worktree" then "S" else "h")
      discard <| p.git #["update-index", s!"--no-{flag}", "a.txt"]
  unseen p "line ends" "! grep -q $'\\r' a.txt" (do p.write ".gitattributes" "*.txt text\n"; p.commit) (p.write "a.txt" (text.replace "\n" "\r\n"))
  unseen p "line ends by a setting" "! grep -q $'\\r' b.txt" (do p.remove ".gitattributes"; p.commit; discard <| p.git #["config", "core.autocrlf", "input"]) (p.write "b.txt" "b\r\n")
    (discard <| p.git #["config", "--unset", "core.autocrlf"])
  unseen p "a filter" "grep -q long big.bin" (do
      discard <| p.git #["config", "filter.short.clean", "echo short"]
      p.write ".gitattributes" "*.bin filter=short\n"; p.write "big.bin" "a long text\n"; p.commit) (p.write "big.bin" "short\n")
  unseen p "the mode of a script" "./one.sh" (discard <| p.git #["config", "core.fileMode", "false"]) (discard <| must p.dir "chmod" #["-x", "one.sh"])
    (do discard <| must p.dir "chmod" #["+x", "one.sh"]; discard <| p.git #["config", "--unset", "core.fileMode"])

def still : Suite where
  name := "Still"
  run c := do cases (← Running.project c)

end CliTest.Suite
