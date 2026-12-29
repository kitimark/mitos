module

public import CliTest.Kit

public section

/-! The project of the suites `Run` and `Before`, with checks that write down that they ran. -/

namespace CliTest.Running

def toml := "[[check]]\nrun = \"./one.sh\"\nwhen = \"every pull request\"\nreads = [\"a.txt\"]\n
[[check]]\nrun = \"./two.sh\"\nwhen = \"every pull request\"\nreads = [\"a.txt\", \"b.txt\"]\n
[[check]]\nrun = \"./night.sh\"\nwhen = \"nightly\"\npr = false\nreads = [\"a.txt\"]\n"

/-- Each script writes its name down, so a test can see what really ran. -/
def script (name body : String) : String × String :=
  (s!"{name}.sh", s!"#!/bin/bash\necho {name} >> .git/ran\n{body}\n")

private def files : List (String × String) := [("mitos.toml", toml), ("a.txt", "a\n"), ("b.txt", "b\n"),
  script "one" "echo fine", script "two" "echo fine", script "night" "echo fine",
  -- It waits for the test.
  script "slow" "until [ -e .git/go ]; do sleep 0.05; done",
  script "bad" "echo start; echo 'x.lean:1:2: error: it is wrong'; echo '  because'; echo 'error: build failed'; exit 7"]

def ran (p : Project) : IO (List String) := do
  try return ((← p.read ".git/ran").splitOn "\n").filter (· != "") catch _ => return []

/-- Until something is there, and not longer than ten seconds. -/
def until_ (what : String) (test : IO Bool) : CheckM Unit := do
  for _ in [0:200] do
    if ← test then return
    IO.sleep 50
  expect s!"{what} in time" false

def case_ (p : Project) (name : String) (act : CheckM Unit) : CheckM Unit := p.case name do
  for f in [".git/ran", ".git/go", ".git/mitos-passed"] do if ← (p.dir / f).pathExists then IO.FS.removeFile (p.dir / f)
  if ← (p.dir / ".git/mitos-run").pathExists then IO.FS.removeDirAll (p.dir / ".git/mitos-run")
  try act finally discard <| p.run ["run", "--stop"]

def project (c : Context) : IO Project := do
  let p ← c.project "run" files
  discard <| must p.dir "bash" #["-c", "chmod +x *.sh"]
  p.commit
  return p

end CliTest.Running
