module

public import MitosGate.Sandbox
public import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`MitosGate.Sandbox`'s policies, their path refusals and the command they print (#932). Layer 1
owns what runs in this process: the golden argument vectors of `argv` for the worker and the author
policy, the `--seconds` limits (`Policy.tighten`), the refusal table, the scratch overlaps and the
path syntax (`AuthorPaths.make`, `AbsPath.parse`), and the file-system refusals of `authorPolicy`
and `workerPolicy` on fixture directories: a symlink component, an absent path, a symlink or the
wrong kind at each of the 9 author paths, a dangling or regular `scratch/home` and `scratch/tmp`,
and a reused scratch. No case starts `bwrap`; `gate/sandbox-test.sh` runs the printed vector under
the real tools.

The cases that check the printer's own parsing and its exit code call `Sandbox.cli`, the function
behind `mitos-gate sandbox argv`, with stdout and stderr captured. Each keeps the name it had in
`gate/sandbox-test.sh`.
-/

namespace MitosGateTest.Suite.SandboxArgv

open System (FilePath)
open MitosGate.Sandbox

/-- The usage line that `gate/Main.lean` passes to `cli`. Only its `usage:` start matters here. -/
def usage : String := "usage: mitos-gate sandbox argv author|worker ..."

/-- The exit code, the standard output bytes and the standard error text of
`Sandbox.cli ("argv" :: args)`. -/
def runCli (args : List String) : IO (UInt32 × ByteArray × String) := do
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let oldOut ← IO.setStdout (IO.FS.Stream.ofBuffer out)
  let oldErr ← IO.setStderr (IO.FS.Stream.ofBuffer err)
  let code ← try cli ("argv" :: args) usage
    finally
      discard <| IO.setStdout oldOut
      discard <| IO.setStderr oldErr
  let stderr := String.fromUTF8! (← err.get).data
  return (code, (← out.get).data, stderr)

/-- `cli` printed `want` as the NUL-terminated stream and nothing else: exit 0, no diagnostic. -/
def printed (name : String) (args : List String) (want : Array String) : CheckM Unit := do
  let (code, stdout, stderr) ← runCli args
  expect (name ++ " NUL stream")
    (code == 0 && stderr == "" && stdout.data.back? == some 0 && stdout == (render want).toUTF8)
    s!"exit {code}, stderr {repr stderr}, stdout {stdout.size} bytes"

/-- `cli` refused: exit 2, no standard output, a `sandbox: ` line that holds `reason`, then the
usage line. -/
def refusedCli (name : String) (args : List String) (reason : String) : CheckM Unit := do
  let (code, stdout, stderr) ← runCli args
  let lines := stderr.splitOn "\n"
  let first := lines.headD ""
  expect name (code == 2 && stdout.isEmpty && lines.length ≥ 2 && first.startsWith "sandbox: " &&
      Workspace.has first reason && (lines.getD 1 "").startsWith "usage:")
    s!"exit {code}, stdout {stdout.size} bytes, stderr {repr (lines.take 2)}"

/-- The policy builder refused with a message that holds `reason`. -/
def refused (name : String) (policy : IO Policy) (reason : String) : CheckM Unit := do
  match ← policy.toBaseIO with
  | .ok _ => expect name false s!"accepted a policy; wanted a refusal that holds {repr reason}"
  | .error e =>
    let msg := e.toString
    expect name (Workspace.has msg reason) s!"{repr msg} does not hold {repr reason}"

/-- `refused` for a failed `Except`, such as `Policy.tighten`. -/
def refusedLimit (name : String) (r : Except String Policy) (reason : String) : CheckM Unit :=
  match r with
  | .ok _ => expect name false s!"accepted a limit; wanted a refusal that holds {repr reason}"
  | .error msg => expect name (Workspace.has msg reason) s!"{repr msg} does not hold {repr reason}"

/-- The front step of `Sandbox.argv`, spelled out so that a change to the printed text fails here. -/
def front : String := r#"if (( EUID == 0 )); then echo "sandbox: run it as a normal user, not root" >&2; exit 125; fi
for n in 0 1 2; do
  if [[ -t $n ]] || ! { [[ -p /dev/fd/$n ]] || [[ -S /dev/fd/$n ]] || [[ -c /dev/fd/$n ]]; }; then
    echo "sandbox: descriptor $n is not a pipe, a socket or a device other than a terminal" >&2
    exit 125
  fi
done
[[ -d /proc/self/fd && -r /proc/self/fd && -x /proc/self/fd ]] || exit 125
for f in /proc/self/fd/*; do
  n=${f##*/}
  [[ $n =~ ^[0-9]+$ ]] || exit 125
  if (( n > 2 )); then exec {n}>&- || exit 125; fi
done
exec -c "$@""#

/-- The argument vector of a policy, written out in the order the policy fixes. -/
def golden (seconds : String) (nest : List String) (mounts : List (String × String))
    (dirs : List String) (env : List (String × String)) (cwd : String) (limits : List String)
    (command : List String) : Array String :=
  let system := [("--ro-bind", "/usr")] ++
    ["/bin", "/lib", "/lib64", "/sbin"].map ("--ro-bind-try", ·)
  ( ["/bin/bash", "-p", "-c", front, "sandbox", "/usr/bin/unshare", "--user", "--map-current-user",
     "--pid", "--fork", "--mount-proc", "--kill-child", "--", "/usr/bin/timeout", "--signal=TERM",
     "--kill-after=5", seconds, "/usr/bin/bwrap", "--unshare-user", "--unshare-ipc",
     "--unshare-pid", "--unshare-net", "--unshare-uts", "--unshare-cgroup-try"] ++ nest ++
    ["--die-with-parent", "--new-session", "--cap-drop", "ALL", "--clearenv", "--proc", "/proc",
     "--dev", "/dev"] ++ (system ++ mounts).flatMap (fun (flag, path) => [flag, path, path]) ++
    dirs.flatMap (fun d => ["--dir", d]) ++
    ["--remount-ro", "/", "--remount-ro", "/dev"] ++
    env.flatMap (fun (k, v) => ["--setenv", k, v]) ++
    ["--chdir", cwd, "--", "/usr/bin/prlimit"] ++ limits ++ ["--"] ++ command).toArray

/-- The element before `bwrap` in a printed vector: the `timeout` limit. -/
def timeLimit (v : Array String) : Option String :=
  (v.findIdx? (· == "/usr/bin/bwrap")).bind fun i => if i == 0 then none else v[i - 1]?

/-- The fixture paths, as strings. -/
structure Fixture where
  base : FilePath
  repo : FilePath
  tool : FilePath
  scratch : FilePath
  ws : FilePath
  program : FilePath
  core : FilePath
  pin : FilePath
  manifests : List FilePath
  packages : FilePath
  gate : FilePath
  accepted : FilePath

/-- `repo`, `toolchain`, `workspace` and `scratch` as the four arguments of `authorPolicy`, with
any of them replaced. -/
def Fixture.author (f : Fixture) (repo : Option FilePath := none) (toolchain : Option FilePath := none)
    (workspace : Option FilePath := none) (scratch : Option FilePath := none) : IO Policy :=
  authorPolicy (repo.getD f.repo).toString (toolchain.getD f.tool).toString
    (workspace.getD f.ws).toString (scratch.getD f.scratch).toString

/-- The arguments of `cli` for the author policy: `flags` with `drop` left out, then the command. -/
def Fixture.authorArgs (f : Fixture) (drop : Option String := none) (extra : List String := [])
    (command : List String := ["/usr/bin/true"]) : List String :=
  ["author"] ++ ([("--repo", f.repo), ("--toolchain", f.tool), ("--workspace", f.ws),
      ("--scratch", f.scratch)].filter (fun (flag, _) => some flag != drop)
    |>.flatMap fun (flag, p) => [flag, p.toString]) ++ extra ++ ["--"] ++ command

def tail : List String := ["", "with space", "two\nlines", "--seconds", "5", "*"]

/-- The path syntax cases: the name of the case and the program path. `fixture` stands for the
fixture directory. -/
def syntaxCases (base program : FilePath) : List (String × String) :=
  [("'relative'", "relative"), ("'/'", "/"), ("'/proc/example'", "/proc/example"),
   ("'/dev/example'", "/dev/example"), ("'fixture/program/'", program.toString ++ "/"),
   ("'fixture//program'", base.toString ++ "//program"),
   ("'fixture/./program'", base.toString ++ "/./program"),
   ("'fixture/../program'", base.toString ++ "/../program"),
   ("'fixture/line\\nbreak'", base.toString ++ "/line\nbreak"),
   ("'fixture/tab\\tname'", base.toString ++ "/tab\tname")]

/-- The name of a scratch overlap case: `p` below the fixture directory, or `p` itself outside it. -/
def overlapLabel (base p : FilePath) : String :=
  if p == base then "fixture root"
  else if p.toString.startsWith (base.toString ++ "/") then (p.toString.drop base.toString.length).toString
  else p.toString

def touch (p : FilePath) : IO Unit := IO.FS.writeFile p ""

def run (_ : Context) : CheckM Unit := IO.FS.withTempDir fun temp => do
  let base ← IO.FS.realPath temp
  let repo := base / "repo space"
  let tool := base / "tool"
  let scratch := base / "scratch"
  let ws := repo / "examples" / "ws"
  let fx : Fixture :=
    { base, repo, tool, scratch, ws, program := base / "program", core := repo / "core" / "Mitos",
      pin := repo / "lean-toolchain",
      manifests := [repo / "lake-manifest.json", repo / "core" / "lake-manifest.json"],
      packages := repo / "core" / ".lake" / "packages",
      gate := repo / ".lake" / "build" / "bin" / "mitos-gate", accepted := ws / "accepted" }
  -- The refusal fixtures name directories that exist, so a refusal that stops working lets
  -- `authorPolicy` succeed instead of failing later on a missing path.
  let colonTool : FilePath := base / "tool:"
  let overlaps : List FilePath :=
    [repo, repo / "gate", fx.accepted / "x", base, tool / "tmp", "/usr/lib"]
  for d in [fx.core, fx.packages, fx.accepted, tool, scratch, fx.gate.parent.getD base, colonTool,
      repo / "accepted", tool / "accepted"] ++ overlaps do
    IO.FS.createDirAll d
  for f in fx.pin :: fx.gate :: fx.program :: fx.manifests do touch f
  let program := fx.program.toString
  let gate := fx.gate.toString

  -- The golden vectors, through `argv` and the printed stream.
  let workerP ← workerPolicy program
  let workerV := argv workerP program tail.toArray
  printed "worker" (["worker", "--", program] ++ tail) workerV
  expectEq "worker argv" workerV
    (golden "300" ["--disable-userns"] [("--ro-bind", program)] [] [] "/"
      ["--nproc=64:64", "--as=6442450944:6442450944", "--fsize=0:0", "--core=0:0"]
      (program :: tail)) 
  let authorP ← fx.author
  let authorV := argv authorP gate ("accept" :: tail).toArray
  printed "author" (fx.authorArgs (command := gate :: "accept" :: tail)) authorV
  let scratchS := scratch.toString
  expectEq "author argv" authorV
    (golden "540" []
      ((["/etc", tool.toString, fx.core.toString, fx.pin.toString] ++
        (fx.manifests ++ [fx.packages, fx.gate, ws]).map (·.toString)).map ("--ro-bind", ·) ++
        [("--bind", fx.accepted.toString), ("--bind", scratchS)])
      ["/home", "/root", "/run/user", "/tmp", "/var", scratchS ++ "/home", scratchS ++ "/tmp"]
      [("PATH", tool.toString ++ "/bin:/usr/bin:/bin"), ("HOME", scratchS ++ "/home"),
       ("TMPDIR", scratchS ++ "/tmp"), ("LAKE_NO_CACHE", "1")] repo.toString
      ["--nproc=512:512", "--as=17179869184:17179869184", "--fsize=4294967296:4294967296",
       "--core=0:0"]
      (gate :: "accept" :: tail))

  -- The `--seconds` limits: the printed stream, then the limit in the vector.
  for (label, secs) in [("worker minimum", 1), ("worker maximum", 300), ("worker", 3)] do
    let some p := (workerP.tighten secs).toOption | expect (label ++ " limit") false "refused"
    let v := argv p program #[]
    printed (label ++ " seconds") ["worker", "--seconds", toString secs, "--", program] v
    expectEq (label ++ " limit") (timeLimit v) (some (toString secs))
  match authorP.tighten 540 with
  | .error e => expect "author limit" false e
  | .ok p =>
    let v := argv p "/usr/bin/true" #[]
    printed "author seconds" (fx.authorArgs (extra := ["--seconds", "540"])) v
    expectEq "author limit" (timeLimit v) (some "540")

  -- The refusal table. The limits and paths call the functions; the printer's own parsing calls
  -- `cli`, whose exit code and diagnostic lines are part of the case.
  refusedCli "unknown policy" ["judge", "--", program] "no policy"
  refusedCli "unknown option" ["worker", "--extra", "x", "--", program] "unknown"
  refusedCli "duplicate option" ["worker", "--seconds", "1", "--seconds", "2", "--", program] "twice"
  refusedCli "no delimiter" ["worker", program] "expected"
  refusedCli "empty command" ["worker", "--", ""] "empty"
  refusedCli "worker path flag" ["worker", "--repo", repo.toString, "--", program] "no path"
  refusedLimit "limit zero" (workerP.tighten 0) "between"
  refusedLimit "limit increase" (workerP.tighten 301) "between"
  refusedCli "invalid limit" ["worker", "--seconds", "-2", "--", program] "positive integer"
  refusedLimit "author limit increase" (authorP.tighten 541) "between"
  refused "workspace equal to repo" (fx.author (workspace := repo)) "inside"
  refused "workspace outside repo" (fx.author (workspace := tool)) "inside"
  refused "author colon" (fx.author (toolchain := colonTool)) "colon"

  -- A scratch directory that overlaps the repository, the toolchain or a mounted path.
  for p in overlaps do
    let label := overlapLabel base p
    expect ("scratch overlap fixture exists " ++ label) (← p.isDir) s!"{p} is not a directory"
    refused ("scratch overlap " ++ label) (fx.author (scratch := p)) "overlaps"
  IO.FS.removeDir (fx.accepted / "x")

  -- The path syntax of a worker program.
  for (label, p) in syntaxCases base fx.program do
    refused ("path syntax " ++ label) (workerPolicy p) "path"
  for flag in ["--repo", "--toolchain", "--workspace", "--scratch"] do
    refusedCli ("missing " ++ flag) (fx.authorArgs (drop := some flag)) ("needs " ++ flag)

  -- The file system: a symlink component, then absent, symlink and wrong kind at each path.
  let alias := base / "alias"
  Workspace.runOk "ln" #["-s", repo.toString, alias.toString]
  refused "worker symlink component" (workerPolicy (alias / "lean-toolchain").toString) "real path"
  refused "worker file" (workerPolicy (base / "absent").toString) "absent"
  refused "worker dir" (workerPolicy ws.toString) "kind"
  for f in [repo, ws, tool, scratch, fx.core, fx.pin] ++ fx.manifests ++
      [fx.packages, fx.gate, fx.accepted, fx.program] do
    let policy := if f == fx.program then workerPolicy program else fx.author
    let saved : FilePath := f.withFileName (f.fileName.getD "" ++ ".saved")
    let wasDir ← f.isDir
    let label := (f.toString.drop (base.toString.length + 1)).toString
    IO.FS.rename f saved
    refused (label ++ " absent") policy (f.fileName.getD "")
    Workspace.runOk "ln" #["-s", saved.toString, f.toString]
    refused (label ++ " symlink") policy "real path"
    IO.FS.removeFile f
    if wasDir then touch f else IO.FS.createDir f
    refused (label ++ " kind") policy "kind"
    if wasDir then IO.FS.removeFile f else IO.FS.removeDir f
    IO.FS.rename saved f
  for n in ["home", "tmp"] do
    let p := scratch / n
    Workspace.runOk "ln" #["-s", (base / "absent").toString, p.toString]
    refused ("dangling scratch " ++ n) fx.author "directory"
    IO.FS.removeFile p
    touch p
    refused ("regular scratch " ++ n) fx.author "directory"
    IO.FS.removeFile p
    IO.FS.createDir p
  printed "reused scratch" (fx.authorArgs) (argv (← fx.author) "/usr/bin/true" #[])

def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.SandboxArgv
