module

public import MitosGate.Sandbox
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`MitosGate.Sandbox`'s policies, their path refusals and their command (#932). Layer 1 owns what
runs in this process: the golden argument vectors of `argv` for the worker, author and builder policy,
the `--seconds` limits (`Policy.tighten`), the refusal table, the scratch overlaps and the path
syntax (`AuthorPaths.make`, `AbsPath.parse`), and the file-system refusals of `authorPolicy` and
`workerPolicy` on fixture directories: a symlink component, an absent path, a symlink or the wrong
kind at each of the 9 author paths and the 5 builder paths, a dangling or regular `scratch/home` and `scratch/tmp`, and a
reused scratch. No case starts `bwrap`: the two refusals of `Sandbox.spawn` here start nothing,
`Suite.SandboxProbes` runs the launch under the real tools, and `Suite.SandboxAuthor` runs
`mitos-gate sandbox author`. Each case keeps the name it had in #988's shell script.
-/

namespace MitosGateTest.Suite.SandboxArgv

open System (FilePath)
open MitosGate.Sandbox

/-- The policy builder or the launch check refused with a message that holds `reason`. -/
def refused (name : String) (act : IO α) (reason : String) : CheckM Unit := do
  match ← act.toBaseIO with
  | .ok _ => expect name false s!"accepted; wanted a refusal that holds {repr reason}"
  | .error e =>
    let msg := e.toString
    expect name (Workspace.has msg reason) s!"{repr msg} does not hold {repr reason}"

/-- `Sandbox.spawn` refused with `reason` among its reasons, and started nothing. A launch that
started fails the case, after its process is killed and reaped. -/
def spawnRefused (name : String) (p : Policy) (cmd : String) (args : Array String)
    (reason : Refusal) : CheckM Unit := do
  match ← spawn p cmd args with
  | .ok child =>
    try child.kill catch _ => pure ()
    discard <| child.wait
    expect name false s!"it started; wanted the refusal {repr reason}"
  | .error rs => expect name (rs.contains reason) s!"{repr rs} does not hold {repr reason}"

/-- `refused` for a failed `Except`, such as `Policy.tighten`. -/
def refusedLimit (name : String) (r : Except String Policy) (reason : String) : CheckM Unit :=
  match r with
  | .ok _ => expect name false s!"accepted a limit; wanted a refusal that holds {repr reason}"
  | .error msg => expect name (Workspace.has msg reason) s!"{repr msg} does not hold {repr reason}"

/-- The closer of `Sandbox.argv`, spelled out so that a change to its text fails here. -/
def closerText : String := r#"[[ -d /proc/self/fd && -r /proc/self/fd && -x /proc/self/fd ]] || exit 125
for f in /proc/self/fd/*; do
  n=${f##*/}
  [[ $n =~ ^[0-9]+$ ]] || exit 125
  if (( n > 2 )); then exec {n}>&- || exit 125; fi
done
exec -c "$@""#

/-- The argument vector of a policy, written out in the order the policy fixes. -/
def golden (seconds : String) (nest : List String) (mounts : List (String × String))
    (dirs : List String) (env : List (String × String)) (cwd : String) (limits : List String)
    (command : List String) (links : List String := []) : Array String :=
  let system := ["--ro-bind", "/usr", "/usr"] ++
    ["/bin", "/lib", "/lib64", "/sbin"].flatMap fun p =>
      if links.contains p then ["--symlink", "usr" ++ p, p] else ["--ro-bind-try", p, p]
  ( ["/bin/bash", "-p", "-c", closerText, "sandbox", "/usr/bin/unshare", "--user", "--map-current-user",
     "--pid", "--fork", "--mount-proc", "--kill-child", "--", "/usr/bin/timeout", "--signal=TERM",
     "--kill-after=5", seconds, "/usr/bin/bwrap", "--unshare-user", "--unshare-ipc",
     "--unshare-pid", "--unshare-net", "--unshare-uts", "--unshare-cgroup-try"] ++ nest ++
    ["--die-with-parent", "--new-session", "--cap-drop", "ALL", "--clearenv", "--proc", "/proc",
     "--dev", "/dev"] ++ system ++ mounts.flatMap (fun (flag, path) => [flag, path, path]) ++
    dirs.flatMap (fun d => ["--dir", d]) ++
    ["--remount-ro", "/", "--remount-ro", "/dev"] ++
    env.flatMap (fun (k, v) => ["--setenv", k, v]) ++
    ["--chdir", cwd, "--", "/usr/bin/prlimit"] ++ limits ++ ["--"] ++ command).toArray

/-- The element before `bwrap` in a vector: the `timeout` limit. -/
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

/-- `repo`, `toolchain`, `workspace` and `scratch` as the four arguments of `authorPolicy`, with
any of them replaced. -/
def Fixture.author (f : Fixture) (repo : Option FilePath := none) (toolchain : Option FilePath := none)
    (workspace : Option FilePath := none) (scratch : Option FilePath := none) : IO Policy :=
  authorPolicy (repo.getD f.repo).toString (toolchain.getD f.tool).toString
    (workspace.getD f.ws).toString (scratch.getD f.scratch).toString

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
      gate := repo / ".lake" / "build" / "bin" / "mitos-gate" }
  -- The refusal fixtures name directories that exist, so a refusal that stops working lets
  -- `authorPolicy` succeed instead of failing later on a missing path.
  let colonTool : FilePath := base / "tool:"
  let overlaps : List FilePath :=
    [repo, repo / "gate", ws / "x", base, tool / "tmp", "/usr/lib"]
  for d in [fx.core, fx.packages, tool, scratch, fx.gate.parent.getD base, colonTool,
      ws] ++ overlaps do
    IO.FS.createDirAll d
  for f in fx.pin :: fx.gate :: fx.program :: fx.manifests do touch f
  let program := fx.program.toString
  let gate := fx.gate.toString

  -- The golden vectors of `argv`.
  let workerP ← workerPolicy program
  let workerV := argv workerP program tail.toArray
  let workerGolden := fun links =>
    golden "300" ["--disable-userns"] [("--ro-bind", program)] [] [] "/"
      ["--nproc=64:64", "--as=6442450944:6442450944", "--fsize=0:0", "--core=0:0"]
      (program :: tail) links
  expectEq "worker argv" workerV (workerGolden [])
  -- Exercise discovery on both layouts independently of the test host.
  let root := base / "layout"
  let aliases := ["/bin", "/lib", "/lib64", "/sbin"]
  for path in aliases do
    IO.FS.createDirAll (root / ("usr" ++ path))
    Workspace.runOk "ln" #["-s", "usr" ++ path, root.toString ++ path]
  let links ← systemLinks root
  expectEq "merged /usr" links aliases
  let linked ← workerPolicy program (links ++ [program, "/usr", "/etc"])
  expectEq "only standard aliases can become links" (argv linked program tail.toArray)
    (workerGolden aliases)
  spawnRefused "linked worker NUL" linked program #["a\x00b"] .nul
  for name in ["lib", "lib64", "sbin"] do IO.FS.removeFile (root / name)
  IO.FS.createDir (root / "lib")
  Workspace.runOk "ln" #["-s", "usr/lib", (root / "lib64").toString]
  let mixed ← systemLinks root
  expectEq "real directory, different target and missing path" mixed ["/bin"]
  expectEq "mixed worker argv" (argv (← workerPolicy program mixed) program tail.toArray)
    (workerGolden ["/bin"])
  IO.FS.removeDir (root / "usr" / "bin")
  expectEq "dangling link" (← systemLinks root) []
  touch (root / "usr" / "bin")
  expectEq "link to a regular file" (← systemLinks root) []
  -- The root directory is a special case for FilePath.join. Check absolute paths directly.
  let host ← systemLinks "/"
  for p in aliases do
    let path := FilePath.mk p
    let standard ← try
      pure ((← path.symlinkMetadata).type == .symlink && (← path.metadata).type == .dir &&
        (← IO.FS.realPath path).toString == "/usr" ++ p)
    catch _ => pure false
    expectEq ("worker host alias " ++ p) (host.contains p) standard
  let authorP ← fx.author
  let authorV := argv authorP gate ("accept" :: tail).toArray
  let scratchS := scratch.toString
  expectEq "author argv" authorV
    (golden "540" []
      ((["/etc", tool.toString, fx.core.toString, fx.pin.toString] ++
        (fx.manifests ++ [fx.packages, fx.gate, ws]).map (·.toString)).map ("--ro-bind", ·) ++
        [("--bind", scratchS)])
      ["/home", "/root", "/run/user", "/tmp", "/var", scratchS ++ "/home", scratchS ++ "/tmp"]
      [("PATH", tool.toString ++ "/bin:/usr/bin:/bin"), ("HOME", scratchS ++ "/home"),
       ("TMPDIR", scratchS ++ "/tmp"), ("LAKE_NO_CACHE", "1")] repo.toString
      ["--nproc=512:512", "--as=17179869184:17179869184", "--fsize=4294967296:4294967296",
       "--core=0:0"]
      (gate :: "accept" :: tail))

  let output := ws / ".lake"
  IO.FS.createDir output
  let builder := builderPolicy repo.toString tool.toString ws.toString
  let lake := (tool / "bin" / "lake").toString
  expectEq "builder argv" (argv (← builder) lake tail.toArray)
    (golden "600" ["--disable-userns"]
      ([tool, repo / "core", ws].map (("--ro-bind", ·.toString)) ++ [("--bind", output.toString)])
      ["/home", "/tmp"]
      [("PATH", tool.toString ++ "/bin:/usr/bin:/bin"), ("HOME", "/home"), ("TMPDIR", "/tmp"),
       ("LAKE_NO_CACHE", "1")] ws.toString
      ["--nproc=512:512", "--as=68719476736:68719476736", "--fsize=1073741824:1073741824",
       "--core=0:0"]
      (lake :: tail))

  -- The `--seconds` limits in the vector.
  for (label, secs) in [("worker minimum", 1), ("worker maximum", 300), ("worker", 3)] do
    let some p := (workerP.tighten secs).toOption | expect (label ++ " limit") false "refused"
    expectEq (label ++ " limit") (timeLimit (argv p program #[])) (some (toString secs))
  match authorP.tighten 540 with
  | .error e => expect "author limit" false e
  | .ok p => expectEq "author limit" (timeLimit (argv p "/usr/bin/true" #[])) (some "540")

  -- The refusal table: the launch's own refusals (`Sandbox.spawn`), the limits and the paths.
  spawnRefused "empty command" workerP "" #[] .emptyCommand
  spawnRefused "argument with a NUL byte" workerP program #["a\x00b"] .nul
  refusedLimit "limit zero" (workerP.tighten 0) "between"
  refusedLimit "limit increase" (workerP.tighten 301) "between"
  refusedLimit "author limit increase" (authorP.tighten 541) "between"
  refused "workspace equal to repo" (fx.author (workspace := repo)) "inside"
  refused "workspace outside repo" (fx.author (workspace := tool)) "inside"
  refused "author colon" (fx.author (toolchain := colonTool)) "colon"
  let build := fun (toolchain workspace : FilePath) =>
    builderPolicy repo.toString toolchain.toString workspace.toString
  refused "builder workspace equal to repo" (build tool repo) "inside"
  refused "builder workspace outside repo" (build tool scratch) "inside"
  refused "builder workspace in core" (build tool fx.core) "overlaps"
  refused "builder workspace holds the toolchain" (build (ws / "x") ws) "overlaps"
  refused "builder colon" (build colonTool ws) "colon"

  -- A scratch directory that overlaps the repository, the toolchain or a mounted path.
  for p in overlaps do
    let label := overlapLabel base p
    expect ("scratch overlap fixture exists " ++ label) (← p.isDir) s!"{p} is not a directory"
    refused ("scratch overlap " ++ label) (fx.author (scratch := p)) "overlaps"
  IO.FS.removeDir (ws / "x")

  -- The path syntax of a worker program.
  for (label, p) in syntaxCases base fx.program do
    refused ("path syntax " ++ label) (workerPolicy p) "path"

  -- The file system: a symlink component, then absent, symlink and wrong kind at each path.
  let alias := base / "alias"
  Workspace.runOk "ln" #["-s", repo.toString, alias.toString]
  refused "worker symlink component" (workerPolicy (alias / "lean-toolchain").toString) "real path"
  refused "worker file" (workerPolicy (base / "absent").toString) "absent"
  refused "worker dir" (workerPolicy ws.toString) "kind"
  for f in [repo, ws, tool, scratch, fx.core, fx.pin] ++ fx.manifests ++
      [fx.packages, fx.gate, fx.program] do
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
  for f in [repo, repo / "core", ws, tool, output] do
    let saved : FilePath := f.withFileName (f.fileName.getD "" ++ ".saved")
    let label := "builder " ++ (f.toString.drop (base.toString.length + 1)).toString
    IO.FS.rename f saved
    refused (label ++ " absent") builder (f.fileName.getD "")
    Workspace.runOk "ln" #["-s", saved.toString, f.toString]
    refused (label ++ " symlink") builder "real path"
    IO.FS.removeFile f
    touch f
    refused (label ++ " kind") builder "kind"
    IO.FS.removeFile f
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
  match ← fx.author.toBaseIO with
  | .ok _ => expect "reused scratch" true
  | .error e => expect "reused scratch" false e.toString

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.SandboxArgv
