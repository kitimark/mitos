module

public import MitosGate.SandboxCli
public import MitosGateTest.Cases
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.SandboxProbes
public import MitosGateTest.Workspace
meta import MitosGate.Util
meta import MitosGateTest.Suite.SandboxProbes
meta import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate sandbox author` (`MitosGate.SandboxCli`), the author's one way to run `accept` under
the author policy. It replaced the wrapper `gate/author-sandbox.sh` and the printer behind it
(#1010), and its cases are the wrapper's, named `author …` where they were `wrapper …`:

- the refusals before anything runs: a root caller, the usage, a scratch or workspace directory
  that does not exist, a second `--workspace`, a path or a toolchain prefix with a newline, a
  policy that refuses the fixture, each of the five tools hidden by a bind of `/dev/null` (a
  refusal of `Sandbox.spawn`, named `launch …`);
- a default scratch directory, made under `TMPDIR`, printed and kept after a refusal, and taken as
  its real path when `TMPDIR` is a link;
- the command's standard input `/dev/null` and its standard output and error two pipes of their
  own, whatever the caller hands it;
- the end-to-end accept of #988: ToyRequire accepted under the author policy, with the Lean kernel
  only and with `--paranoid`, the judging directory kept under the scratch directory and no file of
  the workspace changed. A sampler notes each Lean process's peak address space and resident memory.

The refusal cases run the gate binary of a fixture repository, a link to the one `lake test`
built, with `PATH`, `TMPDIR` and the stub's variables in the environment, and with a `lean` stub
that prints `FIXTURE_TOOL` for `--print-prefix` when it runs in the fixture repository. They run from the fixture's base, so a relative
path that the gate took from its working directory would not exist. The root case runs under
`unshare --user --map-root-user`, so it runs for every caller. The others need a normal user, and
the end-to-end accept needs `bwrap`; a root caller fails the suite with a case that says so.
-/

namespace MitosGateTest.Suite.SandboxAuthor

open System (FilePath)
open MitosGate
open MitosGateTest.Suite.SandboxProbes (Ran spawnRun tools effectiveUid)

/-! ### The judges -/

/-- A refusal: exit 2, nothing on standard output, and `reason` in standard error. -/
def refused (reason : String) (r : Ran) : Bool :=
  r.holds (r.code == 2 && r.rawOut.isEmpty && Workspace.has r.err reason)

/-- The root case: exit 2, and the line says to run it as a normal user. -/
def rootRefused (r : Ran) : Bool :=
  r.holds (r.code == 2 && Workspace.has r.err "normal user")

/-- The refusal of a missing tool: exit 2, nothing on standard output, and a `sandbox: ` line that
names the tool, followed by the usage line. -/
def toolRefused (tool : String) (r : Ran) : Bool :=
  let lines := r.err.splitOn "\n"
  r.holds (r.code == 2 && r.rawOut.isEmpty) &&
    (List.range lines.length).any fun i =>
      (lines[i]!).startsWith "sandbox: " && Workspace.has lines[i]! s!"missing regular tool {tool}" &&
        (lines.getD (i + 1) "").startsWith "usage:"

/-- The path a `sandbox author: scratch <path>` line of `err` names. -/
def printedScratch (err : String) : Option String :=
  (err.splitOn "\n").findSome? fun l =>
    if l.startsWith "sandbox author: scratch " then
      some (String.ofList (l.toList.drop "sandbox author: scratch ".length))
    else none

/-- The judging directory that `accept --keep` names in `text`: the word after
`judging directory kept: `, up to a space or a `)`. -/
def keptDir (text : String) : Option String :=
  match text.splitOn "judging directory kept: " with
  | _ :: after :: _ =>
    let w := after.toList.takeWhile fun c => !c.isWhitespace && c != ')'
    if w.isEmpty then none else some (String.ofList w)
  | _ => none

/-- The end-to-end accept passed: exit 0, the verdict on standard output, and the kept judging
directory named under `keep`'s `tmp`. -/
def accepted (code : UInt32) (out err : String) (keep : FilePath) : Bool :=
  code == 0 && Workspace.has out "VERDICT: ACCEPTED" &&
    match keptDir (out ++ err) with
    | some d => d.startsWith s!"{keep}/tmp/"
    | none => false

private def ran (code : UInt32) (out err : String) (timedOut := false) : Ran :=
  { code, out := trim out, err, rawOut := out, timedOut }

#guard refused "twice" (ran 2 "" "sandbox: --workspace is given twice\nusage: x\n")
#guard !refused "twice" (ran 1 "" "sandbox: --workspace is given twice\n")
#guard !refused "twice" (ran 2 "\n" "sandbox: --workspace is given twice\n")
#guard !refused "twice" (ran 2 "" "sandbox: usage\n")
#guard !refused "twice" (ran 2 "" "twice" (timedOut := true))
#guard rootRefused (ran 2 "" "sandbox: run it as a normal user, not root\n")
#guard !rootRefused (ran 1 "" "sandbox: run it as a normal user, not root\n")
#guard !rootRefused (ran 2 "" "sandbox: x\n")
#guard toolRefused "/t" (ran 2 "" "sandbox author: scratch /s\nsandbox: missing regular tool /t\nusage: x\n")
#guard !toolRefused "/t" (ran 2 "" "sandbox author: scratch /s\nsandbox: missing regular tool /u\nusage: x\n")
#guard !toolRefused "/t" (ran 2 "" "sandbox: missing regular tool /t\n")
#guard !toolRefused "/t" (ran 2 "" "x sandbox: missing regular tool /t\nusage: x\n")
#guard !toolRefused "/t" (ran 126 "" "sandbox: missing regular tool /t\nusage: x\n")
#guard !toolRefused "/t" (ran 2 "x" "sandbox: missing regular tool /t\nusage: x\n")
#guard printedScratch "a\nsandbox author: scratch /tmp/tmp.x y\nb" == some "/tmp/tmp.x y"
#guard printedScratch "sandbox: scratch /tmp/x\n" == none
#guard keptDir "x (judging directory kept: /s/tmp/a)\n" == some "/s/tmp/a"
#guard keptDir "judging directory kept: /s/tmp/a b" == some "/s/tmp/a" && keptDir "nothing" == none
#guard accepted 0 "VERDICT: ACCEPTED\n" "judging directory kept: /k/tmp/j\n" "/k"
#guard !accepted 1 "VERDICT: ACCEPTED\n" "judging directory kept: /k/tmp/j\n" "/k"
#guard !accepted 0 "VERDICT: REJECTED\n" "judging directory kept: /k/tmp/j\n" "/k"
#guard !accepted 0 "VERDICT: ACCEPTED\n" "judging directory kept: /elsewhere/j\n" "/k"
#guard !accepted 0 "VERDICT: ACCEPTED\n" "" "/k"

/-! ### The fixture -/

/-- The wrapper's fixture: a repository whose path holds a space, with each path the author policy
checks, the gate binary linked in, an empty toolchain directory and a scratch directory. -/
structure Fx where
  base : FilePath
  repo : FilePath
  tool : FilePath
  scratch : FilePath
  ws : FilePath
  /-- The last directory that the policy checks. -/
  packages : FilePath
  gate : FilePath
  /-- `lean`, a stub that prints `FIXTURE_TOOL` for `--print-prefix` and exits with
  `FIXTURE_LEAN_EXIT`, and exits 65 when its working directory is not `FIXTURE_REPO`. -/
  stubBin : FilePath
  /-- `lean`, a link to the toolchain's own binary: the tool cases hide `/bin/bash`, which a stub
  might need. -/
  leanBin : FilePath

/-- The fixture's environment: `PATH` with `bin` first, `TMPDIR` (the base unless `tmpdir` is
given), and `FIXTURE_TOOL`, `FIXTURE_LEAN_EXIT` and `FIXTURE_REPO` for the stub. -/
def Fx.env (fx : Fx) (tool : FilePath) (bin : FilePath) (leanExit : Nat := 0)
    (tmpdir : Option FilePath := none) : Array (String × Option String) :=
  #[("PATH", some s!"{bin}:/usr/bin:/bin"), ("FIXTURE_TOOL", some tool.toString),
    ("FIXTURE_LEAN_EXIT", some (toString leanExit)), ("FIXTURE_REPO", some fx.repo.toString),
    ("TMPDIR", some (tmpdir.getD fx.base).toString)]

/-- The fixture's gate on `args`, from the fixture's base. -/
def Fx.gateRun (fx : Fx) (args : List String) (tool : Option FilePath := none) (leanExit : Nat := 0)
    (tmpdir : Option FilePath := none) : IO Ran :=
  spawnRun fx.gate.toString args.toArray (fx.env (tool.getD fx.tool) fx.stubBin leanExit tmpdir)
    15000 (cwd := some fx.base)

/-- `sandbox author args`, run by the fixture's gate. -/
def Fx.author (fx : Fx) (args : List String) (tool : Option FilePath := none) (leanExit : Nat := 0)
    (tmpdir : Option FilePath := none) : IO Ran :=
  fx.gateRun ("sandbox" :: "author" :: args) tool leanExit tmpdir

def Fx.make (root base : FilePath) : IO Fx := do
  let repo := base / "repo space"
  let ws := repo / "examples" / "ws"
  let fx : Fx :=
    { base, repo, tool := base / "tool", scratch := base / "scratch", ws,
      packages := repo / "core" / ".lake" / "packages", gate := repo / ".lake" / "build" / "bin" / "mitos-gate",
      stubBin := base / "fixture-bin", leanBin := base / "lean-bin" }
  for d in [ws, repo / "core" / "Mitos", fx.packages, fx.tool,
      fx.scratch, fx.gate.parent.get!, fx.stubBin, fx.leanBin] do
    IO.FS.createDirAll d
  for f in [repo / "lean-toolchain", repo / "lake-manifest.json", repo / "core" / "lake-manifest.json"] do
    IO.FS.writeFile f ""
  let gate := Workspace.gateBin root
  let linked ← Workspace.runProc "ln" #[gate.toString, fx.gate.toString]
  unless linked.exitCode == 0 do Workspace.runOk "cp" #["-p", gate.toString, fx.gate.toString]
  let stub := fx.stubBin / "lean"
  IO.FS.writeFile stub ("#!/bin/sh\ntest \"$*\" = \"--print-prefix\" || exit 64\n" ++
    "test \"$(pwd -P)\" = \"$FIXTURE_REPO\" || exit 65\n" ++
    "printf '%s\\n' \"$FIXTURE_TOOL\"\nexit \"$FIXTURE_LEAN_EXIT\"\n")
  Workspace.runOk "chmod" #["755", stub.toString]
  let some lean ← Workspace.findOnPath "lean" | throw <| IO.userError "lean is not on PATH"
  let out ← Workspace.runProc lean.toString #["--print-prefix"] (cwd := some root)
    (timeoutMs := some 30000)
  unless out.exitCode == 0 do throw <| IO.userError s!"lean --print-prefix failed: {out.stderr}"
  let prefixDir ← IO.FS.realPath (trim out.stdout)
  Workspace.runOk "ln" #["-s", (prefixDir / "bin" / "lean").toString, (fx.leanBin / "lean").toString]
  return fx

/-! ### The cases -/

/-- `author root refusal`: the fixture's command under `unshare --user --map-root-user`, where the
caller's effective user id is 0. The refusal comes first: no default scratch directory is made
under `TMPDIR` (the base) and none is printed. -/
def Fx.rootCase (fx : Fx) : CheckM Unit := do
  let before ← fx.base.readDir
  let r ← spawnRun "/usr/bin/unshare"
    #["--user", "--map-root-user", "--", fx.gate.toString, "sandbox", "author", "accept",
      "--workspace", fx.ws.toString] (fx.env fx.tool fx.stubBin) 15000 (cwd := some fx.base)
  let made := (← fx.base.readDir).filter fun e => !before.any (·.fileName == e.fileName)
  expect "author root refusal"
    (rootRefused r && made.isEmpty && (printedScratch r.err).isNone)
    s!"{r.code}, {repr r.rawOut}, {repr r.err}, made {made.map (·.fileName)}"

def Fx.refusal (fx : Fx) (name : String) (args : List String) (reason : String)
    (tool : Option FilePath := none) (leanExit : Nat := 0) : CheckM Unit := do
  let r ← fx.author args tool leanExit
  expect name (refused reason r) s!"{r.code}, {repr r.rawOut}, {repr (r.err.take 512).toString}"

/-- The wrapper's cases, in its order. -/
def Fx.cases (fx : Fx) : CheckM Unit := do
  let absent := fx.base / "absent"
  for (args, reason) in [([], "expected accept --workspace <dir>"), (["--scratch"], "--scratch needs a directory")] do
    let r ← fx.author args
    expect "author usage:" (refused reason r && Workspace.has r.err "usage:")
      s!"{r.code}, {repr r.rawOut}, {repr r.err}"
  fx.refusal "author scratch directory" ["--scratch", absent.toString] "scratch directory"
  fx.refusal "author workspace directory" ["accept", "--workspace", absent.toString] "workspace directory"
  fx.refusal "author twice" ["accept", "--workspace", fx.ws.toString, "--workspace", fx.ws.toString] "twice"
  let invalid := fx.base / "scratch\n"
  IO.FS.createDir invalid
  fx.refusal "author preserves the path for validation"
    ["--scratch", invalid.toString, "accept", "--workspace", fx.ws.toString] "sandbox: invalid path"
  let invalidTool := fx.base / "tool\n"
  IO.FS.createDir invalidTool
  fx.refusal "author preserves toolchain prefix"
    ["--scratch", fx.scratch.toString, "accept", "--workspace", fx.ws.toString] "sandbox: invalid path"
    (tool := some invalidTool)
  IO.FS.removeDir fx.packages
  let r ← fx.author ["--scratch", fx.scratch.toString, "accept", "--workspace", "examples/ws"]
  expect "author propagates real policy refusal"
    (refused "sandbox:" r && Workspace.has r.err "packages") s!"{r.code}, {repr r.rawOut}, {repr r.err}"
  -- The toolchain prefix through a link reaches `authorPolicy` as its real path, which the
  -- policy checks before `packages`.
  let link := fx.base / "tool-link"
  Workspace.runOk "ln" #["-s", fx.tool.toString, link.toString]
  let r ← fx.author ["--scratch", fx.scratch.toString, "accept", "--workspace", "examples/ws"]
    (tool := some link)
  expect "author resolves the toolchain prefix"
    (refused "packages" r && !Workspace.has r.err "real path") s!"{r.code}, {repr r.rawOut}, {repr r.err}"
  -- A relative scratch directory is taken from the repository, as the workspace is; from the
  -- base, where the gate runs, the path does not exist.
  let r ← fx.author ["--scratch", "examples/ws/../../../scratch", "accept", "--workspace", "examples/ws"]
  expect "author relative scratch taken from the repository"
    (refused "packages" r && printedScratch r.err == some fx.scratch.toString)
    s!"{r.code}, {repr r.rawOut}, {repr r.err}"
  let before ← fx.base.readDir
  let r ← fx.author ["accept", "--workspace", "examples/ws"]
  let after ← fx.base.readDir
  let made := after.filter fun e => !before.any (·.fileName == e.fileName)
  let printed := printedScratch r.err
  let kept ← match made.toList with
    | [e] => e.path.isDir
    | _ => pure false
  expect "author default scratch kept after refusal"
    (refused "sandbox:" r && kept && printed == (made[0]?.map (·.path.toString)))
    s!"{r.code}, {repr r.rawOut}, {repr r.err}, made {made.map (·.fileName)}"
  -- Through a `TMPDIR` that is a link, the new scratch directory reaches `authorPolicy` as its real
  -- path, which the policy checks before `packages`.
  let tmpReal := fx.base / "tmpdir"
  let tmpLink := fx.base / "tmpdir-link"
  IO.FS.createDir tmpReal
  Workspace.runOk "ln" #["-s", tmpReal.toString, tmpLink.toString]
  let r ← fx.author ["accept", "--workspace", "examples/ws"] (tmpdir := some tmpLink)
  expect "author default scratch through a linked TMPDIR"
    (refused "packages" r && !Workspace.has r.err "real path" &&
      ((printedScratch r.err).map (·.startsWith s!"{tmpReal}/")).getD false)
    s!"{r.code}, {repr r.rawOut}, {repr r.err}"
  IO.FS.createDir fx.packages
  fx.refusal "author refuses a failed lean --print-prefix"
    ["--scratch", fx.scratch.toString, "accept", "--workspace", fx.ws.toString]
    "could not read toolchain prefix" (leanExit := 3)
  let r ← fx.gateRun ["sandbox", "argv", "worker", "--", "/usr/bin/true"]
  expect "sandbox argv is refused" (refused "expected sandbox author" r)
    s!"{r.code}, {repr r.rawOut}, {repr r.err}"

/-- `author hands the command /dev/null and pipes`: the caller's descriptor 0 is a regular file
and 1 and 2 are two logs, which `Sandbox.spawn` never passes on, and the command starts: the
fixture's gate, inside the author policy, prints `accept`'s usage through the author entry's error
pipe onto the error log, nothing onto the output log, and exits 2. No `sandbox: ` line, the entry's
refusal or the closer's error, is printed. -/
def Fx.pipesCase (fx : Fx) : CheckM Unit := do
  let input := fx.base / "stdin"
  let outLog := fx.base / "author.out"
  let errLog := fx.base / "author.err"
  IO.FS.writeFile input "a regular file\n"
  IO.FS.writeFile outLog ""
  IO.FS.writeFile errLog ""
  let r ← spawnRun "/bin/bash"
    #["-c", "exec 0<\"$1\" 1>>\"$2\" 2>>\"$3\"; shift 3; exec \"$@\"", "sh", input.toString,
      outLog.toString, errLog.toString, fx.gate.toString, "sandbox", "author", "--scratch",
      fx.scratch.toString, "accept", "--workspace", fx.ws.toString] (fx.env fx.tool fx.stubBin) 60000
      (cwd := some fx.base)
  let out ← IO.FS.readFile outLog
  let err ← IO.FS.readFile errLog
  expect "author hands the command /dev/null and pipes"
    (r.holds (r.code == 2) && out.isEmpty && Workspace.has err "mitos-gate accept --workspace" &&
      !Workspace.has err "sandbox: " && !Workspace.has err "usage: lake exe")
    s!"{r.code}, {repr out}, {repr (err.take 600).toString}"

/-- `launch refuses a missing <tool>`: in a user and mount namespace of its own, with the caller's
user id and its capabilities kept, a bind of `/dev/null` over the tool takes its regular file away,
then the fixture's gate runs, and `Sandbox.spawn` refuses (`Refusal.tool`). -/
def Fx.toolCases (fx : Fx) : CheckM Unit := do
  let script := "mount --bind /dev/null \"$1\" && shift && exec \"$@\""
  for tool in tools do
    let r ← spawnRun "/usr/bin/unshare"
      (#["--user", "--map-current-user", "--mount", "--keep-caps", "--", "/bin/bash", "-c", script,
        "sh", tool, fx.gate.toString, "sandbox", "author", "--scratch", fx.scratch.toString,
        "accept", "--workspace", fx.ws.toString]) (fx.env fx.tool fx.leanBin) 30000
      (cwd := some fx.base)
    expect s!"launch refuses a missing {tool}" (toolRefused tool r)
      s!"{r.code}, {repr r.rawOut}, {repr (r.err.take 512).toString}"

/-! ### The end-to-end accept -/

/-- The peak address space and resident memory of each Lean process, in KiB, with the number of
reads, and the largest file under the scratch directory's `tmp`. -/
structure Peaks where
  procs : List (String × Nat × Nat × Nat) := []
  largest : Nat := 0

/-- The processes the sampler follows, by the `Name:` of their status. -/
def watched : List String := ["lean", "lake", "leanchecker", "lean4export", "mitos-gate"]

/-- The `kB` number of the status line that starts with `key`. -/
def statusKb (status key : String) : Option Nat :=
  (status.splitOn "\n").findSome? fun l =>
    if l.startsWith key then
      match (l.splitOn " ").filter (· ≠ "") |>.reverse with
      | "kB" :: n :: _ => (trim n).toNat?
      | _ => none
    else none

#guard statusKb "Name:\tlean\nVmPeak:\t  123456 kB\nVmHWM:\t   42 kB\n" "VmPeak:" == some 123456
#guard statusKb "VmHWM:\t   42 kB\n" "VmHWM:" == some 42 && statusKb "VmHWM:\t 42\n" "VmHWM:" == none

/-- One sample: every watched process's status, and the files under `tmp`. -/
def sample (tmp : FilePath) (p : Peaks) : IO Peaks := do
  let mut procs := p.procs
  for e in ← (FilePath.mk "/proc").readDir do
    unless !e.fileName.isEmpty && e.fileName.all Char.isDigit do continue
    let some status ← (try pure (some (← IO.FS.readFile (e.path / "status"))) catch _ => pure none)
      | continue
    let name := ((status.splitOn "\n").headD "").replace "Name:\t" ""
    unless watched.contains name do continue
    let peak := (statusKb status "VmPeak:").getD 0
    let hwm := (statusKb status "VmHWM:").getD 0
    let (p0, h0, n0) := (procs.lookup name).getD (0, 0, 0)
    procs := (name, max p0 peak, max h0 hwm, n0 + 1) :: procs.filter (·.1 != name)
  let mut largest := p.largest
  if ← tmp.isDir then
    for f in ← (try tmp.walkDir catch _ => pure #[]) do
      try
        let m ← f.symlinkMetadata
        if m.type == .file then largest := max largest m.byteSize.toNat
      catch _ => pure ()
  return { procs, largest }

def Peaks.note (p : Peaks) : String :=
  let procs := (p.procs.map (·.1)).toArray.qsort (· < ·)
  let shown := procs.toList.filterMap fun n => (p.procs.lookup n).map fun (peak, hwm, reads) =>
    s!"{n} {peak / 1024} MiB, resident {hwm / 1024} MiB ({reads} reads)"
  (if shown.isEmpty then "no process read" else ", ".intercalate shown) ++
    s!"; largest file in the scratch tmp {p.largest} bytes"

def endToEnd (root base : FilePath) (paranoid : Bool) : CheckM Unit := do
  let status : IO String := do
    let out ← Workspace.runProc "git" #["status", "--porcelain", "--", "examples/acme"] (cwd := some root)
      (timeoutMs := some 60000)
    unless out.exitCode == 0 do throw <| IO.userError s!"git status failed: {out.stderr}"
    return out.stdout
  let before ← status
  let label := if paranoid then "--paranoid" else "default"
  let keep := base / s!"e2e-scratch-{if paranoid then "paranoid" else "default"}"
  IO.FS.createDir keep
  let args := #["sandbox", "author", "--scratch", keep.toString, "accept", "--workspace",
    "examples/acme", "--plugin", "ToyRequire", "--model", "Models.ToyRequire.model", "--keep"] ++
    (if paranoid then #["--paranoid"] else #[])
  let run ← IO.asTask (Workspace.runGate root args (cwd := some root) (timeoutMs := some 1500000))
    .dedicated
  let mut peaks : Peaks := {}
  repeat
    if ← IO.hasFinished run then break
    peaks ← sample (keep / "tmp") peaks
    IO.sleep 200
  let out ← IO.ofExcept (← IO.wait run)
  let kept := (keptDir (out.stdout ++ out.stderr)).getD ""
  let good := accepted out.exitCode out.stdout out.stderr keep && (← (FilePath.mk kept).isDir)
  expect s!"end to end ToyRequire {label}" good
    s!"exit {out.exitCode}: {String.ofList ((out.stdout ++ out.stderr).toList.reverse.take 600).reverse}"
  expect s!"note peak address space {label}: {peaks.note}" true
  let now ← status
  expect s!"end to end ToyRequire {label}: the workspace is unchanged" (now == before) now

def run (ctx : Context) : CheckM Unit := do
  let root ← IO.FS.realPath ctx.root
  IO.FS.withTempDir fun tmp => do
    let base ← IO.FS.realPath tmp
    -- The refusal cases count new entries in fx.base while the parallel
    -- end-to-end cases create their scratch directories directly under base.
    let fx ← Fx.make root (base / "fixture")
    fx.rootCase
    if (← effectiveUid) == some 0 then
      expect "the author cases run as a normal user" false
        "a root caller is refused by sandbox author; run the suite as a normal user"
      return
    let casesSharingScratch : CheckM Unit := do fx.cases; fx.pipesCase; fx.toolCases
    runCases ctx ctx.jobs
      [casesSharingScratch, endToEnd root base false, endToEnd root base true]

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.SandboxAuthor
