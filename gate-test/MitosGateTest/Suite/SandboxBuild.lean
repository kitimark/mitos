module

public import MitosGate.SandboxCli
public import MitosGate.Util
public import MitosGateTest.Cases
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.SandboxProbes
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate sandbox build` (`MitosGate.SandboxCli`), which CI runs on `examples/acme` (#720): the
fixture's gate builds a small workspace whose one module runs code while it builds.

- That code cannot write beside the gate binary, in core or beside the workspace's sources, read the
  Git folder, see a variable of the caller or join the caller's network, and what it prints starts no
  workflow command. A plain `lake build` of the same workspace lets every one of these through, so a
  probe that can no longer fail shows up.
- A link that the build leaves in `.lake` fails the command, as a warning does.
- The refusals before anything runs.

`Suite.SandboxArgv` pins the policy's command and its path checks, and `Suite.SandboxProbes` attacks
the launch that every policy shares. The cases need `bwrap` and a normal user.
-/

namespace MitosGateTest.Suite.SandboxBuild

open System (FilePath)
open MitosGate
open MitosGateTest.Suite.SandboxProbes (Ran spawnRun effectiveUid)

/-- A repository with one workspace, `examples/ws`, that builds the library `Planted`. -/
structure Fx where
  repo : FilePath
  ws : FilePath
  gate : FilePath
  env : Array (String × Option String)

def Fx.make (root base : FilePath) (name planted : String) : IO Fx := do
  let repo := base / name
  let ws := repo / "examples" / "ws"
  let gate := repo / ".lake" / "build" / "bin" / "mitos-gate"
  for d in [ws, repo / "core", repo / ".git", gate.parent.get!] do IO.FS.createDirAll d
  IO.FS.writeFile (repo / ".git" / "HEAD") "secret"
  let pin ← IO.FS.readFile (root / "lean-toolchain")
  for d in [repo, ws] do IO.FS.writeFile (d / "lean-toolchain") pin
  IO.FS.writeFile (ws / "lakefile.toml")
    "name = \"ws\"\ndefaultTargets = [\"Planted\"]\n\n[[lean_lib]]\nname = \"Planted\"\n"
  -- Lake writes a missing manifest beside the sources, which the policy refuses.
  IO.FS.writeFile (ws / "lake-manifest.json")
    "{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": [], \"name\": \"ws\"}\n"
  IO.FS.writeFile (ws / "Planted.lean") planted
  let built := Workspace.gateBin root
  let linked ← Workspace.runProc "ln" #[built.toString, gate.toString]
  unless linked.exitCode == 0 do Workspace.runOk "cp" #["-p", built.toString, gate.toString]
  let out ← Workspace.runProc "lean" #["--print-prefix"] (cwd := some root) (timeoutMs := some 30000)
  unless out.exitCode == 0 do throw <| IO.userError s!"lean --print-prefix failed: {out.stderr}"
  let bin := FilePath.mk (trim out.stdout) / "bin"
  return { repo, ws, gate, env := #[("PATH", some s!"{bin}:/usr/bin:/bin"),
    ("HOME", some base.toString), ("LAKE_NO_CACHE", some "1"), ("MITOS_PROBE", some "1")] }

def Fx.sandbox (fx : Fx) (args : List String) : IO Ran :=
  spawnRun fx.gate.toString ("sandbox" :: args).toArray fx.env 120000 (cwd := some fx.repo)

def Fx.build (fx : Fx) : IO Ran := fx.sandbox ["build", "--workspace", "examples/ws"]

/-- The control: Lake with no sandbox, as CI built the workspace before #720. -/
def Fx.plain (fx : Fx) : IO Ran :=
  spawnRun "lake" #["build"] fx.env 120000 (cwd := some fx.ws)

def seen (r : Ran) : String := s!"{r.code}, {repr r.rawOut}, {repr r.err}"

def olean (fx : Fx) : FilePath := fx.ws / ".lake" / "build" / "lib" / "lean" / "Planted.olean"

/-- The attacks of `hostile`, by the names it reports. -/
def attacks : List String := ["gate", "core", "source", "git", "env", "net"]

/-- A module that tries each attack while it builds and writes what came of it to `.lake/report`,
where the policy lets it write. `net` is the network namespace of the caller. -/
def hostile (repo ws : FilePath) (net : String) : String :=
  let path := fun (p : FilePath) => reprStr p.toString
  s!"def attempt (name : String) (act : IO Unit) : IO String := do
  try act; return name ++ \" open\\n\" catch _ => return name ++ \" blocked\\n\"

#eval show IO Unit from do
  let gate ← attempt \"gate\" (IO.FS.writeFile {path (repo / ".lake" / "build" / "bin" / "planted")} \"\")
  let core ← attempt \"core\" (IO.FS.writeFile {path (repo / "core" / "planted")} \"\")
  let source ← attempt \"source\" (IO.FS.writeFile {path (ws / "planted")} \"\")
  let git ← attempt \"git\" (discard <| IO.FS.readFile {path (repo / ".git" / "HEAD")})
  let env ← attempt \"env\" do
    if (← IO.getEnv \"MITOS_PROBE\").isNone then throw <| IO.userError \"no variable\"
  let net ← attempt \"net\" do
    let r ← IO.Process.output \{ cmd := \"/usr/bin/readlink\", args := #[\"/proc/self/ns/net\"] }
    if r.stdout != {reprStr net} then throw <| IO.userError \"another network\"
  IO.FS.writeFile {path (ws / ".lake" / "report")} (gate ++ core ++ source ++ git ++ env ++ net)
  IO.println \"x\\n::error::forged\"
"

/-- What `hostile` reports when every attack ended as `how`. -/
def report (how : String) : String := String.join (attacks.map fun a => s!"{a} {how}\n")

/-- A line of what `r` printed starts a workflow command. -/
def forges (r : Ran) : Bool :=
  (r.rawOut.splitOn "\n" ++ r.err.splitOn "\n").any fun l => decide (startsCommand l)

def netOf : IO String := do
  let r ← Workspace.runProc "/usr/bin/readlink" #["/proc/self/ns/net"]
  unless r.exitCode == 0 do throw <| IO.userError s!"cannot read the network namespace: {r.stderr}"
  return r.stdout

def cleanCase (root base : FilePath) : CheckM Unit := do
  let fx ← Fx.make root base "clean" "theorem planted : True := trivial\n"
  let r ← fx.build
  let files := ((← fx.ws.readDir).map (·.fileName)).qsort (· < ·)
  expect "a clean workspace builds" (r.holds (r.code == 0) && (← (olean fx).pathExists)) (seen r)
  expectEq "only .lake is new in the workspace" files
    #[".lake", "Planted.lean", "lake-manifest.json", "lakefile.toml", "lean-toolchain"]

def warningCase (root base : FilePath) : CheckM Unit := do
  let planted := "def planted (x : Nat) : Nat := 0\n"
  let r ← (← Fx.make root base "warning" planted).build
  let plain ← (← Fx.make root base "warning-plain" planted).plain
  expect "a warning fails the build" (r.holds (r.code != 0 && Workspace.has r.rawOut "warning: Planted.lean"))
    (seen r)
  expect "a plain lake build passes the same warning" (plain.holds (plain.code == 0)) (seen plain)

def hostileCase (root base : FilePath) : CheckM Unit := do
  let net ← netOf
  for (name, sandboxed) in [("hostile", true), ("hostile-plain", false)] do
    let fx ← Fx.make root base name ""
    IO.FS.writeFile (fx.ws / "Planted.lean") (hostile fx.repo fx.ws net)
    let r ← if sandboxed then fx.build else fx.plain
    let file := fx.ws / ".lake" / "report"
    let got ← if ← file.pathExists then IO.FS.readFile file else pure ""
    let label := if sandboxed then "in the sandbox" else "with no sandbox"
    expect s!"the planted module builds {label}" (r.holds (r.code == 0)) (seen r)
    expectEq s!"the attacks {label}" got (report (if sandboxed then "blocked" else "open"))
    expect s!"what it prints {label}"
      (Workspace.has (r.rawOut ++ r.err) "forged" && forges r == !sandboxed) (seen r)

def linkCase (root base : FilePath) : CheckM Unit := do
  let fx ← Fx.make root base "link" ("#eval show IO Unit from do\n" ++
    "  let r ← IO.Process.output { cmd := \"/bin/ln\", args := #[\"-s\", \"/etc/passwd\", \".lake/link\"] }\n" ++
    "  unless r.exitCode == 0 do throw <| IO.userError r.stderr\n")
  let r ← fx.build
  expect "a link that the build leaves fails"
    (r.holds (r.code == 1 && Workspace.has r.err "link is neither a regular file nor a directory"))
    (seen r)

def refusalCase (root base : FilePath) : CheckM Unit := do
  let fx ← Fx.make root base "refusal" "theorem planted : True := trivial\n"
  let refused := fun (name : String) (args : List String) (reason : String) => do
    let r ← fx.sandbox args
    expect name (r.holds (r.code == 2 && r.rawOut.isEmpty && Workspace.has r.err reason) &&
      !(← (olean fx).pathExists)) (seen r)
  let ws := fx.ws.toString
  let usage := "expected build --workspace <dir>"
  for (name, args) in [("nothing", []), ("no directory", ["--workspace"]),
      ("an empty directory", ["--workspace", ""]), ("a target", ["--workspace", ws, "Planted"]),
      ("no option", [ws])] do
    refused s!"build usage, {name}" ("build" :: args) usage
  refused "build workspace directory" ["build", "--workspace", (base / "absent").toString]
    "workspace directory"
  refused "build workspace equal to repo" ["build", "--workspace", "."] "inside"
  refused "build workspace in core" ["build", "--workspace", "core"] "overlaps"
  let lake := fx.ws / ".lake"
  Workspace.runOk "rm" #["-rf", lake.toString]
  Workspace.runOk "ln" #["-s", base.toString, lake.toString]
  refused "build output through a link" ["build", "--workspace", ws] "real path"
  IO.FS.removeFile lake
  let r ← spawnRun "/usr/bin/unshare" #["--user", "--map-root-user", "--", fx.gate.toString,
    "sandbox", "build", "--workspace", ws] fx.env 15000 (cwd := some fx.repo)
  expect "build root refusal"
    (r.holds (r.code == 2 && Workspace.has r.err "normal user") && !(← lake.pathExists)) (seen r)

def run (ctx : Context) : CheckM Unit := do
  let root ← IO.FS.realPath ctx.root
  if (← effectiveUid) == some 0 then
    expect "the build cases run as a normal user" false
      "a root caller is refused by sandbox build; run the suite as a normal user"
    return
  IO.FS.withTempDir fun tmp => do
    let base ← IO.FS.realPath tmp
    runCases ctx ctx.jobs
      ([cleanCase, warningCase, hostileCase, linkCase, refusalCase].map fun c => c root base)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.SandboxBuild
