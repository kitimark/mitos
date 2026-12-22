module

public import MitosGate.CheatsRun
public import MitosGate.Excerpt
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
The CI log stays free of workflow commands: the gate binary that `lake test` built runs on hostile
file names, manifests and arguments, the cheat runner on hostile case names and options, and the
excerpt of a failed comparator log on hostile output, and no line of what they print starts a
command that GitHub's runner reads, while the hostile text still shows.
-/

namespace MitosGateTest.Suite.CiLogSanitize

open MitosGate
open System (FilePath)

structure CiCase where
  name : String
  args : List String := []
  files : List (String × String) := []
  toy : Bool := false
  linkPackages : Bool := false
  /-- Lines checked in place of a `mitos-gate` run. The comparator excerpt is this case. -/
  direct : Option (List String) := none

/-- A manifest whose package name holds workflow commands, after a line break of each kind. -/
def hostileManifest : String :=
  "{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": [{\"type\": \"git\", " ++
    "\"name\": \"x##[warning]forged\\r::warning::forged\\n::error::forged\", \"url\": \"u\", \"rev\": \"r\"}]}"

def ciCases (root : String) : List CiCase :=
  let plugin := "import Mitos.Core\n\ntheorem t : True := sorry\n"
  [ { name := "lint, a file argument that starts with ::"
      args := ["lint", "::warning::forged.lean"], files := [("::warning::forged.lean", plugin)] },
    { name := "lint, the legacy form in a file argument"
      args := ["lint", "x##[warning]forged.lean"], files := [("x##[warning]forged.lean", plugin)] },
    { name := "lint, a missing file (an uncaught I/O error)"
      args := ["lint", "##[warning]forged.lean"] },
    { name := "imports, the legacy form in a core file name"
      args := ["imports"], files := [("core/Mitos/x##[warning]forged.lean", "import Lean\n")] },
    { name := "manifests, the legacy form and a CR in a package name"
      args := ["manifests"],
      files := [("examples/acme/lake-manifest.json", hostileManifest)],
      linkPackages := true },
    { name := "extract digest, the legacy form in a plugin's file name"
      args := ["extract", "digest", "--workspace", "::warning::forged"],
      files := [("::warning::forged/Plugins/x##[warning]forged.lean", plugin)] },
    { name := "accept, a CR in an unknown argument"
      args := ["accept", "x\r::warning::forged"] },
    { name := "content-id, the legacy form in a revision that is not a commit"
      args := ["content-id", "##[warning]forged", "HEAD"] },
    { name := "accept, gate 0's line"
      args := ["accept", "--workspace", ".", "--plugin", "P", "--model", "Models.X.model",
        "--mitos-root", root, "--plugin-file", "##[warning]forged.lean"] },
    { name := "accept, gate 1's lines, a plugin file that starts with ::"
      args := ["accept", "--workspace", ".", "--plugin", "ToyRequire", "--model",
        "Models.ToyRequire.model", "--mitos-root", root, "--plugin-file", "::warning::forged.lean"],
      files := [("::warning::forged.lean", plugin)], toy := true },
    { name := "cheats, the legacy form in an option's value"
      args := ["cheats", "--jobs", "##[warning]forged"] },
    { name := "cheats, table rows of cases named :: and with the legacy form"
      args := ["cheats", "::warning::forged", "x##[warning]forged"],
      files := [("eval/cheats/README", ""), ("examples/acme/README", "")] },
    { name := "accept, the comparator excerpt of gates 2 to 6, an error message above the tail"
      direct := some (Excerpt.ofLog <| "error: ##[warning]forged\nx\r::warning::forged\n" ++
        String.join (List.replicate 30 "warning: w\n") ++
        "error: ##[warning]forged\nx\r::warning::forged\n::error::forged") } ]

def runnerLines (out : String) : List String :=
  (out.splitOn "\n").flatMap (·.splitOn "\r")

/-- Why case `c` fails, or `none` when it passes. A case with files runs the gate in a scratch
directory that holds them, and the toy and package cases add what their commands read. -/
def failure (root : FilePath) (c : CiCase) : IO (Option String) := do
  match c.direct with
  | some lines =>
    let text := "\n".intercalate lines
    let bad := (lines.flatMap runnerLines).filter (startsCommand ·)
    if let some l := bad.head? then return some s!"a line starts a workflow command: {l}"
    unless (text.splitOn "forged").length > 1 do return some "the output does not show the hostile text"
    return none
  | none =>
    try
      IO.FS.withTempDir fun dir => do
        for (rel, txt) in c.files do
          if let some p := (dir / rel).parent then IO.FS.createDirAll p
          IO.FS.writeFile (dir / rel) txt
        if c.toy then
          let acme := root / "examples" / "acme"
          copyFile (acme / "lean-toolchain") (dir / "lean-toolchain")
          CheatsRun.copyTree (acme / "Models") (dir / "Models")
        if c.linkPackages then
          IO.FS.createDirAll (dir / "core" / ".lake")
          copyFile (root / "lake-manifest.json") (dir / "lake-manifest.json")
          copyFile (root / "core" / "lake-manifest.json") (dir / "core" / "lake-manifest.json")
          let packages := root / "core" / ".lake" / "packages"
          let link := dir / "core" / ".lake" / "packages"
          let linked ← Workspace.runProc "ln" #["-s", packages.toString, link.toString]
          unless linked.exitCode == 0 do
            throw (IO.userError s!"could not link {packages}: {linked.stderr}")
          Workspace.linkCoreBuild root dir
        let out ← Workspace.runGate root c.args.toArray (cwd := dir)
        let bad := (runnerLines out.stdout ++ runnerLines out.stderr).filter (startsCommand ·)
        if let some l := bad.head? then return some s!"a line starts a workflow command: {l}"
        unless ((out.stdout ++ out.stderr).splitOn "forged").length > 1 do
          return some "the output does not show the hostile text"
        return none
    catch e => return some s!"could not run: {e}"

def run (ctx : Context) : CheckM Unit := do
  for c in ciCases ctx.root.toString do
    let why ← failure ctx.root c
    expect s!"ci-log {c.name}" why.isNone (why.getD "")

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.CiLogSanitize
