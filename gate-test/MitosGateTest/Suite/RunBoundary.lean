module

public import Lean.Data.Json
public import MitosGateTest.Cases
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate run-boundary`, which holds the checks of `.github/scripts/run-boundary.sh`, and the
script, which keeps the glue around the build: every case of the retired `run-boundary.test.sh`
under its label there (B1 to B63), then the cases of what the Lean command does beyond the script
(N1 to N29).

The cases run on small Lake trees, as the script test's did: a base with a `core` package, an
`examples/acme` package that requires it, an `eval/x` package that requires `acme`, and a `run`
package that requires only `core`, built once with real Lake. Each case takes a fresh copy of the
base (`Fx.fresh`). A case the static checks refuse runs twice: the gate binary in the copy, which
must print exactly the one `::error::run-boundary: ...` line, and the script on the copy, which
must stop with that line before it moves `examples/` aside. A case of the glue runs the script
alone, which builds `run/` with `examples/` moved aside and runs `run-boundary --built` after the
build. After each run of the script, `examples/` is back in place and no hold folder is left, as
the script test's `check` asked, except where its `check_result` did not.

Lake runs with `LEAN_PATH` unset, so the builds read only the copies.
-/

namespace MitosGateTest.Suite.RunBoundary

open System (FilePath)
open Lean (Json)
open Workspace (has)

/-- The bound on one call of Lake, the gate or the script. -/
def childMs : Nat := 300000

def clip (s : String) : String :=
  if s.length > 600 then "..." ++ String.ofList (s.toList.drop (s.length - 600)) else s

/-- What one call printed. -/
structure Out where
  code : UInt32
  out : String
  err : String

def Out.all (o : Out) : String := o.out ++ o.err

def Out.show (o : Out) : String :=
  s!"exit {o.code}, stdout {repr (clip o.out)}, stderr {repr (clip o.err)}"

/-- The scratch folders of one run of the suite. -/
structure Fx where
  /-- The repository whose gate binary and script run. -/
  root : FilePath
  work : FilePath
  /-- `PATH` as the suite found it. -/
  path : String
  toolchain : String
  treeSuffix : String := ""

namespace Fx

def base (fx : Fx) : FilePath := fx.work / "base"
def tree (fx : Fx) : FilePath := fx.work / s!"tree{fx.treeSuffix}"
def script (fx : Fx) : FilePath := fx.root / ".github" / "scripts" / "run-boundary.sh"
def lakefile (fx : Fx) : FilePath := fx.tree / "run" / "lakefile.toml"
def manifest (fx : Fx) : FilePath := fx.tree / "run" / "lake-manifest.json"
def coreManifest (fx : Fx) : FilePath := fx.tree / "core" / "lake-manifest.json"

/-- Run `cmd` with `LEAN_PATH` unset and `PATH` led by `pathFirst`. -/
def proc (fx : Fx) (cmd : String) (args : Array String) (cwd : Option FilePath := none)
    (pathFirst : List FilePath := []) : IO Out := do
  let path := ":".intercalate (pathFirst.map (·.toString) ++ [fx.path])
  let r ← Workspace.runProc cmd args cwd #[("LEAN_PATH", none), ("PATH", some path)] (some childMs)
  return { code := r.exitCode, out := r.stdout, err := r.stderr }

/-- Lake, which must succeed. -/
def lake (fx : Fx) (args : Array String) : IO Unit := do
  let o ← fx.proc "lake" args
  unless o.code == 0 do
    throw <| IO.userError s!"lake {args} failed: {o.show}"

/-- `mitos-gate run-boundary <args>` in the copy. -/
def gate (fx : Fx) (args : List String := []) : IO Out := do
  let r ← Workspace.runGate fx.root (#["run-boundary"] ++ args.toArray) (some fx.tree)
    #[("LEAN_PATH", none)] (some childMs)
  return { code := r.exitCode, out := r.stdout, err := r.stderr }

/-- The script on the copy, with `extra` arguments after the copy's path. -/
def run (fx : Fx) (extra : List String := []) (pathFirst : List FilePath := []) : IO Out :=
  fx.proc fx.script.toString (#[fx.tree.toString] ++ extra.toArray) none pathFirst

def append (p : FilePath) (text : String) : IO Unit := do
  IO.FS.writeFile p ((← IO.FS.readFile p) ++ text)

/-- The script test's `package`: a `lakefile.toml` with a name, one default target and a package
directory, and the root toolchain. -/
def package (fx : Fx) (dir : FilePath) (name default pkgs : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "lean-toolchain") fx.toolchain
  IO.FS.writeFile (dir / "lakefile.toml")
    s!"name = \"{name}\"\ndefaultTargets = [\"{default}\"]\npackagesDir = \"{pkgs}\"\n"

def addRequire (dir : FilePath) (name path : String) : IO Unit :=
  append (dir / "lakefile.toml") s!"\n[[require]]\nname = \"{name}\"\npath = \"{path}\"\n"

def addLib (dir : FilePath) (name : String) : IO Unit :=
  append (dir / "lakefile.toml") s!"\n[[lean_lib]]\nname = \"{name}\"\n"

/-- The base tree, built as the script test built it. -/
def setup (fx : Fx) : IO Unit := do
  let b := fx.base
  IO.FS.createDirAll b
  IO.FS.writeFile (b / "lean-toolchain") fx.toolchain
  fx.package (b / "core") "mitos-core" "Core" ".lake/packages"
  addLib (b / "core") "Core"
  IO.FS.writeFile (b / "core" / "Core.lean") "def core : Nat := 1\n"
  fx.package (b / "examples" / "acme") "acme" "Sample" "../../core/.lake/packages"
  addRequire (b / "examples" / "acme") "mitos-core" "../../core"
  addLib (b / "examples" / "acme") "Sample"
  IO.FS.writeFile (b / "examples" / "acme" / "Sample.lean") "def sample : Nat := 7\n"
  IO.FS.writeFile (b / "examples" / "sample.txt") "a fixture\n"
  fx.package (b / "eval" / "x") "x" "X" "../../core/.lake/packages"
  addRequire (b / "eval" / "x") "acme" "../../examples/acme"
  addLib (b / "eval" / "x") "X"
  IO.FS.writeFile (b / "eval" / "x" / "X.lean") "import Sample\n\ndef x : Nat := sample\n"
  fx.package (b / "run") "mitos-run" "mitos-run" "../core/.lake/packages"
  addRequire (b / "run") "mitos-core" "../core"
  append (b / "run" / "lakefile.toml") "\n[[lean_exe]]\nname = \"mitos-run\"\nroot = \"Main\"\n"
  IO.FS.writeFile (b / "run" / "Main.lean") "import Core\n\ndef main : IO UInt32 := return 0\n"
  fx.lake #["--dir", (b / "core").toString, "build"]
  fx.lake #["--dir", (b / "run").toString, "build"]

/-- The script test's `fresh`: a copy of the base, times and all. -/
def fresh (fx : Fx) : IO Unit := do
  if ← fx.tree.pathExists then IO.FS.removeDirAll fx.tree
  Workspace.runOk "cp" #["-a", fx.base.toString, fx.tree.toString]

/-- Change the lines of the copy's `run/lakefile.toml`. -/
def editLines (fx : Fx) (f : List String → List String) : IO Unit := do
  IO.FS.writeFile fx.lakefile ("\n".intercalate (f ((← IO.FS.readFile fx.lakefile).splitOn "\n")))

/-- `sed -i '1a <line>'`. -/
def afterFirst (fx : Fx) (line : String) : IO Unit :=
  fx.editLines fun ls => ls.take 1 ++ [line] ++ ls.drop 1

/-- `sed -i 's/<old>/<new>/'` on every line, once a line. -/
def replaceIn (fx : Fx) (old new : String) : IO Unit :=
  fx.editLines fun ls => ls.map fun l =>
    match l.splitOn old with
    | a :: b :: rest => a ++ new ++ old.intercalate (b :: rest)
    | _ => l

/-- `sed -i '1s/<old>/<new>/'`. -/
def replaceFirstLine (fx : Fx) (old new : String) : IO Unit :=
  fx.editLines fun ls => match ls with
    | l :: rest => (match l.splitOn old with
      | a :: b :: r => a ++ new ++ old.intercalate (b :: r)
      | _ => l) :: rest
    | [] => []

/-- Drop the base's `[[lean_exe]]` table, the last three lines, for a case that declares the
executables inline. -/
def dropExeTable (fx : Fx) : IO Unit :=
  fx.editLines fun ls => ls.take (ls.length - 4) ++ [""]

/-- The script test's `set_defaults`. -/
def setDefaults (fx : Fx) (value : String) : IO Unit :=
  fx.editLines fun ls => ls.map fun l =>
    if l.startsWith "defaultTargets = " then s!"defaultTargets = {value}" else l

def appendLakefile (fx : Fx) (text : String) : IO Unit := append fx.lakefile text

/-- The script test's `relist`: Lake writes the manifest again for the lakefile as it is. -/
def relist (fx : Fx) : IO Unit := do
  IO.FS.removeFile fx.manifest
  fx.lake #["--dir", (fx.tree / "run").toString, "build"]

/-- The manifest of the base, as Lake wrote it. -/
def baseManifest (fx : Fx) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile (fx.base / "run" / "lake-manifest.json")))

def writeJson (p : FilePath) (j : Json) : IO Unit := IO.FS.writeFile p (j.pretty ++ "\n")

/-- The script test's `change_manifest`, with the change written in Lean. -/
def changeManifest (fx : Fx) (f : Json → Json) : IO Unit := do
  writeJson fx.manifest (f (← fx.baseManifest))

/-- `examples/` is back in the copy, and no hold folder is left in `.lake`. -/
def restored (fx : Fx) : IO (Option String) := do
  let want ← IO.FS.readFile (fx.base / "examples" / "sample.txt")
  let got ← try IO.FS.readFile (fx.tree / "examples" / "sample.txt") catch _ => pure "(missing)"
  if got != want then return some s!"examples/ was not restored: {repr got}"
  let lake := fx.tree / ".lake"
  if ← lake.isDir then
    for e in ← lake.readDir do
      if e.fileName.startsWith "run-boundary." then return some s!"hold folder {e.fileName} is left"
  return none

end Fx

open Fx (append writeJson)

/-- `json` with `f` applied to its `packages` array. -/
def editPackages (f : Array Json → Array Json) (j : Json) : Json :=
  match j.getObjValD "packages" with
  | .arr ps => j.setObjVal! "packages" (.arr (f ps))
  | _ => j

/-- The one line the gate prints for `msg`. -/
def errorLine (msg : String) : String := s!"::error::run-boundary: {msg}\n"

/-- The one line the script prints for `msg`. -/
def scriptLine (msg : String) : String := s!"::error::run-boundary.sh: {msg}\n"

def okLine : String :=
  "ok   run/ requires only core, it builds with examples/ moved aside, and each executable root " ++
    "has a public main\n"

def okStatic : String :=
  "ok   run/ holds no link and no lakefile.lean, keeps the root toolchain, fits the lakefile " ++
    "schema, and its manifest lists only core\n"

def okBuilt : String := "ok   each executable root of run/ has a public main\n"

def outside (what : String) : String :=
  s!"run/lakefile.toml has {what}, outside the schema that mitos-gate run-boundary allows; a key " ++
    "or value outside it is a gate/ change"

def linkMsg (path : String) : String :=
  s!"{path} is a symbolic link; run/ holds no symbolic link, because Lake follows a link out of " ++
    "run/ and skips a directory link that dangles once examples/ is moved aside"

def otherMsg (path : String) : String :=
  s!"{path} is not a regular file or a directory; run/ holds only regular files and directories"

def manifestMsg : String :=
  "run/lake-manifest.json may list only «mitos-core» at ../core, the git packages " ++
    "core/lake-manifest.json pins, and packagesDir ../core/.lake/packages, each entry field for " ++
    "field as Lake writes it"

def noDefaultsMsg : String :=
  "run/lakefile.toml has no defaultTargets, or an empty one, so lake --dir run build builds " ++
    "nothing; name every lean_lib and lean_exe of run/ in defaultTargets"

def leftOutMsg (names : String) : String :=
  s!"run/lakefile.toml leaves {names} out of defaultTargets, so the build with examples/ moved " ++
    "aside does not reach them; name every lean_lib and lean_exe of run/ in defaultTargets"

def noMainMsg (ir root : String) : String :=
  s!"{ir} defines no _lean_main: the root {root} of a lean_exe of run/ has no public main, because " ++
    "in a module a main without public is private, and the linker then takes another main from " ++
    "the toolchain's libraries, one that behaves as lean4export and exits 0"

def coreRequire : String := "{name = \"mitos-core\", path = \"../core\"}"

/-- The gate's one line, exactly, for a refusal; `prefixOnly` when only the start of the message is
fixed, as for Lake's own TOML error. -/
def gateRefuses (o : Out) (msg : String) (prefixOnly : Bool := false) : Bool :=
  o.code == 1 && o.out.isEmpty &&
    (if prefixOnly then o.err.startsWith s!"::error::run-boundary: {msg}" && (o.err.splitOn "\n").length == 2
     else o.err == errorLine msg)

/-- A static refusal: the gate in the copy prints exactly the one line for `msg` and exits 1, and
the script on the copy stops with the same line before the move. -/
def refuse (fx : Fx) (name msg : String) (prefixOnly : Bool := false) : CheckM Unit := do
  let g ← fx.gate
  expect name (gateRefuses g msg prefixOnly) s!"{g.show}, want {repr (errorLine msg)}"
  let s ← fx.run
  let line := if prefixOnly then s!"::error::run-boundary: {msg}" else errorLine msg
  let r ← fx.restored
  expect s!"{name}: run-boundary.sh stops before the move"
    (s.code == 1 && has s.all line && !has s.all "ok   run/" && r.isNone)
    s!"{s.show}, {r.getD "restored"}"

/-- The script test's `check`: the script exits `code`, prints `part`, and leaves `examples/` in
place with no hold folder. -/
def check (fx : Fx) (name : String) (code : UInt32) (part : String) (extra : List String := [])
    (pathFirst : List FilePath := []) : CheckM Unit := do
  let s ← fx.run extra pathFirst
  let r ← fx.restored
  expect name (s.code == code && (part.isEmpty || has s.all part) && r.isNone)
    s!"{s.show}, want exit {code} and {repr part}; {r.getD "restored"}"

/-- A control: the script builds `run/` and passes. -/
def control (fx : Fx) (name : String) : CheckM Unit := do
  let s ← fx.run
  let r ← fx.restored
  expect name (s.code == 0 && s.out.endsWith okLine && s.err.isEmpty && r.isNone)
    s!"{s.show}; {r.getD "restored"}"

/-- The script test's `lake_refuses_dependency`: Lake itself refuses to build the copy. -/
def lakeRefuses (fx : Fx) (name dep : String) : CheckM Unit := do
  let o ← fx.proc "lake" #["--dir", (fx.tree / "run").toString, "build"]
  expect s!"{name}: Lake refuses the unlisted dependency"
    (o.code != 0 && has o.all s!"dependency '{dep}' not in manifest") o.show

/-- A shim `lake` in `dir` that runs the real one, then `after`. -/
def shim (dir : FilePath) (realLake : String) (after : String) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "lake") s!"#!/usr/bin/env bash\n'{realLake}' \"$@\" || exit\n{after}\n"
  Workspace.runOk "chmod" #["+x", (dir / "lake").toString]

/-! ## The script test's cases -/

def scriptCases (fx : Fx) (dep : Json) : CheckM Unit := do
  fx.fresh
  control fx "B1 core-only runner builds"
  let same := (← IO.FS.readFile (fx.base / "run" / "lake-manifest.json")) ==
    (← IO.FS.readFile fx.manifest)
  expect "B1: manifest unchanged" same ""

  fx.fresh
  Fx.addRequire (fx.tree / "run") "acme" "../examples/acme"
  fx.relist
  let listed := match Json.parse (← IO.FS.readFile fx.manifest) with
    | .ok j => match j.getObjValD "packages" with
      | .arr ps => ps.any fun p => p.getObjValD "name" == "acme"
      | _ => false
    | .error _ => false
  expect "B2a: Lake lists acme in the manifest" listed ""
  let acme := "{name = \"acme\", path = \"../examples/acme\"}"
  refuse fx "B2a declared dependency on acme with updated manifest"
    (outside s!"require = [{coreRequire}, {acme}]")
  fx.fresh
  Fx.addRequire (fx.tree / "run") "acme" "../examples/acme"
  lakeRefuses fx "B2b" "acme"
  refuse fx "B2b declared dependency on acme with committed manifest"
    (outside s!"require = [{coreRequire}, {acme}]")
  fx.fresh
  Fx.addRequire (fx.tree / "run") "x" "../eval/x"
  fx.relist
  refuse fx "B3 indirect dependency on acme"
    (outside ("require = [" ++ coreRequire ++ ", {name = \"x\", path = \"../eval/x\"}]"))
  fx.fresh
  Fx.addLib (fx.tree / "run") "Sample"
  fx.setDefaults "[\"mitos-run\", \"Sample\"]"
  fx.appendLakefile "srcDir = \"../examples/acme\"\n"
  refuse fx "B4 library with another source directory" (outside "the key \"srcDir\" in the lean_lib \"Sample\"")
  fx.fresh
  Workspace.runOk "ln" #["-s", "../examples/sample.txt", (fx.tree / "run" / "sample.txt").toString]
  refuse fx "B5 linked sample file" (linkMsg "run/sample.txt")
  fx.fresh
  IO.FS.writeFile (fx.tree / "run" / "lakefile.lean") ""
  refuse fx "B6 second configuration file"
    "run/lakefile.lean runs code when Lake loads it; run/ is configured by run/lakefile.toml only"
  fx.fresh
  fx.changeManifest (editPackages (·.push (dep.setObjVal! "inherited" true)))
  refuse fx "B7 an extra git package" manifestMsg
  fx.fresh
  IO.FS.writeFile (fx.tree / "run" / "Main.lean")
    "import Core\n\ndef sample := include_str \"../examples/sample.txt\"\n\ndef main : IO UInt32 := return 0\n"
  fx.lake #["--dir", (fx.tree / "run").toString, "build"]
  check fx "B8 a required example input with previous build outputs" 1
    (scriptLine "run/ does not build with examples/ moved aside (exit 1)")
  fx.fresh
  IO.FS.writeFile (fx.tree / "run" / "Main.lean") "def main : IO UInt32 := return \"no\"\n"
  check fx "B9 build errors propagate" 1
    (scriptLine "run/ does not build with examples/ moved aside (exit 1)")

def scriptCases2 (fx : Fx) : CheckM Unit := do
  fx.fresh
  fx.changeManifest (·.setObjVal! "packagesDir" "../examples/acme/.lake/packages")
  refuse fx "B10 incorrect manifest packages directory" manifestMsg
  fx.fresh
  IO.FS.createDirAll (fx.tree / ".lake" / "run-boundary.left" / "examples")
  let s ← fx.run
  let held ← (fx.tree / ".lake" / "run-boundary.left" / "examples").isDir
  let kept := (← IO.FS.readFile (fx.tree / "examples" / "sample.txt")) ==
    (← IO.FS.readFile (fx.base / "examples" / "sample.txt"))
  expect "B11 leftover hold folder"
    (s.code == 1 && has s.all (scriptLine "an earlier run left examples/ moved aside in .lake/run-boundary.left; move it back, then run again"))
    s.show
  expect "B11 an earlier hold folder stays in place" (held && kept) s!"held {held}, tree kept {kept}"
  fx.fresh
  IO.FS.removeFile fx.manifest
  refuse fx "B12 missing manifest" "run/lake-manifest.json is missing or is not a regular file"
  for file in ["run/lakefile.toml", "run/lake-manifest.json", "core/lake-manifest.json"] do
    for kind in ["symlink", "directory"] do
      fx.fresh
      let p := fx.tree / file
      Workspace.runOk "mv" #[p.toString, p.toString ++ ".regular"]
      if kind == "symlink" then
        Workspace.runOk "ln" #["-s", (p.fileName.getD "") ++ ".regular", p.toString]
      else IO.FS.createDir p
      refuse fx s!"B12 {file} is a {kind}" s!"{file} is missing or is not a regular file"
  fx.fresh
  Workspace.runOk "mv" #[(fx.tree / "run").toString, (fx.tree / "runner").toString]
  Workspace.runOk "ln" #["-s", "runner", (fx.tree / "run").toString]
  refuse fx "B13 linked project root" "run/ is missing or is a symlink"
  fx.fresh
  check fx "B14 extra argument" 2 "usage:" ["extra"]
  fx.fresh
  append (fx.tree / "run" / "lean-toolchain") "\n"
  fx.lake #["--dir", (fx.tree / "run").toString, "build"]
  refuse fx "B15 different toolchain" "run/lean-toolchain differs from the root lean-toolchain"
  fx.fresh
  fx.appendLakefile "\n[[require]]\nname = \"other\"\ngit = \"../other\"\nrev = \"main\"\n"
  lakeRefuses fx "B16" "other"
  refuse fx "B16 git requirement"
    (outside ("require = [" ++ coreRequire ++ ", {name = \"other\", git = \"../other\", rev = \"main\"}]"))
  fx.fresh
  Fx.addLib (fx.tree / "run") "Extra"
  IO.FS.writeFile (fx.tree / "run" / "Extra.lean") "def extra : Nat := 0\n"
  refuse fx "B17 omitted library" (leftOutMsg "[\"Extra\"]")
  fx.setDefaults "[\"mitos-run\", \"Extra\"]"
  fx.appendLakefile "roots = [\"Extra\"]\n"
  control fx "B17 control: listed library"
  fx.fresh
  fx.appendLakefile "\n[[lean_exe]]\nname = \"more\"\nroot = \"More\"\n"
  IO.FS.writeFile (fx.tree / "run" / "More.lean") "def main : IO Unit := pure ()\n"
  refuse fx "B18 omitted executable" (leftOutMsg "[\"more\"]")
  fx.setDefaults "[\"mitos-run\", \"more\"]"
  fx.appendLakefile "supportInterpreter = false\n"
  fx.appendLakefile "\n[leanOptions]\nwarningAsError = true\nautoImplicit = false\nrelaxedAutoImplicit = false\n"
  control fx "B18 control: listed executable"

def scriptCases3 (fx : Fx) (dep : Json) : CheckM Unit := do
  fx.fresh
  fx.editLines (·.filter (!·.startsWith "defaultTargets = "))
  refuse fx "B19 missing default targets" noDefaultsMsg
  fx.fresh
  fx.setDefaults "[]"
  refuse fx "B20 empty default targets" noDefaultsMsg
  fx.fresh
  fx.afterFirst "lean_lib = \"Sample\""
  refuse fx "B21 target table has invalid type"
    "run/lakefile.toml has a lean_lib that is not a [[lean_lib]] table with a string name"
  fx.fresh
  Workspace.runOk "ln" #["-s", "../core", (fx.tree / "run" / "extra").toString]
  refuse fx "B22 linked directory" (linkMsg "run/extra")
  fx.fresh
  Workspace.runOk "ln" #["-s", "Main.lean", (fx.tree / "run" / "Alias.lean").toString]
  refuse fx "B23 internal file link" (linkMsg "run/Alias.lean")
  fx.fresh
  Workspace.runOk "ln" #["-sf", "../lean-toolchain", (fx.tree / "run" / "lean-toolchain").toString]
  refuse fx "B24 linked toolchain" (linkMsg "run/lean-toolchain")
  let realLake := ((← Workspace.findOnPath "lake").map (·.toString)).getD "lake"
  shim (fx.work / "rewrite") realLake "echo >> run/lake-manifest.json"
  fx.fresh
  check fx "B25 build rewrites manifest" 1
    (scriptLine "the build changed run/lake-manifest.json, so run/lakefile.toml requires more than the manifest lists")
    [] [fx.work / "rewrite"]
  fx.fresh
  fx.changeManifest (editPackages (·.map fun p =>
    if p.getObjValD "type" == Json.str "path" then p.setObjVal! "configFile" "other.toml" else p))
  refuse fx "B26 changed core configuration file" manifestMsg
  fx.fresh
  let core ← IO.ofExcept (Json.parse (← IO.FS.readFile (fx.base / "core" / "lake-manifest.json")))
  writeJson fx.coreManifest (editPackages (·.push (dep.setObjVal! "inherited" false)) core)
  fx.changeManifest (editPackages (·.push (dep.setObjVal! "inherited" true)))
  control fx "B27 control: same git pin in both manifests"
  fx.changeManifest (editPackages (·.push ((dep.setObjVal! "inherited" true).setObjVal! "configFile" "other.toml")))
  refuse fx "B27 changed git configuration file" manifestMsg
  fx.fresh
  Fx.addRequire (fx.tree / "run") "acme" "../examples/acme"
  fx.relist
  IO.FS.writeFile fx.lakefile (← IO.FS.readFile (fx.base / "run" / "lakefile.toml"))
  refuse fx "B28 extra indexed path package" manifestMsg

def scriptCases4 (fx : Fx) : CheckM Unit := do
  fx.fresh
  Fx.addLib (fx.tree / "run") "Extra"
  fx.setDefaults "[\"mitos-run\", \"Extra\"]"
  fx.appendLakefile "srcDir = \"../fixture\"\n"
  refuse fx "B29 external source directory" (outside "the key \"srcDir\" in the lean_lib \"Extra\"")
  fx.fresh
  Fx.addLib (fx.tree / "run") "Extra"
  fx.setDefaults "[\"mitos-run\", \"Extra\"]"
  fx.appendLakefile "globs = [\"Extra.+\"]\n"
  refuse fx "B30 library glob configuration" (outside "the key \"globs\" in the lean_lib \"Extra\"")
  fx.fresh
  fx.replaceIn "path = \"../core\"" "path = \"../examples/acme\""
  refuse fx "B31 wrong core path"
    (outside "require = [{name = \"mitos-core\", path = \"../examples/acme\"}]")
  fx.fresh
  Fx.addRequire (fx.tree / "run") "mitos-core" "../core"
  refuse fx "B32 duplicate core require" (outside s!"require = [{coreRequire}, {coreRequire}]")
  fx.fresh
  fx.editLines fun ls => ls.map fun l => if l.startsWith "packagesDir = " then "packagesDir = \"deps\"" else l
  refuse fx "B33 wrong lakefile package directory" (outside "packagesDir = \"deps\"")
  fx.fresh
  fx.afterFirst "buildDir = \"build\""
  refuse fx "B34 configured build directory" (outside "the key \"buildDir\"")
  fx.fresh
  fx.appendLakefile "\n[[input_file]]\nname = \"sample\"\npath = \"sample.txt\"\n"
  refuse fx "B35 input file target" (outside "the key \"input_file\"")
  fx.fresh
  fx.afterFirst "unknown = true"
  refuse fx "B36 unknown top-level key" (outside "the key \"unknown\"")
  fx.fresh
  Fx.addLib (fx.tree / "run") "Extra"
  fx.setDefaults "[\"mitos-run\", \"Extra\"]"
  fx.appendLakefile "roots = [\"invalid/root\"]\n"
  refuse fx "B37 invalid library root" (outside "roots = [\"invalid/root\"] in the lean_lib \"Extra\"")
  fx.fresh
  Workspace.runOk "mkfifo" #[(fx.tree / "run" / "pipe").toString]
  refuse fx "B38 named pipe" (otherMsg "run/pipe")
  fx.fresh
  IO.FS.createDirAll (fx.tree / "run" / ".lake")
  IO.FS.writeFile (fx.tree / "run" / ".lake" / "tracked") ""
  discard <| Workspace.git fx.tree #["init", "-q"]
  discard <| Workspace.git fx.tree #["add", "-f", "run/.lake/tracked"]
  refuse fx "B39 tracked build artifact"
    "git tracks run/.lake/tracked under run/.lake; run/.lake holds no tracked file, because every build of run/ reads it"
  fx.fresh
  append fx.manifest (← IO.FS.readFile (fx.base / "run" / "lake-manifest.json"))
  refuse fx "B40 multiple manifest documents" "run/lake-manifest.json is not one JSON document"
  let realLake := ((← Workspace.findOnPath "lake").map (·.toString)).getD "lake"
  shim (fx.work / "recreate") realLake "mkdir examples"
  fx.fresh
  let s ← fx.run [] [fx.work / "recreate"]
  expect "B41 recreated examples directory"
    (s.code == 1 && has s.all "::error::run-boundary.sh: the build made a new examples/ while the real one was moved aside; the real one stays in " &&
      !has s.all okLine)
    s.show
  let mut heldOk := false
  for e in ← (fx.tree / ".lake").readDir do
    if e.fileName.startsWith "run-boundary." then
      heldOk := heldOk || ((← try IO.FS.readFile (e.path / "examples" / "sample.txt") catch _ => pure "") ==
        (← IO.FS.readFile (fx.base / "examples" / "sample.txt")))
  let nested ← (fx.tree / "examples" / "examples").pathExists
  expect "B41 recreated directory leaves the original in its hold folder" (heldOk && !nested)
    s!"held examples kept {heldOk}, nested {nested}"
  fx.fresh
  fx.setDefaults "[\"mitos-run\", \"Extra\"]"
  refuse fx "B42 unknown default target"
    (outside "the defaultTargets entry \"Extra\", which names no lean_lib or lean_exe of run/")


def scriptCases5 (fx : Fx) : CheckM Unit := do
  fx.fresh
  fx.replaceIn "root = \"Main\"" "root = \"invalid root\""
  refuse fx "B43 invalid executable root" (outside "root = \"invalid root\" in the lean_exe \"mitos-run\"")
  fx.fresh
  fx.editLines (·.filter (· != "root = \"Main\""))
  refuse fx "B44 missing executable root" (outside "the lean_exe \"mitos-run\" with no root")
  fx.fresh
  fx.appendLakefile "\n[leanOptions]\nunknown = true\n"
  refuse fx "B45 unknown Lean option" (outside "the Lean option \"unknown\" = true")
  fx.fresh
  fx.replaceFirstLine "mitos-run" "other"
  refuse fx "B46 incorrect package name" (outside "name = \"other\"")
  fx.fresh
  fx.appendLakefile "supportInterpreter = \"false\"\n"
  refuse fx "B47 nonboolean supportInterpreter"
    (outside "supportInterpreter = \"false\" in the lean_exe \"mitos-run\"")
  fx.fresh
  fx.editLines fun ls =>
    let rec go (prev : Option String) : List String → List String
      | [] => []
      | l :: rest =>
        let l' := if prev == some "[[lean_exe]]" && l == "name = \"mitos-run\"" then "name = \"invalid name\"" else l
        l' :: go (some l) rest
    go none ls
  refuse fx "B48 invalid executable name"
    (outside "name = \"invalid name\" in the lean_exe \"invalid name\"")
  fx.fresh
  Fx.addLib (fx.tree / "run") "invalid name"
  refuse fx "B49 invalid library name" (outside "name = \"invalid name\" in the lean_lib \"invalid name\"")
  fx.fresh
  fx.appendLakefile "\n[leanOptions]\nwarningAsError = \"true\"\n"
  refuse fx "B50 nonboolean Lean option" (outside "the Lean option \"warningAsError\" = \"true\"")
  fx.fresh
  fx.appendLakefile "[leanOptions\n"
  refuse fx "B51 malformed TOML" "run/lakefile.toml is not TOML that Lake reads (run/lakefile.toml:" true
  fx.fresh
  fx.afterFirst "leanOptions = \"warningAsError\""
  refuse fx "B52 options table has invalid type" (outside "leanOptions = \"warningAsError\"")
  fx.fresh
  Workspace.runOk "mv" #[(fx.tree / "examples").toString, (fx.tree / "samples").toString]
  Workspace.runOk "ln" #["-s", "samples", (fx.tree / "examples").toString]
  refuse fx "B53 linked examples root" "examples/ is missing or is a symlink"

def scriptCases6 (fx : Fx) : CheckM Unit := do
  fx.fresh
  IO.FS.createDirAll (fx.tree / ".lake")
  let s ← fx.proc "bash" #["-c", "exec 8<\"$1/.lake\" && flock -n 8 && exec \"$2\" \"$1\"", "bash",
    fx.tree.toString, fx.script.toString]
  let r ← fx.restored
  expect "B54 simultaneous check"
    (s.code == 1 && has s.all (scriptLine "another run-boundary.sh is checking this project") && r.isNone)
    s!"{s.show}; {r.getD "restored"}"
  fx.fresh
  IO.FS.createDirAll (fx.work / "interrupt")
  IO.FS.writeFile (fx.work / "interrupt" / "lake") "#!/usr/bin/env bash\nkill -TERM \"$PPID\"\n"
  Workspace.runOk "chmod" #["+x", (fx.work / "interrupt" / "lake").toString]
  check fx "B55 interrupted build restores examples" 143 "" [] [fx.work / "interrupt"]
  for roots in ["[]", "\"Extra\""] do
    fx.fresh
    Fx.addLib (fx.tree / "run") "Extra"
    fx.setDefaults "[\"mitos-run\", \"Extra\"]"
    fx.appendLakefile s!"roots = {roots}\n"
    refuse fx s!"B56 invalid library roots {roots}" (outside s!"roots = {roots} in the lean_lib \"Extra\"")
  fx.fresh
  fx.afterFirst "testDriver = \"«mitos-run»\""
  control fx "B57 control: testDriver names an executable of run/"
  fx.fresh
  fx.afterFirst "testDriver = \"mitos-core/«mitos-run»\""
  refuse fx "B57 testDriver names a target of another package"
    (outside "testDriver = \"mitos-core/«mitos-run»\", which is not «name» of a lean_exe of run/")
  fx.fresh
  Fx.addLib (fx.tree / "run") "Extra"
  fx.setDefaults "[\"mitos-run\", \"Extra\"]"
  fx.afterFirst "testDriver = \"«Extra»\""
  refuse fx "B58 testDriver names a library of run/"
    (outside "testDriver = \"«Extra»\", which is not «name» of a lean_exe of run/")
  fx.fresh
  fx.afterFirst "testDriver = \"«mitos-run»\"\ntestDriverArgs = [\"--record-dir\", \"/tmp\"]"
  refuse fx "B59 test driver arguments" (outside "the key \"testDriverArgs\"")
  fx.fresh
  fx.afterFirst "requiresModuleSystem = true"
  control fx "B60 control: requiresModuleSystem = true"
  for value in ["false", "1", "\"true\""] do
    fx.fresh
    fx.afterFirst s!"requiresModuleSystem = {value}"
    refuse fx s!"B60 requiresModuleSystem = {value}"
      (outside s!"requiresModuleSystem = {value}, and only true is allowed")
  for kind in ["lean_lib", "lean_exe"] do
    fx.fresh
    if kind == "lean_lib" then
      Fx.addLib (fx.tree / "run") "Extra"
      fx.setDefaults "[\"mitos-run\", \"Extra\"]"
    else
      fx.appendLakefile "\n[[lean_exe]]\nname = \"more\"\nroot = \"More\"\n"
      fx.setDefaults "[\"mitos-run\", \"more\"]"
    fx.appendLakefile "requiresModuleSystem = true\n"
    let target := if kind == "lean_lib" then "\"Extra\"" else "\"more\""
    refuse fx s!"B61 requiresModuleSystem inside a {kind}"
      (outside s!"the key \"requiresModuleSystem\" in the {kind} {target}")
  fx.fresh
  fx.afterFirst "allowNonModules = true"
  refuse fx "B62 allowNonModules" (outside "the key \"allowNonModules\"")
  fx.fresh
  IO.FS.writeFile (fx.tree / "run" / "Main.lean") "module\n\npublic def main : IO UInt32 := return 0\n"
  control fx "B63 control: a module with a public main"
  fx.fresh
  IO.FS.writeFile (fx.tree / "run" / "Main.lean") "module\n\ndef main : IO UInt32 := return 0\n"
  check fx "B63 a module whose main is private" 1
    (errorLine (noMainMsg "run/.lake/build/ir/Main.c" "Main"))

/-! ## What the Lean command adds -/

/-- The gate in the copy exits 0 and prints `ok` alone. -/
def passes (fx : Fx) (name : String) (args : List String := []) (ok : String := okStatic) :
    CheckM Unit := do
  let g ← fx.gate args
  expect name (g.code == 0 && g.out == ok && g.err.isEmpty) g.show

def newCases (fx : Fx) : CheckM Unit := do
  for args in [["extra"], ["--built", "extra"], ["--bogus"], ["--built", "--built"]] do
    fx.fresh
    let g ← fx.gate args
    expect s!"N1 usage: run-boundary {" ".intercalate args}"
      (g.code == 2 && g.out.isEmpty && has g.err "mitos-gate run-boundary [--built]") g.show
  let live ← Workspace.runGate fx.root #["run-boundary"] (some fx.root) #[] (some childMs)
  expect "N2 the repository's own run/ passes"
    (live.exitCode == 0 && live.stdout == okStatic && live.stderr.isEmpty)
    s!"exit {live.exitCode}, {repr (clip live.stdout)}, {repr (clip live.stderr)}"
  fx.fresh
  passes fx "N3 the base tree passes the static checks"
  passes fx "N3 the base tree, built, passes --built" ["--built"] okBuilt
  fx.fresh
  append fx.coreManifest "{}"
  refuse fx "N4 core manifest of two documents" "core/lake-manifest.json is not one JSON document"

def newCases2 (fx : Fx) : CheckM Unit := do
  fx.fresh
  IO.FS.writeBinFile fx.manifest ((← IO.FS.readBinFile fx.manifest).push 0xff)
  refuse fx "N5 a manifest that is not UTF-8" "run/lake-manifest.json is not one JSON document"
  fx.fresh
  match (← IO.FS.readFile fx.manifest).splitOn "\"lakeDir\": \".lake" with
  | [a, b] =>
    IO.FS.writeBinFile fx.manifest
      ((a ++ "\"lakeDir\": \".lake").toUTF8.push 0xff ++ b.toUTF8)
  | _ => throw (IO.userError "the base manifest names no lakeDir")
  refuse fx "N5 a byte that is not UTF-8 inside a string, which jq read as U+FFFD"
    "run/lake-manifest.json is not one JSON document"
  fx.fresh
  let text ← IO.FS.readFile fx.manifest
  IO.FS.writeFile fx.manifest
    ("{\"packagesDir\": \"../examples/acme/.lake/packages\"," ++ String.ofList (text.toList.drop 1))
  refuse fx "N5 a repeated key, whose last value jq kept" "run/lake-manifest.json is not one JSON document"
  fx.fresh
  IO.FS.writeBinFile fx.lakefile ((← IO.FS.readBinFile fx.lakefile).push 0xff)
  refuse fx "N6 a lakefile that is not UTF-8" "run/lakefile.toml is not TOML that Lake reads (" true
  fx.fresh
  fx.afterFirst "name = \"mitos-run\""
  refuse fx "N7 a repeated key, which Lake refuses" "run/lakefile.toml is not TOML that Lake reads (run/lakefile.toml:" true
  fx.fresh
  IO.FS.removeFile (fx.tree / "run" / ".lake" / "build" / "ir" / "Main.c")
  let g ← fx.gate ["--built"]
  expect "N8 --built refuses a root with no C file"
    (gateRefuses g "the build left no run/.lake/build/ir/Main.c for the root Main of a lean_exe of run/")
    g.show
  let mainLine := "LEAN_EXPORT lean_object* _lean_main(lean_object* w) {\n"
  for (name, text, ok) in [("N9 --built takes the line after another", "x\n" ++ mainLine, true),
      ("N9 --built takes the line first in the file", mainLine, true),
      ("N9 --built refuses the text inside a line", "x " ++ mainLine, false),
      ("N9 --built refuses another export", "LEAN_EXPORT lean_object* _lean_mainx(\n", false),
      ("N9 --built refuses a C file with no main", "", false)] do
    fx.fresh
    IO.FS.writeFile (fx.tree / "run" / ".lake" / "build" / "ir" / "Main.c") text
    let g ← fx.gate ["--built"]
    expect name (if ok then g.code == 0 && g.out == okBuilt else
      gateRefuses g (noMainMsg "run/.lake/build/ir/Main.c" "Main")) g.show
  fx.fresh
  fx.replaceIn "root = \"Main\"" "root = \"Run.Main\""
  IO.FS.createDirAll (fx.tree / "run" / ".lake" / "build" / "ir" / "Run")
  IO.FS.writeFile (fx.tree / "run" / ".lake" / "build" / "ir" / "Run" / "Main.c") ""
  let g ← fx.gate ["--built"]
  expect "N10 --built reads the C file of a dotted root under its folders"
    (gateRefuses g (noMainMsg "run/.lake/build/ir/Run/Main.c" "Run.Main")) g.show
  IO.FS.writeFile (fx.tree / "run" / ".lake" / "build" / "ir" / "Run" / "Main.c") mainLine
  passes fx "N10 --built passes the dotted root's C file with a main" ["--built"] okBuilt
  fx.fresh
  let ir := fx.tree / "run" / ".lake" / "build" / "ir"
  Workspace.runOk "mv" #[(ir / "Main.c").toString, (ir / "Real.c").toString]
  Workspace.runOk "ln" #["-s", "Real.c", (ir / "Main.c").toString]
  passes fx "N11 --built follows a link to the C file, as [ -f ] does" ["--built"] okBuilt
  fx.fresh
  fx.appendLakefile "[x\n"
  let g ← fx.gate ["--built"]
  expect "N12 --built refuses a lakefile it cannot read"
    (gateRefuses g "could not read the executable roots of run/lakefile.toml") g.show
  fx.fresh
  fx.editLines (·.filter (· != "root = \"Main\""))
  let g ← fx.gate ["--built"]
  expect "N12 --built refuses an executable with no root"
    (gateRefuses g "could not read the executable roots of run/lakefile.toml") g.show

def newCases3 (fx : Fx) : CheckM Unit := do
  fx.fresh
  let dotLake := fx.tree / "run" / ".lake"
  Workspace.runOk "ln" #["-s", "../../examples", (dotLake / "link").toString]
  Workspace.runOk "mkfifo" #[(dotLake / "pipe").toString]
  passes fx "N13 run/.lake is not walked, as find -prune leaves it"
  IO.FS.createDirAll (fx.tree / "run" / "sub" / ".lake")
  Workspace.runOk "ln" #["-s", "../../Main.lean", (fx.tree / "run" / "sub" / ".lake" / "link").toString]
  refuse fx "N13 a nested .lake is walked" (linkMsg "run/sub/.lake/link")
  fx.fresh
  IO.FS.removeDirAll dotLake
  Workspace.runOk "ln" #["-s", "../examples", dotLake.toString]
  passes fx "N13 run/.lake itself is left out, a link too"
  fx.fresh
  Workspace.runOk "mkfifo" #[(fx.tree / "run" / "b-pipe").toString]
  Workspace.runOk "ln" #["-s", "Main.lean", (fx.tree / "run" / "a-link").toString]
  refuse fx "N14 the first stray by name is named" (linkMsg "run/a-link")
  fx.fresh
  IO.FS.createDirAll (fx.tree / "run" / "deep" / "er")
  Workspace.runOk "mkfifo" #[(fx.tree / "run" / "deep" / "er" / "pipe").toString]
  refuse fx "N14 a stray in a subdirectory is found" (otherMsg "run/deep/er/pipe")
  fx.fresh
  discard <| Workspace.git fx.tree #["init", "-q"]
  discard <| Workspace.git fx.tree #["add", "-A", "--", "run/Main.lean"]
  passes fx "N15 a work tree that tracks nothing under run/.lake passes"
  IO.FS.writeFile (fx.tree / ".git" / "index") "not an index"
  refuse fx "N15 git ls-files fails" "git could not list the tracked files under run/.lake"
  fx.fresh
  IO.FS.removeFile (fx.tree / "run" / "lean-toolchain")
  refuse fx "N16 no run/lean-toolchain" "run/lean-toolchain differs from the root lean-toolchain"
  fx.fresh
  IO.FS.removeFile (fx.tree / "lean-toolchain")
  refuse fx "N16 no root lean-toolchain" "run/lean-toolchain differs from the root lean-toolchain"
  fx.fresh
  IO.FS.writeFile (fx.tree / "run" / "lean-toolchain") (fx.toolchain.replace "v4" "v5")
  refuse fx "N16 a toolchain of the same length" "run/lean-toolchain differs from the root lean-toolchain"
  fx.fresh
  IO.FS.removeFile (fx.tree / "lean-toolchain")
  Workspace.runOk "mkfifo" #[(fx.tree / "lean-toolchain").toString]
  refuse fx "N16 a root lean-toolchain that is a named pipe is refused, not read" "run/lean-toolchain differs from the root lean-toolchain"
  fx.fresh
  IO.FS.removeFile (fx.tree / "run" / "lean-toolchain")
  IO.FS.createDirAll (fx.tree / "run" / "lean-toolchain")
  refuse fx "N16 a run/lean-toolchain that is a directory" "run/lean-toolchain differs from the root lean-toolchain"

def newCases4 (fx : Fx) : CheckM Unit := do
  fx.fresh
  fx.editLines fun ls => ls.filter (fun l => l != "[[require]]" && l != "name = \"mitos-core\"" &&
    l != "path = \"../core\"")
  fx.afterFirst "require = [{path = \"../core\", name = \"mitos-core\"}]"
  passes fx "N17 an inline require, its keys in another order, passes"
  fx.fresh
  fx.replaceIn "path = \"../core\"" "path = \"../core\"\nscope = \"\""
  refuse fx "N17 a require with a third key"
    (outside "require = [{name = \"mitos-core\", path = \"../core\", scope = \"\"}]")
  fx.fresh
  fx.editLines fun ls => ls.map fun l => if l == "name = \"mitos-core\"" then "nam = \"mitos-core\"" else l
  refuse fx "N17 a require with no name"
    (outside "require = [{nam = \"mitos-core\", path = \"../core\"}]")
  fx.fresh
  fx.editLines fun ls => ls.map fun l => if l == "name = \"mitos-core\"" then "name = \"core\"" else l
  refuse fx "N17 a require of another name" (outside "require = [{name = \"core\", path = \"../core\"}]")
  fx.fresh
  fx.editLines (·.filter (· != "packagesDir = \"../core/.lake/packages\""))
  refuse fx "N18 no packagesDir" (outside "no packagesDir")
  fx.fresh
  fx.editLines fun ls => ls.drop 1
  refuse fx "N18 no name" (outside "no name")
  fx.fresh
  fx.editLines fun ls => ls.filter (fun l => l != "[[require]]" && l != "name = \"mitos-core\"" &&
    l != "path = \"../core\"")
  refuse fx "N18 no require" (outside "no require")
  fx.fresh
  fx.afterFirst "leanOptions = {}"
  passes fx "N19 an empty leanOptions table passes"
  fx.fresh
  fx.appendLakefile "\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = true\nwarningAsError = false\n"
  passes fx "N19 each allowed Lean option passes with a boolean"
  fx.fresh
  fx.appendLakefile "supportInterpreter = true\n"
  passes fx "N19 supportInterpreter = true passes"
  fx.fresh
  Fx.addLib (fx.tree / "run") "Run.Extra_1"
  fx.setDefaults "[\"mitos-run\", \"Run.Extra_1\"]"
  fx.appendLakefile "roots = [\"Run.Extra_1\", \"_A.b\"]\n"
  passes fx "N19 dotted library names and roots pass"
  fx.fresh
  fx.setDefaults "[\"mitos-run\", 1]"
  refuse fx "N20 a default target that is not a string" noDefaultsMsg
  fx.fresh
  fx.setDefaults "\"mitos-run\""
  refuse fx "N20 defaultTargets that is not a list" noDefaultsMsg
  fx.fresh
  for n in ["B", "A", "B2", "B"] do
    Fx.addLib (fx.tree / "run") n
  fx.appendLakefile "\n[[lean_exe]]\nname = \"a\"\nroot = \"A\"\n"
  refuse fx "N20 the names left out, in byte order, once each" (leftOutMsg "[\"A\", \"B\", \"B2\", \"a\"]")
  fx.fresh
  fx.setDefaults "[\"mitos-run\", \"mitos-run\"]"
  passes fx "N20 a default target named twice passes"
  fx.fresh
  fx.dropExeTable
  fx.afterFirst "lean_exe = [{name = \"mitos-run\", root = 1}]"
  refuse fx "N21 an executable root that is not a string" (outside "root = 1 in the lean_exe \"mitos-run\"")
  fx.fresh
  fx.afterFirst "lean_lib = [{roots = [\"A\"]}]"
  refuse fx "N21 a lean_lib with no name"
    "run/lakefile.toml has a lean_lib that is not a [[lean_lib]] table with a string name"
  fx.fresh
  fx.dropExeTable
  fx.afterFirst "lean_exe = [1]"
  refuse fx "N21 a lean_exe list that holds a number"
    "run/lakefile.toml has a lean_exe that is not a [[lean_exe]] table with a string name"
  fx.fresh
  fx.afterFirst "testDriver = 1"
  refuse fx "N21 a testDriver that is not a string"
    (outside "testDriver = 1, which is not «name» of a lean_exe of run/")
  fx.fresh
  fx.afterFirst "testDriver = \"mitos-run\""
  refuse fx "N21 a testDriver without guillemets"
    (outside "testDriver = \"mitos-run\", which is not «name» of a lean_exe of run/")
  fx.fresh
  fx.replaceIn "packagesDir = \"../core/.lake/packages\"" "packagesDir = 1979-05-27"
  refuse fx "N22 a date value is printed as TOML" (outside "packagesDir = 1979-05-27")
  fx.fresh
  fx.replaceFirstLine "name = \"mitos-run\"" "name = \"a\\\"b\""
  refuse fx "N22 a string is printed escaped" (outside "name = \"a\\u{005C}\"b\"")

def newCases5 (fx : Fx) (dep : Json) : CheckM Unit := do
  fx.fresh
  let man ← fx.baseManifest
  writeJson fx.manifest (editPackages (·.reverse) man)
  passes fx "N23 the manifest's packages in another order pass"
  fx.fresh
  fx.changeManifest (editPackages (·.push (Json.mkObj [("type", "path"), ("name", "x")])))
  refuse fx "N23 a second path package" manifestMsg
  fx.fresh
  fx.changeManifest (editPackages (·.filter (·.getObjValD "type" != Json.str "path")))
  refuse fx "N23 no core package" manifestMsg
  fx.fresh
  fx.changeManifest fun j => j.setObjVal! "packages" (Json.mkObj [("a", 1)])
  refuse fx "N23 packages that is not an array" manifestMsg
  fx.fresh
  fx.changeManifest (editPackages (·.push 1))
  refuse fx "N23 a package that is not an object" manifestMsg
  fx.fresh
  let core ← IO.ofExcept (Json.parse (← IO.FS.readFile (fx.base / "core" / "lake-manifest.json")))
  writeJson fx.coreManifest (editPackages (·.push (dep.setObjVal! "inherited" false)) core)
  refuse fx "N23 a git pin of core that run/ does not list" manifestMsg
  fx.changeManifest (editPackages fun ps => (ps.push (dep.setObjVal! "inherited" true)).push
    (dep.setObjVal! "inherited" true))
  refuse fx "N23 a git pin listed twice" manifestMsg
  fx.changeManifest (editPackages (·.push (dep.setObjVal! "inherited" false)))
  passes fx "N23 a git pin whose inherited differs passes"
  let dep2 := (dep.setObjVal! "name" "dep2").setObjVal! "inherited" false
  writeJson fx.coreManifest (editPackages (fun ps => (ps.push (dep.setObjVal! "inherited" false)).push dep2) core)
  fx.changeManifest (editPackages fun ps => (ps.push (dep.setObjVal! "inherited" true)).push
    (dep.setObjVal! "inherited" true))
  refuse fx "N23 one of core's two git pins listed twice, the other left out" manifestMsg
  writeJson fx.coreManifest (editPackages (fun ps => (ps.push (dep.setObjVal! "inherited" false)).push
    (dep.setObjVal! "inherited" false)) core)
  fx.changeManifest (editPackages fun ps => (ps.push (dep.setObjVal! "inherited" true)).push
    (dep2.setObjVal! "inherited" true))
  refuse fx "N23 a git pin core lists twice, and one core does not list" manifestMsg
  fx.fresh
  writeJson fx.coreManifest (editPackages (·.push 1) core)
  refuse fx "N23 a core package that is not an object" manifestMsg
  fx.fresh
  fx.changeManifest fun j => j.setObjVal! "packagesDir" 1
  refuse fx "N23 a packagesDir that is not a string" manifestMsg
  let fake := fx.work / "fake"
  IO.FS.createDirAll (fake / ".github" / "scripts")
  Workspace.runOk "cp" #[fx.script.toString, (fake / ".github" / "scripts").toString]
  fx.fresh
  let s ← fx.proc (fake / ".github" / "scripts" / "run-boundary.sh").toString #[fx.tree.toString]
  let r ← fx.restored
  expect "N24 the script refuses to run with no gate binary"
    (s.code == 1 && has s.all (scriptLine s!"no gate binary at {fake}/.lake/build/bin/mitos-gate; build it with lake build mitos-gate") && r.isNone)
    s!"{s.show}; {r.getD "restored"}"

def newCases6 (fx : Fx) : CheckM Unit := do
  for root in ["1a", "a..b", "a.", ".a", "a.1b"] do
    fx.fresh
    Fx.addLib (fx.tree / "run") "Extra"
    fx.setDefaults "[\"mitos-run\", \"Extra\"]"
    fx.appendLakefile s!"roots = [\"{root}\"]\n"
    refuse fx s!"N25 a library root {root}, which the module rule refuses"
      (outside s!"roots = [\"{root}\"] in the lean_lib \"Extra\"")
  for name in ["1run", "_run", "-run"] do
    fx.fresh
    fx.editLines fun ls =>
      let rec go (prev : Option String) : List String → List String
        | [] => []
        | l :: rest =>
          let l' := if prev == some "[[lean_exe]]" && l == "name = \"mitos-run\"" then s!"name = \"{name}\"" else l
          l' :: go (some l) rest
      go none ls
    refuse fx s!"N26 an executable name {name}, which starts with no letter"
      (outside s!"name = \"{name}\" in the lean_exe \"{name}\"")
  fx.fresh
  let locked := fx.tree / "run" / "locked"
  IO.FS.createDirAll locked
  Workspace.runOk "chmod" #["000", locked.toString]
  let gate := (Workspace.gateBin fx.root).toString
  let isRoot := Workspace.chomp (← Workspace.runProc "id" #["-u"]).stdout == "0"
  let g ← if isRoot then fx.proc "unshare" #["--user", gate, "run-boundary"] fx.tree
    else fx.proc gate #["run-boundary"] fx.tree
  Workspace.runOk "chmod" #["755", locked.toString]
  expect "N27 a directory under run/ that the caller cannot read, behind unshare --user for root"
    (gateRefuses g "could not read all of run/ (" true) g.show
  fx.fresh
  let odd := "\"$1/run/a$(printf '\\377')b\""
  Workspace.runOk "bash" #["-c", s!"printf x > {odd}", "bash", fx.tree.toString]
  refuse fx "N28 a file whose name is not UTF-8, which Lean reads with U+FFFD and finds no entry at"
    (otherMsg "run/a\\u{FFFD}b")
  Workspace.runOk "bash" #["-c", s!"rm {odd}", "bash", fx.tree.toString]
  for key in ["", "a.b", "1", "[anonymous]", "«name»"] do
    fx.fresh
    fx.afterFirst s!"\"{key}\" = 1"
    refuse fx s!"N29 the quoted key {repr key}, which keeps its text" (outside s!"the key \"{key}\"")

def run (ctx : Context) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let work ← IO.FS.realPath tmp
    let root ← IO.FS.realPath ctx.root
    let path := (← IO.getEnv "PATH").getD ""
    let toolchain ← IO.FS.readFile (ctx.root / "lean-toolchain")
    let fx : Fx := { root := root, work := work, path := path, toolchain := toolchain }
    fx.setup
    let depDir := work / "dep"
    fx.package depDir "dep" "Dep" ".lake/packages"
    Fx.addLib depDir "Dep"
    IO.FS.writeFile (depDir / "Dep.lean") "def dep : Nat := 1\n"
    discard <| Workspace.git depDir #["init", "-q"]
    discard <| Workspace.git depDir #["add", "."]
    discard <| Workspace.git depDir #["commit", "-qm", "fixture"]
    let rev ← Workspace.git depDir #["rev-parse", "HEAD"]
    let dep := Json.mkObj [("type", "git"), ("name", "dep"), ("url", depDir.toString), ("rev", rev),
      ("subDir", Json.null), ("scope", ""), ("manifestFile", "lake-manifest.json"),
      ("inputRev", "main"), ("configFile", "lakefile.toml")]
    let ownTree (n : Nat) : Fx := { fx with treeSuffix := s!"-{n}" }
    runCases ctx ctx.jobs
      [scriptCases (ownTree 1) dep, scriptCases2 (ownTree 2), scriptCases3 (ownTree 3) dep,
        scriptCases4 (ownTree 4), scriptCases5 (ownTree 5), scriptCases6 (ownTree 6),
        newCases (ownTree 7), newCases2 (ownTree 8), newCases3 (ownTree 9), newCases4 (ownTree 10),
        newCases5 (ownTree 11) dep, newCases6 (ownTree 12)]

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.RunBoundary
