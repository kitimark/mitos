module

public import Cli.Repo
public import Cli.Toml

public section

/-!
# A Lake package, as its lakefile says it

Lake translates a `lakefile.lean` first, which runs that file, as every other `lake` command does.
-/

namespace Cli
open Lake.Toml (Table)

/-- A library or a program. Both are a source folder and the modules that a build starts from. -/
structure Target where
  name : String
  src : String
  /-- `A` is one module, `A.+` all below it, and `A.*` both. -/
  globs : List String
  needs : List String
  deriving Inhabited

structure Package where
  dir : String
  name : String := ""
  /-- The folders of the packages that it requires by path. -/
  deps : List String := []
  /-- The names under which it requires them. That can be another name than the package gives itself. -/
  depNames : List (String × String) := []
  /-- Whether it requires a package from somewhere else. -/
  outside : Bool := false
  targets : List Target := []
  /-- Names of input files and folders, with the pattern of the files that they stand for. -/
  inputs : List (String × String) := []
  defaults : List String := []
  testDriver : Option String := none
  lintDriver : Option String := none
  /-- Why the package could not be read. -/
  bad : Option String := none
  deriving Inhabited

def Package.label (p : Package) : String := if p.dir == "" then "the root package" else p.dir

def plain (s : String) : String := (s.replace "«" "").replace "»" ""

def Package.ofToml (dir : String) (t : Table) : Package :=
  let src := join dir ((str? t `srcDir).getD "")
  let target (lib : Bool) (x : Table) : Target :=
    let name := plain ((str? x `name).getD "")
    let roots := if lib then (strs? x `roots).getD [name] else [(str? x `root).getD name]
    { name, src := join src ((str? x `srcDir).getD ""), needs := (strs? x `needs).getD []
      globs := ((if lib then strs? x `globs else none).getD roots).map plain }
  let input (dirs : Bool) (x : Table) : String × String :=
    let path := join dir ((str? x `path).getD "")
    ((str? x `name).getD "", if dirs then path ++ "/" else path)
  { dir, name := plain ((str? t `name).getD "")
    deps := (tables t `require).filterMap fun x => (str? x `path).map (join dir)
    depNames := (tables t `require).filterMap fun x => return (plain (← str? x `name), join dir (← str? x `path))
    outside := (tables t `require).any fun x => (str? x `path).isNone
    targets := (tables t `lean_lib).map (target true) ++ (tables t `lean_exe).map (target false)
    inputs := (tables t `input_file).map (input false) ++ (tables t `input_dir).map (input true)
    defaults := (strs? t `defaultTargets).getD []
    testDriver := str? t `testDriver, lintDriver := str? t `lintDriver }

/-- Every package of the repository. A package that could not be read is kept, with the reason. -/
def readPackages (root : String) (files : List String) : IO (List Package) := do
  let dirs (name : String) := files.filterMap fun f =>
    if f == name then some "" else if f.endsWith ("/" ++ name) then some (f.dropEnd (name.length + 1)).copy else none
  -- Next to a `lakefile.lean`, Lake does not read a `lakefile.toml`.
  let leans := dirs "lakefile.lean"
  let tomls := (dirs "lakefile.toml").filter (!leans.contains ·)
  let one (dir text : String) : IO Package := do
    match ← parseToml (join dir "lakefile.toml") text with
    | .ok t => return Package.ofToml dir t
    | .error e => return { dir, bad := some e }
  let ps ← tomls.mapM fun d => do one d (← IO.FS.readFile s!"{root}/{join d "lakefile.toml"}")
  let qs ← leans.mapM fun d => do
    try
      let text ← IO.FS.withTempDir fun tmp => do
        let out := (tmp / "lakefile.toml").toString
        discard <| sh "lake" #["translate-config", "toml", out] s!"{root}/{d}"
        IO.FS.readFile out
      one d text
    catch e => return { dir := d, bad := some (toString e) }
  return ps ++ qs

end Cli
