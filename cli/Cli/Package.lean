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
  /-- Whether a build of it makes more than its modules: a program is linked, and a library can have facets of its own. -/
  makes : Bool := false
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
  /-- `extraDepTargets`: what Lake builds before any module of it. -/
  extra : List String := []
  defaults : List String := []
  testDriver : Option String := none
  lintDriver : Option String := none
  /-- Whether `lake lint` also starts the linter of Lean, on the default targets. -/
  builtinLint : Bool := false
  /-- Why the package could not be read. -/
  bad : Option String := none
  deriving Inhabited

def Package.label (p : Package) : String := if p.dir == "" then "the root package" else p.dir

def plain (s : String) : String := (s.replace "«" "").replace "»" ""

def Package.ofToml (dir : String) (t : Table) : Except String Package := do
  let src := join dir ((← strictText? t `srcDir).getD "")
  let lists (x : Table) (ks : List Lean.Name) : Except String (List String) := return (← ks.mapM fun k => return (← strictTexts? x k).getD []).flatten
  -- Lake builds these for a program. A plain build of a library does not link.
  let linked := [`moreLinkObjs, `moreLinkLibs]
  let links ← lists t linked
  let target (lib : Bool) (x : Table) : Except String Target := do
    let name := plain ((← strictText? x `name).getD "")
    let roots ← if lib then (·.getD [name]) <$> strictTexts? x `roots else (fun r => [r.getD name]) <$> strictText? x `root
    let globs ← if lib then strictTexts? x `globs else pure none
    let own ← lists x linked
    return { name, makes := !lib || x.contains `defaultFacets || x.contains `precompileModules, src := join src ((← strictText? x `srcDir).getD ""), needs := (← lists x [`needs, `extraDepTargets]) ++ (if lib then [] else links ++ own), globs := (globs.getD roots).map plain }
  let input (dirs : Bool) (x : Table) : Except String (String × String) := do
    let path := join dir ((← strictText? x `path).getD "")
    return ((← strictText? x `name).getD "", if dirs then path ++ "/" else path)
  let requires ← (← strictTables t `require).mapM fun x => return (plain ((← strictText? x `name).getD ""), (← strictText? x `path).map (join dir))
  return { dir, name := plain ((← strictText? t `name).getD "")
           deps := requires.filterMap (·.2), depNames := requires.filterMap fun (n, p) => p.map (n, ·), outside := requires.any (·.2.isNone)
           targets := (← (← strictTables t `lean_lib).mapM (target true)) ++ (← (← strictTables t `lean_exe).mapM (target false))
           inputs := (← (← strictTables t `input_file).mapM (input false)) ++ (← (← strictTables t `input_dir).mapM (input true))
           extra := ← lists t [`extraDepTargets]
           defaults := (← strictTexts? t `defaultTargets).getD []
           testDriver := ← strictText? t `testDriver, lintDriver := ← strictText? t `lintDriver
           builtinLint := ← strictFlag t `builtinLint false }

/-- Every package of the repository. A package that could not be read is kept, with the reason. -/
def readPackages (root : String) (files : List String) : IO (List Package) := do
  let dirs (name : String) := files.filterMap fun f =>
    if f == name then some "" else if f.endsWith ("/" ++ name) then some (f.dropEnd (name.length + 1)).copy else none
  -- Next to a `lakefile.lean`, Lake does not read a `lakefile.toml`.
  let leans := dirs "lakefile.lean"
  let tomls := (dirs "lakefile.toml").filter (!leans.contains ·)
  let one (dir text : String) : IO Package := do
    match (← parseToml (join dir "lakefile.toml") text) >>= Package.ofToml dir with
    | .ok p => return p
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
