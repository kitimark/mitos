module

public import Lean.Data.Position
public import Lean.Parser.Extension
public import Lake.Toml.Load
public import Std.Data.HashSet
public import Cli.Repo

public section

/-!
# What a Lake package builds

Lake's own parser reads the file. Lake translates a `lakefile.lean` first, which runs that file, as every
other `lake` command does.
-/

namespace Cli
open Lake.Toml (Table Value)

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
  deps : List String := []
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

section Read
variable (t : Table)
def str? (k : Lean.Name) : Option String := match t.find? k with | some (.string _ s) => some s | _ => none
def strs? (k : Lean.Name) : Option (List String) := match t.find? k with
  | some (.array _ xs) => some <| xs.toList.filterMap fun | .string _ s => some s | _ => none
  | some (.string _ s) => some [s]
  | _ => none
def tables (k : Lean.Name) : List Table := match t.find? k with
  | some (.array _ xs) => xs.toList.filterMap fun | .table _ s => some s | _ => none
  | _ => []
end Read

def parseToml (name text : String) : IO (Except String Table) := do
  match ← (Lake.Toml.loadToml (Lean.Parser.mkInputContext text name)).toBaseIO with
  | .ok t => return .ok t
  | .error e => return .error ("; ".intercalate (← e.toList.mapM fun m => return (← m.toString).trimAscii.copy))

/-- The line of a value, from 1, or 0 if there is none. -/
def lineOf (text : String) (t : Table) (k : Lean.Name) : Nat :=
  match (t.find? k).bind (·.ref.getPos?) with
  | some p => ((Lean.FileMap.ofString text).toPosition p).line
  | none => 0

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
    targets := (tables t `lean_lib).map (target true) ++ (tables t `lean_exe).map (target false)
    inputs := (tables t `input_file).map (input false) ++ (tables t `input_dir).map (input true)
    defaults := (strs? t `defaultTargets).getD []
    testDriver := str? t `testDriver, lintDriver := str? t `lintDriver }

/-- Every package of the repository. A package that could not be read is kept, with the reason. -/
def readPackages (root : String) (files : List String) : IO (List Package) := do
  let dirs (name : String) := files.filterMap fun f =>
    if f == name then some "" else if f.endsWith ("/" ++ name) then some (f.dropEnd (name.length + 1)).copy else none
  let tomls := dirs "lakefile.toml"
  let one (dir text : String) : IO Package := do
    match ← parseToml (join dir "lakefile.toml") text with
    | .ok t => return Package.ofToml dir t
    | .error e => return { dir, bad := some e }
  let ps ← tomls.mapM fun d => do one d (← IO.FS.readFile s!"{root}/{join d "lakefile.toml"}")
  let qs ← ((dirs "lakefile.lean").filter (!tomls.contains ·)).mapM fun d => do
    try
      let text ← IO.FS.withTempDir fun tmp => do
        let out := (tmp / "lakefile.toml").toString
        discard <| sh "lake" #["translate-config", "toml", out] s!"{root}/{d}"
        IO.FS.readFile out
      one d text
    catch e => return { dir := d, bad := some (toString e) }
  return ps ++ qs

/-- A package and all that it requires by path. -/
partial def closure (ps : List Package) (dir : String) : List Package :=
  go [dir] []
where
  go : List String → List Package → List Package
    | [], out => out.reverse
    | d :: ds, out =>
      if out.any (·.dir == d) then go ds out else
      match ps.find? (·.dir == d) with
      | none => go ds out
      | some p => go (ds ++ p.deps) (p :: out)

abbrev FileSet := Std.HashSet String

def moduleFile (src mod : String) : String := join src (mod.replace "." "/" ++ ".lean")

/-- The files that a glob names. -/
def globFiles (files : List String) (has : FileSet) (src glob : String) : List String :=
  let base := glob.dropEnd 2 |>.copy
  let self (m : String) := (fun f => if has.contains f then [f] else []) (moduleFile src m)
  let under := files.filter fun f => f.endsWith ".lean" && below (join src (base.replace "." "/")) f
  if glob.endsWith ".+" then under else if glob.endsWith ".*" then self base ++ under else self glob

/-- What a build of some targets starts from. -/
structure Build where
  roots : List String := []
  /-- Patterns of files that it reads and does not compile. -/
  reads : List String := []
  /-- Targets that nothing here defines. -/
  unknown : List String := []
  deriving Inhabited

def Build.add (a b : Build) : Build := ⟨a.roots ++ b.roots, a.reads ++ b.reads, a.unknown ++ b.unknown⟩

/-- Follow the names of targets. `@default` and `@test` are what `lake build` and `lake test` build. -/
partial def buildOf (ps : List Package) (files : List String) (has : FileSet) (p : Package)
    (names : List String) : Build :=
  go (names.map (p, ·)) []
where
  go : List (Package × String) → List (String × String) → Build
    | [], _ => {}
    | (p, raw) :: todo, seen =>
      let name := plain ((raw.splitOn ":").headD "")
      let key := (p.dir, name)
      if seen.contains key then go todo seen else
      let seen := key :: seen
      if name == "@default" then
        -- Without default targets, `lake build` builds nothing and still exits with 0.
        let ds := p.defaults
        go (ds.map (p, ·) ++ todo) seen
      else if name == "@test" then
        match p.testDriver with
        | some d => go ((p, d) :: todo) seen
        | none => (Build.mk [] [] ["a test driver"]).add (go todo seen)
      -- Lake looks in the package first, and then in those that it requires.
      else if let some (q, t) := (closure ps p.dir).findSome? fun q => (q.targets.find? (·.name == name)).map (q, ·) then
        ({ roots := t.globs.flatMap (globFiles files has t.src) } : Build).add (go (t.needs.map (q, ·) ++ todo) seen)
      else if let some i := p.inputs.find? (·.1 == name) then
        ({ reads := [i.2] } : Build).add (go todo seen)
      else if name.startsWith "+" then
        let mod := (name.drop 1).copy
        let fs := (p.targets.map (moduleFile ·.src mod)).eraseDups.filter has.contains
        ({ roots := fs } : Build).add (go todo seen)
      else match name.splitOn "/" with
        | [q, rest] =>
          -- A package from outside the repository has no file here that can change.
          match (closure ps p.dir).find? (·.name == q) with
          | some q => go ((q, if rest == "" then "@default" else rest) :: todo) seen
          | none => go todo seen
        | _ =>
          -- `lake build Some.Module` names a module without a sign.
          let fs := (p.targets.map (moduleFile ·.src name)).eraseDups.filter has.contains
          if fs.isEmpty then (Build.mk [] [] [name]).add (go todo seen) else ({ roots := fs } : Build).add (go todo seen)

end Cli
