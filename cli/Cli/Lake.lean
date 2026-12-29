module

public import Lean.Data.Position
public import Lean.Parser.Extension
public import Lake.Toml.Load
public import Std.Data.HashSet
public import Cli.Repo
meta import Cli.Repo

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

/-- The files of a module that these packages can build. -/
private def modulesOf (qs : List Package) (has : FileSet) (mod : String) : List String :=
  (qs.flatMap fun q => q.targets.map (moduleFile ·.src mod)).eraseDups.filter has.contains

/-- A package by a name that Lake knows in `p`: its own, or the one of a `require`. No name is `p` itself. -/
private def named? (qs : List Package) (p : Package) (name : String) : Option Package :=
  if name == "" then some p else
    (qs.find? (·.name == name)).or (qs.find? fun q => qs.any fun r => r.depNames.contains (name, q.dir))

/-- Follow the names of targets. `lake help build` has the forms. `@default` and `@test` are what `lake build` and `lake test` build. -/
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
      else
        let qs := closure ps p.dir
        let foreign := qs.any (·.outside)
        let build (b : Build) := b.add (go todo seen)
        let package (q name : String) := match named? qs p q with
          | some q => go ((q, if name == "" then "@default" else name) :: todo) seen
          -- A package from outside the repository has no file here that can change.
          | none => build (if foreign then {} else { unknown := [raw] })
        -- With a sign it is a package, as in `@a/A`.
        if name.startsWith "@" then match (name.drop 1).copy.splitOn "/" with
          | [q] => package q ""
          | [q, rest] => package q rest
          | _ => build { unknown := [raw] }
        else if let some (q, t) := qs.findSome? fun q => (q.targets.find? (·.name == name)).map (q, ·) then
          ({ roots := t.globs.flatMap (globFiles files has t.src) } : Build).add (go (t.needs.map (q, ·) ++ todo) seen)
        else if let some i := (qs.flatMap (·.inputs)).find? (·.1 == name) then build { reads := [i.2] }
        else if name.startsWith "+" then
          let fs := modulesOf qs has (name.drop 1).copy
          build { roots := fs, unknown := if fs.isEmpty && !foreign then [raw] else [] }
        -- The path of a source, from the root or, after a `cd`, from the package.
        else if let fs@(_ :: _) := if name.endsWith ".lean" then ([join p.dir name, clean name].eraseDups).filter has.contains else [] then
          build { roots := fs }
        else match name.splitOn "/" with
          | [q, rest] => package q rest
          | _ =>
            if name != "" && (named? qs p name).isSome then package name "" else
            -- `lake build Some.Module` names a module without a sign.
            let fs := modulesOf qs has name
            build (if fs.isEmpty then { unknown := [name] } else { roots := fs })

section
private def lib (name : String) (globs : List String) (needs : List String := []) : Target := { name, src := "a", globs, needs }
private def a : Package := { dir := "a", name := "a", defaults := ["A"], targets := [lib "A" ["A.*"] ["B", "data"], lib "B" ["B"]], inputs := [("data", "a/data/")] }
private def q : Package := { dir := "q", name := "q", deps := ["a"], depNames := [("aa", "a")] }
private def all := ["a/A.lean", "a/A/Base.lean", "a/B.lean"]
private def built (p : Package) (name : String) : List String × List String × List String :=
  let b := buildOf [a, q] all (.ofList all) p [name]
  (b.roots.mergeSort, b.reads, b.unknown)

-- `A.*` is the module itself and all below it. What a target needs is built and read too.
#guard ["@default", "A", "@a", "@/A", "a/A"].all fun n => built a n == (all, ["a/data/"], [])
#guard ["a", "@aa", "aa/A", "@a/A:docs"].all fun n => built q n == (all, ["a/data/"], [])
#guard ["+B", "@a/+B", "aa/B", "a/B.lean", "@aa/B"].all fun n => built q n == (["a/B.lean"], [], [])
#guard built a "B.lean" == (["a/B.lean"], [], [])
-- A name that nothing defines is said, but for one that can be from outside.
#guard ["Gone", "+Gone", "@gone", "@gone/A", "gone/A"].all fun n => built q n == ([], [], [n])
#guard ["+Gone", "@gone/A"].all fun n => (buildOf [a, { q with outside := true }] all (.ofList all) { q with outside := true } [n]).unknown == []
#guard (built a "@test").2.2 == ["a test driver"]
end

end Cli
