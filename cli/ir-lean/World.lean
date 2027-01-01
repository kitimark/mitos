import Disk
import Peek
import Parse

/-! # All the built files of a project, each with what Lean kept of it -/

set_option autoImplicit false

open Lean

/-- The entries of an extension. Its name decides, so an older Lean can lack it. The caller has to know the type. -/
unsafe def entriesUnsafe (α : Type) (ext : Name) (data : ModuleData) : Array α :=
  match data.entries.find? (·.1 == ext) with
  | some (_, xs) => unsafeCast xs
  | none => #[]
@[implemented_by entriesUnsafe] opaque entries (α : Type) (ext : Name) (data : ModuleData) : Array α

private unsafe def noEnvUnsafe : Environment := unsafeCast ()
/-- It is never looked at. Lean asks for one where an array is read outside of its bounds. -/
@[implemented_by noEnvUnsafe] private opaque noEnv : Environment
instance : Inhabited Environment := ⟨noEnv⟩
instance : Inhabited Server.Ilean := ⟨{ module := .anonymous, directImports := #[], references := {}, decls := {} }⟩

/-- A source that Lake built, and that Lean can read. -/
structure Source where
  i : Nat
  path : String
  package : String
  name : Name
  text : String
  /-- The hash of the text that it was built from, and whether that is the one on the disk. -/
  of : String
  fresh : Bool
  index : Server.Ilean
  /-- A Lean that has imported it, with others. -/
  env : Environment
  data : ModuleData
  /-- What the compiler kept. -/
  ir : Array IR.Decl
  spans : Std.HashMap Name DeclarationRanges
  cmds : Array Cmd
  deriving Inhabited

/-- What is known of a source before Lean has read its compiled file. -/
structure Built where
  path : String
  package : String
  base : String
  text : String
  of : String
  index : Server.Ilean
  deriving Inhabited

private def built (root : String) (packages files : List String) (path : String) : IO (Except String Built) := do
  let some package := packageOf packages path | return .error "is not built"
  let rel := if package == "" then path else (path.drop (package.length + 1)).copy
  let some (base, of) ← compiled root package rel files | return .error "is not built"
  try
    for e in [".olean", ".olean.server", ".olean.private", ".ir", ".ilean"] do discard <| isThere root (base ++ e)
    unless ← System.FilePath.pathExists s!"{root}/{base}.olean" do return .error "is not built"
    let index ← Server.Ilean.load s!"{root}/{base}.ilean"
    let some text ← textOf root path | return .error "cannot be read"
    return .ok { path, package, base, text, of, index }
  catch e => return .error s!"cannot be read: {((toString e).take 200).copy}"

/-- Files that one Lean can import together: no two of them have a name in common, and no two packages a folder of modules. -/
structure Together where
  files : Std.HashSet Nat := {}
  /-- The file of each name, and the package of each first part of a module. -/
  names : Std.HashMap String Nat := {}
  roots : Std.HashMap Name String := {}

def together (files : Array Built) (imports : Array (Array Nat)) : Array Together := Id.run do
  let defined := files.map fun f => f.index.references.toList.filterMap fun (r, info) => match r with
    | .const _ n => if info.definition?.isSome then some n else none
    | _ => none
  let imported := imports.foldl (init := (∅ : Std.HashSet Nat)) fun s is => s.insertMany is
  let mut out : Array Together := #[]
  for r in (List.range files.size).filter (!imported.contains ·) do
    let all := (reachOf imports r).toList
    let fits (t : Together) : Bool := all.all fun i => t.files.contains i ||
      (t.roots[files[i]!.index.module.getRoot]?).all (· == files[i]!.package) && defined[i]!.all (!t.names.contains ·)
    let k := (out.findIdx? fits).getD out.size
    let t := all.foldl (init := out.getD k {}) fun t i => if t.files.contains i then t else
      { files := t.files.insert i, names := defined[i]!.foldl (·.insert · i) t.names, roots := t.roots.insert files[i]!.index.module.getRoot files[i]!.package }
    out := if k < out.size then out.set! k t else out.push t
  return out

/-- Where Lean finds the modules of these packages and of what they need. -/
private def searchPath (root : String) (packages : List String) : IO SearchPath := do
  let lib (d : System.FilePath) : System.FilePath := d / ".lake" / "build" / "lib" / "lean"
  let mut out := packages.map fun p => lib (System.FilePath.mk root / System.FilePath.mk p)
  for p in packages do
    let dir := System.FilePath.mk root / System.FilePath.mk p
    if let some text ← textOf root (if p == "" then "lake-manifest.json" else s!"{p}/lake-manifest.json") then
      let found := (Json.parse text).toOption.bind fun j => (j.getObjValAs? (Array Json) "packages").toOption
      for e in found.getD #[] do
        match (e.getObjValAs? String "type").toOption, (e.getObjValAs? String "dir").toOption, (e.getObjValAs? String "name").toOption with
        | some "path", some d, _ => out := out ++ [lib (dir / d)]
        | _, _, some n => out := out ++ [lib (dir / ".lake" / "packages" / n), lib (dir / ".lake" / "packages" / n / ((e.getObjValAs? String "subDir").toOption.getD "."))]
        | _, _, _ => pure ()
  return out.eraseDups

/-- The modules that are built below these folders. -/
private partial def modulesIn (path : SearchPath) : IO (List Name) := do
  let rec go (dir : System.FilePath) (m : Name) : IO (List Name) := do
    unless ← dir.isDir do return []
    return (← (← dir.readDir).toList.mapM fun e => do
      if e.fileName.endsWith ".olean" then return [m.str (e.fileName.dropEnd 6).copy]
      if (e.fileName.splitOn ".").length > 1 then return []
      go e.path (m.str e.fileName)).flatten
  return (← path.mapM (go · .anonymous)).flatten

/-- The environment with these files, and for each of them that Lean cannot import the reason. If some do not fit after all, each part is tried. -/
private unsafe def importAll (path : SearchPath) (sysroot : System.FilePath) (files : List (Nat × Name)) : IO (List (List Nat × Except String Environment)) := do
  initSearchPath sysroot path
  -- Lean loads the syntax only if it may run each `initialize` too. It runs none twice, so it hears that all of them have run.
  let all ← modulesIn path
  interpretedModInits.modify fun s => all.foldl (·.insert ·) s
  enableInitializersExecution
  match ← (importModules (files.toArray.map fun (_, n) => { module := n, importAll := true }) {} (leakEnv := true) (loadExts := true)).toBaseIO with
  | .ok env => return [(files.map (·.1), .ok env)]
  | .error e =>
    if files.length < 2 then return [(files.map (·.1), .error s!"cannot be read: {((toString e).take 200).copy}")]
    return (← importAll path sysroot (files.take (files.length / 2))) ++ (← importAll path sysroot (files.drop (files.length / 2)))

/-- The code that the compiler kept of a module. With the module system it has a file of its own. -/
private def codeOf (whole : String) (data : ModuleData) : IO (Array IR.Decl) := do
  let ext := IR.declMapExt.name
  if data.isModule then
    let parts ← ([".ir.sig", ".ir"].map fun e => System.FilePath.mk (whole ++ e)).filterM (·.pathExists)
    if parts.isEmpty then return #[]
    return ((← readModuleDataParts parts.toArray).back?.map fun (d, _) => entries IR.Decl ext d).getD #[]
  return entries IR.Decl ext data

structure Loaded where
  mods : Array Source
  /-- Files without a build that can be read, and why. -/
  bad : Array (String × String)
  files : List String
  packages : List String

unsafe def load (bare : Environment) (root : String) : IO Loaded := do
  let isLake (f : String) := f == "lakefile.toml" || f == "lakefile.lean" || f.endsWith "/lakefile.toml" || f.endsWith "/lakefile.lean"
  let list ← listed root #["*.lean", "lakefile.toml", "*/lakefile.toml"]
  -- Git lists one too that was deleted and not yet committed.
  let files ← (list ++ (← ignored root list)).filterM (isThere root)
  -- The nearest package comes first.
  let packages := ((files.filter isLake).map fun f => "/".intercalate (f.splitOn "/").dropLast).eraseDups.mergeSort fun a b => a.length ≥ b.length
  let tasks ← (files.filter (!isLake ·)).mapM fun f => return (f, ← IO.asTask (built root packages files f))
  let mut found := #[]
  let mut bad := #[]
  for (f, t) in tasks do
    match ← IO.ofExcept t.get with
    | .ok b => found := found.push b
    | .error e => bad := bad.push (f, e)
  let needs ← neededBy bare root packages
  let imports := importsOf needs (found.map fun f => (f.path, f.package, some f.index.module, some (f.index.directImports.map (·.module.toName))))
  let sysroot ← findSysroot
  let mut envs : Std.HashMap Nat Environment := {}
  for t in together found imports do
    let is := t.files.toList.mergeSort
    let path ← searchPath root (is.map (found[·]!.package)).eraseDups
    for (js, r) in ← importAll path sysroot (is.map fun i => (i, found[i]!.index.module)) do
      match r with
      | .ok env => for j in js do unless envs.contains j do envs := envs.insert j env
      | .error e => for j in js do unless envs.contains j do bad := bad.push (found[j]!.path, e)
  let good := (found.zipIdx.filterMap fun (f, i) => (envs[i]?).map (f, ·))
  let mods ← (← good.zipIdx.mapM fun ((f, env), i) => IO.asTask do
    let some k := env.getModuleIdx? f.index.module | throw (.userError s!"{f.path} is not in its environment")
    let data := env.header.moduleData[k]!
    let ext : MapDeclarationExtension DeclarationRanges := declRangeExt
    let spans := Std.HashMap.ofList (entries (Name × DeclarationRanges) ext.name data).toList
    let own := data.constants.filterMap fun c => if isParserType c.type then (spans[c.name]?).map fun s => (c.name, s.range.pos) else none
    let fresh := textHash f.text == f.of
    -- The places of another text say nothing.
    let cmds ← if fresh then commandsIn env f.path f.text own else pure #[]
    return { f with i, name := f.index.module, fresh, env, data, ir := ← codeOf s!"{root}/{f.base}" data, spans, cmds : Source }).mapM fun t => IO.ofExcept t.get
  return { mods, bad, files, packages }
