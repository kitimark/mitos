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
  consts : Std.HashMap Name ConstantInfo
  /-- What the compiler kept. -/
  ir : Array IR.Decl
  spans : Std.HashMap Name DeclarationRanges
  deriving Inhabited

/-- The commands of the source. They are large, so nobody keeps them. The places of another text than the one that was built say nothing. -/
def Source.commands (m : Source) : IO (Array Cmd) :=
  if !m.fresh then pure #[] else commandsIn m.env m.path m.text (m.data.constants.filterMap fun c => if isParserType c.type then (m.spans[c.name]?).map fun s => (c, s.range.pos) else none)

/-- A constant that the file can see. Its own can be private, and then the environment can lack it. -/
def Source.find? (m : Source) (n : Name) : Option ConstantInfo := (m.consts[n]?).orElse fun _ => m.env.find? n

/-- Whether this is the name of a syntax. -/
def Source.isKind (m : Source) (n : Name) : Bool := (Parser.parserExtension.getState m.env).kinds.contains n || (m.consts[n]?).any fun c => isParserType c.type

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
    for e in [".olean.server", ".olean.private", ".ir.sig", ".ir", ".ilean"] do discard <| isThere root (base ++ e)
    unless ← isThere root (base ++ ".olean") do return .error "is not built"
    if (← isThere root (base ++ ".olean.server")) && (← codeFiles s!"{root}/{base}").isNone then return .error "is built without its code"
    let index ← Server.Ilean.load s!"{root}/{base}.ilean"
    let some text ← textOf root path | return .error "cannot be read"
    return .ok { path, package, base, text, of, index }
  catch e => return .error s!"cannot be read: {((toString e).take 200).copy}"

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

/-- A name that is private in the module of Lean that loads compiled files. -/
elab "loader% " n:ident : term => return mkConst (mkPrivateNameCore `Lean.Environment n.getId)

private def onlyPublic (i : EffectiveImport) : EffectiveImport := { i with importAll := false }

/-- A loaded module as one sees it who imports it without what is private. -/
elab "publicPart%" : term => do
  let s := mkPrivateNameCore `Lean.Environment `Lean.ImportedModule
  Meta.withLocalDeclD `m (mkConst s) fun m => do
    let args ← (getStructureFields (← getEnv) s).mapM fun f => do
      let x ← Meta.mkProjection m f
      if f == `toEffectiveImport then Meta.mkAppM ``onlyPublic #[x] else return x
    Meta.mkLambdaFVars #[m] (mkAppN (mkConst (s ++ `mk)) args)

/-- The modules that Lean loaded, those that `keep` has. With `isPublic` nothing private of them is there. -/
def onlyThese (s : ImportState) (isPublic : Bool) (keep : Name → Bool) : ImportState :=
  let map := ((loader% Lean.ImportState.moduleNameMap) s).filter fun n _ => keep n
  (loader% Lean.ImportState.mk) (if isPublic then map.map fun _ m => publicPart% m else map) (((loader% Lean.ImportState.moduleNames) s).filter keep)

/-- Each module with what its first file has, which everybody sees, and with all that its files have. -/
def partsOf (s : ImportState) : Std.HashMap Name (ModuleData × ModuleData) :=
  ((loader% Lean.ImportState.moduleNameMap) s).filterMap fun _ m =>
    let parts := (loader% Lean.ImportedModule.parts) m
    match parts[0]?, parts.back? with
    | some (a, _), some (b, _) => some (a, b)
    | _, _ => none

/-- What a file sees: in a `module` what its imports show, and else all that is behind them. -/
def sees (data : Std.HashMap Name (ModuleData × ModuleData)) (start : Name) : NameSet := Id.run do
  let imports (n : Name) : Array Import := (data[n]?.map (·.1.imports)).getD #[]
  let isModule := (data[start]?).any (·.1.isModule)
  let mut seen := ({} : NameSet).insert start
  let mut todo := (imports start).toList
  while !todo.isEmpty do
    let i :: rest := todo | break
    todo := rest
    unless seen.contains i.module do
      seen := seen.insert i.module
      todo := (imports i.module).toList.filter (fun j => j.isExported || !isModule) ++ todo
  return seen

/-- Modules that one environment can have. Two that never see each other can have a name in common. -/
structure Together where
  isModule : Bool
  files : List Nat := []
  modules : NameSet := {}
  names : NameSet := {}

/-- `ours` are all modules of the project, since two packages can have a name in common that only what these files import has. -/
def together (data : Std.HashMap Name (ModuleData × ModuleData)) (ours : NameSet) (files : List (Nat × Name)) : Array Together := Id.run do
  let defined (n : Name) : Array Name := if ours.contains n then (data[n]?.map (·.1.constNames)).getD #[] else #[]
  -- Most names are there once, and then nothing has to be compared.
  let mut once : NameSet := {}
  let mut twice : NameSet := {}
  for (n, _) in data do for c in defined n do if once.contains c then twice := twice.insert c else once := once.insert c
  let mut out : Array Together := #[]
  if twice.isEmpty then
    let all := data.fold (init := ({} : NameSet)) fun s n _ => s.insert n
    let (a, b) := files.partition fun (_, n) => (data[n]?).any (·.1.isModule)
    return #[(true, a), (false, b)].filterMap fun (isModule, fs) => if fs.isEmpty then none else some { isModule, files := fs.map (·.1), modules := all }
  for (i, n) in files do
    let isModule := (data[n]?).any (·.1.isModule)
    let all := sees data n
    let more (t : Together) : List Name := all.toList.filter (!t.modules.contains ·)
    let k := (out.findIdx? fun t => t.isModule == isModule && (twice.isEmpty || (more t).all fun x => (defined x).all fun c => !(twice.contains c && t.names.contains c))).getD out.size
    let t := out.getD k { isModule }
    let t := (more t).foldl (init := t) fun t x =>
      { t with modules := t.modules.insert x, names := (defined x).foldl (fun s c => if twice.contains c then s.insert c else s) t.names }
    let t := { t with files := i :: t.files }
    out := if k < out.size then out.set! k t else out.push t
  return out

/-- What Lean has of some files, or why it has not. -/
structure Imported where
  env : Environment
  data : Std.HashMap Name (ModuleData × ModuleData)
  deriving Inhabited

/-- Lean with these files. Each compiled file is read once: `before` has those of Lean and of the libraries that were read already. `of` is the folder for the modules with this first
part, if it is one of the project. -/
private unsafe def importAll (sysroot : System.FilePath) (path : SearchPath) (of : Name → Option System.FilePath) (ours : NameSet) (before : ImportState) (files : List (Nat × Name)) : IO (ImportState × List (Nat × Except String Imported)) := do
  -- Lean's own folder comes first: the names of a project that are like those of Lean are told one by one.
  let path := (← getLibDir sysroot) :: path
  searchPathRef.set path
  -- Lean loads the syntax only if it may run each `initialize` too. It runs none twice, so it hears that all of them have run.
  let all ← modulesIn path.tail
  interpretedModInits.modify fun s => all.foldl (fun s (m, _) => s.insert m) s
  let (its, others) := all.partition fun (m, file) => (of m.getRoot).any fun d => file.toString.startsWith (d.toString ++ "/")
  let arts ← hidden path (its ++ others)
  let imports := files.toArray.map fun (_, n) => { module := n, importAll := true : Import }
  match ← ((importModulesCore imports (arts := arts)).run before).toBaseIO with
  | .error e =>
    let n := files.length / 2
    if n == 0 then return (before, files.map fun (i, _) => (i, .error s!"cannot be read: {((toString e).take 200).copy}"))
    let (s, a) ← importAll sysroot path of ours before (files.take n)
    let (s, b) ← importAll sysroot path of ours s (files.drop n)
    return (s, a ++ b)
  | .ok (_, s) =>
    let data := partsOf s
    let out ← (together data ours files).mapM fun t => do
      enableInitializersExecution
      let init : Array Import := (t.files.map fun i => { module := ((files.find? (·.1 == i)).map (·.2)).getD .anonymous }).toArray
      let try_ (isPublic : Bool) : IO Environment := withImporting (finalizeImport (leakEnv := true) (loadExts := true) (onlyThese s isPublic t.modules.contains) init {})
      -- Files without the module system can have a private name in common.
      let env ← (if t.isModule then try_ true else try try_ false catch _ => try_ true).toBaseIO
      return t.files.map fun i => (i, match env with
        | .ok env => .ok { env, data }
        | .error e => .error s!"cannot be read: {((toString e).take 200).copy}")
    return (onlyThese s false (!ours.contains ·), out.toList.flatten)

/-- The code that the compiler kept of a module. With the module system it has a file of its own. -/
private def codeOf (whole : String) (data : ModuleData) : IO (Array IR.Decl) := do
  let ext := IR.declMapExt.name
  if data.isModule then
    let some parts ← codeFiles whole | throw (.userError "the code of this module is not in the build")
    if parts.isEmpty then return #[]
    return ((← readModuleDataParts parts).back?.map fun (d, _) => entries IR.Decl ext d).getD #[]
  return entries IR.Decl ext data

structure Loaded where
  mods : Array Source
  /-- Files without a build that can be read, and why. -/
  bad : Array (String × String)
  files : List String
  packages : List String

unsafe def load (root : String) (step : String → IO Unit) : IO Loaded := do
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
  step "files"
  let sysroot ← findSysroot
  let mut envs : Std.HashMap Nat Imported := {}
  let mut before : ImportState := default
  -- Two packages can have modules with one name. Lean finds a module by its first part, so they are imported apart.
  let ours := found.foldl (init := ({} : NameSet)) fun s f => s.insert f.index.module
  let mut waiting := found.toList.zipIdx
  while !waiting.isEmpty do
    let mut (now, later, roots) := (#[], #[], (∅ : Std.HashMap Name String))
    for (f, i) in waiting do
      let r := f.index.module.getRoot
      if (roots[r]?).all (· == f.package) then (now, roots) := (now.push (i, f.index.module), roots.insert r f.package) else later := later.push (f, i)
    waiting := later.toList
    let of (r : Name) : Option System.FilePath := (roots[r]?).map fun p => System.FilePath.mk root / System.FilePath.mk p / ".lake" / "build" / "lib" / "lean"
    let (s, all) ← importAll sysroot (← searchPath root roots.values.eraseDups) of ours before now.toList
    before := s
    for (j, r) in all do match r with
      | .ok x => envs := envs.insert j x
      | .error e => bad := bad.push (found[j]!.path, e)
  step "environments"
  let good := (found.zipIdx.filterMap fun (f, i) => (envs[i]?).map (f, ·))
  let mods ← (← good.zipIdx.mapM fun ((f, { env, data }), i) => IO.asTask do
    let some (_, data) := data[f.index.module]? | throw (.userError s!"{f.path} is not in its environment")
    let ext : MapDeclarationExtension DeclarationRanges := declRangeExt
    let spans := Std.HashMap.ofList (entries (Name × DeclarationRanges) ext.name data).toList
    let fresh := textHash f.text == f.of
    return { f with i, name := f.index.module, fresh, env, data, consts := .ofList (data.constants.toList.map fun c => (c.name, c)), ir := ← codeOf s!"{root}/{f.base}" data, spans : Source }).mapM fun t => IO.ofExcept t.get
  return { mods, bad, files, packages }
