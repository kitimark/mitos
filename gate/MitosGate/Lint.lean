module

public import Lean
public import MitosGate.Imports
public import MitosGate.Loaded
import all Init.Prelude
import all Lean.Environment

@[expose] public section

namespace MitosGate.Lint
open Lean

structure Token where
  text : String
  line : Nat
  col  : Nat
  deriving Repr

inductive Rule where
  | parse | parseStop | parseHeader | parseLibrary | parseScope | parseOpen
  | importModule | importPrelude | importModifier | importComponent | importRoot | importSyntax
  | hash | setOption | includeStr | banned (token : String) | bannedKind (kind : String) | attr
  | command | modelModifier | modelComputedFields
  deriving BEq, DecidableEq, Repr

def Rule.id : Rule → String
  | .parse => "parse"
  | .parseStop => "parse:stop"
  | .parseHeader => "parse:header"
  | .parseLibrary => "parse:library"
  | .parseScope => "parse:scope"
  | .parseOpen => "parse:open"
  | .importModule => "import:module"
  | .importPrelude => "import:prelude"
  | .importModifier => "import:modifier"
  | .importComponent => "import:component"
  | .importRoot => "import:root"
  | .importSyntax => "import:syntax"
  | .hash => "hash"
  | .setOption => "set_option"
  | .includeStr => "include_str"
  | .banned t => "banned:" ++ t
  | .bannedKind k => "kind:" ++ k
  | .attr => "attribute"
  | .command => "command"
  | .modelModifier => "model:modifier"
  | .modelComputedFields => "model:computed-fields"

def Rule.fixed : List Rule :=
  [ .parse, .parseStop, .parseHeader, .parseLibrary, .parseScope, .parseOpen, .importModule,
    .importPrelude, .importModifier,
    .importComponent, .importRoot, .importSyntax, .hash, .setOption, .includeStr, .attr,
    .command, .modelModifier, .modelComputedFields ]

theorem Rule.banned_or_fixed (r : Rule) :
    (∃ t, r = .banned t) ∨ (∃ k, r = .bannedKind k) ∨ r ∈ Rule.fixed := by
  cases r <;> simp [Rule.fixed]

theorem Rule.id_injective : Function.Injective Rule.id := by
  intro a b h
  cases a <;> cases b <;> simp_all [Rule.id] <;>
    (have := congrArg String.toList h; simp [String.toList_append] at this)

def Rule.guardable : Rule → Bool
  | .parse | .parseStop | .parseHeader | .parseLibrary | .parseScope | .parseOpen => false
  | _ => true

structure Violation where
  line : Nat
  col  : Nat
  rule : Rule
  msg  : String

def Violation.render (file : String) (v : Violation) : String :=
  s!"{file}:{v.line}:{v.col}: {v.msg} [{v.rule.id}]"

private def isText (k : SyntaxNodeKind) : Bool :=
  k == strLitKind || k == charLitKind || k == interpolatedStrLitKind || k == nameLitKind ||
  k == numLitKind || k == scientificLitKind ||
  k == ``Parser.Command.docComment || k == ``Parser.Command.moduleDoc

def deEscapeIdent (n : Name) : String :=
  n.toString (escape := false)

private def tokenAt (fm : FileMap) (stx : Syntax) (text : String) : Token :=
  let pos := fm.toPosition (stx.getPos?.getD 0)
  { text, line := pos.line, col := pos.column + 1 }

@[no_expose]
def tokensOf (fm : FileMap) (stx : Syntax) (acc : Array Token) : Array Token :=
  let push (text : String) := acc.push (tokenAt fm stx text)
  match stx with
  | .node _ k args => if isText k then acc else args.foldl (fun a s => tokensOf fm s a) acc
  | .atom _ v => push v
  | .ident _ _ n _ => push (deEscapeIdent n)
  | .missing => acc
termination_by stx

/-- Carry the first token seen so far, leaving later subtrees untouched once one is found. -/
@[no_expose]
def findHead (fm : FileMap) (stx : Syntax) (acc : Option Token) : Option Token :=
  match stx with
  | .node _ k args => if isText k then acc else
    args.foldl (fun a s => match a with
      | some t => some t
      | none => findHead fm s none) acc
  | .atom _ v => acc.or (some (tokenAt fm stx v))
  | .ident _ _ n _ => acc.or (some (tokenAt fm stx (deEscapeIdent n)))
  | .missing => acc
termination_by stx

private theorem findHead_some (fm : FileMap) (stx : Syntax) (t : Token) :
    findHead fm stx (some t) = some t := by
  cases stx <;> rw [findHead] <;> try rfl
  split
  · rfl
  · rw [← Array.foldl_toList]
    generalize Array.toList _ = xs
    induction xs <;> simp_all

private theorem fold_firstToken (f : Array Token → Syntax → Array Token)
    (g : Option Token → Syntax → Option Token)
    (xs : Array Syntax) (a : Array Token) (h : ∀ s ∈ xs, ∀ b, (f b s)[0]? = g b[0]? s) :
    (xs.foldl f a)[0]? = xs.foldl g a[0]? := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  replace h : ∀ s ∈ xs.toList, ∀ b, (f b s)[0]? = g b[0]? s := by simpa using h
  generalize xs.toList = ys at *
  induction ys generalizing a with
  | nil => rfl
  | cons s ys ih =>
    simp only [List.foldl_cons]
    rw [ih (f a s) (fun y hy => h y (by simp [hy])), h s (by simp)]

private theorem tokensOf_findHead (fm : FileMap) (stx : Syntax) (a : Array Token) :
    (tokensOf fm stx a)[0]? = findHead fm stx a[0]? := by
  cases stx with
  | node info k args =>
    rw [tokensOf, findHead]
    split
    · rfl
    · apply fold_firstToken
      intro s hs b
      rw [tokensOf_findHead fm s b]
      cases b[0]? with
      | none => rfl
      | some t => exact findHead_some fm s t
  | missing => rw [tokensOf, findHead]
  | atom | ident =>
    rw [tokensOf, findHead, Array.getElem?_push]
    by_cases h : 0 = a.size
    · simp [← h]
    · simp [Array.getElem?_eq_getElem (show 0 < a.size by omega), h]
termination_by stx
decreasing_by
  have := Array.sizeOf_lt_of_mem hs
  simp only [Syntax.node.sizeOf_spec]
  omega

/-- The same token the full scan begins with, including the position used for hash commands. -/
@[no_expose]
def firstToken (fm : FileMap) (s : Syntax) := (tokensOf fm s #[])[0]?

@[no_expose]
def firstTokenFast (fm : FileMap) (s : Syntax) := findHead fm s none

@[csimp] theorem firstToken_eq_fast : @firstToken = @firstTokenFast := by
  funext fm s
  exact tokensOf_findHead fm s #[]

/-! ## Walks over syntax

`subterms` lists what a syntax tree holds, and `walk` is the one recursion that the passes over whole
trees use, so `walk_eq_foldl` proves for each of them that it reaches every node, at any depth, once
and in source order. -/

private theorem sizeOf_lt_of_mem_getArgs {stx a : Syntax} (h : a ∈ stx.getArgs) :
    sizeOf a < sizeOf stx := by
  cases stx with
  | node i k args =>
    have := Array.sizeOf_lt_of_mem (show a ∈ args from h)
    simp only [Syntax.node.sizeOf_spec]
    omega
  | _ => simp [Syntax.getArgs, Array.empty] at h

private theorem sizeOf_getElem_lt {stx : Syntax} {k : SyntaxNodeKind} (h : stx.isOfKind k = true)
    (hk : k ≠ `missing) (i : Nat) : sizeOf stx[i] < sizeOf stx := by
  have hpos (info : SourceInfo) : 0 < sizeOf info := by cases info <;> simp <;> omega
  cases stx with
  | missing => exact absurd (by simpa [Syntax.isOfKind, Syntax.getKind] using h) hk.symm
  | node info k' args =>
    change sizeOf (args.getD i .missing) < _
    rw [Array.getD_eq_getD_getElem?]
    rcases Nat.lt_or_ge i args.size with hi | hi
    · rw [Array.getElem?_eq_getElem hi]
      exact sizeOf_lt_of_mem_getArgs (stx := .node info k' args) (Array.getElem_mem hi)
    · rw [Array.getElem?_eq_none hi]
      have := hpos info
      simp
      omega
  | atom info v | ident info _ v _ =>
    have := hpos info
    change sizeOf Syntax.missing < _
    simp
    omega

/-- `stx` and everything below it, each parent before its children and those from left to right. -/
@[no_expose]
def subterms (stx : Syntax) : List Syntax :=
  stx :: stx.getArgs.toList.attach.flatMap fun ⟨a, _⟩ => subterms a
termination_by stx
decreasing_by exact sizeOf_lt_of_mem_getArgs (by simp_all)

theorem subterms_eq (stx : Syntax) :
    subterms stx = stx :: stx.getArgs.toList.flatMap subterms := by
  rw [subterms]
  simp [List.flatMap_subtype]

/-- What `subterms` holds, one level at a time. -/
theorem mem_subterms_iff {s stx : Syntax} :
    s ∈ subterms stx ↔ s = stx ∨ ∃ a ∈ stx.getArgs, s ∈ subterms a := by
  rw [subterms_eq]
  simp

/-- Fold `f` over `stx` and everything below it. -/
@[specialize]
private def walk {α : Type} (f : α → Syntax → α) (stx : Syntax) (acc : α) : α :=
  match stx with
  | .node _ _ args => args.foldl (fun a s => walk f s a) (f acc stx)
  | _ => f acc stx
termination_by stx

private theorem walk_eq_foldl {α : Type} (f : α → Syntax → α) (stx : Syntax) (acc : α) :
    walk f stx acc = (subterms stx).foldl f acc := by
  cases stx with
  | node i k args =>
    rw [walk, subterms_eq, List.foldl_cons, List.foldl_flatMap, ← Array.foldl_toList]
    have h : ∀ s ∈ args.toList, ∀ a, walk f s a = (subterms s).foldl f a :=
      fun s hs a => walk_eq_foldl f s a
    change args.toList.foldl _ _ = args.toList.foldl _ _
    generalize f acc _ = b
    generalize args.toList = xs at h
    induction xs generalizing b with
    | nil => rfl
    | cons s xs ih =>
      rw [List.foldl_cons, List.foldl_cons, h s (by simp)]
      exact ih _ fun s hs => h s (by simp [hs])
  | _ => rw [walk, subterms_eq] <;> simp [Syntax.getArgs, Array.empty]
termination_by stx
decreasing_by exact sizeOf_lt_of_mem_getArgs (stx := .node i k args) (Array.mem_toList_iff.mp hs)

/-- A fold that adds the violations of each element keeps every one of them, and adds no other. -/
private theorem mem_foldl_iff {α β : Type} {f : Array β → α → Array β} {P : α → β → Prop}
    (hf : ∀ acc x v, v ∈ f acc x ↔ v ∈ acc ∨ P x v) (xs : List α) (acc : Array β) (v : β) :
    v ∈ xs.foldl f acc ↔ v ∈ acc ∨ ∃ x ∈ xs, P x v := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, hf, or_assoc]

private theorem mem_foldl_array_iff {α β : Type} {f : Array β → α → Array β} {P : α → β → Prop}
    (hf : ∀ acc x v, v ∈ f acc x ↔ v ∈ acc ∨ P x v) (xs : Array α) (acc : Array β) (v : β) :
    v ∈ xs.foldl f acc ↔ v ∈ acc ∨ ∃ x ∈ xs, P x v := by
  rw [← Array.foldl_toList, mem_foldl_iff hf]
  simp

def headerSyntax (src : String) : IO (Except Violation (FileMap × Syntax)) := do
  let ictx := Parser.mkInputContext src "<source>"
  let (header, _, msgs) ← Parser.parseHeader ictx
  match msgs.toList.find? (·.severity == .error) with
  | some m =>
    let text ← m.data.toString
    return .error { line := m.pos.line, col := m.pos.column + 1, rule := .parseHeader,
                    msg := s!"the header does not parse ({text.trimAscii}), so its imports cannot be checked" }
  | none => return .ok (ictx.fileMap, header)

def isEmptyNode (stx : Syntax) : Bool :=
  stx.isMissing || (stx.isOfKind nullKind && stx.getNumArgs == 0)

def plainIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => isIdFirst c && cs.all isIdRest
  | [] => false

def plainComponents : Name → Option (List String)
  | .anonymous => some []
  | .str p s => do
    let ps ← plainComponents p
    if plainIdent s then some (ps ++ [s]) else none
  | .num .. => none

def moduleAllowed (allowed : List String) (mod : List String) : Bool :=
  allowed.any fun p => (p.splitOn ".").isPrefixOf mod

/-- Which header a file may have. A `judged` file is a plugin or a model: gates 2 to 6 build it as a
`module`, and gate 1 parses it with the syntax Lean loads for a module (`Loaded`). An
`infrastructure` file is core, gate or test code, whose build Lake decides and whose header gate 1
reads only for the import policy. -/
inductive HeaderPolicy
  | judged
  | infrastructure
  deriving DecidableEq

def importViolations (fm : FileMap) (policy : HeaderPolicy) (allowedImports : List String)
    (imp : Syntax) : List Violation :=
  let at_ (stx : Syntax) (rule : Rule) (msg : String) : Violation :=
    let pos := fm.toPosition (stx.getPos?.getD 0)
    { line := pos.line, col := pos.column + 1, rule, msg }
  (if policy == .judged && !(isEmptyNode imp[1] && isEmptyNode imp[3]) then
    [at_ imp .importModifier "only a plain or a `public` import is allowed, not `meta` or `all`"]
  else []) ++
  match imp[4] with
  | .ident _ _ n _ =>
    match plainComponents n with
    | none =>
      [at_ imp[4] .importComponent
        s!"import `{n}` is not allowed: each component of a module name must be a plain identifier"]
    | some mod =>
      if moduleAllowed allowedImports mod then []
      else
        [at_ imp[4] .importRoot
          s!"import `{n}` is not allowed; imports must lie under {", ".intercalate allowedImports}"]
  | stx => [at_ imp .importSyntax s!"import of `{stx}` is not allowed"]

/-- The rules a header breaks. A judged file must start with `module` and may not say `prelude`,
`meta import` or `import all`; a `public import` is allowed, as a module's public declarations need
it (`Loaded`). -/
def importRules (fm : FileMap) (header : Syntax) (allowedImports : List String)
    (policy : HeaderPolicy) : Array Violation :=
  let at_ (stx : Syntax) (rule : Rule) (msg : String) : Violation :=
    let pos := fm.toPosition (stx.getPos?.getD 0)
    { line := pos.line, col := pos.column + 1, rule, msg }
  let header' : List Violation :=
    (if policy == .judged && isEmptyNode header[0] then
      [at_ header .importModule "a plugin or a model must start with `module`"]
    else []) ++
    (if policy == .judged && !isEmptyNode header[1] then
      [at_ header[1] .importPrelude "`prelude` is not allowed"]
    else [])
  (header' ++ header[2].getArgs.toList.flatMap (importViolations fm policy allowedImports)).toArray

/-- What one import must be: no `meta` or `all` when judged, and an identifier of plain components
under an allowed root. -/
theorem importViolations_eq_nil_iff (fm : FileMap) (policy : HeaderPolicy) (allowed : List String)
    (imp : Syntax) :
    importViolations fm policy allowed imp = [] ↔
      (policy = .judged → isEmptyNode imp[1] = true ∧ isEmptyNode imp[3] = true) ∧
      ∃ n info raw pre, imp[4] = .ident info raw n pre ∧
        ∃ mod, plainComponents n = some mod ∧ moduleAllowed allowed mod = true := by
  unfold importViolations
  generalize imp[4] = x
  cases x with
  | ident info raw n pre =>
    cases hp : plainComponents n with
    | none => simp [hp]
    | some mod =>
      by_cases ha : moduleAllowed allowed mod = true
      · simp [hp, ha, Bool.and_eq_true]
      · simp [hp, ha]
  | missing => simp
  | node info k args => simp
  | atom info v => simp

/-- **What a header must be, as an `iff`.** A judged header breaks no rule exactly when it starts with
`module`, has no `prelude`, and each import has no `meta` or `all` and names a module of plain
components under an allowed root. -/
theorem importRules_judged_iff (fm : FileMap) (header : Syntax) (allowed : List String) :
    importRules fm header allowed .judged = #[] ↔
      isEmptyNode header[0] = false ∧ isEmptyNode header[1] = true ∧
      ∀ imp ∈ header[2].getArgs.toList, isEmptyNode imp[1] = true ∧ isEmptyNode imp[3] = true ∧
        ∃ n info raw pre, imp[4] = .ident info raw n pre ∧
          ∃ mod, plainComponents n = some mod ∧ moduleAllowed allowed mod = true := by
  simp [importRules, importViolations_eq_nil_iff, and_assoc]

/-- **What an infrastructure header must be, as an `iff`.** Core, gate and test files break no rule
exactly when each import names a module of plain components under an allowed root: any header
modifier and any prelude is theirs to use. -/
theorem importRules_infrastructure_iff (fm : FileMap) (header : Syntax) (allowed : List String) :
    importRules fm header allowed .infrastructure = #[] ↔
      ∀ imp ∈ header[2].getArgs.toList, ∃ n info raw pre, imp[4] = .ident info raw n pre ∧
        ∃ mod, plainComponents n = some mod ∧ moduleAllowed allowed mod = true := by
  simp [importRules, importViolations_eq_nil_iff]

/-! ## The syntax a file is parsed with

Gate 1 parses a judged file with the syntax Lean parses it with: the parsers of the library
modules Lean loads for a `module` with the file's imports (`Loaded`: the modules it imports, and
each module that a loaded module imports with `public import`, through the core and model files as
through the libraries), and the scoped parsers its `namespace`, `section`, `end`, `open` and
`… in` commands turn on. A token table that differs from Lean's could read a comment or a string
where Lean reads code, so each step below copies what Lean's frontend does. -/

/-- Whether `mod` lies under a library root (`Imports.libraryRoots`). -/
def isLibrary (mod : Name) : Bool :=
  match plainComponents mod with
  | some comps => moduleAllowed Imports.libraryRoots comps
  | none => false

/-- The module a file path names: `Mitos/Core/Fact.lean` is `Mitos.Core.Fact`. -/
def moduleOfPath (rel : String) : Option Name := do
  let stem ← rel.dropSuffix? ".lean" |>.map (·.toString)
  let comps := stem.splitOn "/"
  if comps.any (·.isEmpty) then none
  return comps.foldl Name.mkStr .anonymous

/-- The imports of each core, model and plugin source, read from its header as Lean reads them. -/
@[no_expose]
def sourceEdges (sources : Array (Name × String)) : IO Loaded.Sources := do
  let mut edges : Std.HashMap Name (List Loaded.Edge) := {}
  let mut unparsed : List Name := []
  for (m, src) in sources do
    let (imps, _, msgs) ← Elab.parseImports src
    if msgs.hasErrors then unparsed := m :: unparsed
    else edges := edges.insert m (imps.toList.map fun i => ⟨i.module, i.isExported⟩)
  return ⟨edges, unparsed⟩

private def badComponent (c : String) : Bool :=
  c.isEmpty || c == "." || c == ".." || c.any fun ch => ch == '/' || ch == '\\'

/-- The toolchain's `lib/lean` and the build directory of each git package the root manifest at
`root` pins. `LEAN_PATH` is not read, so the gate loads the same files however it is started.
Without a manifest no package is on the path, and a file that loads one is rejected. -/
@[no_expose]
def librarySearchPath (root : System.FilePath) : IO SearchPath := do
  let file := root / "lake-manifest.json"
  unless ← file.pathExists do return [(← findSysroot) / "lib" / "lean"]
  let j ← match Json.parse (← IO.FS.readFile file) with
    | .ok j => pure j
    | .error e => throw <| IO.userError s!"{file} is not JSON: {e}"
  let paths : Except String SearchPath := do
    let dir ← (← j.getObjVal? "packagesDir").getStr?
    let dirPath : System.FilePath := dir
    if dir.isEmpty || dirPath.isAbsolute || dirPath.components.any badComponent then
      throw s!"packagesDir {dir} is not a relative path inside the workspace"
    let mut out : SearchPath := []
    for p in ← (← j.getObjVal? "packages").getArr? do
      unless (← (← p.getObjVal? "type").getStr?) == "git" do continue
      let name ← (← p.getObjVal? "name").getStr?
      if badComponent name then throw s!"package name {name} is not a single path component"
      out := out ++ [root / dirPath / name / ".lake" / "build" / "lib" / "lean"]
    return out
  match paths with
  | .ok ps => return ((← findSysroot) / "lib" / "lean") :: ps
  | .error e => throw <| IO.userError s!"{file}: {e}"

/-- The imports of a module of `env`, as `Loaded` reads them. -/
def envEdges (env : Environment) (m : Name) : List Loaded.Edge :=
  match env.getModuleIdx? m with
  | some idx => ((env.header.moduleData[idx.toNat]?).map fun d =>
      d.imports.toList.map fun i => (⟨i.module, i.isExported⟩ : Loaded.Edge)).getD []
  | none => []

/-- The positions in `env` of the modules Lean loads for a `module` that imports `mods`. The fuel is
the size of the index that `getModuleIdx?` reads, one unit for each module of `env`. -/
@[no_expose]
def parserPositions (env : Environment) (mods : Array Name) : Option (Array Nat) :=
  Loaded.positions env.header.moduleNames (envEdges env) mods env.header.moduleName2Idx.size

/-- **The search over an environment never runs out of fuel**, whatever `env` holds. -/
theorem parserPositions_isSome (env : Environment) (mods : Array Name) :
    (parserPositions env mods).isSome := by
  refine Loaded.positions_isSome (univ := env.header.moduleName2Idx.keys) (fun m hm => ?_) mods
    (Nat.le_of_eq Std.HashMap.length_keys)
  refine Std.HashMap.mem_keys.mpr (Decidable.byContradiction fun hn => hm ?_)
  simp [envEdges, Environment.getModuleIdx?, Std.HashMap.getElem?_eq_none hn]

/-- Lean's own record of the namespaces each module declares. It is private to `Lean.Namespace`,
so it is found among the registered extensions by its name. -/
def namespacesExt? : IO (Option (PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)) := do
  return (← persistentEnvExtensionsRef.get).find? fun e =>
    e.name.componentsRev.head? == some `namespacesExt

/-- What gate 1 needs to parse judged files: the sources of the core, model and plugin modules a file
may import, and one environment that holds every library module the judged files load.

Importing modules a second time in one process maps their `.olean` files again, about 2 GB for a
Mathlib tactic's closure, and the memory is not returned. So the libraries are loaded once, and
each file is parsed with the parser and namespace state rebuilt from the module entries of its own
closure, as `importModules` builds it (`Context.envFor`). -/
structure Context where
  private mk ::
  sources : Loaded.Sources
  searchPath : SearchPath
  union : Except String Environment
  envs : IO.Ref (List (Array Name × Except String Environment))

private def oleanExists (sp : SearchPath) (m : Name) : IO Bool := do
  match ← sp.findWithExt "olean" m with
  | some p => p.pathExists
  | none => return false

private def headerOf (src : String) : IO (Array Name) := do
  let (header, _, _) ← Parser.parseHeader (Parser.mkInputContext src "<source>")
  return header.raw[2].getArgs.filterMap fun imp => if imp[4].isIdent then some imp[4].getId else none

/-- `root` is the Mitos checkout whose root manifest pins the libraries. `files` are the core
files by their paths relative to `core/` and the model and plugin files by their paths relative to
the workspace. `judged` are the sources the context will check: the library modules they load, whose
`.olean` file exists, are loaded once, here. -/
@[no_expose]
def Context.new (root : System.FilePath) (files : Array (String × String)) (judged : Array String) :
    IO Context := do
  let sources := files.filterMap fun (rel, txt) => (moduleOfPath rel).map (·, txt)
  let sources ← sourceEdges sources
  let searchPath ← librarySearchPath root
  let mut mods : Array Name := #[]
  for src in judged do
    if let .ok ms := sources.libraries isLibrary (← headerOf src).toList then
      for m in ms do
        if !mods.contains m && (← oleanExists searchPath m) then mods := mods.push m
  let union ← try
      searchPathRef.set searchPath
      unsafe enableInitializersExecution
      pure (.ok (← importModules (mods.map ({ module := · })) {} (loadExts := true)))
    catch err => pure (.error (toString err))
  return ⟨sources, searchPath, union, ← IO.mkRef []⟩

/-- The environment a file that loads the library modules `mods` is parsed with: the loaded
libraries, with the parser state and the namespaces rebuilt from the entries of `mods` and the
modules they import, in import order, by the extensions' own `addImportedFn`. That is the state
`importModules mods` builds (`Suite.LintAllowlist` of `lake test` compares the two). -/
@[no_expose]
def Context.envFor (c : Context) (mods : Array Name) : IO (Except String Environment) := do
  if let some (_, e) := (← c.envs.get).find? (·.1 == mods) then return e
  let e ← match c.union with
    | .error err => pure (.error err)
    | .ok env =>
      match mods.find? fun m => (env.getModuleIdx? m).isNone with
      | some m =>
        let where_ := if ← oleanExists c.searchPath m then "it was not loaded"
          else "no .olean file for it is built under the pinned packages"
        pure (.error s!"module {m}: {where_}")
      | none =>
        try
          let some idxs := parserPositions env mods
            | throw <| IO.userError "the library modules nest deeper than gate 1 follows"
          let pEntries := idxs.map fun i => Parser.parserExtension.ext.getModuleEntries env i
          let pState ← (Parser.parserExtension.ext.addImportedFn pEntries).run { env, opts := {} }
          let mut env := Parser.parserExtension.ext.setState env pState
          let some ns ← namespacesExt? | throw <| IO.userError "Lean's namespace extension is not registered"
          let nEntries := idxs.map fun i => ns.getModuleEntries env i
          let nState ← (ns.addImportedFn nEntries).run { env, opts := {} }
          env := ns.setState env nState
          pure (.ok env)
        catch err => pure (.error (toString err))
  c.envs.modify ((mods, e) :: ·)
  return e

/-- Load `mods` afresh, at the level Lean loads them for a file: `.exported` for a `module`, which is
what a judged file is, and `.private` for a file with no `module` header. Only for
`Suite.LintAllowlist`, which checks that `Context.envFor` builds the parser state and namespaces of
the first, and that the two levels differ for a library that imports a module privately. -/
def Context.freshEnv (c : Context) (mods : Array Name) (level : OLeanLevel := .exported) :
    IO Environment := do
  searchPathRef.set c.searchPath
  unsafe enableInitializersExecution
  importModules (mods.map ({ module := · })) {} (loadExts := true) (level := level)

/-- One scope of the file, as Lean's `Command.Scope` keeps it for the parser. -/
structure Scope where
  header : String
  ns : Name
  openDecls : List OpenDecl

/-- One reading of the file so far. Lean resolves `open Y` inside `namespace X` to `X.Y` when that
namespace exists, and the file's own declarations can create it, so gate 1 cannot always tell
whether an `open` turns on a library namespace's scoped syntax. It then follows both readings, and
Lean's is one of them. -/
structure Branch where
  env : Environment
  scopes : List Scope
  st : Parser.ModuleParserState
  msgs : MessageLog
  cmds : Array Syntax := #[]

def Branch.scope (b : Branch) : Scope :=
  b.scopes.headD { header := "", ns := .anonymous, openDecls := [] }

private def setScope (b : Branch) (s : Scope) : Branch :=
  { b with scopes := s :: b.scopes.drop 1 }

/-- Lean's `addScope`: register the namespace, push a scope and, for a `namespace`, turn on its
scoped syntax. -/
private def addScope (b : Branch) (isNewNamespace : Bool) (header : String) (ns : Name) : Branch :=
  let s := b.scope
  let env := Parser.parserExtension.pushScope (b.env.registerNamespace ns)
  let env := if isNewNamespace then Parser.parserExtension.activateScoped env ns else env
  { b with env, scopes := { s with header, ns } :: b.scopes }

private def addScopes (b : Branch) (isNewNamespace : Bool) : Name → Branch
  | .str p header =>
    let b := addScopes b isNewNamespace p
    let ns := if isNewNamespace then Name.mkStr b.scope.ns header else b.scope.ns
    addScope b isNewNamespace header ns
  | _ => b

private def popScopes (b : Branch) (n : Nat) : Branch :=
  if n < b.scopes.length then
    { b with env := (List.range n).foldl (fun e _ => Parser.parserExtension.popScope e) b.env,
             scopes := b.scopes.drop n }
  else b

private def hasScopedSyntax (env : Environment) (ns : Name) : Bool :=
  (Parser.parserExtension.ext.getState env).scopedEntries.map.contains ns

private def scopedActive (env : Environment) (ns : Name) : Bool :=
  (Parser.parserExtension.ext.getState env).stateStack.head?.any (·.activeScopes.contains ns)

/-- The library namespace `open id` would turn on through the enclosing namespaces when the file's
own declarations have not created a nearer `currNs.….id`, if that changes the syntax. -/
@[no_expose]
def shadowable (env : Environment) (currNs id : Name) : Option Name :=
  match ResolveName.resolveNamespaceUsingScope? env id currNs with
  | some n =>
    if n != currNs ++ id && hasScopedSyntax env n && !scopedActive env n then some n else none
  | none => none

/-- Lean's `elabOpenDecl`, for what it changes for the parser. A namespace that does not resolve,
or does not resolve to one for `hiding`, is an error Lean stops the build on. -/
private def openDecl (b : Branch) (decl : Syntax) : Branch := Id.run do
  let mut b := b
  let k := decl.getKind
  if k == ``Parser.Command.openSimple || k == ``Parser.Command.openScoped then
    let ids := if k == ``Parser.Command.openSimple then decl[0].getArgs else decl[1].getArgs
    for id in ids do
      let s := b.scope
      for n in ResolveName.resolveNamespace b.env s.ns s.openDecls id.getId do
        if k == ``Parser.Command.openSimple then
          b := setScope b { s with openDecls := OpenDecl.simple n [] :: b.scope.openDecls }
        b := { b with env := Parser.parserExtension.activateScoped b.env n }
  else if k == ``Parser.Command.openHiding then
    let s := b.scope
    match ResolveName.resolveNamespace b.env s.ns s.openDecls decl[0].getId with
    | [n] =>
      b := { b with env := Parser.parserExtension.activateScoped b.env n }
      let hidden := decl[2].getArgs.toList.map (·.getId)
      b := setScope b { s with openDecls := OpenDecl.simple n hidden :: s.openDecls }
    | _ => pure ()
  return b

/-- What a top-level command changes for the parser of the commands after it. `A in B` is Lean's
`section A B end`. -/
private def applyScope (b : Branch) (cmd : Syntax) : Branch :=
  let k := cmd.getKind
  if k == ``Parser.Command.namespace then addScopes b true cmd[1].getId
  else if k == ``Parser.Command.section then
    if isEmptyNode cmd[2] then addScope b false "" b.scope.ns
    else addScopes b false cmd[2][0].getId
  else if k == ``Parser.Command.end then
    popScopes b (if isEmptyNode cmd[1] then 1 else cmd[1][0].getId.getNumParts)
  else if k == ``Parser.Command.open then openDecl b cmd[1]
  else if h : k == ``Parser.Command.in then
    let b := addScope b false "" b.scope.ns
    popScopes (applyScope (applyScope b cmd[0]) cmd[2]) 1
  else b
termination_by cmd
decreasing_by all_goals exact sizeOf_getElem_lt h (by decide) _

private def scopeKinds : List SyntaxNodeKind :=
  [``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end,
   ``Parser.Command.open, ``Parser.Command.in]

/-- `applyScope` follows no command but those of `scopeKinds`, the kinds that `nestedScope?` looks
for. -/
private theorem applyScope_other (b : Branch) (cmd : Syntax) (h : cmd.getKind ∉ scopeKinds) :
    applyScope b cmd = b := by
  simp only [scopeKinds, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rw [applyScope]
  simp [h]

private def scopeCommandIn (stx : Syntax) : Option Syntax :=
  stx.getArgs.attach.findSome? fun ⟨a, _⟩ =>
    if scopeKinds.contains a.getKind then some a else scopeCommandIn a
termination_by stx
decreasing_by exact sizeOf_lt_of_mem_getArgs ‹_›

private theorem scopeCommandIn_eq_none_iff (stx : Syntax) :
    scopeCommandIn stx = none ↔
      ∀ a ∈ stx.getArgs, ∀ s ∈ subterms a, s.getKind ∉ scopeKinds := by
  rw [scopeCommandIn]
  simp only [Array.findSome?_eq_none_iff, Array.mem_attach, forall_const, Subtype.forall]
  refine forall₂_congr fun a ha => ?_
  rw [subterms_eq]
  by_cases hk : a.getKind ∈ scopeKinds
  · simp [hk]
  · have := scopeCommandIn_eq_none_iff a
    simp_all
    grind
termination_by stx
decreasing_by exact sizeOf_lt_of_mem_getArgs ha

/-- A scope command that another command holds, such as `whatsnew in open X`: gate 1 does not
follow it. -/
@[no_expose]
def nestedScope? (cmd : Syntax) : Option Syntax :=
  if h : cmd.isOfKind ``Parser.Command.in then
    (nestedScope? cmd[0]).orElse fun _ => nestedScope? cmd[2]
  else scopeCommandIn cmd
termination_by cmd
decreasing_by all_goals exact sizeOf_getElem_lt h (by decide) _

/-- `InChain cmd c`: `c` is `cmd`, or a side of a `… in` that `cmd` is or holds as a side. These are
the commands `applyScope` follows. -/
inductive InChain : Syntax → Syntax → Prop
  | refl (cmd : Syntax) : InChain cmd cmd
  | left {cmd c : Syntax} : cmd.isOfKind ``Parser.Command.in → InChain cmd[0] c → InChain cmd c
  | right {cmd c : Syntax} : cmd.isOfKind ``Parser.Command.in → InChain cmd[2] c → InChain cmd c

/-- `nestedScope?` passes a command exactly when no scope command is below a command of its `… in`
chain, at any depth. -/
private theorem nestedScope?_eq_none_iff (cmd : Syntax) :
    nestedScope? cmd = none ↔
      ∀ c, InChain cmd c → ¬ c.isOfKind ``Parser.Command.in →
        ∀ a ∈ c.getArgs, ∀ s ∈ subterms a, s.getKind ∉ scopeKinds := by
  rw [nestedScope?]
  by_cases h : cmd.isOfKind ``Parser.Command.in
  · rw [dite_eq_left h]
    have h0 := nestedScope?_eq_none_iff cmd[0]
    have h2 := nestedScope?_eq_none_iff cmd[2]
    rw [Option.orElse_eq_or, Option.or_eq_none_iff, h0, h2]
    constructor
    · rintro ⟨h0, h2⟩ c hc hn
      cases hc with
      | refl => exact absurd h hn
      | left _ hc => exact h0 c hc hn
      | right _ hc => exact h2 c hc hn
    · exact fun H => ⟨fun c hc => H c (.left h hc), fun c hc => H c (.right h hc)⟩
  · rw [dite_eq_right h, scopeCommandIn_eq_none_iff]
    constructor
    · intro H c hc _
      cases hc with
      | refl => exact H
      | left h' _ | right h' _ => exact absurd h' h
    · exact fun H => H cmd (.refl cmd) h
termination_by cmd
decreasing_by all_goals exact sizeOf_getElem_lt h (by decide) _

@[inline] private def openIdsAt (acc : Array Syntax) (stx : Syntax) : Array Syntax :=
  let k := stx.getKind
  if k == ``Parser.Command.openSimple then acc ++ stx[0].getArgs
  else if k == ``Parser.Command.openScoped then acc ++ stx[1].getArgs
  else if k == ``Parser.Command.openHiding then acc.push stx[0]
  else acc

/-- The names that the `open`s of `stx` open, at any depth. -/
private def openIds (stx : Syntax) (acc : Array Syntax) : Array Syntax :=
  walk openIdsAt stx acc

def keepHashExitDropEoi (cmd : Syntax) : Bool :=
  !cmd.isOfKind ``Parser.Command.eoi

/-- The most readings of one file gate 1 follows. -/
def maxBranches : Nat := 64

/-- How one reading of the file ends. -/
inductive Reading
  | /-- Lean reports a parse error here, so a file read this way does not build. -/
    failed (v : Violation)
  | /-- Lean's parser stops before the end of the file. -/
    stopped (v : Violation)
  | /-- The file's commands, read to the end. -/
    done (cmds : Array Syntax)

private def at_' (fm : FileMap) (stx : Syntax) (rule : Rule) (msg : String) : Violation :=
  let pos := fm.toPosition (stx.getPos?.getD 0)
  { line := pos.line, col := pos.column + 1, rule, msg }

private def firstError (msgs : MessageLog) : IO (Option Violation) := do
  match msgs.toList.find? (·.severity == .error) with
  | some m =>
    let text ← m.data.toString
    return some { line := m.pos.line, col := m.pos.column + 1, rule := .parse,
                  msg := s!"does not parse with the syntax of the toolchain and the libraries it imports ({text.trimAscii}); plugins may not declare notation" }
  | none => return none

/-- Parse one command, reading each `open` in it that `shadowable` cannot settle both ways.
`decided` holds the names of this command already read one way. -/
private partial def parseOne (ictx : Parser.InputContext) (b : Branch) (decided : List Name)
    (count : IO.Ref Nat) : IO (Except Violation (Array (Branch × Syntax))) := do
  let s := b.scope
  let pctx : Parser.ParserModuleContext :=
    { env := b.env, options := {}, currNamespace := s.ns, openDecls := s.openDecls }
  let (cmd, st, msgs) := Parser.parseCommand ictx pctx b.st b.msgs
  let undecided := (openIds cmd #[]).toList.filterMap fun id =>
    if decided.contains id.getId then none
    else (shadowable b.env s.ns id.getId).map (id, ·)
  match undecided with
  | [] => return .ok #[({ b with st, msgs }, cmd)]
  | (id, n) :: _ =>
    count.modify (· + 1)
    if (← count.get) ≥ maxBranches then
      return .error <| at_' ictx.fileMap id .parseOpen
        s!"gate 1 cannot tell which namespace `open {id.getId}` names: inside `namespace {s.ns}`, Lean takes `{s.ns ++ id.getId}` or a nearer one before `{n}` when the file's own declarations create it, and this file has too many such `open`s to read every way; write them before the `namespace`"
    let near := s.ns ++ id.getId
    let keep ← parseOne ictx b (id.getId :: decided) count
    let shadow ← parseOne ictx { b with env := b.env.registerNamespace near } (id.getId :: decided)
      count
    match keep, shadow with
    | .ok a, .ok c => return .ok (a ++ c)
    | .error v, _ | _, .error v => return .error v

/-- Every reading of the file. `.error` is a header that does not parse, a library that does not
load, a scope command gate 1 does not follow, or too many readings. -/
@[no_expose]
partial def readings (ictx : Parser.InputContext) (env : Environment) (st : Parser.ModuleParserState)
    (msgs : MessageLog) : IO (Except Violation (Array Reading)) := do
  let count ← IO.mkRef 1
  let rec go (b : Branch) : IO (Except Violation (Array Reading)) := do
    match ← parseOne ictx b [] count with
    | .error v => return .error v
    | .ok next =>
      let mut out := #[]
      for (b, cmd) in next do
        if let some v ← firstError b.msgs then
          out := out.push (.failed v)
          continue
        if let some inner := nestedScope? cmd then
          return .error <| at_' ictx.fileMap inner .parseScope
            s!"gate 1 does not follow the scope command `{(firstToken ictx.fileMap inner).map (·.text) |>.getD "?"}` inside `{(firstToken ictx.fileMap cmd).map (·.text) |>.getD "?"}`; write it as a command of its own"
        let b := { b with cmds := if keepHashExitDropEoi cmd then b.cmds.push cmd else b.cmds }
        if Parser.isTerminalCommand cmd then
          if cmd.isOfKind ``Parser.Command.eoi || cmd.isOfKind ``Parser.Command.exit then
            out := out.push (.done b.cmds)
          else
            let text := ((firstToken ictx.fileMap cmd).map (·.text)).getD (toString cmd.getKind)
            out := out.push <| .stopped <| at_' ictx.fileMap cmd .parseStop
              s!"Lean's parser stops at `{text}` before the end of the file, so the rest would go unchecked; it is not allowed"
          continue
        match ← go (applyScope b cmd) with
        | .error v => return .error v
        | .ok rs => out := out ++ rs
      return .ok out
  go { env, scopes := [{ header := "", ns := .anonymous, openDecls := [] }], st, msgs }

/-- The readings Lean's parse can be one of: those that do not end in a parse error. If none is
left, the first reading's parse error. -/
def viable (rs : Array Reading) : Except Violation (Array Reading) :=
  let ok := rs.filter fun | .failed _ => false | _ => true
  if ok.isEmpty then
    match (rs[0]? : Option Reading) with
    | some (.failed v) => .error v
    | _ => .ok #[]
  else .ok ok

/-- Parse `src` with `env`, following its scopes; the first reading that does not fail. -/
def parse (env : Environment) (src : String) :
    IO (Except Violation (FileMap × Syntax × Array Syntax)) := do
  let ictx := Parser.mkInputContext src "<source>"
  let (header, st, msgs) ← Parser.parseHeader ictx
  match ← readings ictx env st msgs with
  | .error v => return .error v
  | .ok rs =>
    match viable rs with
    | .error v => return .error v
    | .ok ok =>
      match (ok[0]? : Option Reading) with
      | some (.done cmds) => return .ok (ictx.fileMap, header, cmds)
      | some (.stopped v) | some (.failed v) => return .error v
      | none => return .ok (ictx.fileMap, header, #[])

private def allTokens (fm : FileMap) (header : Syntax) (cmds : Array Syntax) : Array Token :=
  cmds.foldl (fun a c => tokensOf fm c a) (tokensOf fm header #[])

/-- The import names of a parsed header. -/
def headerImports (header : Syntax) : Array Name :=
  header[2].getArgs.filterMap fun imp => if imp[4].isIdent then some imp[4].getId else none

/-- The file's header and the commands of each reading Lean's parse can be, or a violation that
stops the check. -/
@[no_expose]
def parseFile (c : Context) (src : String) :
    IO (Except Violation (FileMap × Syntax × Array Reading)) := do
  let ictx := Parser.mkInputContext src "<source>"
  let (header, st, msgs) ← Parser.parseHeader ictx
  let fail (msg : String) : Violation := at_' ictx.fileMap header .parseLibrary msg
  match c.sources.libraries isLibrary (headerImports header).toList with
  | .error e => return .error (fail s!"gate 1 cannot find the libraries this file loads: {e}")
  | .ok mods =>
    match ← c.envFor mods with
    | .error e => return .error (fail s!"gate 1 cannot load the libraries this file loads, so it cannot parse the file with their syntax: {e}")
    | .ok env =>
      match ← readings ictx env st msgs with
      | .error v => return .error v
      | .ok rs => return (viable rs).map (ictx.fileMap, header, ·)

def runsInTerm : List String :=
  ["run_tac", "builtin_run_tac", "by_elab", "builtin_by_elab", "try?", "suggestions", "autoParam"]

/-- Library terms and tactics, by a name of their own, that run code the file wrote or close a goal
with `sorry`. A library tactic whose name is also an ordinary word is in `bannedKinds` instead. A
command is judged by its kind against `TopCommand`'s closed list, and an attribute against
`Attribute`'s, so neither has a word here. -/
def libraryWords : List String :=
  [ -- evaluate a term the file wrote: `eval%`, Qq's `by_elab` and `run_tac`, Mathlib's
    -- `run_conv` (a `run_tac`), the message of `success_if_fail_with_msg`, the rationals of
    -- `pi_lower_bound` and `pi_upper_bound`, the strings of `from_lrat`, and the decidable
    -- propositions `plausible` tests (it then admits the goal)
    "eval%", "by_elabq", "run_tacq", "run_conv", "success_if_fail_with_msg", "pi_lower_bound",
    "pi_upper_bound", "from_lrat", "plausible",
    -- closes the goal with `sorry`
    "calc?" ]

/-- The words a plugin or a model may not write, as a token or a component of one. Gate 1 judges
every top-level command by its kind against `TopCommand`'s closed list (#461), so no word here names
only commands, or only commands and attributes. A word that names only attributes, such as
`implemented_by`, stays, and the closed list of attributes leaves those to it (`attributeRejected`).
`_unsafe_rec` needs no attribute: Lean compiles a definition `f` from the constant `f._unsafe_rec`
whenever that exists (`Lean.Compiler.LCNF.getDeclInfo?`, which reads a name whose last component
is `_unsafe_rec`), so a file that declares one, for its own `f` or for core's, gives `f` compiled
code that the kernel never relates to `f`. Lean writes that constant itself for a recursive
definition; a file may not. Gate 1 reads an identifier without its `«»` escapes, so
`f.«_unsafe_rec»` is the same word. -/
def banned : List String :=
  [ "sorry", "admit", "axiom", "unsafe", "partial", "noncomputable",
    "implemented_by", "extern", "csimp", "init", "builtin_init", "never_extract", "_unsafe_rec",
    "native_decide", "native", "ofReduceBool", "reduceBool", "trustCompiler",
    "leading_parser", "trailing_parser", "scoped", "meta",
    "debug", "Lean" ] ++ runsInTerm ++ libraryWords

/-- The words of `banned` that a model may write (#941): a model may mark declarations
`noncomputable`. Plugins keep the ban: `noncomputable` would let an
extractor be defined by choice, provable with no code to run. -/
def modelAllowed : List String := ["noncomputable"]

/-- Toolchain and library syntax, by kind, with the banned form its macro expands to. -/
def aliasKinds : List (String × String) :=
  [ ("tactic∎", "try?"), ("term∎", "try?"), ("Lean.Parser.Tactic.tacticStop_", "sorry"),
    ("Inclusion.dyadicInterval", "inclusion"), ("Inclusion.dyadicInterval?", "inclusion?") ]

/-- Syntax that gate 1 bans by kind: library syntax whose first token is also an ordinary word, and
the kinds of `aliasKinds`. Mathlib's `trace e`
evaluates `e` (on a string literal it evaluates nothing, and `trace "msg"` stays allowed, as Lean's
own `traceMessage` reads it too); `aesop (add r)` can add
a declaration of the file as a tactic rule; `inclusion` and `inclusion?` evaluate the goal with
compiled code; `hint` admits the goal. -/
def bannedKinds : List String :=
  [ "Lean.Parser.Tactic.trace", "Aesop.Frontend.Parser.tactic_clause(Add_)",
    "Inclusion.inclusion", "Inclusion.inclusion?", "Mathlib.Tactic.Hint.hintStx" ] ++
    aliasKinds.map (·.1)

/-- Every ban, as the rule that reports it. -/
def bannedRules : List Rule :=
  banned.map .banned ++ bannedKinds.map .bannedKind

def Rule.tokenComponent : Rule → Option String
  | .includeStr => some (Rule.id .includeStr)
  | .banned t => some t
  | _ => none

def tokenComponentRules : List Rule :=
  (Rule.fixed ++ banned.map Rule.banned).filter (·.tokenComponent.isSome)

/-- The word bans a file may not write, given the words of `banned` it may (`modelAllowed`). -/
def componentRulesFor (allowed : List String) : List Rule :=
  tokenComponentRules.filter (·.tokenComponent.all (!allowed.contains ·))

/-- The word ban that a component `c` of a token is, among `rules`: `c` itself, or `c` without the
`%` of a term such as `eval%`. -/
def wordRule? (rules : List Rule) (c : String) : Option Rule :=
  rules.find? fun r => r.tokenComponent == some c || r.tokenComponent.map (· ++ "%") == some c

/-- Build one lookup per token scan. The specification retains the first matching
rule, including when one rule's percent spelling is another rule's literal spelling. -/
structure WordLookup where
  find? : String → Option Rule

def wordLookup (rules : List Rule) : WordLookup :=
  ⟨wordRule? rules⟩

def wordIndex : List Rule → Std.HashMap String Rule
  | [] => {}
  | r :: rs =>
    let index := wordIndex rs
    match r.tokenComponent with
    | none => index
    | some t => (index.insert t r).insert (t ++ "%") r

def indexedLookup (rules : List Rule) : WordLookup :=
  let index := wordIndex rules
  ⟨fun c => index[c]?⟩

theorem wordIndex_find (rules : List Rule) (c : String) :
    (wordIndex rules)[c]? = wordRule? rules c := by
  induction rules with
  | nil => simp [wordIndex, wordRule?]
  | cons r rs ih =>
    unfold wordRule? at *
    cases h : r.tokenComponent with
    | none => simp [wordIndex, h, ih]
    | some t =>
      simp only [wordIndex, h, Std.HashMap.getElem?_insert, ih, List.find?_cons,
        Option.map_some, beq_iff_eq]
      by_cases ht : t = c
      · simp [ht]
      · by_cases hp : t ++ "%" = c
        · simp [hp]
        · simp [ht, hp, beq_eq_false_iff_ne.mpr ht, beq_eq_false_iff_ne.mpr hp]

@[csimp] theorem wordLookup_eq_indexedLookup : @wordLookup = @indexedLookup := by
  funext rules
  exact congrArg WordLookup.mk (funext fun c => (wordIndex_find rules c).symm)

/-- The syntax kinds that set an option: the toolchain's `set_option` command, term and tactic,
and `grind`'s. The option's name is the node's second child. -/
def setOptionKinds : List SyntaxNodeKind :=
  [``Parser.Command.set_option, ``Parser.Term.set_option, ``Parser.Tactic.set_option,
   ``Parser.Tactic.Grind.setOption]

@[inline] private def optionNamesAt (fm : FileMap) (acc : Array (Nat × Nat)) (stx : Syntax) :
    Array (Nat × Nat) :=
  match stx with
  | .node _ k _ =>
    if setOptionKinds.contains k && stx[1].isIdent && stx[1].getPos?.isSome then
      (tokensOf fm stx[1] #[]).foldl (fun a t => a.push (t.line, t.col)) acc
    else acc
  | _ => acc

/-- Where each option name that a `set_option` sets starts, as line and column. A plugin or a model
may set any option but those `parserOptions` names (the owner, 8 Dec 2026), so no word ban reads an
option's name: an option that turns a check off, such as `debug.skipKernelTC` or `debug.byAsSorry`,
leaves a proof that gate 5 or gate 4 refuses. Only an identifier is a name. In a syntax quotation
the name can be an antiquotation, `` `(set_option $(e) true in 1) ``, whose `e` is a term that Lean
elaborates, so the bans read it. -/
@[no_expose]
def optionNames (fm : FileMap) (stx : Syntax) (acc : Array (Nat × Nat)) : Array (Nat × Nat) :=
  walk (optionNamesAt fm) stx acc

def components (t : String) : List String :=
  (t.splitOn ".").filter (· != "")

/-- The options that change how Lean parses the rest of the file, which gate 1 cannot follow, by
the first words of their names. `doc.verso` and `doc.verso.module` turn on Verso doc comments, and
Lean elaborates the `lean` code blocks of one as commands while gate 1 reads a doc comment as
text, so a `#eval` there would run unseen. `internal.parseQuotWithCurrentStage` makes Lean's
parser interpret the parsers it runs inside a syntax quotation. Any token that names one is
rejected, whichever command sets it: `set_option`, `grind`'s, or Mathlib's `sudo set_option`. -/
def parserOptions : List (List String) := [["doc", "verso"], ["internal", "parseQuotWithCurrentStage"]]

/-- Get the position only when a token can cause a violation. Parser options take
precedence over the exemption for the names of other options. -/
def inspectToken (what : String) (words : WordLookup) (optionTokens commandHeads : Array (Nat × Nat))
    (before : Array Violation) (text : String) (get : Unit → Token) : Array Violation := Id.run do
  let mut vs := before
  let parts := components text
  if parserOptions.any (·.isPrefixOf parts) then
    let t := get ()
    vs := vs.push { line := t.line, col := t.col, rule := .setOption,
                    msg := s!"`{text}` names an option that changes how Lean parses the file, which gate 1 cannot follow, so it may not be set" }
  else if text.startsWith "#" then
    let t := get ()
    unless optionTokens.contains (t.line, t.col) || commandHeads.contains (t.line, t.col) do
      vs := vs.push { line := t.line, col := t.col, rule := .hash,
                      msg := s!"`{text}` is not allowed in {what}; a token that starts with `#` may only begin a command, and the closed list of commands judges that" }
  else
    -- Several banned components of one identifier share a single position lookup.
    let visible := Thunk.mk fun _ =>
      let t := get ()
      if optionTokens.contains (t.line, t.col) then none else some t
    for c in parts do
      if let some rule := words.find? c then
        if let some t := visible.get then
          vs := vs.push { line := t.line, col := t.col, rule,
                          msg := s!"`{c}` is not allowed in {what}" }
  return vs

private abbrev TokenCheck := Array Violation → String → (Unit → Token) → Array Violation

private def stepToken (f : TokenCheck) (a : Array Violation) (t : Token) :=
  f a t.text (fun _ => t)

/-- The bans on tokens. A token that names an option of `parserOptions` is rejected; any other
token that starts at a position of `optionTokens` is part of an option's name (`optionNames`),
which no word ban reads. A token that starts with `#` is rejected unless it starts at a position of
`commandHeads`: there it begins a command, such as `#eval`, which the closed list of commands
judges by its kind. Elsewhere it begins a term or a tactic, such as `#[` or LeanSearchClient's
`#leansearch`, which no list judges. -/
def tokenRules (toks : Array Token) (what := "plugins") (allowed : List String := [])
    (optionTokens : Array (Nat × Nat) := #[]) (commandHeads : Array (Nat × Nat) := #[]) :
    Array Violation :=
  let words := wordLookup (componentRulesFor allowed)
  toks.foldl (fun vs t => inspectToken what words optionTokens commandHeads vs t.text (fun _ => t)) #[]

/-- Check the tokens during the walk, in the same order as `tokensOf`. -/
private def scanSyntaxTokens (f : TokenCheck) (fm : FileMap) (stx : Syntax) (a : Array Violation) :
    Array Violation :=
  let inspect := fun text => f a text (fun _ => tokenAt fm stx text)
  match stx with
  | .node _ k args => if isText k then a else args.foldl (fun v s => scanSyntaxTokens f fm s v) a
  | .atom _ v => inspect v
  | .ident _ _ n _ => inspect (deEscapeIdent n)
  | .missing => a
termination_by stx

private theorem foldTokens (f : TokenCheck) (fm : FileMap) (xs : Array Syntax) (a : Array Token)
    (ih : ∀ s ∈ xs, ∀ b, (tokensOf fm s b).foldl (stepToken f) #[] =
        scanSyntaxTokens f fm s (b.foldl (stepToken f) #[])) :
    (xs.foldl (fun b s => tokensOf fm s b) a).foldl (stepToken f) #[] =
      xs.foldl (fun v s => scanSyntaxTokens f fm s v) (a.foldl (stepToken f) #[]) := by
  rw [← Array.foldl_toList (xs := xs), ← Array.foldl_toList (xs := xs)]
  replace ih : ∀ s ∈ xs.toList, ∀ b, (tokensOf fm s b).foldl (stepToken f) #[] =
        scanSyntaxTokens f fm s (b.foldl (stepToken f) #[]) := by simpa using ih
  generalize xs.toList = ys at *
  induction ys generalizing a with
  | nil => rfl
  | cons s ys rec_ih =>
    simp only [List.foldl_cons]
    rw [rec_ih (tokensOf fm s a) (fun y hy => ih y (by simp [hy])), ih s (by simp)]

private theorem scanSyntaxTokens_eq (f : TokenCheck) (fm : FileMap) (s : Syntax) (a : Array Token) :
    (tokensOf fm s a).foldl (stepToken f) #[] = scanSyntaxTokens f fm s (a.foldl (stepToken f) #[]) := by
  cases s with
  | node info k args =>
    rw [tokensOf, scanSyntaxTokens]
    split
    · rfl
    · apply foldTokens
      intro t ht b
      exact scanSyntaxTokens_eq f fm t b
  | missing => rw [tokensOf, scanSyntaxTokens]
  | atom | ident =>
    rw [tokensOf, scanSyntaxTokens, Array.foldl_push]
    rfl
termination_by s
decreasing_by
  have := Array.sizeOf_lt_of_mem ht
  simp only [Syntax.node.sizeOf_spec]
  omega

/-- The reference check collects all positioned tokens before applying the rules. -/
@[no_expose]
def checkTokens (fm : FileMap) (header : Syntax) (cmds : Array Syntax) (what : String)
    (allowed : List String) (optionTokens commandHeads : Array (Nat × Nat)) : Array Violation :=
  tokenRules (allTokens fm header cmds) what allowed optionTokens commandHeads

/-- Check tokens as we visit them. Computing every column from the start of a long
line can take quadratic time, even when the line contains no violation. -/
@[no_expose]
def checkTokensFast (fm : FileMap) (header : Syntax) (cmds : Array Syntax) (what : String)
    (allowed : List String) (optionTokens commandHeads : Array (Nat × Nat)) : Array Violation :=
  let f := inspectToken what (wordLookup (componentRulesFor allowed)) optionTokens commandHeads
  cmds.foldl (fun vs s => scanSyntaxTokens f fm s vs) (scanSyntaxTokens f fm header #[])

@[csimp] theorem checkTokens_eq_fast : @checkTokens = @checkTokensFast := by
  funext fm header cmds what allowed opts heads
  let f := inspectToken what (wordLookup (componentRulesFor allowed)) opts heads
  change (allTokens fm header cmds).foldl (stepToken f) #[] = _
  unfold allTokens
  rw [foldTokens f fm cmds _ (fun s _ b => scanSyntaxTokens_eq f fm s b), scanSyntaxTokens_eq]
  rfl

private def kindName (k : SyntaxNodeKind) : String :=
  match k with
  | .str _ s => s
  | _ => k.toString

private def at_ (fm : FileMap) (stx : Syntax) (rule : Rule) (msg : String) : Violation :=
  let pos := fm.toPosition (stx.getPos?.getD 0)
  { line := pos.line, col := pos.column + 1, rule, msg }

private def headText (fm : FileMap) (stx : Syntax) : String :=
  ((firstToken fm stx).map (·.text)).getD "?"

private def byKind? {α : Type} (all : List α) (kind : α → SyntaxNodeKind) (k : SyntaxNodeKind) :
    Option α :=
  all.find? fun a => kind a == k

private theorem byKind?_none_of_ne {α : Type} (all : List α) (kind : α → SyntaxNodeKind)
    (k : SyntaxNodeKind) (h : ∀ a ∈ all, kind a ≠ k) : byKind? all kind k = none := by
  rw [byKind?, List.find?_eq_none]
  intro a ha
  rw [Bool.not_eq_true, beq_eq_false_iff_ne]
  exact h a ha

/-- A top-level command gate 1 admits, by syntax kind. Lean elaborates a command by its kind, and a
library adds commands of its own kinds, so a closed list of kinds judges every command a file can
write, whatever library declares it. -/
private inductive TopCommand
  | moduleDoc | «namespace» | «section» | «end» | «open» | declaration | «deriving»
  | «variable» | «universe» | «mutual» | setOption
  | «attribute» | check | print | irreducibleDef | sudoSetOption
  deriving DecidableEq

private def TopCommand.kind : TopCommand → SyntaxNodeKind
  | .moduleDoc => ``Parser.Command.moduleDoc
  | .«namespace» => ``Parser.Command.namespace
  | .«section» => ``Parser.Command.section
  | .«end» => ``Parser.Command.end
  | .«open» => ``Parser.Command.open
  | .declaration => ``Parser.Command.declaration
  | .«deriving» => ``Parser.Command.deriving
  | .«variable» => ``Parser.Command.variable
  | .«universe» => ``Parser.Command.universe
  | .«mutual» => ``Parser.Command.mutual
  | .setOption => ``Parser.Command.set_option
  | .«attribute» => ``Parser.Command.attribute
  | .check => ``Parser.Command.check
  | .print => ``Parser.Command.print
  -- Mathlib's `elab … "irreducible_def" …` in `namespace Lean.Elab.Command` and its
  -- `elab "sudo " "set_option " …` in no namespace, named as Lean names a syntax that has no
  -- `name :=`; the gate does not import Mathlib, so the names are written out
  | .irreducibleDef => `Lean.Elab.Command.command_Irreducible_def____
  | .sudoSetOption => `commandSudoSet_option___

private def TopCommand.shown : TopCommand → String
  | .check => "#check"
  | .print => "#print"
  | .irreducibleDef => "irreducible_def"
  | .sudoSetOption => "sudo set_option"
  | c => kindName c.kind

/-- The commands a model may write. Each one changes what a model can state, so the list is the
owner's (#941, #948). -/
private def TopCommand.forModel : List TopCommand :=
  [.moduleDoc, .«namespace», .«section», .«end», .«open», .declaration, .«deriving», .«variable»,
   .«universe», .«mutual», .setOption]

/-- The commands a plugin may write: a model's, and five more. `attribute` applies the attributes of
`Attribute`'s closed list to a declaration after the fact. `#check` shows a term's type, and
`#print` a declaration or a string. Mathlib's `irreducible_def` adds no axiom, and the code that
runs is the real value (the owner, 8 Dec 2026). Mathlib's `sudo set_option` sets an option to a
literal, as `set_option` does, and a plugin may set any option but `parserOptions` (the owner,
8 Dec 2026). Any other command, the toolchain's or a library's, is rejected (#461): a command can
declare syntax, run code the file wrote, or register it to run later, and the old word bans named
only those found so far. A model may write none of the five, since widening the model list is the
owner's call. A plugin's commands have none of a model's rules on sections, modifiers and `mutual`
blocks. -/
private def TopCommand.forPlugin : List TopCommand :=
  TopCommand.forModel ++ [.«attribute», .check, .print, .irreducibleDef, .sudoSetOption]

private theorem TopCommand.forModel_subset : TopCommand.forModel ⊆ TopCommand.forPlugin := by
  unfold TopCommand.forPlugin
  exact List.subset_append_left _ _

private theorem TopCommand.byKind_kind (c : TopCommand) :
    byKind? TopCommand.forPlugin TopCommand.kind c.kind = some c := by
  cases c <;> rfl

/-- The modifiers a model's declaration may have besides a doc comment and attributes. -/
private def modelModifierKinds : List SyntaxNodeKind :=
  [``Parser.Command.private, ``Parser.Command.protected, ``Parser.Command.noncomputable,
   ``Parser.Command.nonrec]

private def modifierAllowed (m : Syntax) : Bool :=
  isEmptyNode m || modelModifierKinds.contains m[0].getKind

private def declarationRules (fm : FileMap) (cmd : Syntax) : Array Violation :=
  let mods := cmd[0]
  if (mods.getArgs.extract 2 mods.getNumArgs).all modifierAllowed then #[]
  else #[at_ fm cmd .modelModifier
    "declaration modifiers other than a doc comment, attributes, `private`, `protected`, `noncomputable` and `nonrec` are not allowed in models"]

/-- A model's rules for one command of a `mutual` block. -/
private def mutualRules (fm : FileMap) (vs : Array Violation) (d : Syntax) : Array Violation :=
  if d.isOfKind ``Parser.Command.declaration then vs ++ declarationRules fm d
  else vs.push <| at_ fm d .command
    s!"command `{headText fm d}` ({kindName d.getKind}) is not allowed in a model's `mutual` block, which may hold only declarations"

private theorem mem_mutualRules {fm : FileMap} (vs : Array Violation) (d : Syntax) (v : Violation) :
    v ∈ mutualRules fm vs d ↔ v ∈ vs ∨ v ∈ mutualRules fm #[] d := by
  unfold mutualRules
  split <;> simp

/-- A model's rules for a command of `forModel`. -/
private def TopCommand.modelAdmit (fm : FileMap) : TopCommand → Syntax → Array Violation
  | .moduleDoc, _ => #[]
  | .«namespace», _ => #[]
  | .«section», _ => #[]
  | .«end», _ => #[]
  | .«open», _ => #[]
  | .declaration, cmd => declarationRules fm cmd
  | .«deriving», _ => #[]
  | .«variable», cmd =>
    if modifierAllowed cmd[0] then #[]
    else #[at_ fm cmd .modelModifier "`variable` may have no modifier but `private` in models"]
  | .«universe», _ => #[]
  | .«mutual», cmd => cmd[1].getArgs.foldl (mutualRules fm) #[]
  | .setOption, _ => #[]
  -- not on `forModel`, so `topRules` never admits them for a model
  | .«attribute», _ | .check, _ | .print, _ | .irreducibleDef, _ | .sudoSetOption, _ => #[]

/-- The attributes a plugin or a model may apply, `local` or not. Lean runs the attribute that the
last component of its syntax kind names, or for `Parser.Attr.simple` the one its identifier names,
after it expands the attribute's macros, so a kind and that name fix the attribute, whatever library
declares it and however it is spelled. The list is closed because an attribute may evaluate the
declaration it tags: while Lean elaborates the file and every file that imports it, as
`@[unused_variables_ignore_fn]` does (#946), when a tactic, the compiler or the pretty printer runs,
or in the editor. -/
inductive Attribute
  | simp | «instance» | ext | reducible
  deriving DecidableEq

def Attribute.kind : Attribute → SyntaxNodeKind
  | .simp => ``Parser.Attr.simp
  | .«instance» => ``Parser.Attr.instance
  | .ext => ``Parser.Attr.ext
  | .reducible => ``Parser.Attr.simple

def Attribute.simpleName : Attribute → Option Name
  | .reducible => some `reducible
  | _ => none

def Attribute.all : List Attribute := [.simp, .«instance», .ext, .reducible]

/-- `Parser.Attr.simple` is the kind of `implemented_by`, `inline`, `csimp` and the rest, so an arm
of that kind must name its attribute, or it would admit them all. -/
theorem Attribute.simple_named (a : Attribute)
    (h : a.kind = ``Parser.Attr.simple) : a.simpleName.isSome := by
  cases a <;> first | rfl | exact absurd h (by decide)

def Attribute.admit (attr : Syntax) (a : Attribute) : Bool :=
  attr.getKind == a.kind && a.simpleName.all (attr[0].getId == ·)

private def commandKinds (allowed : List TopCommand) : String :=
  ", ".intercalate (allowed.map TopCommand.shown)

private def attributeNames : String :=
  ", ".intercalate <| Attribute.all.map fun a =>
    (a.simpleName.map toString).getD (kindName a.kind)

private def rejectCommand (fm : FileMap) (what after : String) (allowed : List TopCommand)
    (cmd : Syntax) : Array Violation :=
  let k := cmd.getKind
  #[at_ fm cmd .command
    s!"command `{headText fm cmd}` ({kindName k}) is not allowed in {what}; they may contain only {commandKinds allowed}, {after}"]

/-- Judge one command against the closed list `allowed`; `admit` gives the rules for a listed one. -/
private def topRules (fm : FileMap) (what after : String) (allowed : List TopCommand)
    (admit : TopCommand → Syntax → Array Violation) (cmd : Syntax) : Array Violation :=
  match byKind? allowed TopCommand.kind cmd.getKind with
  | none => rejectCommand fm what after allowed cmd
  | some c => admit c cmd

/-- A command whose kind no listed command has is rejected, by the rule `command` alone. -/
private theorem topRules_other (fm : FileMap) (what after : String) (allowed : List TopCommand)
    (admit : TopCommand → Syntax → Array Violation) (cmd : Syntax)
    (h : ∀ c ∈ allowed, c.kind ≠ cmd.getKind) :
    (topRules fm what after allowed admit cmd).map (·.rule) = #[.command] := by
  have hnone := byKind?_none_of_ne allowed TopCommand.kind cmd.getKind h
  simp only [topRules, hnone, rejectCommand, Array.map_singleton]
  rfl

private def modelTopRules (fm : FileMap) (cmd : Syntax) : Array Violation :=
  topRules fm "models" "each also after `set_option … in`" TopCommand.forModel
    (TopCommand.modelAdmit fm) cmd

private def pluginTopRules (fm : FileMap) (cmd : Syntax) : Array Violation :=
  topRules fm "plugins" "each also after `… in` and inside `mutual`" TopCommand.forPlugin
    (fun _ _ => #[]) cmd

/-- A plugin's command of a kind that `TopCommand.forPlugin` does not list, such as `#eval`,
`run_cmd`, `notation`, `macro`, `syntax`, `initialize`, `simproc` or a library's
`register_…` command, is rejected by the rule `command`. -/
private theorem pluginTopRules_other (fm : FileMap) (cmd : Syntax)
    (h : ∀ c ∈ TopCommand.forPlugin, c.kind ≠ cmd.getKind) :
    (pluginTopRules fm cmd).map (·.rule) = #[.command] := by
  unfold pluginTopRules
  exact topRules_other _ _ _ _ _ cmd h

@[inline] private def nestedRulesAt (fm : FileMap) (vs : Array Violation) (stx : Syntax) : Array Violation :=
  match stx with
  | .node _ k _ =>
    if k == ``Parser.Command.computedFields then
      vs.push <| at_ fm stx .modelComputedFields
        "computed fields (`with`) are not allowed in models"
    else vs
  | _ => vs

private def nestedRules (fm : FileMap) (stx : Syntax) (vs : Array Violation) : Array Violation :=
  walk (nestedRulesAt fm) stx vs

private theorem mem_nestedRules {fm : FileMap} {stx : Syntax} {vs : Array Violation}
    {v : Violation} :
    v ∈ nestedRules fm stx vs ↔ v ∈ vs ∨ ∃ s ∈ subterms stx, v ∈ nestedRulesAt fm #[] s := by
  rw [nestedRules, walk_eq_foldl]
  refine mem_foldl_iff (fun acc s v => ?_) _ _ _
  unfold nestedRulesAt
  split
  · split <;> simp
  · simp

/-- The command that `set_option … in` prefixes, under every such prefix: a model may set any
option for one command it may write. -/
private def underSetOption (cmd : Syntax) : Syntax :=
  if h : cmd.isOfKind ``Parser.Command.in && cmd[0].isOfKind ``Parser.Command.set_option then
    underSetOption cmd[2]
  else cmd
termination_by cmd
decreasing_by exact sizeOf_getElem_lt (Bool.and_eq_true_iff.mp h).1 (by decide) _

private def commandRules (fm : FileMap) (cmds : Array Syntax) : Array Violation :=
  cmds.foldl (fun vs cmd => nestedRules fm cmd vs) <|
    cmds.foldl (fun vs cmd => vs ++ modelTopRules fm (underSetOption cmd)) #[]

/-- The commands `cmd` is made of, each of which Lean elaborates as a command: both sides of every
`A in B`, and a `mutual` block with each command in it. -/
private def commandsOf (cmd : Syntax) : Array Syntax :=
  if h : cmd.isOfKind ``Parser.Command.in then commandsOf cmd[0] ++ commandsOf cmd[2]
  else if h : cmd.isOfKind ``Parser.Command.mutual then
    cmd[1].getArgs.attach.foldl (fun a ⟨c, _⟩ => a ++ commandsOf c) #[cmd]
  else #[cmd]
termination_by cmd
decreasing_by
  · exact sizeOf_getElem_lt h (by decide) _
  · exact sizeOf_getElem_lt h (by decide) _
  · exact Nat.lt_trans (sizeOf_lt_of_mem_getArgs ‹_›) (sizeOf_getElem_lt h (by decide) _)

/-- `Elaborates cmd c`: Lean elaborates `c` as a command when it elaborates `cmd`. `A in B` is
`section A B end` (`expandInCmd`) and a `mutual` block's commands are the arguments of its second
child (`elabMutual`), so `c` is `cmd` or one of these, at any depth. -/
inductive Elaborates : Syntax → Syntax → Prop
  | refl (cmd : Syntax) : Elaborates cmd cmd
  | left {cmd c : Syntax} :
    cmd.isOfKind ``Parser.Command.in → Elaborates cmd[0] c → Elaborates cmd c
  | right {cmd c : Syntax} :
    cmd.isOfKind ``Parser.Command.in → Elaborates cmd[2] c → Elaborates cmd c
  | mutual {cmd d c : Syntax} :
    cmd.isOfKind ``Parser.Command.mutual → d ∈ cmd[1].getArgs → Elaborates d c → Elaborates cmd c

private theorem commandsOf_mutual {cmd : Syntax} (h : cmd.isOfKind ``Parser.Command.mutual)
    (c : Syntax) : c ∈ commandsOf cmd ↔ c = cmd ∨ ∃ d ∈ cmd[1].getArgs, c ∈ commandsOf d := by
  have hin : ¬ cmd.isOfKind ``Parser.Command.in := by
    simp only [Syntax.isOfKind, beq_iff_eq] at h ⊢
    rw [h]; decide
  rw [commandsOf, dite_eq_right hin, dite_eq_left h,
    mem_foldl_array_iff (P := fun x v => v ∈ commandsOf x.1) (by simp)]
  simp

/-- `commandsOf` returns every command that Lean elaborates in `cmd`, and nothing else. The `… in`
nodes are the one exception: their two sides stand for them. -/
private theorem mem_commandsOf_iff {cmd c : Syntax} :
    c ∈ commandsOf cmd ↔ Elaborates cmd c ∧ ¬ c.isOfKind ``Parser.Command.in := by
  by_cases hin : cmd.isOfKind ``Parser.Command.in
  · rw [commandsOf, dite_eq_left hin, Array.mem_append, mem_commandsOf_iff (cmd := cmd[0]),
      mem_commandsOf_iff (cmd := cmd[2])]
    constructor
    · rintro (⟨h, hn⟩ | ⟨h, hn⟩)
      · exact ⟨.left hin h, hn⟩
      · exact ⟨.right hin h, hn⟩
    · rintro ⟨h, hn⟩
      cases h with
      | refl => exact absurd hin hn
      | left _ h => exact .inl ⟨h, hn⟩
      | right _ h => exact .inr ⟨h, hn⟩
      | «mutual» hm _ _ =>
        simp only [Syntax.isOfKind, beq_iff_eq] at hin hm
        exact absurd (hin.symm.trans hm) (by decide)
  · by_cases hm : cmd.isOfKind ``Parser.Command.mutual
    · rw [commandsOf_mutual hm]
      constructor
      · rintro (rfl | ⟨d, hd, h⟩)
        · exact ⟨.refl _, hin⟩
        · have := (mem_commandsOf_iff (cmd := d)).mp h
          exact ⟨.mutual hm hd this.1, this.2⟩
      · rintro ⟨h, hn⟩
        have : c = cmd ∨ ∃ d ∈ cmd[1].getArgs, Elaborates d c := by
          cases h with
          | refl => exact .inl rfl
          | left h _ | right h _ => exact absurd h hin
          | «mutual» _ hd h => exact .inr ⟨_, hd, h⟩
        rcases this with rfl | ⟨d, hd, h⟩
        · exact .inl rfl
        · exact .inr ⟨d, hd, mem_commandsOf_iff.mpr ⟨h, hn⟩⟩
    · rw [commandsOf, dite_eq_right hin, dite_eq_right hm]
      constructor
      · intro h
        obtain rfl : c = cmd := by simpa using h
        exact ⟨.refl _, hin⟩
      · rintro ⟨h, -⟩
        cases h with
        | refl => simp
        | left h _ | right h _ => exact absurd h hin
        | «mutual» h _ _ => exact absurd h hm
termination_by cmd
decreasing_by
  · exact sizeOf_getElem_lt hin (by decide) _
  · exact sizeOf_getElem_lt hin (by decide) _
  all_goals exact Nat.lt_trans (sizeOf_lt_of_mem_getArgs hd) (sizeOf_getElem_lt hm (by decide) _)

/-- A model command that the model rules pass holds no command, after `… in` or inside `mutual`,
that they would reject on its own. -/
private theorem modelTopRules_commandsOf {fm : FileMap} {cmd c : Syntax}
    (h : modelTopRules fm (underSetOption cmd) = #[]) (hc : c ∈ commandsOf cmd) :
    modelTopRules fm c = #[] := by
  by_cases hin : cmd.isOfKind ``Parser.Command.in
  · by_cases hs : cmd[0].isOfKind ``Parser.Command.set_option
    · rw [underSetOption, dite_eq_left (by simp [hin, hs])] at h
      rw [commandsOf, dite_eq_left hin, Array.mem_append] at hc
      rcases hc with hc | hc
      · have hk : cmd[0].getKind = TopCommand.kind .setOption := by
          simpa [Syntax.isOfKind, TopCommand.kind] using hs
        rw [commandsOf, dite_eq_right (by simp [Syntax.isOfKind, hk, TopCommand.kind]),
          dite_eq_right (by simp [Syntax.isOfKind, hk, TopCommand.kind])] at hc
        obtain rfl : c = cmd[0] := by simpa using hc
        rw [modelTopRules, topRules, hk]
        rfl
      · exact modelTopRules_commandsOf h hc
    · rw [underSetOption, dite_eq_right (by simp [hs])] at h
      have hk : cmd.getKind = ``Parser.Command.in := by simpa [Syntax.isOfKind] using hin
      have := topRules_other fm "models" "each also after `set_option … in`" TopCommand.forModel
        (TopCommand.modelAdmit fm) cmd (by rw [hk]; decide)
      rw [← modelTopRules, h] at this
      simp at this
  · rw [underSetOption, dite_eq_right (by simp [hin])] at h
    by_cases hm : cmd.isOfKind ``Parser.Command.mutual
    · rcases (commandsOf_mutual hm c).mp hc with rfl | ⟨d, hd, hc⟩
      · exact h
      · have hk : cmd.getKind = TopCommand.kind .«mutual» := by
          simpa [Syntax.isOfKind, TopCommand.kind] using hm
        rw [modelTopRules, topRules, hk] at h
        have hv (v : Violation) : v ∉ TopCommand.modelAdmit fm .«mutual» cmd :=
          fun hv => by
            rw [show TopCommand.modelAdmit fm .«mutual» cmd = #[] from h] at hv
            simp at hv
        simp only [TopCommand.modelAdmit] at hv
        by_cases hdecl : d.isOfKind ``Parser.Command.declaration
        · have hkd : d.getKind = TopCommand.kind .declaration := by
            simpa [Syntax.isOfKind, TopCommand.kind] using hdecl
          rw [commandsOf, dite_eq_right (by simp [Syntax.isOfKind, hkd, TopCommand.kind]),
            dite_eq_right (by simp [Syntax.isOfKind, hkd, TopCommand.kind])] at hc
          obtain rfl : c = d := by simpa using hc
          rw [modelTopRules, topRules, hkd]
          change declarationRules fm c = #[]
          refine Array.eq_empty_iff_forall_not_mem.mpr fun v hvd => hv v ?_
          refine (mem_foldl_array_iff (P := fun d v => v ∈ mutualRules fm #[] d) mem_mutualRules _ _ _).mpr
            (.inr ⟨c, hd, ?_⟩)
          simpa [mutualRules, hdecl] using hvd
        · exact absurd ((mem_foldl_array_iff (P := fun d v => v ∈ mutualRules fm #[] d) mem_mutualRules
            _ _ _).mpr (.inr ⟨d, hd, by
              simp only [mutualRules, hdecl]; exact Array.mem_push_self⟩)) (hv _)
    · rw [commandsOf, dite_eq_right hin, dite_eq_right hm] at hc
      obtain rfl : c = cmd := by simpa using hc
      exact h
termination_by cmd
decreasing_by exact sizeOf_getElem_lt hin (by decide) _

/-- Every command of `cmds`, after any `… in` and inside `mutual` (`commandsOf`). -/
private def allCommands (cmds : Array Syntax) : Array Syntax :=
  cmds.foldl (fun a cmd => a ++ commandsOf cmd) (#[] : Array Syntax)

/-- Where each command of `allCommands` begins, as line and column. -/
private def commandHeads (fm : FileMap) (cmds : Array Syntax) : Array (Nat × Nat) :=
  (allCommands cmds).filterMap fun c => (firstToken fm c).map fun t => (t.line, t.col)

/-- The closed list of commands for plugins: every command of the file, after any `… in` and inside
`mutual`, is one that `TopCommand.forPlugin` lists. -/
private def pluginCommandRules (fm : FileMap) (cmds : Array Syntax) : Array Violation :=
  (allCommands cmds).foldl (fun vs c => vs ++ pluginTopRules fm c) (#[] : Array Violation)

/-- Mathlib's `trace e` on a string literal: `trace "msg"` parses both as Lean's
`traceMessage` and as Mathlib's `trace`, and evaluating a literal runs no code of the file. -/
private def evaluatesOnlyALiteral (k : SyntaxNodeKind) (stx : Syntax) : Bool :=
  k == `Lean.Parser.Tactic.trace && stx[1].isOfKind strLitKind

/-- An attribute that a word ban of `words` names, such as `implemented_by`, is left to that ban,
so its cheat cases report one rule (`Cheats.guardsWhy`). -/
private def attributeRejected (fm : FileMap) (words : List Rule) (attr : Syntax) : Bool :=
  !Attribute.all.any (·.admit attr) &&
    (components (headText fm attr)).all fun c => (wordRule? words c).isNone

/-- The closed list of attributes and the bans on syntax kinds, for one node. -/
@[inline] private def syntaxRulesAt (fm : FileMap) (what : String) (words : List Rule)
    (vs : Array Violation) (stx : Syntax) : Array Violation :=
  match stx with
  | .node _ k _ =>
    let vs :=
      if k == ``Parser.Term.attrInstance && attributeRejected fm words stx[1] then
        vs.push <| at_ fm stx[1] .attr
          s!"attribute `{headText fm stx[1]}` is not allowed in {what}; they may use only {attributeNames}, because an attribute can run the declaration it tags"
      else vs
    let name := k.toString (escape := false)
    if bannedKinds.contains name && !evaluatesOnlyALiteral k stx then
      vs.push <| at_ fm stx (.bannedKind name) s!"`{headText fm stx}` ({kindName k}) is not allowed in {what}"
    else vs
  | _ => vs

/-- `syntaxRulesAt` for every node of a command. -/
private def syntaxRules (fm : FileMap) (what : String) (words : List Rule) (stx : Syntax)
    (vs : Array Violation) : Array Violation :=
  walk (syntaxRulesAt fm what words) stx vs

/-- `syntaxRules` reports what `syntaxRulesAt` finds at any node, however deep, and nothing else. -/
private theorem mem_syntaxRules {fm : FileMap} {what : String} {words : List Rule} {stx : Syntax}
    {vs : Array Violation} {v : Violation} :
    v ∈ syntaxRules fm what words stx vs ↔
      v ∈ vs ∨ ∃ s ∈ subterms stx, v ∈ syntaxRulesAt fm what words #[] s := by
  rw [syntaxRules, walk_eq_foldl]
  refine mem_foldl_iff (fun acc s v => ?_) _ _ _
  unfold syntaxRulesAt
  split
  · dsimp only
    split <;> split <;> simp [or_assoc]
  · simp

/-- Check `src` with `rules` on every reading Lean's parse can be, each violation once. -/
private def checkReadings (c : Context) (src : String)
    (rules : FileMap → Syntax → Array Syntax → Array Violation) : IO (Array Violation) := do
  match ← parseFile c src with
  | .error v => return #[v]
  | .ok (fm, header, rs) =>
    let mut out : Array Violation := #[]
    for r in rs do
      let vs := match r with
        | .done cmds => rules fm header cmds
        | .stopped v | .failed v => #[v]
      for v in vs do
        unless out.any (fun w => w.line == v.line && w.col == v.col && w.rule == v.rule) do
          out := out.push v
    return out

/-- The token and syntax rules that plugins and models share. -/
private def sharedRules (fm : FileMap) (header : Syntax) (cmds : Array Syntax) (what : String)
    (allowed : List String) : Array Violation :=
  let words := componentRulesFor allowed
  checkTokens fm header cmds what allowed
      (cmds.foldl (fun a cmd => optionNames fm cmd a) #[]) (commandHeads fm cmds) ++
    cmds.foldl (fun a cmd => syntaxRules fm what words cmd a) #[]

/-- What gate 1 rejects in one reading of a plugin. -/
private def pluginRules (allowedImports : List String) (fm : FileMap) (header : Syntax)
    (cmds : Array Syntax) : Array Violation :=
  importRules fm header allowedImports .judged ++ sharedRules fm header cmds "plugins" [] ++
    pluginCommandRules fm cmds

/-- What gate 1 rejects in one reading of a model. -/
private def modelRules (allowedImports : List String) (fm : FileMap) (header : Syntax)
    (cmds : Array Syntax) : Array Violation :=
  importRules fm header allowedImports .judged ++
    sharedRules fm header cmds "models" modelAllowed ++ commandRules fm cmds

/-! ### Nesting hides nothing

For every file: a command that Lean elaborates is judged under any `… in` and inside `mutual`, and a
node of a banned kind or attribute is reported at any depth. -/

private theorem mem_sharedRules_of_node {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {what : String} {allowed : List String} {cmd s : Syntax} {v : Violation} (hcmd : cmd ∈ cmds)
    (hs : s ∈ subterms cmd) (hv : v ∈ syntaxRulesAt fm what (componentRulesFor allowed) #[] s) :
    v ∈ sharedRules fm header cmds what allowed :=
  Array.mem_append_right _ <|
    (mem_foldl_array_iff (f := fun a cmd => syntaxRules fm what _ cmd a)
      (fun _ _ _ => mem_syntaxRules) cmds #[] v).mpr (.inr ⟨cmd, hcmd, s, hs, hv⟩)

private theorem mem_pluginRules_of_node {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {imports : List String} {cmd s : Syntax} {v : Violation} (hcmd : cmd ∈ cmds)
    (hs : s ∈ subterms cmd)
    (hv : v ∈ syntaxRulesAt fm "plugins" (componentRulesFor []) #[] s) :
    v ∈ pluginRules imports fm header cmds :=
  Array.mem_append_left _ (Array.mem_append_right _ (mem_sharedRules_of_node hcmd hs hv))

private theorem mem_modelRules_of_node {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {imports : List String} {cmd s : Syntax} {v : Violation} (hcmd : cmd ∈ cmds)
    (hs : s ∈ subterms cmd)
    (hv : v ∈ syntaxRulesAt fm "models" (componentRulesFor modelAllowed) #[] s) :
    v ∈ modelRules imports fm header cmds :=
  Array.mem_append_left _ (Array.mem_append_right _ (mem_sharedRules_of_node hcmd hs hv))

private theorem syntaxRulesAt_bannedKind (fm : FileMap) (what : String) (words : List Rule)
    {i : SourceInfo} {k : SyntaxNodeKind} {args : Array Syntax}
    (hk : k.toString (escape := false) ∈ bannedKinds)
    (hlit : ¬ evaluatesOnlyALiteral k (.node i k args)) :
    ∃ v ∈ syntaxRulesAt fm what words #[] (.node i k args),
      v.rule = .bannedKind (k.toString (escape := false)) := by
  simp only [syntaxRulesAt]
  rw [ite_eq_left (c := (bannedKinds.contains _ && _) = true) (by simp [hk, hlit])]
  exact ⟨_, Array.mem_push_self, rfl⟩

private theorem syntaxRulesAt_attribute (fm : FileMap) (what : String) (words : List Rule)
    {i : SourceInfo} {args : Array Syntax}
    (h : attributeRejected fm words (Syntax.node i ``Parser.Term.attrInstance args)[1]) :
    ∃ v ∈ syntaxRulesAt fm what words #[] (.node i ``Parser.Term.attrInstance args),
      v.rule = .attr := by
  simp only [syntaxRulesAt, h, beq_self_eq_true, Bool.and_self, ite_true]
  split
  · exact ⟨_, Array.mem_push_of_mem _ Array.mem_push_self, rfl⟩
  · exact ⟨_, Array.mem_push_self, rfl⟩

/-- A node of a banned syntax kind is reported at any depth, in a plugin and in a model. -/
private theorem bannedKind_reported {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {imports : List String} {cmd : Syntax} {i : SourceInfo} {k : SyntaxNodeKind}
    {args : Array Syntax} (hcmd : cmd ∈ cmds) (hs : .node i k args ∈ subterms cmd)
    (hk : k.toString (escape := false) ∈ bannedKinds)
    (hlit : ¬ evaluatesOnlyALiteral k (.node i k args)) :
    (∃ v ∈ pluginRules imports fm header cmds,
        v.rule = .bannedKind (k.toString (escape := false))) ∧
      ∃ v ∈ modelRules imports fm header cmds,
        v.rule = .bannedKind (k.toString (escape := false)) := by
  obtain ⟨v, hv, hr⟩ := syntaxRulesAt_bannedKind fm "plugins" (componentRulesFor []) hk hlit
  obtain ⟨w, hw, hr'⟩ :=
    syntaxRulesAt_bannedKind fm "models" (componentRulesFor modelAllowed) hk hlit
  exact ⟨⟨v, mem_pluginRules_of_node hcmd hs hv, hr⟩, w, mem_modelRules_of_node hcmd hs hw, hr'⟩

/-- An attribute off the closed list is reported at any depth. One that a word ban names is left to
that ban (`attributeRejected`). -/
private theorem attribute_reported {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {imports : List String} {cmd : Syntax} {i : SourceInfo} {args : Array Syntax}
    (hcmd : cmd ∈ cmds) (hs : .node i ``Parser.Term.attrInstance args ∈ subterms cmd) :
    let attr := (Syntax.node i ``Parser.Term.attrInstance args)[1]
    (attributeRejected fm (componentRulesFor []) attr →
        ∃ v ∈ pluginRules imports fm header cmds, v.rule = .attr) ∧
      (attributeRejected fm (componentRulesFor modelAllowed) attr →
        ∃ v ∈ modelRules imports fm header cmds, v.rule = .attr) := by
  constructor <;> intro h
  · obtain ⟨v, hv, hr⟩ := syntaxRulesAt_attribute fm "plugins" _ h
    exact ⟨v, mem_pluginRules_of_node hcmd hs hv, hr⟩
  · obtain ⟨v, hv, hr⟩ := syntaxRulesAt_attribute fm "models" _ h
    exact ⟨v, mem_modelRules_of_node hcmd hs hv, hr⟩

/-- `allCommands` returns the commands that Lean elaborates in `cmds`, and nothing else. -/
private theorem mem_allCommands_iff {cmds : Array Syntax} {c : Syntax} :
    c ∈ allCommands cmds ↔
      ∃ cmd ∈ cmds, Elaborates cmd c ∧ ¬ c.isOfKind ``Parser.Command.in := by
  rw [allCommands, mem_foldl_array_iff (P := fun cmd c => c ∈ commandsOf cmd) (by simp)]
  simp [mem_commandsOf_iff]

/-- The rules judge every command of a plugin that Lean elaborates, however it is nested, and
report nothing else as a command. -/
private theorem mem_pluginCommandRules {fm : FileMap} {cmds : Array Syntax} {v : Violation} :
    v ∈ pluginCommandRules fm cmds ↔
      ∃ cmd ∈ cmds, ∃ c, Elaborates cmd c ∧ ¬ c.isOfKind ``Parser.Command.in ∧
        v ∈ pluginTopRules fm c := by
  rw [pluginCommandRules, mem_foldl_array_iff (P := fun c v => v ∈ pluginTopRules fm c) (by simp)]
  simp only [mem_allCommands_iff]
  grind

/-- A command off the closed list is reported wherever Lean elaborates one in a plugin. -/
private theorem plugin_command_reported {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {imports : List String} {cmd c : Syntax} (hcmd : cmd ∈ cmds) (hc : Elaborates cmd c)
    (hin : ¬ c.isOfKind ``Parser.Command.in)
    (hk : ∀ t ∈ TopCommand.forPlugin, t.kind ≠ c.getKind) :
    ∃ v ∈ pluginRules imports fm header cmds, v.rule = .command := by
  have h := pluginTopRules_other fm c hk
  obtain ⟨v, hv, hr⟩ := Array.mem_map.mp (h ▸ Array.mem_singleton_self Rule.command)
  exact ⟨v, Array.mem_append_right _ (mem_pluginCommandRules.mpr ⟨cmd, hcmd, c, hc, hin, hv⟩), hr⟩

/-- In a model that passes, every command Lean elaborates, however nested, is one that
`TopCommand.forModel` lists and passes that command's rules, and no node is a computed field. -/
private theorem modelRules_nil {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {imports : List String} (h : modelRules imports fm header cmds = #[]) {cmd : Syntax}
    (hcmd : cmd ∈ cmds) :
    (∀ c, Elaborates cmd c → ¬ c.isOfKind ``Parser.Command.in →
      modelTopRules fm c = #[] ∧ ∃ t ∈ TopCommand.forModel, t.kind = c.getKind) ∧
    ∀ i args, .node i ``Parser.Command.computedFields args ∉ subterms cmd := by
  have hr : commandRules fm cmds = #[] := (Array.append_eq_empty_iff.mp h).2
  have hv (v : Violation) : ¬ ((v ∈ #[] ∨ ∃ c ∈ cmds, v ∈ modelTopRules fm (underSetOption c)) ∨
      ∃ c ∈ cmds, ∃ s ∈ subterms c, v ∈ nestedRulesAt fm #[] s) := by
    rw [← mem_foldl_array_iff (f := fun vs cmd => vs ++ modelTopRules fm (underSetOption cmd))
        (by simp),
      ← mem_foldl_array_iff (f := fun vs cmd => nestedRules fm cmd vs)
        fun _ _ _ => mem_nestedRules]
    change v ∉ commandRules fm cmds
    simp [hr]
  constructor
  · intro c hc hin
    have hc := modelTopRules_commandsOf
      (Array.eq_empty_iff_forall_not_mem.mpr fun v hc => hv v (.inl (.inr ⟨cmd, hcmd, hc⟩)))
      (mem_commandsOf_iff.mpr ⟨hc, hin⟩)
    refine ⟨hc, Classical.byContradiction fun hk => ?_⟩
    have := topRules_other fm "models" "each also after `set_option … in`" TopCommand.forModel
      (TopCommand.modelAdmit fm) c (fun t ht hk' => hk ⟨t, ht, hk'⟩)
    rw [← modelTopRules, hc] at this
    simp at this
  · intro i args hs
    refine hv (at_ fm (.node i ``Parser.Command.computedFields args) .modelComputedFields
      "computed fields (`with`) are not allowed in models") (.inr ⟨cmd, hcmd, _, hs, ?_⟩)
    simp [nestedRulesAt]

/-! ### No banned word goes unreported

For every file: a banned word in the file's code is reported at its token's position, in a plugin and
in a model, except at the position of an option's name. Code is every atom and identifier outside the
literals and doc comments (`isText`). -/

/-- `InCode stx s`: `s` is `stx` or a node below it, and no literal or doc comment holds it. -/
private inductive InCode : Syntax → Syntax → Prop
  | refl (stx : Syntax) : InCode stx stx
  | child {i : SourceInfo} {k : SyntaxNodeKind} {args : Array Syntax} {a s : Syntax} :
    ¬ isText k → a ∈ args → InCode a s → InCode (.node i k args) s

/-- What an atom or an identifier says, without the `«»` escapes of the identifier. -/
private def leafText? : Syntax → Option String
  | .atom _ v => some v
  | .ident _ _ n _ => some (deEscapeIdent n)
  | _ => none

/-- `t` is an atom or an identifier in the code of `stx`. -/
private def TokenOf (fm : FileMap) (stx : Syntax) (t : Token) : Prop :=
  ∃ s, InCode stx s ∧ ∃ text, leafText? s = some text ∧ t = tokenAt fm s text

private theorem tokenOf_node {fm : FileMap} {i : SourceInfo} {k : SyntaxNodeKind}
    {args : Array Syntax} {t : Token} :
    TokenOf fm (.node i k args) t ↔ ¬ isText k ∧ ∃ a ∈ args, TokenOf fm a t := by
  constructor
  · rintro ⟨s, hs, ht⟩
    cases hs with
    | refl => simp [leafText?] at ht
    | child hk ha hs => exact ⟨hk, _, ha, s, hs, ht⟩
  · rintro ⟨hk, a, ha, s, hs, ht⟩
    exact ⟨s, .child hk ha hs, ht⟩

private theorem inCode_leaf {stx s : Syntax} (h : ∀ i k args, stx ≠ .node i k args) :
    InCode stx s ↔ s = stx := by
  constructor
  · intro hs
    cases hs with
    | refl => rfl
    | child => exact absurd rfl (h _ _ _)
  · rintro rfl
    exact .refl _

/-- `tokensOf` lists every token in the code of `stx`, and nothing else. -/
private theorem mem_tokensOf_iff {fm : FileMap} {stx : Syntax} {acc : Array Token} {t : Token} :
    t ∈ tokensOf fm stx acc ↔ t ∈ acc ∨ TokenOf fm stx t := by
  cases stx with
  | node i k args =>
    rw [tokensOf, tokenOf_node]
    split
    · simp [*]
    · rw [← Array.foldl_attach, mem_foldl_array_iff (P := fun s t => TokenOf fm s.1 t)
        fun acc s t => by have := s.2; exact mem_tokensOf_iff]
      simp [*]
  | _ => rw [tokensOf] <;> simp [TokenOf, inCode_leaf, leafText?]
termination_by stx
decreasing_by exact sizeOf_lt_of_mem_getArgs (stx := .node i k args) ‹_›

/-- `t` starts where the option name of a `set_option` in `cmds` starts. The name is the node's second
child, and only an identifier is one. -/
private def AtOptionName (fm : FileMap) (cmds : Array Syntax) (t : Token) : Prop :=
  ∃ cmd ∈ cmds, ∃ i k args, .node i k args ∈ subterms cmd ∧ k ∈ setOptionKinds ∧
    (Syntax.node i k args)[1].isIdent ∧
      ∃ u, TokenOf fm (Syntax.node i k args)[1] u ∧ u.line = t.line ∧ u.col = t.col

/-- `t` starts where a command that Lean elaborates starts. -/
private def AtCommandHead (fm : FileMap) (cmds : Array Syntax) (t : Token) : Prop :=
  ∃ cmd ∈ cmds, ∃ c, Elaborates cmd c ∧ ¬ c.isOfKind ``Parser.Command.in ∧
    ∃ u, firstToken fm c = some u ∧ u.line = t.line ∧ u.col = t.col

private theorem atOptionName_of_mem {fm : FileMap} {cmds : Array Syntax} {t : Token}
    (h : (t.line, t.col) ∈ cmds.foldl (fun a cmd => optionNames fm cmd a) #[]) :
    AtOptionName fm cmds t := by
  have step (acc s p) : p ∈ optionNamesAt fm acc s ↔ p ∈ acc ∨ p ∈ optionNamesAt fm #[] s := by
    unfold optionNamesAt
    split
    · split
      · simp only [mem_foldl_array_iff (P := fun (t : Token) p => p = (t.line, t.col))
          (f := fun a t => a.push (t.line, t.col)) (by simp)]
        simp
      · simp
    · simp
  rw [mem_foldl_array_iff
    (P := fun cmd p => ∃ s ∈ subterms cmd, p ∈ optionNamesAt fm #[] s) fun acc cmd p => by
      rw [optionNames, walk_eq_foldl]
      exact mem_foldl_iff step _ _ _] at h
  obtain h | ⟨cmd, hcmd, s, hs, h⟩ := h
  · simp at h
  · unfold optionNamesAt at h
    split at h
    · split at h
      · rename_i hk
        obtain h | ⟨u, hu, h⟩ := (mem_foldl_array_iff (P := fun (t : Token) p => p = (t.line, t.col))
          (f := fun a t => a.push (t.line, t.col)) (by simp) _ _ _).mp h
        · simp at h
        · simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hk
          simp only [Prod.mk.injEq] at h
          exact ⟨cmd, hcmd, _, _, _, hs, hk.1.1, hk.1.2, u,
            (mem_tokensOf_iff.mp hu).resolve_left (by simp), h.1.symm, h.2.symm⟩
      · simp at h
    · simp at h

private theorem atCommandHead_of_mem {fm : FileMap} {cmds : Array Syntax} {t : Token}
    (h : (t.line, t.col) ∈ commandHeads fm cmds) : AtCommandHead fm cmds t := by
  simp only [commandHeads, Array.mem_filterMap, mem_allCommands_iff, Option.map_eq_some_iff,
    Prod.mk.injEq] at h
  obtain ⟨c, ⟨cmd, hcmd, hc, hin⟩, u, hu, h⟩ := h
  exact ⟨cmd, hcmd, c, hc, hin, u, hu, h⟩

/-- The rules that a token breaks: it names an option of `parserOptions`, or it starts with `#` away
from an option's name and the start of a command, or it holds a banned word away from an option's
name. -/
private inductive Fault (words : WordLookup) (optionTokens commandHeads : Array (Nat × Nat))
    (t : Token) : Rule → Prop
  | option {o : List String} : o ∈ parserOptions → o <+: components t.text →
    Fault words optionTokens commandHeads t .setOption
  | hash : (∀ o ∈ parserOptions, ¬ o <+: components t.text) → t.text.startsWith "#" →
    (t.line, t.col) ∉ optionTokens → (t.line, t.col) ∉ commandHeads →
    Fault words optionTokens commandHeads t .hash
  | word {c : String} {r : Rule} : (∀ o ∈ parserOptions, ¬ o <+: components t.text) →
    ¬ t.text.startsWith "#" → (t.line, t.col) ∉ optionTokens → c ∈ components t.text →
    words.find? c = some r → Fault words optionTokens commandHeads t r

/-- The loop of `inspectToken` over the components of a token. -/
private theorem mem_wordLoop {what : String} {words : WordLookup} {opts : Array (Nat × Nat)}
    {t : Token} {v : Violation} (cs : List String) (vs : Array Violation) :
    v ∈ Id.run (forIn cs vs fun c s =>
      match words.find? c with
      | some rule =>
        match (Thunk.mk fun _ => if opts.contains (t.line, t.col) then none else some t).get with
        | some t => pure (.yield (s.push
            { line := t.line, col := t.col, rule, msg := s!"`{c}` is not allowed in {what}" }))
        | _ => pure (.yield s)
      | _ => pure (.yield s)) ↔
    v ∈ vs ∨ (t.line, t.col) ∉ opts ∧ ∃ c ∈ cs, ∃ r, words.find? c = some r ∧
      v = { line := t.line, col := t.col, rule := r, msg := s!"`{c}` is not allowed in {what}" } := by
  induction cs generalizing vs with
  | nil => simp
  | cons c cs ih =>
    by_cases ho : (t.line, t.col) ∈ opts <;> cases hc : words.find? c <;>
      simp_all [Thunk.get, or_assoc]

private theorem mem_inspectToken {what : String} {words : WordLookup}
    {opts heads : Array (Nat × Nat)} (vs : Array Violation) (t : Token) (v : Violation) :
    v ∈ inspectToken what words opts heads vs t.text (fun _ => t) ↔
      v ∈ vs ∨ v ∈ inspectToken what words opts heads #[] t.text (fun _ => t) := by
  unfold inspectToken
  simp only [bind_pure]
  split
  · simp
  · split
    · split <;> simp
    · refine (mem_wordLoop _ _).trans (or_congr_right ((mem_wordLoop _ _).trans ?_).symm)
      simp

/-- `inspectToken` reports the rules that the token breaks, at the token, and nothing else. -/
private theorem inspectToken_iff {what : String} {words : WordLookup}
    {opts heads : Array (Nat × Nat)} {t : Token} {line col : Nat} {r : Rule} :
    (∃ v ∈ inspectToken what words opts heads #[] t.text (fun _ => t),
        v.line = line ∧ v.col = col ∧ v.rule = r) ↔
      t.line = line ∧ t.col = col ∧ Fault words opts heads t r := by
  unfold inspectToken
  simp only [bind_pure]
  split
  · rename_i ho
    obtain ⟨o, ho, hp⟩ : ∃ o ∈ parserOptions, o <+: components t.text := by simpa using ho
    have : Fault words opts heads t r ↔ r = .setOption :=
      ⟨fun h => by cases h with
        | option => rfl
        | hash hn | word hn => exact absurd hp (hn o ho), fun h => h ▸ .option ho hp⟩
    simp [this, eq_comm]
  · rename_i ho
    replace ho : ∀ o ∈ parserOptions, ¬ o <+: components t.text := by simpa using ho
    split
    · rename_i hh
      have : Fault words opts heads t r ↔
          ((t.line, t.col) ∉ opts ∧ (t.line, t.col) ∉ heads) ∧ r = .hash :=
        ⟨fun h => by cases h with
          | option h hp => exact absurd hp (ho _ h)
          | hash _ _ h1 h2 => exact ⟨⟨h1, h2⟩, rfl⟩
          | word _ hn => exact absurd hh hn, fun h => h.2 ▸ .hash ho hh h.1.1 h.1.2⟩
      rw [this]
      by_cases h : (t.line, t.col) ∈ opts ∨ (t.line, t.col) ∈ heads
      · rw [ite_eq_left (by simpa using h)]
        simp
        grind
      · rw [ite_eq_right (by simpa using h)]
        simp
        grind
    · rename_i hh
      have : Fault words opts heads t r ↔
          (t.line, t.col) ∉ opts ∧ ∃ c ∈ components t.text, words.find? c = some r :=
        ⟨fun h => by cases h with
          | option h hp => exact absurd hp (ho _ h)
          | hash _ hn => exact absurd hn hh
          | word _ _ hx hc hr => exact ⟨hx, _, hc, hr⟩, fun ⟨hx, _, hc, hr⟩ => .word ho hh hx hc hr⟩
      rw [this]
      refine (exists_congr fun v => and_congr_left' (mem_wordLoop _ _)).trans ?_
      simp
      grind

/-- `t` is a token in the code of the file: in its header or in one of its commands. -/
private def InFile (fm : FileMap) (header : Syntax) (cmds : Array Syntax) (t : Token) : Prop :=
  TokenOf fm header t ∨ ∃ cmd ∈ cmds, TokenOf fm cmd t

/-- The token check of a file reports the rules that its tokens break, and nothing else. -/
private theorem checkTokens_iff {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {what : String} {allowed : List String} {opts heads : Array (Nat × Nat)} {line col : Nat}
    {r : Rule} :
    (∃ v ∈ checkTokens fm header cmds what allowed opts heads,
        v.line = line ∧ v.col = col ∧ v.rule = r) ↔
      ∃ t, InFile fm header cmds t ∧ t.line = line ∧ t.col = col ∧
        Fault (wordLookup (componentRulesFor allowed)) opts heads t r := by
  have hall (t : Token) : t ∈ allTokens fm header cmds ↔ InFile fm header cmds t := by
    rw [allTokens, mem_foldl_array_iff (P := fun cmd t => TokenOf fm cmd t)
      fun _ _ _ => mem_tokensOf_iff, mem_tokensOf_iff]
    simp [InFile]
  simp only [checkTokens, tokenRules, mem_foldl_array_iff (P := fun t v => v ∈ inspectToken what
    (wordLookup (componentRulesFor allowed)) opts heads #[] t.text (fun _ => t)) mem_inspectToken,
    hall, ← inspectToken_iff (what := what)]
  simp
  grind

set_option maxRecDepth 4000 in
/-- Each word is reported by its own rule, with a `%` after it or without. -/
private theorem wordRule?_own {allowed : List String}
    (h : allowed = [] ∨ allowed = modelAllowed) :
    ∀ r ∈ componentRulesFor allowed, ∀ w ∈ r.tokenComponent.toList,
      wordRule? (componentRulesFor allowed) w = some r ∧
        wordRule? (componentRulesFor allowed) (w ++ "%") = some r := by
  rcases h with rfl | rfl <;> decide

/-- The rules on words are `include_str` and every word of `banned`. -/
private theorem mem_tokenComponentRules_iff {r : Rule} :
    r ∈ tokenComponentRules ↔ r = .includeStr ∨ ∃ w ∈ banned, r = .banned w := by
  simp only [tokenComponentRules, Rule.fixed, List.mem_filter, List.mem_append, List.mem_map]
  cases r <;> simp [Rule.tokenComponent]

/-- A rule that a token breaks is reported at the token. -/
private theorem fault_reported {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {what : String} {allowed : List String} {t : Token} {r : Rule} (ht : InFile fm header cmds t)
    (h : ∀ opts heads, ((t.line, t.col) ∈ opts → AtOptionName fm cmds t) →
      ((t.line, t.col) ∈ heads → AtCommandHead fm cmds t) →
      Fault (wordLookup (componentRulesFor allowed)) opts heads t r) :
    ∃ v ∈ sharedRules fm header cmds what allowed, v.line = t.line ∧ v.col = t.col ∧ v.rule = r := by
  obtain ⟨v, hv, h⟩ := checkTokens_iff (what := what).mpr
    ⟨t, ht, rfl, rfl, h _ _ atOptionName_of_mem atCommandHead_of_mem⟩
  exact ⟨v, Array.mem_append_left _ hv, h⟩

/-- A banned word is reported at its token, by its own rule unless the token already breaks the rule
on `parserOptions` or the one on `#`. -/
private theorem word_reported {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {what : String} {allowed : List String} (ha : allowed = [] ∨ allowed = modelAllowed)
    {t : Token} {r : Rule} {w : String} (ht : InFile fm header cmds t)
    (hr : r ∈ componentRulesFor allowed) (hrw : r.tokenComponent = some w)
    (hw : w ∈ components t.text ∨ w ++ "%" ∈ components t.text) (hopt : ¬ AtOptionName fm cmds t)
    (hhead : t.text.startsWith "#" → ¬ AtCommandHead fm cmds t) :
    ∃ v ∈ sharedRules fm header cmds what allowed,
      v.line = t.line ∧ v.col = t.col ∧ v.rule ∈ [r, .setOption, .hash] := by
  suffices ∃ r' ∈ [r, .setOption, .hash], ∀ opts heads,
      ((t.line, t.col) ∈ opts → AtOptionName fm cmds t) →
      ((t.line, t.col) ∈ heads → AtCommandHead fm cmds t) →
      Fault (wordLookup (componentRulesFor allowed)) opts heads t r' by
    obtain ⟨r', hr', h⟩ := this
    obtain ⟨v, hv, hl, hc, rfl⟩ := fault_reported (what := what) ht h
    exact ⟨v, hv, hl, hc, hr'⟩
  by_cases ho : ∃ o ∈ parserOptions, o <+: components t.text
  · obtain ⟨o, ho, hp⟩ := ho
    exact ⟨.setOption, by simp, fun _ _ _ _ => .option ho hp⟩
  · replace ho : ∀ o ∈ parserOptions, ¬ o <+: components t.text := by simpa using ho
    by_cases hh : t.text.startsWith "#"
    · exact ⟨.hash, by simp, fun _ _ h1 h2 => .hash ho hh (hopt ∘ h1) (hhead hh ∘ h2)⟩
    · have own := wordRule?_own ha r hr w (by simp [hrw])
      refine ⟨r, by simp, fun _ _ h1 _ => ?_⟩
      exact hw.elim (.word ho hh (hopt ∘ h1) · own.1) (.word ho hh (hopt ∘ h1) · own.2)

/-- **Every banned word is reported**, in a plugin and in a model, at the line and column of its
token, wherever the token stands in the file's code. `r` is the rule of the word `w`: `include_str`
or a word of `banned` (`mem_tokenComponentRules_iff`), and a model may write those of `modelAllowed`.
The two exceptions are a token where an option's name stands (`AtOptionName`), and a token that
starts with `#` where a command starts, which the closed list of commands judges. -/
private theorem bannedWord_reported {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {imports : List String} {t : Token} {r : Rule} {w : String} (ht : InFile fm header cmds t)
    (hr : r ∈ tokenComponentRules) (hrw : r.tokenComponent = some w)
    (hw : w ∈ components t.text ∨ w ++ "%" ∈ components t.text) (hopt : ¬ AtOptionName fm cmds t)
    (hhead : t.text.startsWith "#" → ¬ AtCommandHead fm cmds t) :
    (∃ v ∈ pluginRules imports fm header cmds,
        v.line = t.line ∧ v.col = t.col ∧ v.rule ∈ [r, .setOption, .hash]) ∧
      (w ∉ modelAllowed → ∃ v ∈ modelRules imports fm header cmds,
        v.line = t.line ∧ v.col = t.col ∧ v.rule ∈ [r, .setOption, .hash]) := by
  have hr' (allowed : List String) (hw : w ∉ allowed) : r ∈ componentRulesFor allowed := by
    simp [componentRulesFor, hr, hrw, hw]
  constructor
  · obtain ⟨v, hv, h⟩ := word_reported (what := "plugins") (.inl rfl) ht (hr' [] (by simp)) hrw hw
      hopt hhead
    exact ⟨v, Array.mem_append_left _ (Array.mem_append_right _ hv), h⟩
  · intro hm
    obtain ⟨v, hv, h⟩ := word_reported (what := "models") (.inr rfl) ht (hr' _ hm) hrw hw hopt hhead
    exact ⟨v, Array.mem_append_left _ (Array.mem_append_right _ hv), h⟩

/-- **What the tokens of a passing file can be.** None names an option of `parserOptions`. One that
starts with `#` stands where a command or an option's name starts. One that holds `include_str` or a
word of `banned` that the file may not write stands where an option's name starts, or starts with `#`
where a command starts. -/
private theorem passing_token {fm : FileMap} {header : Syntax} {cmds : Array Syntax}
    {imports : List String} {allowed : List String}
    (h : allowed = [] ∧ pluginRules imports fm header cmds = #[] ∨
      allowed = modelAllowed ∧ modelRules imports fm header cmds = #[])
    {t : Token} (ht : InFile fm header cmds t) :
    (∀ o ∈ parserOptions, ¬ o <+: components t.text) ∧
      (t.text.startsWith "#" → AtOptionName fm cmds t ∨ AtCommandHead fm cmds t) ∧
      ∀ w ∈ "include_str" :: banned, w ∉ allowed →
        w ∈ components t.text ∨ w ++ "%" ∈ components t.text →
        AtOptionName fm cmds t ∨ t.text.startsWith "#" ∧ AtCommandHead fm cmds t := by
  obtain ⟨ha, what, hs⟩ : (allowed = [] ∨ allowed = modelAllowed) ∧
      ∃ what, sharedRules fm header cmds what allowed = #[] := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨.inl rfl, _, (Array.append_eq_empty_iff.mp (Array.append_eq_empty_iff.mp h).1).2⟩
    · exact ⟨.inr rfl, _, (Array.append_eq_empty_iff.mp (Array.append_eq_empty_iff.mp h).1).2⟩
  have clean {P : Violation → Prop} : ¬ ∃ v ∈ sharedRules fm header cmds what allowed, P v := by
    simp [hs]
  have hopt : ∀ o ∈ parserOptions, ¬ o <+: components t.text := fun o ho hp =>
    clean (fault_reported ht fun _ _ _ _ => .option ho hp)
  refine ⟨hopt, fun hh => ?_, fun w hw hwa hwt => ?_⟩
  · refine Classical.byContradiction fun hn => ?_
    rw [not_or] at hn
    exact clean (fault_reported ht fun _ _ h1 h2 => .hash hopt hh (hn.1 ∘ h1) (hn.2 ∘ h2))
  · refine Classical.byContradiction fun hn => ?_
    rw [not_or, not_and] at hn
    obtain ⟨r, hr, hrw⟩ : ∃ r ∈ tokenComponentRules, r.tokenComponent = some w := by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨.includeStr, mem_tokenComponentRules_iff.mpr (.inl rfl), rfl⟩
      · exact ⟨.banned w, mem_tokenComponentRules_iff.mpr (.inr ⟨w, hw, rfl⟩), rfl⟩
    exact clean (word_reported ha ht (by simp [componentRulesFor, hr, hrw, hwa]) hrw hwt hn.1 hn.2)

@[no_expose]
def check (c : Context) (allowedImports : List String) (src : String) : IO (Array Violation) :=
  checkReadings c src (pluginRules allowedImports)

@[no_expose]
def checkModel (c : Context) (allowedImports : List String) (src : String) :
    IO (Array Violation) :=
  checkReadings c src (modelRules allowedImports)

end MitosGate.Lint
