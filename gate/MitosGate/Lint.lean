module

public import Lean
public import MitosGate.Imports
import all Init.Prelude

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
  | hash | setOption | includeStr | banned (token : String)
  | bannedAttribute (name : String) | bannedKind (kind : String)
  | modelCommand | modelSection | modelModifier | modelAttribute | modelComputedFields
  deriving BEq, Repr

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
  | .bannedAttribute a => "attribute:" ++ a
  | .bannedKind k => "kind:" ++ k
  | .modelCommand => "model:command"
  | .modelSection => "model:section"
  | .modelModifier => "model:modifier"
  | .modelAttribute => "model:attribute"
  | .modelComputedFields => "model:computed-fields"

def Rule.fixed : List Rule :=
  [ .parse, .parseStop, .parseHeader, .parseLibrary, .parseScope, .parseOpen, .importModule,
    .importPrelude, .importModifier,
    .importComponent, .importRoot, .importSyntax, .hash, .setOption, .includeStr, .modelCommand,
    .modelSection, .modelModifier, .modelAttribute, .modelComputedFields ]

theorem Rule.banned_or_fixed (r : Rule) :
    (∃ t, r = .banned t) ∨ (∃ a, r = .bannedAttribute a) ∨ (∃ k, r = .bannedKind k) ∨
      r ∈ Rule.fixed := by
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

@[no_expose]
partial def tokensOf (fm : FileMap) (stx : Syntax) (acc : Array Token) : Array Token :=
  let push (text : String) : Array Token :=
    let pos := fm.toPosition (stx.getPos?.getD 0)
    acc.push { text, line := pos.line, col := pos.column + 1 }
  match stx with
  | .node _ k args => if isText k then acc else args.foldl (fun a s => tokensOf fm s a) acc
  | .atom _ v => push v
  | .ident _ _ n _ => push (deEscapeIdent n)
  | .missing => acc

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

def importRules (fm : FileMap) (header : Syntax) (allowedImports : List String)
    (strict := true) : Array Violation := Id.run do
  let at_ (stx : Syntax) (rule : Rule) (msg : String) : Violation :=
    let pos := fm.toPosition (stx.getPos?.getD 0)
    { line := pos.line, col := pos.column + 1, rule, msg }
  let mut vs : Array Violation := #[]
  if strict && !isEmptyNode header[0] then
    vs := vs.push <| at_ header[0] .importModule "a `module` header is not allowed"
  if strict && !isEmptyNode header[1] then
    vs := vs.push <| at_ header[1] .importPrelude "`prelude` is not allowed"
  for imp in header[2].getArgs do
    if strict && !(isEmptyNode imp[0] && isEmptyNode imp[1] && isEmptyNode imp[3]) then
      vs := vs.push <| at_ imp .importModifier
        "only a plain `import` is allowed, not `public`, `meta` or `all`"
    match imp[4] with
    | .ident _ _ n _ =>
      match plainComponents n with
      | none =>
        vs := vs.push <| at_ imp[4] .importComponent
          s!"import `{n}` is not allowed: each component of a module name must be a plain identifier"
      | some mod =>
        unless moduleAllowed allowedImports mod do
          vs := vs.push <| at_ imp[4] .importRoot
            s!"import `{n}` is not allowed; imports must lie under {", ".intercalate allowedImports}"
    | stx => vs := vs.push <| at_ imp .importSyntax s!"import of `{stx}` is not allowed"
  return vs

/-! ## The syntax a file is parsed with

Gate 1 parses a judged file with the syntax Lean parses it with: the parsers of the library
modules the file imports, directly or through the core and model files it imports, and the scoped
parsers its `namespace`, `section`, `end`, `open` and `… in` commands turn on. A token table that
differs from Lean's could read a comment or a string where Lean reads code, so each step below
copies what Lean's frontend does. -/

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

/-- The library modules a file with these imports loads, with `Init`. A core or model import is
followed through its source in `sources`. An import that is neither a library module nor in
`sources` adds nothing: the judging workspace holds exactly the core's surface and the models, so
Lean cannot build a file that imports it. -/
def libraryClosure (sources : Array (Name × String)) (imports : Array Name) :
    IO (Except String (Array Name)) := do
  let mut libs : Array Name := #[`Init]
  let mut seen : Array Name := #[]
  let mut queue := imports.toList
  repeat
    match queue with
    | [] => break
    | m :: rest =>
      queue := rest
      if seen.contains m then continue
      seen := seen.push m
      if isLibrary m then
        unless libs.contains m do libs := libs.push m
      else if let some (_, src) := sources.find? (·.1 == m) then
        let (imps, _, msgs) ← Elab.parseImports src
        if msgs.hasErrors then return .error s!"the header of {m}, which it imports, does not parse"
        queue := queue ++ (imps.map (·.module)).toList
  return .ok (libs.qsort (·.toString < ·.toString))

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

/-- The modules `mods` import, with them, as indices into `env`'s module list, in its order. -/
def importClosure (env : Environment) (mods : Array Name) : Array Nat := Id.run do
  let mut want : NameSet := {}
  let mut stack := mods.toList
  repeat
    match stack with
    | [] => break
    | m :: rest =>
      stack := rest
      if want.contains m then continue
      want := want.insert m
      if let some idx := env.getModuleIdx? m then
        if let some d := env.header.moduleData[idx.toNat]? then
          stack := stack ++ (d.imports.map (·.module)).toList
  let names := env.header.moduleNames
  return (Array.range names.size).filter fun i => names[i]?.any want.contains

/-- Lean's own record of the namespaces each module declares. It is private to `Lean.Namespace`,
so it is found among the registered extensions by its name. -/
def namespacesExt? : IO (Option (PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)) := do
  return (← persistentEnvExtensionsRef.get).find? fun e =>
    e.name.componentsRev.head? == some `namespacesExt

/-- What gate 1 needs to parse judged files: the sources of the core and model modules a file may
import, and one environment that holds every library module the judged files load.

Importing modules a second time in one process maps their `.olean` files again, about 2 GB for a
Mathlib tactic's closure, and the memory is not returned. So the libraries are loaded once, and
each file is parsed with the parser and namespace state rebuilt from the module entries of its own
closure, as `importModules` builds it (`Context.envFor`). -/
structure Context where
  private mk ::
  sources : Array (Name × String)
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
files by their paths relative to `core/` and the model files by their paths relative to the
workspace. `judged` are the sources the context will check: the library modules they load, whose
`.olean` file exists, are loaded once, here. -/
@[no_expose]
def Context.new (root : System.FilePath) (files : Array (String × String)) (judged : Array String) :
    IO Context := do
  let sources := files.filterMap fun (rel, txt) => (moduleOfPath rel).map (·, txt)
  let searchPath ← librarySearchPath root
  let mut mods : Array Name := #[]
  for src in judged do
    if let .ok ms ← libraryClosure sources (← headerOf src) then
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
          let idxs := importClosure env mods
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

/-- Load `mods` afresh. Only for `Suite.LintAllowlist`, which checks that `Context.envFor` builds the
same parser state and namespaces. -/
def Context.freshEnv (c : Context) (mods : Array Name) : IO Environment := do
  searchPathRef.set c.searchPath
  unsafe enableInitializersExecution
  importModules (mods.map ({ module := · })) {} (loadExts := true)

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
private partial def applyScope (b : Branch) (cmd : Syntax) : Branch :=
  let k := cmd.getKind
  if k == ``Parser.Command.namespace then addScopes b true cmd[1].getId
  else if k == ``Parser.Command.section then
    if isEmptyNode cmd[2] then addScope b false "" b.scope.ns
    else addScopes b false cmd[2][0].getId
  else if k == ``Parser.Command.end then
    popScopes b (if isEmptyNode cmd[1] then 1 else cmd[1][0].getId.getNumParts)
  else if k == ``Parser.Command.open then openDecl b cmd[1]
  else if k == ``Parser.Command.in then
    let b := addScope b false "" b.scope.ns
    popScopes (applyScope (applyScope b cmd[0]) cmd[2]) 1
  else b

private def scopeKinds : List SyntaxNodeKind :=
  [``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end,
   ``Parser.Command.open, ``Parser.Command.in]

private partial def scopeCommandIn (stx : Syntax) : Option Syntax :=
  stx.getArgs.findSome? fun a => if scopeKinds.contains a.getKind then some a else scopeCommandIn a

/-- A scope command that another command holds, such as `whatsnew in open X`: gate 1 does not
follow it. -/
@[no_expose]
partial def nestedScope? (cmd : Syntax) : Option Syntax :=
  if cmd.isOfKind ``Parser.Command.in then (nestedScope? cmd[0]).orElse fun _ => nestedScope? cmd[2]
  else scopeCommandIn cmd

private partial def openIds (stx : Syntax) (acc : Array Syntax) : Array Syntax :=
  let k := stx.getKind
  let acc :=
    if k == ``Parser.Command.openSimple then acc ++ stx[0].getArgs
    else if k == ``Parser.Command.openScoped then acc ++ stx[1].getArgs
    else if k == ``Parser.Command.openHiding then acc.push stx[0]
    else acc
  stx.getArgs.foldl (fun a s => openIds s a) acc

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
            s!"gate 1 does not follow the scope command `{(tokensOf ictx.fileMap inner #[])[0]?.map (·.text) |>.getD "?"}` inside `{(tokensOf ictx.fileMap cmd #[])[0]?.map (·.text) |>.getD "?"}`; write it as a command of its own"
        let b := { b with cmds := if keepHashExitDropEoi cmd then b.cmds.push cmd else b.cmds }
        if Parser.isTerminalCommand cmd then
          if cmd.isOfKind ``Parser.Command.eoi || cmd.isOfKind ``Parser.Command.exit then
            out := out.push (.done b.cmds)
          else
            let text := ((tokensOf ictx.fileMap cmd #[])[0]?.map (·.text)).getD (toString cmd.getKind)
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
  match ← libraryClosure c.sources (headerImports header) with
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

def runsAsCommand : List String :=
  ["run_cmd", "run_elab", "run_meta",
   "simproc", "builtin_simproc", "dsimproc", "builtin_dsimproc",
   "simproc_decl", "builtin_simproc_decl", "dsimproc_decl", "builtin_dsimproc_decl",
   "cbv_simproc", "builtin_cbv_simproc", "cbv_simproc_decl", "builtin_cbv_simproc_decl",
   "simproc_pattern", "builtin_simproc_pattern", "cbv_simproc_pattern", "builtin_cbv_simproc_pattern",
   "set_library_suggestions", "register_error_explanation", "register_try?_tactic"]

def runsAsAttribute : List String :=
  ["try_suggestion", "sevalproc", "builtin_sevalproc", "library_suggestions",
   "builtin_term_parser", "term_parser", "builtin_command_parser", "command_parser",
   "builtin_prio_parser", "prio_parser", "builtin_attr_parser", "attr_parser",
   "builtin_doElem_parser", "doElem_parser", "builtin_level_parser",
   "builtin_syntax_parser", "stx_parser", "builtin_prec_parser", "prec_parser",
   "builtin_tactic_parser", "tactic_parser", "builtin_structInstFieldDecl_parser",
   "builtin_doElem_control_info", "doElem_control_info",
   "builtin_tactic", "tactic", "builtin_grind_tactic", "grind_tactic",
   "builtin_sym_dsimproc", "sym_dsimproc", "builtin_sym_simproc", "sym_simproc",
   "builtin_sym_discharger", "sym_discharger", "builtin_try_tactic", "try_tactic",
   "builtin_term_elab", "term_elab", "builtin_macro",
   "builtin_command_elab", "command_elab", "builtin_doElem_elab", "doElem_elab",
   "app_unexpander", "app_delab", "delab", "builtin_delab",
   "run_parser_attribute_hooks", "run_builtin_parser_attribute_hooks"]

/-- Library commands, terms and tactics, by a name of their own, that run code the file wrote,
close a goal with `sorry`, or declare what the toolchain's own words above are banned for: syntax,
`initialize` code, elaborators, simprocs or compiler overrides. A library attribute or tactic whose
name is also an ordinary word is in `bannedAttributes` or `bannedKinds` instead. -/
def libraryWords : List String :=
  [ -- evaluate a term the file wrote: `eval%`, Qq's `by_elab` and `run_tac`, Mathlib's
    -- `run_conv` (a `run_tac`), the message of `success_if_fail_with_msg`, the rationals of
    -- `pi_lower_bound` and `pi_upper_bound`, the strings of `from_lrat` and `lrat_proof`, the
    -- decidable propositions `plausible` tests (it then admits the goal), and `test_extern`
    "eval%", "by_elabq", "run_tacq", "run_conv", "success_if_fail_with_msg", "pi_lower_bound",
    "pi_upper_bound", "from_lrat", "lrat_proof", "plausible", "test_extern",
    -- closes the goal with `sorry`
    "calc?",
    -- declare syntax
    "notation3", "name_poly_vars", "name_power_vars", "reduction_notation",
    "lts_transition_notation",
    -- declare compiled code, `initialize` code, elaborators or simprocs
    "compile_inductive", "compile_def", "suppress_compilation",
    "unsuppress_compilation", "register_simp_attr", "register_label_attr", "register_option",
    "register_builtin_option", "register_linter_set", "register_grind_attr",
    "register_sym_simp_attr", "declare_aesop_rule_sets", "declare_aesop_exception",
    "add_aesop_rules", "declare_config_elab", "declare_command_config_elab",
    "declare_core_config_elab", "declare_term_config_elab", "declare_config_elab_legacy",
    "declare_command_config_elab_legacy", "def_eval_config_item", "elab_stx_quot",
    "declare_eval_bin", "declare_eval_bin_bitwise", "declare_eval_bin_bool_pred",
    "declare_sint_simprocs", "declare_uint_simprocs" ]

def banned : List String :=
  [ "sorry", "admit", "axiom", "unsafe", "partial", "noncomputable",
    "implemented_by", "extern", "export", "csimp", "init", "builtin_init", "never_extract",
    "native_decide", "native", "ofReduceBool", "reduceBool", "trustCompiler",
    "notation", "infix", "infixl", "infixr", "prefix", "postfix",
    "macro", "macro_rules", "syntax", "elab", "elab_rules", "declare_syntax_cat",
    "binder_predicate", "scoped", "meta", "initialize", "builtin_initialize",
    "debug", "Lean" ] ++ runsInTerm ++ runsAsCommand ++ runsAsAttribute ++ libraryWords

/-- The words of `banned` that a model may write (#941): a model may mark declarations
`noncomputable`. Plugins keep the ban: no lock pins a plugin, and `noncomputable` would let an
extractor be defined by choice, provable with no code to run. -/
def modelAllowed : List String := ["noncomputable"]

/-- Library attributes that evaluate a declaration the file wrote, when the attribute is applied
or when its tactic runs: Aesop rules (a rule may be a tactic, and the default builder tries that
first), `norm_num`, `positivity` and `gcongr_forward` extensions, tactic analyses, `notation_class`
finders, Inclusion, Bareiss and polynomial extensions; and CSLib's two attributes that declare
notation. Matched on the attribute's first token, so the tactics `aesop`, `norm_num` and
`positivity` stay allowed. -/
def bannedAttributes : List String :=
  [ "aesop", "norm_num", "positivity", "gcongr_forward", "tacticAnalysis", "notation_class",
    "inclusion_ext", "hypothesis_ext", "bareiss_ext", "polynomial_infer_base", "reduction_sys",
    "lts" ]

/-- Library syntax, by kind, whose first token is also an ordinary word: Mathlib's `trace e`
evaluates `e` (on a string literal it evaluates nothing, and `trace "msg"` stays allowed, as Lean's
own `traceMessage` reads it too); `aesop (add r)` can add
a declaration of the file as a tactic rule; `inclusion` and `inclusion?` evaluate the goal with
compiled code; `hint` admits the goal. -/
def bannedKinds : List String :=
  [ "Lean.Parser.Tactic.trace", "Aesop.Frontend.Parser.tactic_clause(Add_)",
    "Inclusion.inclusion", "Inclusion.inclusion?", "Mathlib.Tactic.Hint.hintStx" ]

/-- Every ban, as the rule that reports it. -/
def bannedRules : List Rule :=
  banned.map .banned ++ bannedAttributes.map .bannedAttribute ++ bannedKinds.map .bannedKind

def Rule.tokenComponent : Rule → Option String
  | .includeStr => some (Rule.id .includeStr)
  | .banned t => some t
  | _ => none

def tokenComponentRules : List Rule :=
  (Rule.fixed ++ banned.map Rule.banned).filter (·.tokenComponent.isSome)

def allowedHashCommands : List String := ["#check", "#print"]

/-- The syntax kinds that set an option: the toolchain's `set_option` command, term and tactic,
and `grind`'s. The option's name is the node's second child. -/
def setOptionKinds : List SyntaxNodeKind :=
  [``Parser.Command.set_option, ``Parser.Term.set_option, ``Parser.Tactic.set_option,
   ``Parser.Tactic.Grind.setOption]

/-- Where each token of an option name that a `set_option` sets starts, as line and column. A
plugin or a model may set any option but those `parserOptions` names (the owner, 8 Dec 2026), so
no word ban reads an option's name: an option that turns a check off, such as
`debug.skipKernelTC` or `debug.byAsSorry`, leaves a proof that gate 5 or gate 4 refuses. -/
partial def optionNames (fm : FileMap) (stx : Syntax) (acc : Array (Nat × Nat)) :
    Array (Nat × Nat) :=
  match stx with
  | .node _ k args =>
    let acc :=
      if setOptionKinds.contains k && stx[1].getPos?.isSome then
        (tokensOf fm stx[1] #[]).foldl (fun a t => a.push (t.line, t.col)) acc
      else acc
    args.foldl (fun a s => optionNames fm s a) acc
  | _ => acc

def components (t : String) : List String :=
  (t.splitOn ".").filter (· != "")

/-- The options that change how Lean parses the rest of the file, which gate 1 cannot follow, by
the first words of their names. `doc.verso` and `doc.verso.module` turn on Verso doc comments, and
Lean elaborates the `lean` code blocks of one as commands while gate 1 reads a doc comment as
text, so a `#eval` there would run unseen. `internal.parseQuotWithCurrentStage` makes Lean's
parser interpret the parsers it runs inside a syntax quotation. Any token that names one is
rejected, whichever command sets it: `set_option`, `grind`'s, or Mathlib's `sudo set_option`. -/
def parserOptions : List (List String) := [["doc", "verso"], ["internal", "parseQuotWithCurrentStage"]]

/-- The bans on tokens. A token that names an option of `parserOptions` is rejected; any other
token that starts at a position of `optionTokens` is part of an option's name (`optionNames`),
which no word ban reads. -/
def tokenRules (toks : Array Token) (what := "plugins") (allowed : List String := [])
    (optionTokens : Array (Nat × Nat) := #[]) : Array Violation := Id.run do
  let componentRules := tokenComponentRules.filter (·.tokenComponent.all (!allowed.contains ·))
  let mut vs : Array Violation := #[]
  for t in toks do
    if parserOptions.any (·.isPrefixOf (components t.text)) then
      vs := vs.push { line := t.line, col := t.col, rule := .setOption,
                      msg := s!"`{t.text}` names an option that changes how Lean parses the file, which gate 1 cannot follow, so it may not be set" }
    else if optionTokens.contains (t.line, t.col) then continue
    else if t.text.startsWith "#" then
      unless allowedHashCommands.contains t.text do
        vs := vs.push { line := t.line, col := t.col, rule := .hash,
                        msg := s!"command `{t.text}` is not allowed" }
    else
      for c in components t.text do
        if let some rule := componentRules.find? (fun r =>
            r.tokenComponent == some c || r.tokenComponent.map (· ++ "%") == some c) then
          vs := vs.push { line := t.line, col := t.col, rule,
                          msg := s!"`{c}` is not allowed in {what}" }
        else if c.endsWith "_parser" then
          vs := vs.push { line := t.line, col := t.col, rule := .banned c,
                          msg := s!"`{c}` is not allowed in {what}" }
  return vs

private def kindName (k : SyntaxNodeKind) : String :=
  match k with
  | .str _ s => s
  | _ => k.toString

private def listed (ks : List SyntaxNodeKind) : String :=
  ", ".intercalate (ks.map kindName)

private def at_ (fm : FileMap) (stx : Syntax) (rule : Rule) (msg : String) : Violation :=
  let pos := fm.toPosition (stx.getPos?.getD 0)
  { line := pos.line, col := pos.column + 1, rule, msg }

private def headText (fm : FileMap) (stx : Syntax) : String :=
  ((tokensOf fm stx #[])[0]?.map (·.text)).getD "?"

private def byKind? {α : Type} (all : List α) (kind : α → SyntaxNodeKind) (k : SyntaxNodeKind) :
    Option α :=
  all.find? fun a => kind a == k

private theorem byKind?_none_of_ne {α : Type} (all : List α) (kind : α → SyntaxNodeKind)
    (k : SyntaxNodeKind) (h : ∀ a, kind a ≠ k) : byKind? all kind k = none := by
  rw [byKind?, List.find?_eq_none]
  intro a _
  rw [Bool.not_eq_true, beq_eq_false_iff_ne]
  exact h a

private inductive ModelCommand
  | moduleDoc | «namespace» | «section» | «end» | «open» | declaration | «deriving»
  | «variable» | «universe» | «mutual» | setOption
  deriving DecidableEq

private def ModelCommand.kind : ModelCommand → SyntaxNodeKind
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

private def ModelCommand.all : List ModelCommand :=
  [.moduleDoc, .«namespace», .«section», .«end», .«open», .declaration, .«deriving», .«variable»,
   .«universe», .«mutual», .setOption]

private theorem ModelCommand.byKind_kind (c : ModelCommand) :
    byKind? ModelCommand.all ModelCommand.kind c.kind = some c := by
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

private def ModelCommand.admit (fm : FileMap) : ModelCommand → Syntax → Array Violation
  | .moduleDoc, _ => #[]
  | .«namespace», _ => #[]
  | .«section», cmd =>
    if cmd[0].getArgs.all fun m => isEmptyNode m || m[0].isToken "noncomputable" then #[]
    else #[at_ fm cmd .modelSection
      s!"`{headText fm cmd} … section` is not allowed in models; only `section`, `noncomputable section` or a named one, with no `@[expose]`, `public` or `meta`"]
  | .«end», _ => #[]
  | .«open», _ => #[]
  | .declaration, cmd => declarationRules fm cmd
  | .«deriving», _ => #[]
  | .«variable», cmd =>
    if modifierAllowed cmd[0] then #[]
    else #[at_ fm cmd .modelModifier "`variable` may have no modifier but `private` in models"]
  | .«universe», _ => #[]
  | .«mutual», cmd =>
    cmd[1].getArgs.foldl (init := (#[] : Array Violation)) fun vs d =>
      if d.isOfKind ``Parser.Command.declaration then vs ++ declarationRules fm d
      else vs.push <| at_ fm d .modelCommand
        s!"command `{headText fm d}` ({kindName d.getKind}) is not allowed in a model's `mutual` block, which may hold only declarations"
  | .setOption, _ => #[]

/-- The attributes a model may use. Lean runs the attribute that the last component of its syntax
kind names, or for `Parser.Attr.simple` the one its identifier names, so a kind and that name fix
the attribute. The list is closed because an attribute may evaluate the declaration it tags, as
`@[inductive_elab]` does, and `banned` names only those found so far (#461). -/
private inductive ModelAttribute
  | simp | «instance» | ext | reducible
  deriving DecidableEq

private def ModelAttribute.kind : ModelAttribute → SyntaxNodeKind
  | .simp => ``Parser.Attr.simp
  | .«instance» => ``Parser.Attr.instance
  | .ext => ``Parser.Attr.ext
  | .reducible => ``Parser.Attr.simple

private def ModelAttribute.simpleName : ModelAttribute → Option Name
  | .reducible => some `reducible
  | _ => none

private def ModelAttribute.all : List ModelAttribute := [.simp, .«instance», .ext, .reducible]

/-- `Parser.Attr.simple` is the kind of `implemented_by`, `inline`, `csimp` and the rest, so an arm
of that kind must name its attribute, or it would admit them all. -/
private theorem ModelAttribute.simple_named (a : ModelAttribute)
    (h : a.kind = ``Parser.Attr.simple) : a.simpleName.isSome := by
  cases a <;> first | rfl | exact absurd h (by decide)

private def ModelAttribute.admit (attr : Syntax) (a : ModelAttribute) : Bool :=
  attr.getKind == a.kind && a.simpleName.all (attr[0].getId == ·)

private def commandKinds : String := listed (ModelCommand.all.map ModelCommand.kind)

private def attributeNames : String :=
  ", ".intercalate <| ModelAttribute.all.map fun a =>
    (a.simpleName.map toString).getD (kindName a.kind)

private def rejectCommand (fm : FileMap) (cmd : Syntax) : Array Violation :=
  let k := cmd.getKind
  #[at_ fm cmd .modelCommand
    s!"command `{headText fm cmd}` ({kindName k}) is not allowed in models; they may contain only {commandKinds}, each also after `set_option … in`"]

private def topRules (fm : FileMap) (cmd : Syntax) : Array Violation :=
  match byKind? ModelCommand.all ModelCommand.kind cmd.getKind with
  | none => rejectCommand fm cmd
  | some c => ModelCommand.admit fm c cmd

private theorem topRules_other (fm : FileMap) (cmd : Syntax)
    (h : ∀ c : ModelCommand, c.kind ≠ cmd.getKind) :
    (topRules fm cmd).map (·.rule) = #[.modelCommand] := by
  have hnone := byKind?_none_of_ne ModelCommand.all ModelCommand.kind cmd.getKind h
  simp only [topRules, hnone, rejectCommand, Array.map_singleton]
  rfl

private partial def nestedRules (fm : FileMap) (stx : Syntax) (vs : Array Violation) :
    Array Violation :=
  match stx with
  | .node _ k args =>
    let vs :=
      if k == ``Parser.Term.attrInstance && !ModelAttribute.all.any (·.admit stx[1]) then
        vs.push <| at_ fm stx[1] .modelAttribute
          s!"attribute `{headText fm stx[1]}` is not allowed in models; they may use only {attributeNames}"
      else if k == ``Parser.Command.computedFields then
        vs.push <| at_ fm stx .modelComputedFields
          "computed fields (`with`) are not allowed in models"
      else vs
    args.foldl (fun a s => nestedRules fm s a) vs
  | _ => vs

/-- The command that `set_option … in` prefixes, under every such prefix: a model may set any
option for one command it may write. -/
private partial def underSetOption (cmd : Syntax) : Syntax :=
  if cmd.isOfKind ``Parser.Command.in && cmd[0].isOfKind ``Parser.Command.set_option then
    underSetOption cmd[2]
  else cmd

private partial def commandRules (fm : FileMap) (cmds : Array Syntax) : Array Violation := Id.run do
  let mut vs : Array Violation := #[]
  for cmd in cmds do
    for v in topRules fm (underSetOption cmd) do
      vs := vs.push v
  return cmds.foldl (fun a c => nestedRules fm c a) vs

/-- Mathlib's `trace e` on a string literal: `trace "msg"` parses both as Lean's
`traceMessage` and as Mathlib's `trace`, and evaluating a literal runs no code of the file. -/
private def evaluatesOnlyALiteral (k : SyntaxNodeKind) (stx : Syntax) : Bool :=
  k == `Lean.Parser.Tactic.trace && stx[1].isOfKind strLitKind

/-- The bans on attributes and syntax kinds, anywhere in a command. -/
private partial def syntaxRules (fm : FileMap) (what : String) (stx : Syntax)
    (vs : Array Violation) : Array Violation :=
  match stx with
  | .node _ k args =>
    let vs :=
      if k == ``Parser.Term.attrInstance then
        let a := headText fm stx[1]
        if bannedAttributes.contains a then
          vs.push <| at_ fm stx[1] (.bannedAttribute a) s!"attribute `{a}` is not allowed in {what}"
        else vs
      else vs
    let name := k.toString (escape := false)
    let vs :=
      if bannedKinds.contains name && !evaluatesOnlyALiteral k stx then
        vs.push <| at_ fm stx (.bannedKind name) s!"`{headText fm stx}` ({kindName k}) is not allowed in {what}"
      else vs
    args.foldl (fun a s => syntaxRules fm what s a) vs
  | _ => vs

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
  tokenRules (allTokens fm header cmds) what allowed
      (cmds.foldl (fun a cmd => optionNames fm cmd a) #[]) ++
    cmds.foldl (fun a cmd => syntaxRules fm what cmd a) #[]

@[no_expose]
def check (c : Context) (allowedImports : List String) (src : String) : IO (Array Violation) :=
  checkReadings c src fun fm header cmds =>
    importRules fm header allowedImports ++ sharedRules fm header cmds "plugins" []

@[no_expose]
def checkModel (c : Context) (allowedImports : List String) (src : String) :
    IO (Array Violation) :=
  checkReadings c src fun fm header cmds =>
    importRules fm header allowedImports ++ sharedRules fm header cmds "models" modelAllowed ++
      commandRules fm cmds

end MitosGate.Lint
