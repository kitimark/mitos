import Project
import Cli.Registered.Needs

/-!
# What can act in a source that does not name it

An attribute, a command, a `deriving` handler or an `initialize` puts a name into an extension, and something that runs later finds it there. This reads the entries of all
extensions in one way, also those of a library: an entry ties the names that it has in it to each other. What follows from the ties is in `Cli/Registered/Needs.lean`,
with a proof.
-/

set_option autoImplicit false

open Lean Registered

/-- The extensions of Lean itself. They are there before anything is imported. -/
initialize ofLean : NameSet ← return (← persistentEnvExtensionsRef.get).foldl (fun s e => s.insert e.name) {}

/-- Extensions that only say something of a name that is already in hand: where it stands, how it is compiled, or what it is. An extension that is not here counts as one
where something finds a name. What the compiler keeps says `Run.lean`, and what a syntax is says `Parse.lean`. -/
def speaksOf (ext : Name) : Bool :=
  let last := lastOf ext
  last == "moduleSummary" || (`Lean.Compiler.LCNF).isPrefixOf (plain ext) && last != "passManagerExt" || (`Lean.IR).isPrefixOf ext ||
  (`Lean.PrettyPrinter).isPrefixOf ext && (last.startsWith "parenthesizer" || last.startsWith "formatter" || last.startsWith "mkCombinator") ||
  ["declRangeExt", "exportedAxiomsExt", "modPkgExt", "deprecatedModuleExt", "extraModUses", "indirectModUseExt", "isExtraRevModUseExt", "metaExt", "reducibilityCore", "reducibilityExtra",
    "namespacesExt", "parserExtension", "inlineAttrs", "protectedExt", "auxRecExt", "sparseCasesOnExt", "sparseCasesOnInfoExt", "noConfusionExt", "completionBlackListExt", "structureExt",
    "projectionFnInfoExt", "extension", "classExtension", "recExt", "docStringExt", "versoDocStringExt", "versoModuleDocExt", "moduleDocExt", "inheritDocStringExt", "lintLogExt", "structuralRecArgPosExt",
    "eqnInfoExt", "noncomputableExt", "elabAsElim", "regularInitAttr", "builtinInitAttr", "externAttr", "exportAttr", "implementedByAttr", "defeqAttr", "backwardDefeqAttr",
    "computedFieldAttr", "methodSpecsAttr", "ppNoDotAttr", "neverExtractAttr", "matchPatternAttr", "coeDeclAttr", "cbvOpaqueExt", "deprecatedAttr", "privateConstKindsExt",
    "declMetaExt", "nospecializeAttr", "specializeAttr", "weakSpecializeAttr", "elabWithoutExpectedTypeAttr", "noFallbackAttr", "incrementalAttr", "unboxAttr", "taggedReturnAttr", "eqnOptionsExt",
    "funIndInfoExt", "matcherLikeExt", "congrKindsExt", "globalInstanceExtension", "ppUsingAnonymousConstructorAttr", "auxParentProjInfoExt", "symbolFrequency", "sineQueNon", "symbolPrioExt",
    "knownTacticTagExt", "tacticAlternativeExt", "tacticDocExtExt", "tacticNameExt", "tacticTagExt", "recommendedSpellingByNameExt", "recommendedSpellingExt", "errorExplanationExt", "deprecatedSyntaxExt",
    "deprecatedSyntaxReplacementExt", "deprecatedArgExt", "userRpcProcedures", "moduleRegistry", "panelWidgetsExt", "cmdCodeActionExt", "holeCodeActionExt", "codeActionProviderExt", "envLinterSnapshotExt",
    "codeQualityLogExt", "packageCheckExt", "builtinNolintAttr", "muteExt", "skipExt", "skipSuffixExt", "triggerDenyListExt", "moduleDenyListExt", "nameDenyListExt", "typePrefixDenyListExt"].contains last

/-- What a type gives in the end, and what that is behind each definition such as `Macro`. -/
partial def headsOf (env : Environment) (type : Expr) (fuel : Nat := 12) : List Name :=
  match type with
  | .forallE _ _ b _ | .lam _ _ b _ | .mdata _ b => headsOf env b fuel
  | _ => match type.getAppFn.constName?, fuel with
    | some n, fuel + 1 => n :: match env.find? n with
      | some (.defnInfo v) => headsOf env v.value fuel
      | _ => []
    | n, _ => n.toList

/-- Whether Lean runs a value of this type and never puts it into a term, as a macro, a tactic or a `simproc`. -/
def isProgram (env : Environment) (type : Expr) : Bool :=
  let isOfLean (n : Name) : Bool := (env.getModuleIdxFor? n).any fun i => (env.header.moduleNames.getD i .anonymous).getRoot == `Lean
  (headsOf env type).any fun n => isOfLean n || [``ParserDescr, ``TrailingParserDescr, ``IO, ``ST, ``EIO, ``BaseIO, ``MacroM, ``Macro].contains n

/-- One name that an entry has, and what has to be there before it acts. -/
structure Entry where
  name : Name
  file : Nat
  /-- One of these lists is enough. -/
  needs : List (List Name)
  /-- One of these syntaxes, or one of these words in a source, makes it act too. -/
  kinds : List Name := []
  words : List String := []
  /-- The classes that a deriving handler is registered with, as far as the code says them. -/
  classes : List Name := []
  isProof : Bool := false
  /-- The finished declaration does not say that it acted. -/
  silent : Bool
  /-- Only a proof by a tactic takes it. -/
  byTactic : Bool := false
  /-- It is one of those for which Lean writes down the module if it took one. -/
  recorded : Bool := false
  /-- The extension is not one of Lean, so only code that is not Lean's finds it. -/
  foreign : Bool := false
  ext : Name
  /-- It is a part that Lean made, such as `Foo._sizeOf_inst`, and not the name itself. -/
  isPart : Bool := false

structure Registry where
  acts : Acts := {}
  /-- What acts in a source whatever it says. It is found once for the whole project, so it can be more than one file can import, and never less. -/
  before : Thunk (Derive.State Fact) := .mk fun _ => ⟨∅, [], ∅⟩
  always : Thunk (List Name) := .mk fun _ => []
  entries : Array Entry := #[]
  /-- Those that leave no trace and that no syntax asks for, so each declaration has to look at them. -/
  quiet : Array Entry := #[]
  /-- By the file that has the entry. -/
  byFile : Std.HashMap Nat (Array Entry) := {}
  byKind : Std.HashMap Name (Array Entry) := {}
  byWord : Std.HashMap String (Array Entry) := {}
  /-- Functions with a tactic as the default of an argument. -/
  auto : Std.HashSet Name := {}
  /-- Syntaxes of Lean for which a library has a program too. -/
  taken : NameSet := {}
  /-- Syntaxes of the project whose program looks through all declarations, and those whose program runs code that it found, such as an instance. -/
  searching : Std.HashSet Name := {}
  /-- Declarations of the project whose code gets to all declarations. -/
  looking : Std.HashSet Name := {}
  evaluating : Std.HashSet Name := {}
  /-- Instances, and whether each is a coercion. -/
  instances : Std.HashMap Name Bool := {}
  /-- The class of each instance. -/
  classOf : Std.HashMap Name Name := {}
  /-- The classes that an instance asks for and that its value does not have. Nothing is left of what was taken for them. -/
  spare : Std.HashMap Name (List Name) := {}
  /-- Theorems that hold by `rfl`, also those that `simp` only takes so with an option. -/
  byRfl : NameSet := {}
  /-- By the name of an attribute of the project, what registers it. Lean has each name once. -/
  attributes : Std.HashMap Name (List Name) := {}
  /-- See `Project.defaults`. -/
  defaults : Thunk NameSet := .pure {}
  /-- Syntaxes of the project for which an elaborator can run, which can do anything, and those that can come to a tactic. A macro only writes other syntax. -/
  computing : Std.HashSet Name := {}
  proving : Std.HashSet Name := {}
  /-- For each name, the names and the syntaxes that it has as data, such as the quotes of a macro. -/
  quotes : Std.HashMap Name (List Name) := {}
  /-- Texts in a program that are names of the project. -/
  texts : Std.HashMap Name (List Name) := {}

/-- The names that act, of what is known. -/
def actsIn (known : Std.HashSet Fact) : List Name := known.toList.filterMap fun | .act n => some n | _ => none

/-- What is known in a source that gets to the names `start`, and where `more` acts, without what `before` has. Together they are all (`Acts.mem_also`). -/
def Registry.also (r : Registry) (start more : List Name) : Std.HashSet Fact := r.acts.also (fun _ => true) (fun _ => true) r.before.get start more

/-- The names that stand in a value as data: `` `f ``, and each name in a quote. The second part has the texts. -/
def dataIn (value : Expr) : List Name × List String := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut todo := [value]
  let mut out := []
  let mut texts := []
  while !todo.isEmpty do
    let e :: rest := todo | break
    todo := rest
    if seen.contains e then continue
    if e.isApp || e.isLambda || e.isLet then seen := seen.insert e
    match e with
    | .app f a =>
      if let some n := e.name? then out := n :: out else todo := f :: a :: todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .letE _ t v b _ => todo := t :: v :: b :: todo
    | .mdata _ b | .proj _ _ b => todo := b :: todo
    | .lit (.strVal s) => texts := s :: texts
    | _ => pure ()
  return (out, texts)

def hasNames (value : Expr) : Bool := (value.find? fun e => match e with
  | .const (.str (.str (.str .anonymous "Lean") "Name") _) _ => true
  | _ => false).isSome

/-- The arguments of a class that a goal has to give. Lean looks for an instance also if another one is not known. -/
def inputsOf (type : Expr) (outs : Array Nat) : List Nat := Id.run do
  let mut (t, i, out) := (type, 0, [])
  while t.isForall do
    unless outs.contains i || t.bindingDomain!.isOutParam || t.bindingDomain!.isSemiOutParam || t.bindingInfo!.isInstImplicit do out := i :: out
    (t, i) := (t.bindingBody!, i + 1)
  return out

/-- The class of an instance, and the constants in the arguments that a goal has to give. -/
def goalOf (env : Environment) (type : Expr) : Option (Name × List Name) := do
  let mut t := type
  while t.isForall do t := t.bindingBody!
  let c ← t.getAppFn.constName?
  let info ← env.find? c
  let args := t.getAppArgs
  return (c, c :: (inputsOf info.type ((getOutParamPositions? env c).getD #[])).flatMap fun i => ((args[i]?).map (·.getUsedConstants.toList)).getD [])

/-- The classes whose instances Lean always unfolds. -/
def coercions : List Name := [``Coe, ``CoeTC, ``CoeOut, ``CoeOTC, ``CoeHead, ``CoeHTC, ``CoeTail, ``CoeHTCT, ``CoeDep, ``CoeT, ``CoeFun, ``CoeSort, ``MonadLift, ``MonadLiftT]

/-- The theorems that hold by `rfl`. `simp` writes nothing down of them. The second part has those that it only takes with an option. -/
def byRfl (data : ModuleData) : NameSet × NameSet :=
  let set (ns : Array Name) : NameSet := ns.foldl (·.insert ·) {}
  (set (entries Name defeqAttr.ext.name data), set (entries Name `Lean.backwardDefeqAttr data))

/-- What one file puts into extensions. -/
def Project.entriesOf (p : Project) (m : Source) (rfls weak : NameSet) (useWeak : Bool) : Array Entry := Id.run do
  let env := m.env
  -- Without this check of Lean, an instance can ask for another one before its type is known.
  let anyOrder := (m.text.splitOn "checkSynthOrder").length > 1
  let mut out := #[]
  for (ext, xs) in m.data.entries do
    if xs.isEmpty || speaksOf ext then continue
    for x in xs do
      let s := Peek.seen x
      let names := s.names.toList
      let (here, rest) := names.partition p.own
      let (kinds, rest) := rest.partition m.isKind
      let kinds := kinds ++ here.filter m.isKind
      let (library, rest) := rest.partition fun n => (m.find? n).isSome
      -- A scoped entry has its namespace too, and that is no word that makes it act.
      let words := (rest.filter fun n => !n.hasMacroScopes && !n.isAnonymous && !env.isNamespace n).map lastOf
      let ours (ns : List Name) : List Name := ((ns.filter p.own).map p.owner).eraseDups
      let foreign := !ofLean.contains ext
      let states (c : Name) : Bool := (m.find? c).any fun info => let said := info.type.getUsedConstants; here.all fun n => n == c || said.contains n
      -- A theorem or an instance has all others of its entry in what it says. Then it is the one that is registered, and they are its pattern.
      let stated := if foreign && here.length < 2 && s.keys.isEmpty then [] else here.filter states
      let open_ := here.filter (!s.keys.contains ·)
      for c in if !stated.isEmpty then stated else if open_.isEmpty then here else open_ do
        -- A command can keep a syntax under a name of its own. Who writes the name runs what is behind the syntax.
        if kinds.contains c then
          unless words.isEmpty do out := out.push { name := p.owner c, file := m.i, needs := [], words, silent := true, ext }
          continue
        let some info := m.find? c | continue
        let others := here.filter (· != c)
        let pattern := !s.keys.isEmpty || stated.contains c
        let isInstance := ext == Meta.instanceExtension.ext.name
        let needs := if !kinds.isEmpty then [] else
          if isInstance then (if anyOrder then [[]] else [((goalOf env info.type).map fun (_, ns) => ours ns).getD []])
          -- Lean puts it in place of the first one, and only who has that one runs it.
          else if ext == Compiler.CSimp.ext.ext.name then others.map (ours [·])
          -- What Lean makes for a type, such as `Foo.mk.injEq`, is a part of it. So a type can need itself.
          else if !s.keys.isEmpty then [ours (s.keys.toList.filter (· != c))]
          -- A type is its own pattern.
          else if pattern then [ours (if info matches .inductInfo _ | .ctorInfo _ then here else others)]
          else if library.isEmpty && (!others.isEmpty || !words.isEmpty) then others.map (ours [·])
          else [[]]
        let isProof := info matches .thmInfo _ | .axiomInfo _
        -- `grind` and `ext` write down what they take.
        let isRfl := (rfls.contains c || useWeak && weak.contains c) && ![Meta.Ext.extExtension.ext.name, Meta.Grind.grindExt.ext.name, Meta.Rfl.reflExt.ext.name].contains ext
        let program := (info matches .defnInfo _ | .opaqueInfo _) && isProgram env info.type
        -- A set of theorems that a project makes for `simp` is no extension of Lean, and what it has is taken as from one.
        let silent := !isInstance && if isProof then (if pattern then isRfl else foreign) else program || foreign && !pattern || ext == `Lean.Meta.unificationHintExtension
        out := out.push { name := p.owner c, file := m.i, needs, kinds, words, silent, ext, isProof, isPart := p.owner c != c
                          recorded := isProof && pattern || (headsOf env info.type 0).any [``Meta.Simp.Simproc, ``Meta.Simp.DSimproc].contains
                          byTactic := isProof && pattern || program && ((headsOf env info.type 0).any fun h => (lastOf h).endsWith "improc"), foreign := foreign && !pattern }
  return out

/-- The tactic of a default, such as `f._auto_1`. -/
def isDefault : Name → Bool
  | .str p x => x.startsWith "_auto" || isDefault p
  | .num p _ => isDefault p
  | .anonymous => false

def derivesBy : Name := ``Elab.registerDerivingHandler

/-- What gives all declarations, and what of Lean looks through them for its caller. -/
def goesThrough (n : Name) : Bool := [``Environment.constants, ``EnvironmentHeader.moduleData].contains n ||
  [`Lean.LibrarySuggestions, `Lean.Meta.LibrarySearch, `Lean.Meta.LazyDiscrTree, `Lean.Linter.EnvLinter].any (·.isPrefixOf n)

/-- What of Lean runs code that somebody else wrote. A term does not show it. -/
def evaluates (n : Name) : Bool := (`Lean).isPrefixOf n && ["evalConst", "evalConstCheck", "evalExpr", "evalExpr'", "evalDecl", "evalTerm"].contains (lastOf n)

def isOfLean (m : Name) : Bool := [`Init, `Std, `Lean, `Lake].contains m.getRoot

/-- The syntaxes of Lean that a library has a program for. -/
def Project.taken (p : Project) : NameSet := Id.run do
  let mine := Std.HashSet.ofArray (p.mods.map (·.name))
  let mut (out, seen) := (({} : NameSet), (∅ : Std.HashSet Name))
  for m in p.mods do for (x, data) in m.env.header.moduleNames.zip m.env.header.moduleData do
    if isOfLean x || mine.contains x || seen.contains x then continue
    seen := seen.insert x
    for (ext, xs) in data.entries do
      if (lastOf ext).endsWith "Attribute" && !speaksOf ext then for e in xs do
        for n in (Peek.seen e).names do if (`Lean).isPrefixOf n then out := out.insert n
  return out

/-- The classes that an instance asks for and that its value does not use, as `Tag` in `instance [Tag α] : Coe α String := ⟨fun _ => "a"⟩`. -/
def spareIn (type value : Expr) : List Name := Id.run do
  let mut (t, v, out) := (type, value, [])
  while t.isForall do
    let .lam _ _ body _ := v | break
    if t.bindingInfo!.isInstImplicit && !body.hasLooseBVar 0 then
      let mut c := t.bindingDomain!
      while c.isForall do c := c.bindingBody!
      out := c.getAppFn.constName?.toList ++ out
    (t, v) := (t.bindingBody!, body)
  return out

/-- Names that a syntax can add and nobody writes at that place: the default of a field or of an argument. -/
def Project.defaults (p : Project) : NameSet := Id.run do
  let mut out := {}
  for m in p.mods do for c in m.data.constants do
    if isDefault c.name || lastOf c.name == "_default" then for n in constantsOf c do out := out.insert n
    let mut t := c.type
    while t.isForall do
      if t.bindingDomain!.isAppOf ``optParam || t.bindingDomain!.isAppOf ``autoParam then for n in t.bindingDomain!.getUsedConstants do out := out.insert n
      t := t.bindingBody!
  return out

/-- What one file adds to the registry. -/
structure Share where
  entries : Array Entry := #[]
  runs : List Name := []
  has : List (Name × List Name) := []
  quotes : List (Name × List Name) := []
  texts : List (Name × List Name) := []
  /-- The class of each instance. -/
  classes : List (Name × Name) := []
  /-- A class that has another one as its parent, and that parent. -/
  parents : List (Name × Name) := []
  spare : List (Name × List Name) := []
  searches : List Name := []
  evaluates : List Name := []
  attributes : List (Name × List Name) := []
  auto : List Name := []
  parts : List (Name × Name) := []

/-- A field, a constructor and a helper such as `f.go`, each with the declaration that it is written in. It acts where that one is. -/
def Project.partsIn (p : Project) (m : Source) : List (Name × Name) :=
  m.spans.toList.filterMap fun (n, s) =>
    let q := p.owner n.getPrefix
    match m.spans[q]? with
    | some o => if p.known.contains n && q != n && !s.range.pos.lt o.range.pos && !o.range.endPos.lt s.range.endPos then some (n, q) else none
    | none => none

def hasAuto (type : Expr) : Bool := (type.find? (·.isConstOf ``autoParam)).isSome

def Project.share (p : Project) (m : Source) (rfls weak : NameSet) (useWeak : Bool) : Share := Id.run do
  let mut s : Share := { entries := p.entriesOf m rfls weak useWeak }
  for c in m.data.constants do
    let n := p.owner c.name
    let program := isProgram m.env c.type
    if program then s := { s with runs := n :: s.runs }
    if (m.env.getProjectionFnInfo? c.name).isSome then
      if let some (cls, _) := goalOf m.env c.type then if isClass m.env cls then s := { s with parents := (c.name.getPrefix, cls) :: s.parents }
    if hasAuto c.type then s := { s with auto := c.name :: s.auto }
    let isProof := c matches .thmInfo _
    let uses := if isProof then c.type.getUsedConstants.toList else constantsOf c
    let ours := ((uses.filter p.own).map p.owner).eraseDups.filter (· != n)
    unless ours.isEmpty do s := { s with has := (n, ours) :: s.has }
    -- `toExpr` of a value gives a term with its type, and `quote` a syntax.
    if (headsOf m.env c.type 0).any fun h => h == ``ToExpr || h == ``Quote then
      s := { s with quotes := (n, (c.type.getUsedConstants.toList.filter p.own).map p.owner) :: s.quotes }
    if isProof then continue
    if uses.any goesThrough then s := { s with searches := n :: s.searches }
    if uses.any evaluates then s := { s with evaluates := n :: s.evaluates }
    let some value := c.value? (allowOpaque := true) | continue
    unless hasNames value do continue
    let (data, texts) := dataIn value
    -- The tactic of a default has its names as they are written.
    let loose := if isDefault c.name then data.flatMap fun x => (p.byLast.getD (lastOf x) []).filter (p.can m.i) else []
    let ns := (((data.filter fun x => p.own x || m.isKind x).map fun x => if p.own x then p.owner x else x) ++ loose).eraseDups.filter (· != n)
    unless ns.isEmpty do s := { s with quotes := (n, ns) :: s.quotes }
    if program then
      -- A quote has each name as a text too.
      let named := (texts.map (·.toName)).filter fun x => p.own x && !x.isAnonymous && x != n && !data.contains x
      unless named.isEmpty do s := { s with texts := (n, named) :: s.texts }
    -- `initialize registerBuiltinAttribute { name := `mine, … }`, and `registerTagAttribute` and the like.
    if uses.any fun x => (`Lean).isPrefixOf x && (let l := lastOf x; l.startsWith "register" && (l.endsWith "Attribute" || l.endsWith "Attr" || l.endsWith "AttributeImpl")) then
      s := { s with attributes := (data.map (·.eraseMacroScopes)).eraseDups.map (·, [p.owner n]) ++ s.attributes }
    if uses.contains derivesBy then
      -- It acts for each type that derives one of the classes that it names.
      s := { s with entries := s.entries.push { name := n, file := m.i, needs := ((data.filter p.own).map fun x => [p.owner x]), kinds := [], silent := true, ext := derivesBy
                                                words := (data.filter fun x => !p.own x).map lastOf, classes := data.eraseDups.filter (isClass m.env ·) } }
  for (n, outer) in p.partsIn m do s := { s with parts := (n, outer) :: s.parts }
  for e in s.entries do
    -- Those that Lean makes for each type are a part of the type.
    if e.ext == Meta.instanceExtension.ext.name && !e.isPart then
      let c := (((m.find? e.name).bind fun i => goalOf m.env i.type).map (·.1)).getD .anonymous
      s := { s with classes := (e.name, c) :: s.classes }
      if let some i := m.find? e.name then if let some v := i.value? (allowOpaque := true) then
        let spare := spareIn i.type v
        unless spare.isEmpty do s := { s with spare := (e.name, spare) :: s.spare }
  return { s with has := together s.has, quotes := together s.quotes, texts := together s.texts }
where
  together (l : List (Name × List Name)) : List (Name × List Name) :=
    ((l.foldl (fun h (n, ns) => h.alter n fun l => some ((l.getD ∅).insertMany ns)) (∅ : Std.HashMap Name (Std.HashSet Name))).toList).map fun (n, ns) => (n, ns.toList)

/-- Everything that is registered in the files of a project. `useWeak` says for each file whether it sets the option that lets `simp` take more theorems silently. -/
def Project.registry (p : Project) (useWeak : Nat → Bool) : Registry := Id.run do
  let sets := p.mods.map fun m => byRfl m.data
  let rfls := sets.foldl (fun s (a, _) => a.foldl (·.insert ·) s) ({} : NameSet)
  let weak := sets.foldl (fun s (_, b) => b.foldl (·.insert ·) s) ({} : NameSet)
  let anyWeak := p.mods.any fun m => useWeak m.i
  let shares := (p.mods.map fun m => Task.spawn fun _ => p.share m rfls weak anyWeak).map (·.get)
  let gather (f : Share → List (Name × List Name)) : Std.HashMap Name (List Name) :=
    shares.foldl (init := ∅) fun h s => (f s).foldl (fun h (n, ns) => h.alter n fun l => some (match l with | none => ns | some l => ns ++ l)) h
  let has := gather (·.has)
  let mut r : Registry := { attributes := gather (·.attributes), quotes := gather (·.quotes), texts := gather (·.texts), taken := p.taken }
  let mut needs : Std.HashMap Name (Std.HashSet (List Name)) := ∅
  for (s, i) in shares.zipIdx do
    r := { r with entries := r.entries ++ s.entries, byFile := r.byFile.insert i s.entries }
    for e in s.entries do
      unless e.needs.isEmpty do needs := needs.alter e.name fun l => some ((l.getD ∅).insertMany e.needs)
      for k in e.kinds do r := { r with byKind := r.byKind.alter k fun l => some ((l.getD #[]).push e) }
      for w in e.words do r := { r with byWord := r.byWord.alter w fun l => some ((l.getD #[]).push e) }
      if e.silent && e.kinds.isEmpty then r := { r with quiet := r.quiet.push e }
  for s in shares do for (n, outer) in s.parts do needs := needs.alter n fun l => some ((l.getD ∅).insert [outer])
  -- `class A extends Coe B C` has the coercion in its instances.
  let classes := shares.toList.flatMap (·.classes)
  let parents := shares.toList.flatMap (·.parents)
  let mut coes : Std.HashSet Name := .ofList coercions
  let mut more := true
  while more do
    more := false
    for (n, c) in parents do if coes.contains c && !coes.contains n then (coes, more) := (coes.insert n, true)
  r := { r with classOf := .ofList classes, instances := .ofList (classes.map fun (n, c) => (n, c.isAnonymous || coes.contains c)) }
  -- What a syntax of the project runs, for a source that gets to the syntax.
  let handlers := r.byKind.fold (init := (∅ : Std.HashMap Name (List Name))) fun h k es => if p.own k then h.insert k (es.toList.map (·.name)) else h
  let quotes := handlers.fold (init := r.quotes) fun q k ns => q.alter k fun l => some (ns ++ l.getD [])
  let all := r
  let fix (start : Name → List Entry → Bool) : Std.HashSet Name := Id.run do
    let mut out := all.byKind.fold (init := (∅ : Std.HashSet Name)) fun s k es => if p.own k && start k es.toList then s.insert k else s
    let mut more := true
    while more do
      more := false
      for (k, es) in all.byKind do
        if p.own k && !out.contains k && es.any fun e => (all.quotes.getD e.name []).any fun q => out.contains q || all.taken.contains q then (out, more) := (out.insert k, true)
    return out
  let computes (es : List Entry) : Bool := es.any (·.ext != Elab.macroAttribute.ext.ext.name)
  let computing := fix fun _ es => computes es
  let proving := fix fun _ es => computes es || es.any fun e => (all.quotes.getD e.name []).any fun q => q == ``Parser.Term.byTactic || q == ``Parser.Term.byTactic'
  let reaches (goals : Std.HashSet Name) (n : Name) : Bool := Id.run do
    let mut (seen, todo) := ((∅ : Std.HashSet Name).insert n, [n])
    while !todo.isEmpty do
      let x :: rest := todo | break
      if goals.contains x then return true
      todo := rest
      for y in has.getD x [] do unless seen.contains y do (seen, todo) := (seen.insert y, y :: todo)
    return false
  -- Who has one of these in it, and who has that one.
  let looking := Id.run do
    let mut out := Std.HashSet.ofList (shares.toList.flatMap (·.searches))
    if out.isEmpty then return out
    let back := has.fold (init := (∅ : Std.HashMap Name (List Name))) fun m n ns => ns.foldl (fun m x => m.alter x fun l => some (n :: l.getD [])) m
    let mut todo := out.toList
    while !todo.isEmpty do
      let x :: rest := todo | break
      todo := rest
      for y in back.getD x [] do unless out.contains y do (out, todo) := (out.insert y, y :: todo)
    return out
  let leading (f : Share → List Name) : Std.HashSet Name :=
    let goals := Std.HashSet.ofList (shares.toList.flatMap f)
    if goals.isEmpty then ∅ else fix fun _ es => es.any fun e => reaches goals e.name
  let acts : Acts := { needs := needs.map fun _ ns => if ns.contains [] then [[]] else ns.toList, has, runs := .ofList (shares.toList.flatMap (·.runs)), quotes := quotes.map fun _ (ns : List Name) => ns.filter p.own }
  let acts := acts.index
  let before : Thunk (Derive.State Fact) := .mk fun _ => acts.before (fun _ => true) fun _ => true
  return { r with acts, before, byRfl := sets.foldl (fun s (a, b) => b.foldl (·.insert ·) (a.foldl (·.insert ·) s)) {}, defaults := .mk fun _ => p.defaults, always := .mk fun _ => actsIn before.get.known, looking, searching := leading (·.searches), evaluating := leading (·.evaluates), computing, proving, auto := .ofList (shares.toList.flatMap (·.auto)), spare := .ofList (shares.toList.flatMap (·.spare)) }
