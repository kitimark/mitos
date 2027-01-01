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
    "eqnInfoExt", "noncomputableExt", "elabAsElim", "regularInitAttr", "builtinInitAttr", "externAttr", "exportAttr", "implementedByAttr", "defeqAttr", "backwardDefeqAttr", "aliasExtension",
    "computedFieldAttr", "methodSpecsAttr", "ppNoDotAttr", "neverExtractAttr", "matchPatternAttr", "coeDeclAttr", "cbvOpaqueExt", "privateConstKindsExt",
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
  entries : Array Entry := #[]
  /-- Those that leave no trace and that no syntax asks for, so each declaration has to look at them. -/
  quiet : Array Entry := #[]
  /-- By the file that has the entry. -/
  byFile : Std.HashMap Nat (Array Entry) := {}
  byKind : Std.HashMap Name (Array Entry) := {}
  byWord : Std.HashMap String (Array Entry) := {}
  /-- Syntaxes of Lean for which a library has a program too. -/
  taken : NameSet := {}
  /-- Syntaxes of the project whose program looks through all declarations. -/
  searching : Std.HashSet Name := {}
  /-- Instances, and whether each is a coercion. -/
  instances : Std.HashMap Name Bool := {}
  /-- For each name, the names and the syntaxes that it has as data, such as the quotes of a macro. -/
  quotes : Std.HashMap Name (List Name) := {}
  /-- Texts in a program that are names of the project. -/
  texts : Std.HashMap Name (List Name) := {}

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
      let words := (rest.filter fun n => !n.hasMacroScopes && !n.isAnonymous).map lastOf
      let ours (ns : List Name) : List Name := ((ns.filter p.own).map p.owner).eraseDups
      let foreign := !ofLean.contains ext
      let states (c : Name) : Bool := (m.find? c).any fun info => names.all fun n => n == c || info.type.getUsedConstants.contains n
      -- A theorem or an instance has all others of its entry in what it says. Then it is the one that is registered, and they are its pattern.
      let stated := if foreign && names.length < 2 then [] else here.filter states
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
          else if !s.keys.isEmpty then [(ours s.keys.toList).filter (· != p.owner c)]
          -- A type is its own pattern.
          else if pattern then [ours (if info matches .inductInfo _ | .ctorInfo _ then here else others)]
          else if library.isEmpty && (!others.isEmpty || !words.isEmpty) then others.map (ours [·])
          else [[]]
        let isProof := info matches .thmInfo _ | .axiomInfo _
        -- `grind` and `ext` write down what they take.
        let isRfl := (rfls.contains c || useWeak && weak.contains c) && ![Meta.Ext.extExtension.ext.name, Meta.Grind.grindExt.ext.name, Meta.Rfl.reflExt.ext.name].contains ext
        let program := !isProof && isProgram env info.type
        -- A set of theorems that a project makes for `simp` is no extension of Lean, and what it has is taken as from one.
        let silent := if isProof then (if pattern then isRfl else foreign) else program || foreign && !pattern || ext == `Lean.Meta.unificationHintExtension
        out := out.push { name := p.owner c, file := m.i, needs, kinds, words, silent, ext, isPart := p.owner c != c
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

/-- What one file adds to the registry. -/
structure Share where
  entries : Array Entry := #[]
  runs : List Name := []
  has : List (Name × List Name) := []
  quotes : List (Name × List Name) := []
  texts : List (Name × List Name) := []
  /-- The class of each instance. -/
  classes : List (Name × Name) := []
  searches : List Name := []

def Project.share (p : Project) (m : Source) (rfls weak : NameSet) (useWeak : Bool) : Share := Id.run do
  let mut s : Share := { entries := p.entriesOf m rfls weak useWeak }
  for c in m.data.constants do
    let n := p.owner c.name
    let program := isProgram m.env c.type
    if program then s := { s with runs := n :: s.runs }
    let isProof := c matches .thmInfo _
    let uses := if isProof then c.type.getUsedConstants.toList else constantsOf c
    let ours := ((uses.filter p.own).map p.owner).eraseDups.filter (· != n)
    unless ours.isEmpty do s := { s with has := (n, ours) :: s.has }
    -- `toExpr` of a value gives a term with its type, and `quote` a syntax.
    if (headsOf m.env c.type 0).any fun h => h == ``ToExpr || h == ``Quote then
      s := { s with quotes := (n, (c.type.getUsedConstants.toList.filter p.own).map p.owner) :: s.quotes }
    if isProof then continue
    if uses.any goesThrough then s := { s with searches := n :: s.searches }
    let some value := c.value? (allowOpaque := true) | continue
    unless hasNames value do continue
    let (data, texts) := dataIn value
    -- The tactic of a default has its names as they are written.
    let loose := if isDefault c.name then data.flatMap fun x => (p.byLast.getD (lastOf x) []).filter (p.can m.i) else []
    let ns := (((data.filter fun x => p.own x || m.isKind x).map fun x => if p.own x then p.owner x else x) ++ loose).eraseDups.filter (· != n)
    unless ns.isEmpty do s := { s with quotes := (n, ns) :: s.quotes }
    if program then
      let named := (texts.map (·.toName)).filter fun x => p.own x && !x.isAnonymous && x != n
      unless named.isEmpty do s := { s with texts := (n, named) :: s.texts }
    if uses.contains derivesBy then
      -- It acts for each type that derives one of the classes that it names.
      s := { s with entries := s.entries.push { name := n, file := m.i, needs := ((data.filter p.own).map fun x => [p.owner x]), kinds := [], silent := true, ext := derivesBy
                                                words := (data.filter fun x => !p.own x).map lastOf } }
  for e in s.entries do
    -- Those that Lean makes for each type are a part of the type.
    if e.ext == Meta.instanceExtension.ext.name && !e.isPart then
      s := { s with classes := (e.name, (((m.find? e.name).bind fun i => goalOf m.env i.type).map (·.1)).getD .anonymous) :: s.classes }
  return s

/-- Everything that is registered in the files of a project. `useWeak` says for each file whether it sets the option that lets `simp` take more theorems silently. -/
def Project.registry (p : Project) (useWeak : Nat → Bool) : Registry := Id.run do
  let sets := p.mods.map fun m => byRfl m.data
  let rfls := sets.foldl (fun s (a, _) => a.foldl (·.insert ·) s) ({} : NameSet)
  let weak := sets.foldl (fun s (_, b) => b.foldl (·.insert ·) s) ({} : NameSet)
  let anyWeak := p.mods.any fun m => useWeak m.i
  let shares := (p.mods.map fun m => Task.spawn fun _ => p.share m rfls weak anyWeak).map (·.get)
  let gather (f : Share → List (Name × List Name)) : Std.HashMap Name (List Name) :=
    shares.foldl (init := ∅) fun h s => (f s).foldl (fun h (n, ns) => h.alter n fun l => some (match l with | none => ns | some l => (ns ++ l).eraseDups)) h
  let has := gather (·.has)
  let mut r : Registry := { quotes := gather (·.quotes), texts := gather (·.texts), taken := p.taken }
  let mut needs : Std.HashMap Name (List (List Name)) := ∅
  for (s, i) in shares.zipIdx do
    r := { r with entries := r.entries ++ s.entries, byFile := r.byFile.insert i s.entries }
    for e in s.entries do
      unless e.needs.isEmpty do needs := needs.alter e.name fun l => some (e.needs ++ l.getD [])
      for k in e.kinds do r := { r with byKind := r.byKind.alter k fun l => some ((l.getD #[]).push e) }
      for w in e.words do r := { r with byWord := r.byWord.alter w fun l => some ((l.getD #[]).push e) }
      if e.silent && e.kinds.isEmpty then r := { r with quiet := r.quiet.push e }
  -- `class A extends Coe B C` has the coercion in its instances.
  let classes := shares.toList.flatMap (·.classes)
  let used := Std.HashSet.ofList (classes.map (·.2))
  let mut coes : Std.HashSet Name := .ofList coercions
  let mut more := true
  while more do
    more := false
    for (n, c) in classes do
      if coes.contains c && !coes.contains n.getPrefix && used.contains n.getPrefix then (coes, more) := (coes.insert n.getPrefix, true)
  r := { r with instances := .ofList (classes.map fun (n, c) => (n, c.isAnonymous || coes.contains c)) }
  -- What a syntax of the project runs, for a source that gets to the syntax.
  let handlers := r.byKind.fold (init := (∅ : Std.HashMap Name (List Name))) fun h k es => if p.own k then h.insert k (es.toList.map (·.name)) else h
  let quotes := handlers.fold (init := r.quotes) fun q k ns => q.alter k fun l => some (ns ++ l.getD [])
  let searches := Std.HashSet.ofList (shares.toList.flatMap (·.searches))
  let reaches (n : Name) : Bool := Id.run do
    let mut (seen, todo) := ((∅ : Std.HashSet Name).insert n, [n])
    while !todo.isEmpty do
      let x :: rest := todo | break
      if searches.contains x then return true
      todo := rest
      for y in has.getD x [] do unless seen.contains y do (seen, todo) := (seen.insert y, y :: todo)
    return false
  let searching := if searches.isEmpty then ∅ else handlers.fold (init := (∅ : Std.HashSet Name)) fun s k ns => if ns.any reaches then s.insert k else s
  let acts : Acts := { needs, has, runs := .ofList (shares.toList.flatMap (·.runs)), quotes := quotes.map fun _ (ns : List Name) => ns.filter p.own }
  return { r with acts := acts.index, searching }
