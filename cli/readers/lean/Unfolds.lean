import Project

/-! ## What Lean unfolds in a declaration

Lean takes an instance and then unfolds it, so nothing in the compiled declaration names it. That is so for a coercion, and for an
instance that is copied to another type. But for its command `shake`, Lean writes down the module of each one that it unfolds. -/

set_option autoImplicit false

open Lean

/-- The classes whose instances Lean always unfolds. -/
def coercions : List Name := [``Coe, ``CoeTC, ``CoeOut, ``CoeOTC, ``CoeHead, ``CoeHTC, ``CoeTail, ``CoeHTCT, ``CoeDep, ``CoeT, ``CoeFun, ``CoeSort,
  ``MonadLift, ``MonadLiftT]

/-- The names of a project that Lean can take without a trace in the term. -/
structure Unfolds where
  /-- Coercions, also those of a class that has one as its parent. -/
  coercions : Std.HashSet Name := {}
  /-- All instances. `deriving` and `inferInstanceAs` can copy each of them. -/
  instances : Std.HashSet Name := {}
  /-- For a coercion, the names that are left of it in a term, also those of a library. -/
  left : Std.HashMap Name (List Name) := {}
  /-- Those that a coercion can ask for and not use, as in `instance [Tag α] : Coe α String := ⟨fun _ => "a"⟩`. -/
  asked : Std.HashSet Name := {}
  /-- Each `unif_hint`. Lean does not write down that it took one. -/
  hints : List Name := []
  /-- Instances for one file or section. No compiled file has them. By the file, each with whether it is a coercion. -/
  locals : Std.HashMap Nat (List (Name × Bool)) := {}

/-- What a type says at its end, such as the class of an instance. -/
def endOf (type : Expr) : Option Name := Id.run do
  let mut t := type
  while t.isForall do t := t.bindingBody!
  return t.getAppFn.constName?

/-- What is left of a coercion in a term: the constants in the function that it is, or nothing if that is not known. The types of its
arguments are gone, as `Foo` in `⟨fun (x : Foo) => x.n⟩`. -/
def leftOf (value : Expr) : List Name := Id.run do
  let mut v := value
  while v.isLambda do v := v.bindingBody!
  unless v.getAppFn.isConst && v.getAppNumArgs > 0 do return []
  let .str _ "mk" := v.getAppFn.constName! | return []
  let mut f := v.appArg!
  while f.isLambda do f := f.bindingBody!
  if (f.find? (·.isProj)).isSome then return []
  return f.getUsedConstants.toList

/-- The classes that an instance asks for and that its value does not use. -/
def unusedIn (type value : Expr) : List Name := Id.run do
  let mut t := type
  let mut v := value
  let mut out := []
  while t.isForall do
    let .lam _ _ body _ := v | break
    if t.bindingInfo!.isInstImplicit && !body.hasLooseBVar 0 then out := (endOf t.bindingDomain!).toList ++ out
    (t, v) := (t.bindingBody!, body)
  return out

def Project.unfolds (p : Project) : Unfolds := Id.run do
  let mut classes : Std.HashSet Name := .ofList _root_.coercions
  let mut all : Array (Name × Name) := #[]
  for r in p.reads do
    for e in scopedEntries Meta.instanceExtension r.mod do
      if let some n := e.globalName? then
        if let some c := (argumentsIn.constantsIn (e.keys.toList.take 1)).head? then all := all.push (n, c)
        else all := all.push (n, .anonymous)
  -- `class A extends Coe B C` has the coercion in its instances.
  let mut more := true
  while more do
    more := false
    for (n, c) in all do
      if classes.contains c && !classes.contains n.getPrefix && all.any (·.2 == n.getPrefix) then
        classes := classes.insert n.getPrefix
        more := true
  -- Lean makes some for each type, such as `Foo._sizeOf_inst`. Those are a part of the type.
  let own := all.filter fun (n, _) => p.known.owner n == n
  let isCoercion (c : Name) : Bool := classes.contains c || c == .anonymous
  let mut out : Unfolds := { coercions := .ofArray ((own.filter fun (_, c) => isCoercion c).map (·.1)), instances := .ofArray (own.map (·.1)) }
  let mut asked : Std.HashSet Name := {}
  let mut premises : Std.HashMap Name (List Name) := {}
  for (r, i) in p.reads.zipIdx do
    let lines := (r.code.splitOn "\n").toArray
    let ends := Std.HashMap.ofList (r.mod.constants.toList.map fun c => (c.name, (endOf c.type).getD .anonymous))
    for c in r.mod.constants do
      if out.instances.contains c.name then
        let value := (c.value? (allowOpaque := true)).getD c.type
        if out.coercions.contains c.name then
          asked := asked.insertMany (unusedIn c.type value)
          out := { out with left := out.left.insert c.name (leftOf value) }
        premises := premises.insert (ends.getD c.name .anonymous) (unusedIn c.type value ++ premises.getD (ends.getD c.name .anonymous) [])
    let mut here := []
    if (r.code.splitOn "local").length > 1 || (r.code.splitOn "unif").length > 1 then
      for (n, d) in ranges r.mod do
        let text := "\n".intercalate (lines.extract (d.range.pos.line - 1) d.range.endPos.line).toList
        if (text.splitOn "unif_hint").length > 1 || (text.splitOn "unification_hint").length > 1 then out := { out with hints := n :: out.hints }
        let attributes := (text.splitOn "@[").tail.flatMap attributesIn
        if attributes.contains ("instance", true) || (text.splitOn "local instance").length > 1 then
          if p.known.contains n then here := (n, isCoercion (ends.getD n .anonymous)) :: here
      -- `attribute [local instance] f`, for a name of any file.
      let below := reachOf p.compiledImports i
      for t in (r.code.splitOn "attribute").tail do
        let t := t.trimAsciiStart.copy
        if t.startsWith "[" && (attributesIn (t.drop 1).copy).contains ("instance", true) then
          -- Up to `in`, or to the next line at the margin.
          let ls := ("]".intercalate ((t.splitOn "]").tail)).splitOn "\n"
          let own := "\n".intercalate (ls.headD "" :: ls.tail.takeWhile (·.startsWith " "))
          for w in wordsOf ((own.splitOn " in").headD "") do
            for n in p.byLast.getD w [] do
              for h in p.homes.getD n #[] do
                if below.contains h then
                  let c := (p.reads[h]?).bind fun r => (r.mod.constants.find? (·.name == n)).bind fun c => endOf c.type
                  if c.isSome then here := (n, isCoercion (c.getD .anonymous)) :: here
    unless here.isEmpty do out := { out with locals := out.locals.insert i here.eraseDups }
  -- What is asked for can ask for more.
  let mut todo := asked.toList
  while !todo.isEmpty do
    let c :: rest := todo | break
    todo := rest
    for q in premises.getD c [] do
      unless asked.contains q do
        asked := asked.insert q
        todo := q :: todo
  return { out with asked := .ofArray ((own.filter fun (_, c) => asked.contains c).map (·.1)) }
