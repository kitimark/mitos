import Project

/-! # What has to be in a goal before Lean takes an instance or a registered theorem -/

set_option autoImplicit false

open Lean

/-- The arguments of a class that a goal has to give. Lean looks for an instance also if another one is not known. -/
def inputsOf (type : Expr) (outs : Array Nat) : List Nat := Id.run do
  let mut t := type
  let mut i := 0
  let mut out := []
  while t.isForall do
    unless outs.contains i || t.bindingDomain!.isOutParam || t.bindingDomain!.isSemiOutParam || t.bindingInfo!.isInstImplicit do out := i :: out
    (t, i) := (t.bindingBody!, i + 1)
  return out

/-- The classes of Lean itself with these arguments, taken from the Lean that builds the reader. -/
elab "classesOfLean" : term => do
  let env ← getEnv
  let lines := env.constants.fold (init := []) fun out n c =>
    if isClass env n then s!"{n} {" ".intercalate ((inputsOf c.type ((getOutParamPositions? env n).getD #[])).map toString)}" :: out else out
  return mkStrLit ("\n".intercalate lines)

def classesOfLeanText : String := classesOfLean

/-- What the compiled files say of `simp` theorems, instances and others: the kind of each entry, and the names of this project in the
pattern that has to be there before Lean takes one. -/
def Project.patterns (p : Project) : Std.HashMap Name (List (String × List Name)) := Id.run do
  let mine (ns : List Name) : List Name := ((ns.filter p.own.contains).map p.known.owner).eraseDups
  let names := argumentsIn.constantsIn
  let heads (hs : List HeadIndex) : List Name := hs.filterMap fun | .const n | .proj n _ => some n | _ => none
  let mut inputs := Std.HashMap.ofList ((classesOfLeanText.splitOn "\n").map fun l =>
    let words := l.splitOn " "
    ((words.headD "").toName, words.tail.filterMap (·.toNat?)))
  for r in p.reads do
    for c in entries classExtension r.mod do
      if let some x := r.mod.constants.find? (·.name == c.name) then inputs := inputs.insert c.name (inputsOf x.type c.outParams)
  let mut found := #[]
  -- Without this check of Lean, an instance can ask for another one before its type is known.
  let anyOrder := p.reads.any fun r => (r.code.splitOn "checkSynthOrder").length > 1
  for r in p.reads do
    for e in scopedEntries Meta.instanceExtension r.mod do
      if let some n := e.globalName? then
        let key := e.keys.toList
        found := if anyOrder then found.push (n, "instance", []) else found ++ match (argumentsIn.constantsIn (key.take 1)).head?, argumentsIn key with
          | some c, some (args, []) => match inputs[c]? with
            | some is => #[(n, "instance", c :: is.flatMap fun i => args.getD i [])]
            -- The class is of a library. One of its arguments is an input, and this does not know which.
            | none => if args.isEmpty then #[(n, "instance", [])] else (args.map fun ns => (n, "instance", ns)).toArray
          | _, _ => #[(n, "instance", [])]
    -- It can give a type to a number or another term that has none.
    for e in entries Meta.defaultInstanceExtension r.mod do found := found.push (e.instanceName, "default_instance", [])
    for e in scopedEntries Meta.simpExtension r.mod do
      match e with
      | .thm t => if let .decl n .. := t.origin then found := found.push (n, "simp", names t.keys.toList)
      | .toUnfold n | .toUnfoldThms n _ => found := found.push (n, "simp", [n])
    for e in scopedEntries Meta.Grind.grindExt r.mod do
      match e with
      | .ematch t => if let .decl n := t.origin then found := found.push (n, "grind", heads t.symbols)
      | .inj t => if let .decl n := t.origin then found := found.push (n, "grind", heads t.symbols)
      | .cases n _ => found := found.push (n, "grind", [n])
      | .ext n | .funCC n => found := found.push (n, "grind", [])
    for e in scopedEntries Compiler.CSimp.ext r.mod do found := found.push (e.thmName, "csimp", [e.fromDeclName])
    for e in scopedEntries Meta.Ext.extExtension r.mod do found := found.push (e.declName, "ext", names e.keys.toList)
    for (n, keys) in scopedEntries Meta.Rfl.reflExt r.mod do found := found.push (n, "refl", names keys.toList)
  return found.foldl (init := {}) fun m (n, kind, ns) => let n := p.known.owner n; m.insert n ((kind, mine ns) :: m.getD n [])
