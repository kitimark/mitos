import Lean

/-! # What the compiled file of a module has in it for the extensions of Lean -/

set_option autoImplicit false

open Lean

/-- Where Lean says that each name was written. Its own file format is read with its own types. -/
unsafe def rangesUnsafe (mod : ModuleData) : Array (Name × DeclarationRanges) :=
  let ext : MapDeclarationExtension DeclarationRanges := declRangeExt
  match mod.entries.find? (·.1 == ext.name) with
  | some (_, xs) => unsafeCast xs
  | none => #[]

/-- The theorems that hold by `rfl`. -/
unsafe def silentUnsafe (mod : ModuleData) : Array Name :=
  let ext : PersistentEnvExtension Name Name NameSet := defeqAttr.ext
  match mod.entries.find? (·.1 == ext.name) with
  | some (_, xs) => unsafeCast xs
  | none => #[]

@[implemented_by silentUnsafe] opaque silent (mod : ModuleData) : Array Name

@[implemented_by rangesUnsafe] opaque ranges (mod : ModuleData) : Array (Name × DeclarationRanges)

unsafe def entriesUnsafe {α β σ : Type} (ext : PersistentEnvExtension α β σ) (mod : ModuleData) : Array α :=
  match mod.entries.find? (·.1 == ext.name) with
  | some (_, xs) => unsafeCast xs
  | none => #[]

/-- What a file has registered with `ext`. The type of the entries is the one of the extension. -/
@[implemented_by entriesUnsafe] opaque entries {α β σ : Type} (ext : PersistentEnvExtension α β σ) (mod : ModuleData) : Array α

unsafe def entriesNamedUnsafe (α : Type) (ext : Name) (mod : ModuleData) : Array α :=
  match mod.entries.find? (·.1 == ext) with
  | some (_, xs) => unsafeCast xs
  | none => #[]

/-- The same for an extension that only has a name here, such as one that an older Lean lacks or that the project itself registers. The caller has to know the
type of its entries. -/
@[implemented_by entriesNamedUnsafe] opaque entriesNamed (α : Type) (ext : Name) (mod : ModuleData) : Array α

/-- The attributes of Lean that tie a declaration to a syntax, such as `term_elab` and `doElem_elab`, taken from the Lean that builds the reader. What
only prints a term is left out: no declaration comes from it. -/
elab "keyedOfLean" : term => do
  let names := (← getEnv).constants.fold (init := []) fun out n c =>
    if c.type.getAppFn.isConstOf ``KeyedDeclsAttribute && c.type.isApp && !(`Lean.PrettyPrinter).isPrefixOf n then n :: out else out
  return toExpr names

def keyed : List Name := keyedOfLean

#guard [``Elab.Term.termElabAttribute, ``Elab.Tactic.tacticElabAttribute, ``Elab.Command.commandElabAttribute, ``Elab.macroAttribute].all keyed.contains

/-- What a file ties to a syntax, by one of these attributes: the syntax, and the declaration. -/
def keyedEntries (attributes : List Name) (mod : ModuleData) : Array (Name × Name) :=
  attributes.toArray.flatMap fun a => (entriesNamed (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry) a mod).map fun | .global e | .scoped _ e => (e.key, e.declName)

def scopedEntries {α β σ : Type} (ext : ScopedEnvExtension α β σ) (mod : ModuleData) : Array α :=
  (entries ext.ext mod).map fun | .global e | .scoped _ e => e

/-- The constants in a key of Lean's search tree, one list for each argument at its top, and what stands behind it. -/
partial def argumentsIn (keys : List Meta.DiscrTree.Key) : Option (List (List Name) × List Meta.DiscrTree.Key) := do
  let k :: rest := keys | none
  let mut rest := rest
  let mut out := #[]
  for _ in [0:k.arity] do
    let (args, more) ← argumentsIn rest
    out := out.push (constantsIn (rest.take (rest.length - more.length)) ++ args.flatten)
    rest := more
  return (out.toList, rest)
where
  constantsIn (keys : List Meta.DiscrTree.Key) : List Name := keys.filterMap fun
    | .const n _ | .proj n _ _ => some n
    | _ => none

unsafe def tookFromUnsafe (mod : ModuleData) : Option (Array Name) :=
  (mod.entries.find? fun e => e.1.components.getLast? == some `extraModUses).map fun (_, xs) => (unsafeCast xs : Array ExtraModUse).map (·.module)

/-- The other modules that a file has taken something from that can be missing in it, such as a coercion, or what `simp` used without a trace. An
older Lean does not keep them. -/
@[implemented_by tookFromUnsafe] opaque tookFrom (mod : ModuleData) : Option (Array Name)
