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

unsafe def unfoldedFromUnsafe (mod : ModuleData) : Array Name :=
  match mod.entries.find? fun e => e.1.components.getLast? == some `extraModUses with
  | some (_, xs) => (unsafeCast xs : Array ExtraModUse).map (·.module)
  | none => #[]

/-- The other modules that a file has taken something from that can be missing in it. -/
@[implemented_by unfoldedFromUnsafe] opaque unfoldedFrom (mod : ModuleData) : Array Name
