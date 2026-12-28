module

public import Mitos.Core.Spec.Rules.LeanImport
public import Std.Data.HashSet

@[expose] public section

/-! The table of `Mitos.Rules.LeanImport`, for contexts with thousands of files. The definitions of the
spec go through the list of files for every library and every import. These ask a hash set, which is
built once for each context, and `table_eq` says that the table is the same one. -/

namespace Mitos.Impl.Rules.LeanImport

open Mitos.LeanProvider
open Mitos.Rules (Table)
open Mitos.Rules.LeanImport (isImport moduleOf fileOf fileValue libs headerGaps)
open Mitos.Run (Placed)

deriving instance Hashable for Loc

/-- A context, and whether a file is one of its files. -/
structure Known where
  context : Context
  file    : Loc → Bool

def known (c : Context) : Known :=
  let files := Std.HashSet.ofList c.files
  { context := c, file := fun f => files.contains f }

/-- `Context.builds`. -/
def Known.builds (k : Known) (f : Loc) : Bool :=
  k.file f && k.context.targets.any fun t => (t.moduleOf f).isSome

/-- `Context.reasons`. -/
def Known.reasonsOf (k : Known) (m : Module) : List Reason :=
  if !supported m then [.unsupportedPart]
  else
    let libs := k.context.libraries m
    let missing := ((libs.map (·.file m)).filter fun f => !k.file f).dedup
    let exes := k.context.targets.filter fun t => !t.isLib && t.maps m
    missing.map (if k.context.complete then .noFile else .notPinned) ++
      (if fromToolchain m then [.toolchain] else []) ++
      (if libs.isEmpty then
        if exes.isEmpty then if fromToolchain m then [] else [.noTarget]
        else exes.map fun t => .executableRoot t.package t.name
      else [])

/-- `Mitos.Rules.LeanImport.reasons`. -/
def Known.reasons (k : Known) (p : Placed) : List Reason :=
  ((moduleOf p).map k.reasonsOf).getD [.unsupportedPart]

/-- `Mitos.Rules.LeanImport.rule`, for a library of the context. -/
def Known.rule (k : Known) (t : Target) : Mitos.Rules.Rule where
  name  := "lean.import"
  param := [k.context.name, t.package, t.name]
  steps := [{ types := ["lean.import"]
              ok := fun _ p => (moduleOf p).any fun m => supported m && t.maps m && k.file (t.file m) }]
  value ch := ((ch.head?.bind moduleOf).map fun m => fileValue (t.file m)).getD (.file "" "")

/-- `Mitos.Rules.LeanImport.unsettled`. -/
def Known.unsettled (k : Known) : Mitos.Rules.Debt where
  upto := [{ types := ["lean.import"], ok := fun _ p => !(k.reasons p).isEmpty }]
  ways := []

def tableOf (ks : List Known) : Table where
  rules
    | .provider n => (ks.filter (·.context.name == n)).flatMap fun k => (libs k.context).map k.rule
    | _ => []
  asks
    | .provider n, p => isImport p && ks.any fun k => k.context.name == n && k.builds (fileOf p)
    | _, _ => false
  debts
    | .provider n => (ks.filter (·.context.name == n)).map (·.unsettled)
    | _ => []
  gapTypes := headerGaps

/-- `Mitos.Rules.LeanImport.table`. Give one table to all questions, since it holds the hash sets. -/
def table (cs : List Context) : Table := tableOf (cs.map known)

/-- `Mitos.Rules.LeanImport.noContext`. -/
def noContext (cs : List Context) (ps : List Placed) : List Placed :=
  let ks := cs.map known
  ps.filter fun p => isImport p &&
    let f := fileOf p
    !ks.any (·.builds f)

end Mitos.Impl.Rules.LeanImport
