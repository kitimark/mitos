module

public import Mitos.Impl.Modules.Reach
public import Mitos.Impl.Rules.LeanImport

@[expose] public section

/-! The steps of one context. The resolver would give the same answers, by one pass over the libraries for
every rule. This asks for each import once. -/

namespace Mitos.Impl.Modules

open Mitos.LeanProvider (Loc Context Target supported)
open Mitos.Modules (Step)
open Mitos.Rules (Scan Answer)
open Mitos.Rules.LeanImport (isImport moduleOf fileOf fileValue libs)
open Mitos.Run (Placed)

/-- The files that the context builds. -/
def built (c : Context) : Ask Loc Bool := setOf (c.files.filter (Rules.LeanImport.known c).builds)

/-- Nothing in the scan says that the question about the context is incomplete. -/
def whole (S : Scan) (c : Context) : Bool := S.incomplete.all (·.question != .provider c.name)

def answerOf (c : Context) (p : Placed) (st : Status) (f : Loc) (t : Target) : Answer :=
  { key := ⟨"lean.import", [c.name, t.package, t.name], [p.id]⟩, value := fileValue f
    assumes := [p.origin], status := st }

/-- The steps of an import in a file that the context builds. `ls` are the libraries of the context. -/
def stepsOf (k : Rules.LeanImport.Known) (ls : List Target) (whole : Bool) (p : Placed) :
    List (Step Loc) :=
  match moduleOf p with
  | none => []
  | some m =>
    if supported m then
      let found := ls.filter fun t => t.maps m && k.file (t.file m)
      let files := (found.map (·.file m)).dedup
      let st : Status :=
        if whole && !p.origin.isAI && files.length == 1 && (k.reasons p).isEmpty then .confirmed
        else .inferred
      files.map fun f =>
        { imp := p.id, user := fileOf p, file := f, status := st
          via := (found.filter (·.file m = f)).map (answerOf k.context p st f) }
    else []

def steps : Mitos.Modules.Stepper := fun _ S c =>
  let k := Rules.LeanImport.known c
  let inside := built c
  let ls := libs c
  let whole := whole S c
  (S.placed.filter fun p => isImport p && inside.get (fileOf p)).flatMap (stepsOf k ls whole)

end Mitos.Impl.Modules
