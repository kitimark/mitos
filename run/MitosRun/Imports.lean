module

public import MitosRun.Providers
public import Std.Data.HashMap

public section

/-!
`mitos imports`: the Lean imports of a saved snapshot as each build context answers them (#1390).
Each line names the importing file and the byte of its `import`, the name as written, and then the
files that can provide it, each with the library that maps it and whether the answer is confirmed.
An import without a file says why. The words are glue: what a line says comes from `View.lean` and
`Rules.LeanImport`.
-/

namespace MitosRun

open Mitos
open Mitos.LeanProvider (Loc Reason)

def Loc.show (l : Loc) : String := "/".intercalate (l.repo :: l.path)

def reasonText : Reason → String
  | .notPinned f => s!"no pinned file {Loc.show f}"
  | .noFile f => s!"no file {Loc.show f}"
  | .noTarget => "no known library maps the module"
  | .executableRoot p t => s!"only the executable {p}/{t} has it as its root"
  | .toolchain => "it comes with Lean, whose sources are not scanned"
  | .unsupportedPart => "a part of the name is no plain file name"
  | .noContext => "no build context"

def statusText : Status → String
  | .confirmed => "confirmed"
  | .inferred => "inferred"

/-- The name of an import as written, and where its `import` is. -/
def importAt (p : Run.Placed) : String :=
  let name := ((p.obs.field? "name").map (·.text)).getD "?"
  s!"{p.repo}/{p.path} byte {p.site.start} {name}"

def valueText : Rules.Value → String
  | .file repo path => s!"{repo}/{path}"
  | _ => "?"

/-- What a context found for one import. `byId` holds the observations of the snapshot. -/
def findingLines (k : Impl.Rules.LeanImport.Known) (byId : Std.HashMap Nat Run.Placed)
    (f : Rules.Finding) : List String :=
  match byId[f.subject]? with
  | none => []
  | some p =>
    let head := s!"{k.context.name}: {importAt p}"
    let reasons := k.reasons p
    let why := if reasons.isEmpty then [] else
      [s!"  open: {", ".intercalate (reasons.map reasonText)}"]
    if f.answers.isEmpty then [s!"{head} -> no file"] ++ why
    else head :: (f.answers.map fun a =>
      let via := "/".intercalate (a.key.param.drop 1)
      s!"  -> {valueText a.value} via {via}, {statusText a.status}") ++ why

def importLines (v : View) : List String :=
  match v.lean with
  | .error why => [s!"Lean imports | no answer: {why}"]
  | .ok lv =>
    let byId := Std.HashMap.ofList (v.observations.map fun p => (p.id, p))
    let asked := lv.found.map (·.2.length)
    let opened := Rules.LeanImport.incomplete (lv.found.map (·.1))
    [s!"Lean imports | contexts {lv.found.length}, questions {asked.sum}, in no context {lv.noContext.length}"] ++
      (opened.map fun i => match i.question with
        | .provider n => s!"Context {n} is incomplete: {i.why}"
        | _ => s!"Incomplete: {i.why}") ++
      lv.found.flatMap (fun (c, fs) => fs.flatMap (findingLines (Impl.Rules.LeanImport.known c) byId)) ++
      lv.noContext.map fun p => s!"No context: {importAt p}"

end MitosRun
