module

public meta import Lean.Elab.Term
public meta import Score.Sources

public meta section

/-!
`extractor_sources% "<P>"` is `Score.Sources.digest` of the plugin `<P>` when the module is
compiled, as a string literal.
-/

open Lean Elab Term

/-- The digest of the sources that this build compiled. The path starts at the package that holds
the elaborated file, `eval/score`. -/
elab "extractor_sources% " p:str : term => do
  let root := ((System.FilePath.mk (← getFileName)).parent.getD ".") / ".." / ".."
  return toExpr (← Score.Sources.digest root p.getString)

end
