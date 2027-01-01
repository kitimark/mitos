module

public import Ir.Basic

public section

/-!
# Links between languages by the symbol

A linker knows names and nothing else, and so does this table. A unit gives a symbol with a row `(s, F)` of `symbols`: what others call `s` is the function `F`.
A symbol in `needs` that no unit gives has code that is not known, so it can do anything.
Who needs a symbol speaks of the function `s` in the unit with no name. `bySymbol` writes that unit: each `s` in it hands the call to all that give `s`.
It has only steps that the contract has. Nothing here knows which language is on which side.
-/

namespace Ir

def symbol (s : String) : Name := ⟨"", s, s⟩

def bySymbol (us : List Unit) : Unit :=
  let rows := us.flatMap (·.symbols)
  let fns := us.flatMap (·.fns)
  let made := (rows.map (·.1)).eraseDups.map fun s =>
    let to := (rows.filter (·.1 == s)).flatMap fun r => fns.filter (·.name == r.2)
    let size (f : Fn → Nat) := (to.map f).foldl max 0
    let ps := (List.range (size (·.params.length))).map fun i => { symbol s with text := s!"{s}({i})" }
    let os := (List.range (size (·.outs.length))).map fun i => { symbol s with text := s!"{s} result {i}" }
    let F : Fn := { name := symbol s, line := s!"the symbol {s}", method := false, params := ps, outs := os }
    (F, to.map fun t => Step.call { site := ⟨"", s, s!"the symbol {s}"⟩, callee := .known t.name, args := ps, outs := os })
  let have' := made.map (·.1.name.text)
  let lost := (us.flatMap (·.needs)).eraseDups.filter (!have'.contains ·)
  let dark := lost.map fun s =>
    let on : Name := { symbol s with text := s!"{s} code" }
    let F : Fn := { name := symbol s, line := s!"the symbol {s}", method := false, params := [], outs := [] }
    (F, [Step.dark on "no unit gives this symbol", Step.call { site := ⟨"", s, s!"the symbol {s}"⟩, callee := .value on, args := [], outs := [] }])
  let all := made ++ dark
  { name := "", fns := all.map (·.1), impls := [], steps := all.flatMap (·.2) }

end Ir
