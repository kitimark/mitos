module

public import Ir.Basic

public section

/-!
# Links between languages by the symbol

A linker knows names and nothing else, and so does this table. A unit gives a symbol with a row `symbol, s, F`: what others call `s` is the function `F`.
Who needs a symbol speaks of the function `s` in the unit with no name. `bySymbol` writes that unit: each `s` in it hands the call to all that give `s`.
It has only steps that the contract has. Nothing here knows which language is on which side.
-/

namespace Ir

def symbolRow : String := "symbol"
def symbol (s : String) : Name := ⟨"", s, s⟩

/-- A symbol that a unit needs. If no unit gives it, its code is not known, so it can do anything. -/
def neededRow : String := "symbol needed"

def bySymbol (us : List Unit) : Unit :=
  let rows := us.flatMap fun u => u.impls.filter (·.type == symbolRow)
  let fns := us.flatMap (·.fns)
  let made := (rows.map (·.word)).eraseDups.map fun s =>
    let to := (rows.filter (·.word == s)).flatMap fun r => fns.filter (·.name == r.fn)
    let size (f : Fn → Nat) := (to.map f).foldl max 0
    let ps := (List.range (size (·.params.length))).map fun i => { symbol s with text := s!"{s}({i})" }
    let os := (List.range (size (·.outs.length))).map fun i => { symbol s with text := s!"{s} result {i}" }
    let F : Fn := { name := symbol s, line := s!"the symbol {s}", method := false, params := ps, outs := os }
    (F, to.map fun t => Step.call { site := ⟨"", s, s!"the symbol {s}"⟩, callee := .known t.name, args := ps, outs := os })
  let have' := made.map (·.1.name.text)
  let lost := ((us.flatMap fun u => u.impls.filter (·.type == neededRow)).map (·.word)).eraseDups.filter (!have'.contains ·)
  let dark := lost.map fun s =>
    let on : Name := { symbol s with text := s!"{s} code" }
    let F : Fn := { name := symbol s, line := s!"the symbol {s}", method := false, params := [], outs := [] }
    (F, [Step.is on .any, Step.call { site := ⟨"", s, s!"the symbol {s}"⟩, callee := .value on, args := [], outs := [] }])
  let all := made ++ dark
  { name := "", fns := all.map (·.1), impls := [], steps := all.flatMap (·.2) }

end Ir
