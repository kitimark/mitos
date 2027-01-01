module

public import Ir.Basic

public section

/-!
# Links between languages by the symbol

A linker knows names and nothing else, and so does this table. A unit gives a symbol with a row `symbol, s, F`: what others call `s` is the function `F`.
Who needs a symbol speaks of the function `s` in the unit with no name. `link` writes that unit: each `s` in it hands the call to all that give `s`.
It has only steps that the contract has. Nothing here knows which language is on which side.
-/

namespace Ir

def symbolRow : String := "symbol"
def outside (s : String) : Name := ⟨"", s, s⟩

def link (us : List Unit) : Unit :=
  let rows := us.flatMap fun u => u.impls.filter (·.type == symbolRow)
  let fns := us.flatMap (·.fns)
  let made := (rows.map (·.word)).eraseDups.map fun s =>
    let to := (rows.filter (·.word == s)).flatMap fun r => fns.filter (·.name == r.fn)
    let size (f : Fn → Nat) := (to.map f).foldl max 0
    let ps := (List.range (size (·.params.length))).map fun i => { outside s with text := s!"{s}({i})" }
    let os := (List.range (size (·.outs.length))).map fun i => { outside s with text := s!"{s} result {i}" }
    let F : Fn := { name := outside s, line := s!"the symbol {s}", method := false, params := ps, outs := os }
    (F, to.map fun t => Step.call { site := ⟨"", s, s!"the symbol {s}"⟩, callee := .known t.name, args := ps, outs := os })
  { name := "", fns := made.map (·.1), impls := [], steps := made.flatMap (·.2) }

end Ir
