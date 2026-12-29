import Lean
open Lean
def f : Nat := 3
elab "h" : term => return mkNatLit f
