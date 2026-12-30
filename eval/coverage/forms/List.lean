import Lean
open Lean
-- The attributes that Lean knows, as list.go does it for Go.
run_cmd
  let env ← getEnv
  let names := (getAttributeNames env).toArray.qsort (·.toString < ·.toString)
  IO.println ("\n".intercalate (names.map fun n => s!"attribute {n}\tno\t").toList)
