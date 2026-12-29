module
import all Cli.Scripts
import Lean.Data.Json
open Cli Lean
public def main (as : List String) : IO Unit := do
  for f in (← IO.FS.lines as.head!) do
    let t ← IO.FS.readFile f
    let norm (s : String) := " ".intercalate (((s.replace "\n" " ").replace "\t" " ").splitOn " " |>.filter (· != ""))
    IO.println (Json.arr #[f, Json.arr ((runsOf (yaml t)).map fun s => Json.arr #[norm s.run]).toArray]).compress
