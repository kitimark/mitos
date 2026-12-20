module

import Bench.Compare
meta import Bench.Compare

/-! Run only from a trusted harness checkout. The observation subprocess receives
the compiled plan and writes partial measurements. Only Lean publishes a verdict. -/

open Bench.Compare
open Lean (Json toJson)

private def manifest (p : Plan) : Json :=
  let repos := "1229065d1cbb9cb09fbce1960a50118e6b5b655b18e428e0255ca3511e9ea3a0"
  let sample := "4ce7e09c01e922d4dac10cbc6b30a74e013a423ea293161bf4f482498d4aa774"
  Json.mkObj [("profile", toJson (if p.full then "full" else "sample")),
    ("request", toJson p), ("schedule", toJson (schedule p)),
    ("jobs", toJson 4), ("plugins", toJson plugins), ("accepted", toJson accepted),
    ("compiler", toJson Lean.githash),
    ("repos", toJson repos), ("reference", toJson (reference p.full)),
    ("pins", toJson "dc5c1d37e576734c8d1196bf1ad35f03f7f4f0be064bb083c936a1a86955eade"),
    ("sample", toJson "0bee1fdff5b9a60505c217bcefb923dd85cb8d8a51b281e12a9246f346846fd3"),
    ("workload", toJson (if p.full then repos else sample))]

public def main (args : List String) : IO UInt32 := do
  let some (p, dest) := parse args
    | IO.eprintln "usage: mitos-bench compare --base SHA --head SHA --profile sample|full --out NEW_DIR"
      return 2
  let observer := include_str "observe.py"
  unless (← IO.FS.readFile "tools/Bench/observe.py") == observer &&
      (← IO.FS.readFile "tools/Bench/Compare.lean") == (include_str "Compare.lean") do
    throw <| IO.userError "rebuild mitos-bench from the trusted checkout"
  let compiler ← IO.Process.run { cmd := "lean", args := #["--print-prefix"] }
  let command ← IO.Process.output { cmd := "/usr/bin/python3", args := #["-I", "-c",
    observer, (manifest p).compress, compiler.trimAscii.toString, dest] }
  if command.exitCode != 0 then
    IO.eprintln command.stderr
    IO.eprintln "Benchmark interrupted or failed. No verdict."
    return 1
  let .ok observations := Json.parse command.stdout | throw <| IO.userError "bad observations"
  let .ok rows := observations.getObjValAs? (List Row) "rows"
    | throw <| IO.userError "invalid scan metrics"
  let result := summary p rows
  let out := System.FilePath.mk dest
  IO.FS.writeFile (out / "comparison.tmp") ((observations.setObjVal! "summary" result).pretty ++ "\n")
  IO.FS.rename (out / "comparison.tmp") (out / "comparison.json")
  IO.println result.pretty
  return if complete p rows then 0 else 1
