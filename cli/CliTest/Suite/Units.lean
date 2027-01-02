module

public import CliTest.Kit
import Cli.Units

/-! # What is kept in `.mitos`, with a reader that counts what it is asked for -/

namespace CliTest.Suite
open Cli

/-- A unit for each `.x` file. It rests on its own text, and the one that says `all` on who has the word `zz`. -/
private def reader (root : System.FilePath) (log : IO.Ref (List String)) (edit : IO Unit := pure ()) : IO Ir.Pipe := do
  let say (s : String) : IO Unit := log.modify (· ++ [s])
  say "start"
  let files : IO (List String) := do return ((← root.readDir).toList.map (·.fileName)).filter (·.endsWith ".x") |>.mergeSort
  return {
    stop := say "stop"
    send := fun
      | .index _ => do return .units (← files) [.folder "" [".x"]]
      | .having ws => do
        say s!"having {ws}"
        return .having (← (← files).mapM fun (f : String) => do let t ← IO.FS.readFile (root / f); return (f, ws.filter fun w => (t.splitOn w).length > 1))
      | .read us => do
        say s!"read {us}"
        let out ← us.mapM fun (u : String) => do
          let t ← IO.FS.readFile (root / u)
          return { name := u, fns := [], impls := [], steps := [.dark ⟨u, "", u⟩ t], asked := [.file u], rests := if (t.splitOn "all").length > 1 then ["zz"] else [] }
        edit -- while it reads, and after it saw the text
        return .read out
      | .stop => return .failed "" }

public def keptUnits : Suite where
  name := "Units"
  run c := do
    let p ← c.project "units" [("a.x", "one"), ("b.x", "two"), ("c.x", "all")]
    let log ← IO.mkRef ([] : List String)
    -- What was written in the same moment as the reader ran is not kept, so the files are older.
    let ask : IO (List String × List (String × Ir.Unit)) := do
      discard <| must p.dir "touch" #["-d", "2020-01-01", "a.x", "b.x", "c.x", "."]
      log.set []
      let k ← unitsOf p.dir.toString "fake-1" (reader p.dir log)
      let us ← k.load
      -- They come in the order of the reader, also if only some were read.
      return (← log.get, us.map fun u => (u.name, u))
    let texts (us : List (String × Ir.Unit)) := us.map fun (_, u) => match u.steps with | [.dark _ t] => t | _ => ""
    let (did, us) ← ask
    expect "the first time all is read" (did.contains "read [a.x, b.x, c.x]") (toString did)
    expectEq "each unit" (texts us) ["one", "two", "all"]
    expectEq "Git shows nothing of it" ((← p.git #["status", "--short"]).splitOn ".mitos").length 1
    let (did, us) ← ask
    expectEq "if nothing changed no reader starts" did []
    expectEq "and the units are the same" (texts us) ["one", "two", "all"]
    p.write "a.x" "three"
    let (did, us) ← ask
    expect "only the changed one is read" (did.contains "read [a.x]") (toString did)
    expectEq "with the new text" (texts us) ["three", "two", "all"]
    p.write "b.x" "a zz"
    let (did, us) ← ask
    expect "and the one that rests on a word that somebody has now" (did.contains "read [b.x, c.x]") (toString did)
    expectEq "b and c" (texts us) ["three", "a zz", "all"]
    p.write "d.x" "new"
    let (did, us) ← ask
    expect "a new file is found" (did.contains "read [d.x]") (toString did)
    expectEq "four units" us.length 4
    p.remove "d.x"
    let (_, us) ← ask
    expectEq "and one that is gone" us.length 3
    -- A file that was cut is not used.
    let dir := p.dir / ".mitos" / "fake-1"
    for e in ← dir.readDir do if e.fileName.all Char.isDigit then IO.FS.writeBinFile e.path ((← IO.FS.readBinFile e.path).extract 0 20)
    let (did, us) ← ask
    expect "a damaged unit is read again" (did.contains "read [a.x, b.x, c.x]") (toString did)
    expectEq "all three" (texts us) ["three", "a zz", "all"]
    let (did, _) ← ask
    expectEq "and then it is kept" did []
    -- Somebody edits while it reads.
    let during (edit : IO Unit) : IO (KeptUnits × List String × List String) := do
      log.set []
      let k ← unitsOf p.dir.toString "fake-1" (reader p.dir log edit)
      return (k, ← log.get, (← k.load).map fun u => match u.steps with | [.dark _ t] => t | _ => "")
    let times ← IO.mkRef 0
    p.write "a.x" "four"
    let (k, did, us) ← during do
      if (← times.modifyGet fun n => (n, n + 1)) == 0 then p.write "b.x" "five"
    expectEq "a unit that was kept and changed meanwhile is read too" us ["four", "five", "all"]
    expectEq "and then all is of one state" k.moved []
    expect "only what changed is read again" (did.filter (·.startsWith "read [") == ["read [a.x]", "read [b.x, c.x]"]) (toString did)
    times.set 0
    let (k, did, _) ← during do
      p.write "a.x" s!"{← times.modifyGet fun n => (n, n + 1)} times"
    expectEq "no edit, so nothing is read" (k.moved, did) ([], [])
    p.write "a.x" "six"
    let (k, did, _) ← during do
      p.write "a.x" s!"{← times.modifyGet fun n => (n, n + 1)} times"
    expectEq "what changes each time is named" k.moved ["a.x"]
    expectEq "after three times" (did.filter (·.startsWith "read [")).length 3
    let (k, _, us) ← during (pure ())
    expectEq "and the next question has the text of now" (k.moved, us) ([], ["2 times", "five", "all"])

end CliTest.Suite
