module

public import Mitos.Core.Query.SchemaExamples
public import Mitos.Impl.JsonText
public import RunTest.Suite.Repos

/-!
The example responses in `run/RunTest/Query/`, against the schema `Mitos.Query.encode`. The files are
laid out for people, so each is read with the compiled JSON reader, and its value must be the one that
`encode` gives. The names in the files were reviewed as text, which a proof about `encode` cannot do.
-/

public section

namespace RunTest.Suite.QueryJson

open Mitos Mitos.JsonText

/-- The limits that `Mitos.Query.Examples.files_ok` proves enough. -/
def limits : Limits := { depth := 12, nat := Query.maxNumber }

/-- The one text of the value in a file, or `none` when the reader refuses it. Two values that fit have
different texts. -/
def canonical (file : ByteArray) : Option ByteArray := do
  Impl.JsonText.write limits (← Impl.JsonText.read limits file)

def expected (r : Query.Response) : Option ByteArray := Impl.JsonText.write limits (Query.encode r)

def passes (file : ByteArray) (r : Query.Response) : Bool :=
  match canonical file, expected r with
  | some a, some b => a == b
  | _, _ => false

def checks : IO (List (String × Bool)) := do
  let dir := (← Repos.findRoot (← IO.currentDir)) / "run" / "RunTest" / "Query"
  let names := (← dir.readDir).toList.map (·.fileName) |>.filter (·.endsWith ".json")
  let known := Query.Examples.files.map (·.1 ++ ".json")
  let files ← Query.Examples.files.mapM fun (name, r) => do
    let path := dir / (name ++ ".json")
    let file ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
    return (name, r, file)
  return [("each example has one file, and each file one example",
      names.length == known.length && known.all names.contains),
    ("no file passes for another example",
      files.all fun (name, _, file) => files.all fun (other, r, _) => name == other || !passes file r)]
    ++ files.map fun (name, r, file) => (s!"{name}.json is what the schema gives", passes file r)

end RunTest.Suite.QueryJson
