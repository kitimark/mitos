module

public import Mitos.Core.Query.SchemaExamples
public import Mitos.Impl.Query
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

/-- The compiled parser reads the file as the response, and what the compiled printer writes reads back. -/
def codec (file : ByteArray) (r : Query.Response) : Bool :=
  Impl.Query.parse file == some r && (Impl.Query.print r).bind Impl.Query.parse == some r

/-- The end of the snapshot's identity in `trace.json`, where a response may have any text. -/
def digest : String := "5e1f"

/-- Edits of a file that the parser must refuse, each with the text it replaces. -/
def edits : List (String × String × String) :=
  [("another version", "\"version\": 1", "\"version\": 2"),
    ("a repeated name", "\"version\": 1", "\"version\": 1, \"version\": 1"),
    ("a repeated name in another spelling", "\"version\": 1", "\"version\": 1, \"\\u0076ersion\": 1"),
    ("an unknown field", "\"version\": 1", "\"version\": 1, \"note\": 1"),
    ("a missing field", "\"verification\": \"unverified\",", ""),
    ("an unknown code", "\"unverified\"", "\"verified\""),
    ("a result beside an error", "\"result\":", "\"error\": {}, \"result\":"),
    ("a malformed escape", digest, "5e1\\x")]

def refuses (file : ByteArray) (find replace : String) : Bool :=
  match String.fromUTF8? file with
  | some text => (text.splitOn find).length == 2 &&
      (Impl.Query.parse (text.replace find replace).toUTF8).isNone
  | none => false

def checks : IO (List (String × Bool)) := do
  let dir := (← Repos.findRoot (← IO.currentDir)) / "run" / "RunTest" / "Query"
  let names := (← dir.readDir).toList.map (·.fileName) |>.filter (·.endsWith ".json")
  let known := Query.Examples.files.map (·.1 ++ ".json")
  let files ← Query.Examples.files.mapM fun (name, r) => do
    let path := dir / (name ++ ".json")
    let file ← if ← path.pathExists then IO.FS.readBinFile path else pure .empty
    return (name, r, file)
  let refused := (files.filter (·.1 == "trace")).flatMap fun (_, _, file) =>
    let around := ((String.fromUTF8? file).getD "").splitOn digest
    let between := fun (b : ByteArray) => match around with
      | [before, after] => Impl.Query.parse (before.toUTF8 ++ b ++ after.toUTF8)
      | _ => none
    [("trace.json with another digest is read", (between "5e1e".toUTF8).isSome),
      ("trace.json with an invalid byte in the digest is refused",
        around.length == 2 && (between ⟨#[0xff]⟩).isNone),
      ("trace.json with a text after it is refused",
        (Impl.Query.parse file).isSome && (Impl.Query.parse (file ++ " {}".toUTF8)).isNone)] ++
      edits.map fun (what, find, replace) =>
        (s!"trace.json with {what} is refused", refuses file find replace)
  return [("each example has one file, and each file one example",
      names.length == known.length && known.all names.contains),
    ("no file passes for another example",
      files.all fun (name, _, file) => files.all fun (other, r, _) => name == other || !passes file r)]
    ++ (files.map fun (name, r, file) => (s!"{name}.json is what the schema gives", passes file r))
    ++ (files.map fun (name, r, file) => (s!"{name}.json goes through the compiled codec", codec file r))
    ++ refused

end RunTest.Suite.QueryJson
