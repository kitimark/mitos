module

public import Mitos.Core.Snapshot.ObligationExamples
public import Mitos.Impl.Snapshot

/-!
The compiled reader and writer of snapshots, on the examples of the specification and on damaged files.
The proofs are about the same two functions. This runs what the compiler makes of them, and of the bytes,
strings and hash sets they use.
-/

public section

namespace RunTest.Suite.SnapshotJson

open Mitos Mitos.Snapshot

def outcome (file : ByteArray) : String :=
  match Impl.Snapshot.read file with
  | .ok _ => "read"
  | .error (.version n) => s!"version {n}"
  | .error (.rules n) => s!"rules {n}"
  | .error .malformed => "malformed"

/-- The writer gives the bytes of the schema, and the reader gives the snapshot back from them. -/
def codec (s : Snapshot) (file : ByteArray) : Bool :=
  Impl.Snapshot.write s == some file &&
    match Impl.Snapshot.read file with
    | .ok t => t == s
    | .error _ => false

/-- Edits of `Examples.text`: what each does, the text it replaces, which stands there once, the new text
and what the reader says. -/
def edits : List (String × String × String × String) :=
  [("another version", "\"version\":6,", "\"version\":7,", "version 7"),
    ("an earlier version", "\"version\":6,", "\"version\":5,", "version 5"),
    ("a version too large to name", "\"version\":6,",
      "\"version\":99999999999999999999,", "malformed"),
    ("other rules", "\"rules\":1,", "\"rules\":2,", "rules 2"),
    ("a space in the manifest", "\"builds\":0", "\"builds\": 0", "malformed"),
    ("a wrong number of files", "\"files\":2", "\"files\":3", "malformed"),
    ("a wrong number of observations", "\"entries\":3", "\"entries\":2", "malformed"),
    ("a wrong number of builds", "\"builds\":0", "\"builds\":1", "malformed"),
    ("a missing field", "\"builds\":0,", "", "malformed"),
    ("a repeated field", "\"builds\":0,", "\"builds\":0,\"builds\":0,", "malformed"),
    ("an unknown field", "\"builds\":0,", "\"builds\":0,\"note\":0,", "malformed"),
    ("two records of one file", "\"repo\":\"lib\",\"path\"", "\"repo\":\"shop\",\"path\"", "malformed"),
    ("an id that is skipped", "\"id\":2", "\"id\":3", "malformed"),
    ("an id that is repeated", "\"id\":2", "\"id\":1", "malformed"),
    ("a text shorter than its span", "x/shop\"}", "x/sho\"}", "malformed"),
    ("an escape that the writer does not use", "c0ffee", "c0ff\\u0065e", "malformed")]

def edited (find replace expected : String) : Bool :=
  (Examples.text.splitOn find).length == 2 &&
    outcome (Examples.text.replace find replace).toUTF8 == expected

def checks : IO (List (String × Bool)) := do
  let file := Examples.text.toUTF8
  let last := (file.toList.dropLast.reverse.dropWhile (· != 10)).reverse.toByteArray
  let digest := Examples.text.splitOn "5e1f"
  let invalid := match digest with
    | [before, after] => before.toUTF8 ++ ⟨#[0xff]⟩ ++ after.toUTF8
    | _ => file
  return [("the small example goes through the compiled codec", codec Examples.small file),
      ("the example of every record goes through the compiled codec",
        codec Examples.every Examples.every.encoding),
      ("an old report is named by its version", outcome Examples.oldReport == "version 4"),
      ("an empty file is malformed", outcome .empty == "malformed"),
      ("a file cut inside its last line is malformed",
        outcome (file.extract 0 (file.size - 9)) == "malformed"),
      ("a file without its last line break is malformed",
        outcome (file.extract 0 (file.size - 1)) == "malformed"),
      ("a file without its last line is malformed", outcome last == "malformed"),
      ("a file with an empty line after it is malformed",
        outcome (file ++ "\n".toUTF8) == "malformed"),
      ("a file with a byte that is no text is malformed", outcome invalid == "malformed")] ++
    edits.map fun (what, find, replace, expected) =>
      (s!"the small example with {what}: {expected}", edited find replace expected)

end RunTest.Suite.SnapshotJson
