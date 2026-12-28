module

public import Mitos.Impl.JsonText
public import RunTest.Suite.Repos

/-!
The compiled JSON reader and writer on the 318 files of JSONTestSuite, with what Python's `json` reads
from each. `run/RunTest/Json/corpus.py` fetches the files at a pinned commit and prints the corpus
(`run/RunTest/Json/README.md`). The suite fails when it cannot. The theorems are about the
kernel's definitions and say nothing of the compiler or of `Std.HashSet` at run time, so the suite
runs the code on bytes that Mitos did not make.
-/

public section

namespace RunTest.Suite.JsonText

open Mitos Mitos.JsonText

/-- The limits that `corpus.py` was run with. -/
def limits : Limits := { depth := 32, nat := 2 ^ 53 - 1 }

structure Row where
  name : String
  input : ByteArray
  /-- What the codec must write for the value it reads, or `none` when it must refuse. -/
  expected : Option ByteArray

/-- Written here, and not taken from the codec, so that a fault there cannot change what is expected. -/
def digit (c : Char) : Option Nat := "0123456789abcdef".toList.idxOf? c

def unhex (s : String) : Option ByteArray :=
  go s.toList (ByteArray.emptyWithCapacity (s.length / 2))
where
  go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | a :: b :: rest, acc => do go rest (acc.push (.ofNat ((← digit a) * 16 + (← digit b))))
    | [_], _ => none

/-- Pieces joined by `+`, each `<hex>` or `<hex>*<count>`. -/
def unpack (s : String) : Option ByteArray :=
  (s.splitOn "+").foldlM (init := ByteArray.empty) fun acc piece =>
    match piece.splitOn "*" with
    | [hex] => return acc ++ (← unhex hex)
    | [hex, count] => do
      let bytes ← unhex hex
      return (← count.toNat?).fold (init := acc) fun _ _ acc => acc ++ bytes
    | _ => none

def Row.parse (line : String) : Option Row := do
  let [name, input, expected] := line.splitOn "\t" | none
  return { name, input := ← unpack input,
           expected := ← if expected == "refused" then some none else (unhex expected).map some }

/-- Reads the row's bytes and writes the value again. -/
def Row.passes (r : Row) : Bool :=
  match read limits r.input, r.expected with
  | none, none => true
  | some v, some bytes => write limits v == some bytes
  | _, _ => false
where
  read := Impl.JsonText.read
  write := Impl.JsonText.write

def checks : IO (List (String × Bool)) := do
  let root ← Repos.findRoot (← IO.currentDir)
  let text ← IO.Process.run
    { cmd := "python3", args := #["-I", (root / "run" / "RunTest" / "Json" / "corpus.py").toString] }
  let lines := (text.splitOn "\n").filter (!·.isEmpty)
  let rows := lines.filterMap Row.parse
  let accepted := rows.filter (·.expected.isSome)
  return [("every line of the corpus is a row", rows.length == lines.length),
    ("the corpus has 318 files, of which 70 are accepted",
      rows.length == 318 && accepted.length == 70),
    ("no accepted file is one that a JSON parser must refuse",
      accepted.all fun r => !r.name.startsWith "n_"),
    ("a changed expectation fails",
      accepted.all fun r => !{ r with expected := none }.passes &&
        !{ r with expected := r.expected.map fun (b : ByteArray) => b.push 0 }.passes)] ++
    rows.map fun r => (s!"{r.name}: {if r.expected.isSome then "read and written again" else "refused"}",
      r.passes)

end RunTest.Suite.JsonText
