module

public import Coverage.Judge
meta import Coverage.Judge

public section

/-!
# The results of one version, as they are kept in `today.tsv`

The first line is `# <version>`, and each other line has a case and its two results with a tab between them.
-/

namespace Coverage

structure Stored where
  version : String
  rows : List (String × Results)
  deriving DecidableEq, Repr

private def rowOf (line : String) : Except String (String × Results) := do
  let [name, to, back] := line.splitOn "\t" | throw "it does not have a case and two results with a tab between them"
  let result (w : String) : Except String Result := match Result.ofWord? w with
    | some r => pure r
    | none => throw s!"{w} is no result. There are {", ".intercalate (Result.all.map (·.word))}"
  return (name, ⟨← result to, ← result back⟩)

/-- A line that is misspelled or there twice is an error. Without that a case could be compared with the wrong result. -/
def readStored (text : String) : Except String Stored := do
  let first :: rest := text.splitOn "\n" | throw "it is empty"
  unless first.startsWith "# " do throw "line 1 has to be `# <version>`"
  let rows ← (rest.zipIdx 2).foldlM (init := []) fun rows (line, n) => do
    if line == "" || line.startsWith "#" then return rows
    let row ← (rowOf line).mapError fun e => s!"line {n}: {e}"
    if rows.any (·.1 == row.1) then throw s!"line {n}: {row.1} is there twice"
    return rows ++ [row]
  return ⟨(first.drop 2).copy, rows⟩

def Stored.text (s : Stored) : String :=
  s!"# {s.version}\n# case\task start --to target\task target --back\n" ++
    String.join (s.rows.map fun (name, r) => s!"{name}\t{r.to.word}\t{r.back.word}\n")

#guard let s : Stored := ⟨"v 1", [("go/a", ⟨.reached, .open_⟩), ("ts/a", ⟨.tooWide, .missed⟩)]⟩; (readStored s.text).toOption == some s

end Coverage
