module

public import Coverage.Judge
meta import Coverage.Judge

public section

/-!
# The results of one version, as they are kept in a file

The first line is `# <version>`. Each other line has a few cells with a tab between them: first what was asked, and then what came out.
-/

namespace Coverage

/-- What stands in one line. `α` is what came out. -/
structure Format (α : Type) where
  /-- What was asked. -/
  asked : List String
  results : List String
  read : List Result → Option α
  write : α → List Result

/-- `eval/coverage/today.tsv`. -/
def casesFormat : Format Results where
  asked := ["case"]
  results := ["ask start --to target", "ask target --back"]
  read | [to, back] => some ⟨to, back⟩ | _ => none
  write r := [r.to, r.back]

/-- `eval/coverage/projects/<name>.tsv`. -/
def projectFormat : Format Result where
  asked := ["question", "name"]
  results := ["result"]
  read | [r] => some r | _ => none
  write r := [r]

structure Stored (α : Type) where
  version : String
  /-- The cells that say what was asked, with a tab between them, and what came out. -/
  rows : List (String × α)
  deriving DecidableEq, Repr

private def rowOf {α : Type} (f : Format α) (line : String) : Except String (String × α) := do
  let cells := line.splitOn "\t"
  let results ← (cells.drop f.asked.length).mapM fun w => match Result.ofWord? w with
    | some r => pure r
    | none => throw s!"{w} is no result. There are {", ".intercalate (Result.all.map (·.word))}"
  let some r := f.read results | throw s!"it does not have these cells with a tab between them: {", ".intercalate (f.asked ++ f.results)}"
  return ("\t".intercalate (cells.take f.asked.length), r)

/-- A line that is misspelled or there twice is an error. Without that a result could be compared with the wrong one. -/
def Format.load {α : Type} (f : Format α) (text : String) : Except String (Stored α) := do
  let first :: rest := text.splitOn "\n" | throw "it is empty"
  unless first.startsWith "# " do throw "line 1 has to be `# <version>`"
  let rows ← (rest.zipIdx 2).foldlM (init := []) fun rows (line, n) => do
    if line == "" || line.startsWith "#" then return rows
    let row ← (rowOf f line).mapError fun e => s!"line {n}: {e}"
    if rows.any (·.1 == row.1) then throw s!"line {n}: {row.1} is there twice"
    return rows ++ [row]
  return ⟨(first.drop 2).copy, rows⟩

def Format.text {α : Type} (f : Format α) (s : Stored α) : String :=
  s!"# {s.version}\n# {"\t".intercalate (f.asked ++ f.results)}\n" ++
    String.join (s.rows.map fun (asked, r) => "\t".intercalate (asked :: (f.write r).map (·.word)) ++ "\n")

#guard let s : Stored Results := ⟨"v 1", [("go/a", ⟨.reached, .open_⟩), ("ts/a", ⟨.tooWide, .missed⟩)]⟩
  (casesFormat.load (casesFormat.text s)).toOption == some s
#guard let s : Stored Result := ⟨"v", [("f --back\ta.g", .open_), ("f --back\ta.h", .missed)]⟩
  (projectFormat.load (projectFormat.text s)).toOption == some s

end Coverage
