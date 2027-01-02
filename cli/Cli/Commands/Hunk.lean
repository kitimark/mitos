module

public import Init

public section

/-! # What `git diff -U0` says: which lines of which file changed -/

namespace Cli.Commands

/-- Lines that changed together. A count of 0 says that there are none on this side. -/
structure Hunk where
  old : String
  new : String
  /-- The old text, as Git names it. -/
  blob : String := ""
  oldFirst : Nat := 0
  oldMany : Nat := 0
  newFirst : Nat := 0
  newMany : Nat := 0
  deriving BEq, Repr

private def range (s : String) : Option (Nat × Nat) := match (s.drop 1).copy.splitOn "," with
  | [a] => a.toNat?.map (·, 1)
  | [a, n] => do return (← a.toNat?, ← n.toNat?)
  | _ => none

/-- Each hunk of a diff with `-U0 --full-index --no-prefix`. A file without one, such as a binary one, is a hunk without lines. A line of code that looks like a head of the diff is
no head, since each hunk says how many lines it has. -/
def hunksOf (diff : String) : List Hunk := Id.run do
  let mut out : Array Hunk := #[]
  let mut file : Hunk := { old := "", new := "" }
  let mut left := 0
  let mut bare := false
  for l in diff.splitOn "\n" do
    if left > 0 then
      unless l.startsWith "\\" do left := left - 1
      continue
    if l.startsWith "diff --git " then
      if bare then out := out.push file
      (file, bare) := ({ old := "", new := "" }, true)
    else if l.startsWith "index " then file := { file with blob := (((l.drop 6).copy).splitOn "..").headD "" }
    else if l.startsWith "--- " then file := { file with old := name l }
    else if l.startsWith "+++ " then file := { file with new := name l }
    else if l.startsWith "rename from " then file := { file with old := (l.drop 12).copy }
    else if l.startsWith "rename to " then file := { file with new := (l.drop 10).copy }
    else if l.startsWith "@@ " then
      match (l.splitOn " ").drop 1 with
      | a :: b :: _ => if let (some (x, n), some (y, m)) := (range a, range b) then
          out := out.push { file with oldFirst := x, oldMany := n, newFirst := y, newMany := m }
          (left, bare) := (n + m, false)
      | _ => pure ()
  return (if bare then out.push file else out).toList
where name (l : String) : String := let n := ((l.drop 4).copy.splitOn "\t").headD ""; if n == "/dev/null" then "" else n

private def sample := "diff --git a.go a.go\nindex 11..22 100644\n--- a.go\n+++ a.go\n@@ -3 +3,2 @@ func f() {\n-x\n+--- b\n+@@ -1 +1 @@\n@@ -9,2 +10,0 @@\n-a\n-b\ndiff --git b.png b.png\nindex 1..2\nBinary files differ\ndiff --git old.go new.go\nrename from old.go\nrename to new.go\n"
#guard hunksOf sample == [⟨"a.go", "a.go", "11", 3, 1, 3, 2⟩, ⟨"a.go", "a.go", "11", 9, 2, 10, 0⟩, ⟨"", "", "1", 0, 0, 0, 0⟩, ⟨"old.go", "new.go", "", 0, 0, 0, 0⟩]

end Cli.Commands
