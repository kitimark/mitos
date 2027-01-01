module

public import Init

public section

/-! # One line of `rg -n` or `git grep -n` -/

namespace Cli.Commands

/-- `a.go:120`, `a.go:120:5:text`, `a.go:120-140` and `a.go:120:text`: the file, and the first and the last line. -/
def hitOf (l : String) : Option (String × Nat × Nat) :=
  let ps := l.splitOn ":"
  let number (s : String) : Option (Nat × Nat) := match s.splitOn "-" with
    | [a] => a.toNat?.map fun n => (n, n)
    | [a, b] => do let (a, b) := (← a.toNat?, ← b.toNat?); guard (a ≤ b); return (a, b)
    | _ => none
  (List.range ps.length).findSome? fun i => if i == 0 then none else do
    let (a, b) ← number (ps.getD i "")
    guard (a > 0)
    return (":".intercalate (ps.take i), a, b)

/-- A line that `rg -C` shows around a hit: `a.go-12-text`. -/
def isAround (l : String) : Bool := ((l.splitOn "-").drop 1).any fun p => p != "" && p.all Char.isDigit

#guard hitOf "a/b.go:12" == some ("a/b.go", 12, 12) && hitOf "b.go:12:5:x: 7" == some ("b.go", 12, 12) && hitOf "b.go:12-20" == some ("b.go", 12, 20) && hitOf "b.go:12:\tx := 1" == some ("b.go", 12, 12)
#guard hitOf "12:text" == none && hitOf "b.go" == none && isAround "a.go-12-text"

end Cli.Commands
