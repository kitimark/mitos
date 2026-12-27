module

public import CliTest.Kit

public section

/-! The kit itself: what it must not let pass. -/

set_option autoImplicit false

namespace CliTest.Suite

/-- The checks that `act` records, apart from those of this suite. -/
private def inside (act : CheckM Unit) : CheckM (Array Checked) := do return (← (act.run #[] : IO _)).2

private def fails (act : IO Unit) : IO Bool := do try act; return false catch _ => return true

def kit : Suite where
  name := "Kit"
  run c := do
    let p ← c.project "p" [("a.txt", "one two one"), ("b.txt", "x <1> y <2> z")]
    expect "an edit of a text that is not there is an error" (← fails (p.edit "a.txt" "three" ""))
    expect "an edit of a text that is there twice is an error" (← fails (p.edit "a.txt" "one" ""))
    p.edit "a.txt" "two" "2"
    expectEq "an edit" (← p.read "a.txt") "one 2 one"
    p.editTo "b.txt" "<1>" "<2>" "-"
    expectEq "an edit of a range" (← p.read "b.txt") "x -<2> z"
    expect "a range without its end is an error" (← fails (p.editTo "b.txt" "x" "<9>" ""))
    let r ← inside do
      p.case "throws" do throw (.userError "stop")
      p.case "changes" do p.write "a.txt" "other"; p.write "new.txt" ""; expect "x" true
      p.case "empty" (pure ())
    expectEq "a case that throws fails, the next one runs, and one without a check fails" (r.map (·.ok)).toList [false, true, false]
    expectEq "a case is undone" (← p.read "a.txt", ← (p.dir / "new.txt").pathExists) ("one two one", false)
    expect "a missing key is an error" (← fails (discard <| key (.mkObj [("a", 1)]) "b"))

end CliTest.Suite
