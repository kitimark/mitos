module

public import Cli.Facts
public import Cli.Uses
public import Std.Data.HashSet

public section

/-!
# The answer: each check that the change can affect, and what it compiles and reads
-/

namespace Cli
open Mitos

/-- One check that the change can affect. -/
structure Need where
  run : String
  when_ : String
  pr : Bool
  passed : Bool
  /-- Affected files that it compiles, without the changed ones. Those that use a change or may use it come first, then
  those of its own package, then the nearest to the change. -/
  compiles : List String
  /-- Those of them that use what changed, and those of which that is not known. -/
  using_ : List String
  unsure : List String
  /-- Changed files that it compiles or reads by itself. -/
  direct : List String
  /-- Whether it compiles one of the changed files itself. -/
  own : Bool
  /-- The affected files that it starts to build from. It compiles what they import too. -/
  roots : List State
  /-- What it makes besides modules, such as a program that it links. -/
  makes : List String

structure Reply where
  complete : Bool
  doubts : List String
  given : List String
  changed : Nat
  skipped : Nat
  reached : Nat
  needs : List Need
  stuck : List String
  /-- Changed Lean files that some check reads as text and none compiles. -/
  onlyRead : List String
  told : List (String × Spot)
  /-- Commands of CI for other tools that no row has. The answer is not about them. -/
  others : List (String × Spot)
  /-- Files that import a change, by what is known of their uses: it is used, it may be, and the reason if nothing is known. -/
  uses : Nat × Nat × Option String
  /-- The nearest uses, each with its line. -/
  first : List String

def reply (f : Facts) (passed : List String) (u : Uses := {}) : Option Reply := do
  let a ← ask (.of f.ledger) checksQuery (f.changed.map (⟨"changed", ·⟩))
  let changed := Std.HashSet.ofList f.changed
  let states := a.nearest.map (·.1)
  let ofKind (k : String) := (states.filter (·.point == k)).map (·.name)
  let hops := a.hops
  let back := hops.foldl (init := (∅ : Std.HashMap State (List State))) fun m (s, _, t) => m.insert t (s :: m.getD t [])
  -- These states, and all that leads to them.
  let before (ends : List State) : Std.HashSet State := Id.run do
    let mut seen : Std.HashSet State := {}
    let mut todo := ends
    for _ in [0:states.length + 1] do
      let new := unique (todo.filter (!seen.contains ·))
      if new.isEmpty then break
      seen := seen.insertMany new
      todo := new.flatMap (back.getD · [])
    return seen
  let compiled := before ((hops.filter fun (_, l, t) => t.point == "check" && l.rel == "builds").map (·.1))
  let needs := (states.filter (·.point == "check")).map fun check =>
    let run := check.name
    let row := (f.table.checks.find? (·.run == run)).getD { run }
    let home := row.package
    let leading := before [check]
    -- The nearest to the change first.
    let files := (states.filter fun s => s.point == "file" && leading.contains s && !changed.contains s.name).map (·.name)
    let (own, other) := files.partition (home != "" && below home ·)
    -- In its own package, what may use a change comes before what does so elsewhere: nobody else compiles it.
    let (using_, unsure) := (u.using_.contains, fun f => u.unsure.contains f && !u.using_.contains f)
    let first := own.filter using_ ++ own.filter unsure ++ other.filter using_ ++ other.filter unsure
    let into := hops.filter (·.2.2 == check)
    { run, when_ := row.when_, pr := row.pr, passed := passed.contains run, compiles := first ++ (own ++ other).filter fun f => !using_ f && !unsure f
      using_ := first.filter using_, unsure := first.filter unsure
      direct := unique ((into.filter (·.1.point == "changed")).map (·.1.name))
      own := into.any fun (s, l, _) => s.point == "changed" && l.rel == "builds"
      makes := (f.makes.filter (·.1 == run)).flatMap (·.2)
      roots := unique ((into.filter (·.2.1.rel == "builds")).map (·.1)) }
  let files := ofKind "file"
  let others := files.filter (!changed.contains ·)
  let stuck := unique ((a.stuck fun s => s.point != "check").map (·.name))
  return { complete := a.complete, doubts := unique (a.holes.map (·.why)), given := givenOf a
           changed := f.changed.length, skipped := f.skipped, reached := files.length, needs
           -- Files that a check may read come before those that only import one.
           stuck, onlyRead := f.changed.filter fun x => x.endsWith ".lean" && (x.splitOn "/").getLast? != some "lakefile.lean" &&
             !stuck.contains x && !compiled.contains ⟨"changed", x⟩
           told := f.told, others := f.others
           uses := ((others.filter u.using_.contains).length, (others.filter fun f => u.unsure.contains f && !u.using_.contains f).length, u.failed)
           first := u.first }

end Cli
