module

public import Cli.Ask

public section

/-!
# `mitos rules`: whether what a project says of its wiring holds
-/

set_option autoImplicit false

namespace Cli
open Mitos

structure Judged where
  rule : Rule
  verdict : Verdict
  notes : List String

def Wired.judge (w : Wired) (r : Rule) : IO Judged := do
  let starts := w.find r.start
  let targets := r.never ++ r.must
  -- A name that is not there would make "never" true for no reason.
  let lost := (r.start :: targets).filter fun t => (w.find t).isEmpty
  unless lost.isEmpty do return ⟨r, .unknown, lost.map fun t => s!"nothing here is named {t}"⟩
  let goal := Std.HashSet.ofList (targets.flatMap w.find)
  let mut verdict := Verdict.holds
  let mut notes := #[]
  for s in starts do
    let a ← w.walk s false
    let test (x : State) := goal.contains (pair x) && pair x != s
    let v := if r.must.isEmpty then a.answer.never test else a.answer.must test
    match v with
    | .holds => pure ()
    | .unknown =>
      if verdict == .holds then verdict := .unknown
      notes := notes ++ (a.doubts.map fun d => s!"not known from {s.2}: {d}").toArray
    | .broken =>
      verdict := .broken
      if r.must.isEmpty then
        for x in a.reached.filter test do
          let steps := way a.into a.answer.start x
          notes := notes.push (s.2 ++ String.join (steps.map fun h => s!"\n      -> {h.after.vars.headD ""}  {h.link.place.text}"))
      else notes := notes.push s!"{s.2} does not reach it"
  return ⟨r, verdict, notes.toList⟩

def Judged.text (j : Judged) (limit : Nat) : String :=
  let mark := match j.verdict with | .holds => "[holds]" | .broken => "[BROKEN]" | .unknown => "[not known]"
  "\n".intercalate (s!"{mark} {j.rule.says}" :: (j.notes.take limit).map ("    " ++ ·) ++
    if j.notes.length > limit then [s!"    … and {j.notes.length - limit} more (--all)"] else [])

end Cli
