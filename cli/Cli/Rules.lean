module

public import Cli.Ask
public import Cli.Spelled

public section

/-!
# `mitos rules`: whether what a project says of its wiring holds
-/

namespace Cli
open Mitos

structure Judged where
  rule : Rule
  verdict : Verdict
  notes : List String
  /-- Who resolved what the verdict rests on, if nobody can know more than that. -/
  by_ : List String := []

private def Wired.judgeOne (w : Wired) (r : Rule) : IO Judged := do
  let starts := w.look r.start
  let targets := r.never ++ r.must
  -- A name that is not there would make "never" true for no reason.
  let lost := (r.start :: targets).filter fun t => (w.look t).isEmpty
  unless lost.isEmpty do return ⟨r, .unknown, lost.map fun t => s!"nothing here is named {t}", []⟩
  let goal := Std.HashSet.ofList (w.withParts (targets.flatMap w.look))
  -- That a generic name can be one of its parts says nothing, unless the rule names that part.
  let named := (targets.filter (!·.contains '*')).flatMap w.look
  -- What only code outside can do is no doubt about the code that was read. The sentence stands below the rule.
  let free (o : Hole) := (w.ruleOf false o.why).outside
  let aside (o : Hole) := w.unresolved o.why || free o
  let sentences (os : List Hole) := (unique ((os.filter free).map fun o => (w.ruleOf false o.why).says)).map (s!"unless {·}")
  let mut frees := []
  let mut verdict := Verdict.holds
  let mut notes := #[]
  let mut by_ := []
  for s in starts do
    let a ← w.walk s false
    let test (x : State) := goal.contains x && x != s && (!isPart s x || named.contains x)
    let v := if r.must.isEmpty then a.answer.never test else a.answer.must test
    -- A place where a name can be used and nobody resolved it opens no rule. It says so in its words.
    let v ← if v == .unknown && a.answer.holes.all aside then
        frees := unique (frees ++ sentences a.answer.holes)
        pure (if r.must.isEmpty then .holds else .broken)
      else pure v
    unless v == .holds && r.never.isEmpty || v == .broken && r.must.isEmpty do by_ := unique (by_ ++ a.resolves)
    match v with
    | .holds => pure ()
    | .unknown =>
      if verdict == .holds then verdict := .unknown
      notes := notes ++ (a.doubts.map fun d => s!"not known from {s.name}: {d}").toArray
    | .broken =>
      verdict := .broken
      if r.must.isEmpty then
        for x in a.reached.filter test do
          notes := notes.push (s.name ++ String.join ((a.answer.way x).map fun (t, l) => s!"\n      -> {t.name}  {l.at_}"))
      else notes := notes.push s!"{s.name} does not reach it"
  -- A start with a `*` also stands for names that nobody listed. They do not lead to a target if all that does is known.
  let q : Query := { wires := w.config.wires }
  let more := if verdict == .holds && r.start.contains '*' then (w.unlisted q).filter (!free ·) else []
  if more.isEmpty then return ⟨r, verdict, notes.toList ++ (if verdict == .holds then frees else []), by_⟩
  if r.must.isEmpty && !targets.any (·.contains '*') then
    let some b := ask w.graph q.flip goal.toList | throw (.userError "the search did not pass its check")
    if b.holes.all aside then return ⟨r, .holds, unique (frees ++ sentences b.holes), unique (by_ ++ w.resolvers "" (b.states.map (·.name)))⟩
  return ⟨r, .unknown, (unique (more.map (·.why))).map fun d => s!"not known if there are more of {r.start}: {d}", []⟩

/-- A rule that holds without HTTP still does if nobody knows what goes over HTTP, and then it says so. -/
def Wired.judge (w : Wired) (r : Rule) : IO Judged := do
  let j ← w.judgeOne r
  if w.still.isNone || j.verdict != .unknown || r.never.isEmpty then return j
  let near ← w.butHttp.judgeOne r
  return if near.verdict == .holds then { near with notes := s!"over HTTP it is not known, for {many j.notes.length "reason"}" :: near.notes } else j

def Judged.text (j : Judged) (limit : Nat) : String :=
  let far := if j.by_.isEmpty then "" else s!", as far as {" and ".intercalate j.by_} resolves"
  let mark := match j.verdict with | .holds => s!"[holds{far}]" | .broken => s!"[BROKEN{far}]" | .unknown => "[not known]"
  "\n".intercalate (s!"{mark} {j.rule.says}" :: (j.notes.take limit).map ("    " ++ ·) ++
    if j.notes.length > limit then [s!"    … and {j.notes.length - limit} more (--all)"] else [])

end Cli
