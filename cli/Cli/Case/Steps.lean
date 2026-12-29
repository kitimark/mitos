module

public import Cli.Case.Text

public section

/-!
# What a case asks, and what is true

The file `case` of a made-up case has one row in each line:

    do: <command>       before the question. It can be left out
    ask: mitos …        the question
    says: <text>        what `mitos` prints and is wrong
    lacks: <text>       what it leaves out
    truth: <command>    what really happens
    shows: <text>       what this command prints
    exit: <number>      how it ends
-/

namespace Cli.Case

inductive Kind where
  | before | ask | truth
  deriving BEq, Repr

inductive Want where
  | says (text : String)
  | lacks (text : String)
  | exits (code : Nat)
  deriving BEq, Repr

structure Step where
  kind : Kind
  command : String
  wants : List Want := []
  deriving BEq, Repr

/-- How a command ended, with all that it printed. -/
structure Outcome where
  code : Nat
  text : String

def Want.holds (o : Outcome) : Want → Bool
  | .says t => (o.text.splitOn t).length > 1
  | .lacks t => (o.text.splitOn t).length == 1
  | .exits n => o.code == n

/-- Add one row to the steps so far, the last one first. -/
private def add (steps : List Step) (row : String) : Except String (List Step) := do
  let key := (row.takeWhile (· != ':')).copy
  let value := ((row.drop (key.length + 1)).trimAscii).copy
  if value == "" then throw s!"nothing stands after `{key}:`"
  let want (kind : Kind) (name : String) (w : Want) : Except String (List Step) := match steps with
    | s :: ss => if s.kind == kind then pure ({ s with wants := s.wants ++ [w] } :: ss) else throw s!"`{key}` has to come after `{name}`"
    | [] => throw s!"`{key}` has to come after `{name}`"
  match key with
  | "do" => return ⟨.before, value, []⟩ :: steps
  | "ask" => if value.startsWith "mitos " then return ⟨.ask, value, []⟩ :: steps else throw "`ask` has to start with `mitos`"
  | "truth" => return ⟨.truth, value, []⟩ :: steps
  | "says" => want .ask "ask" (.says value)
  | "lacks" => want .ask "ask" (.lacks value)
  | "shows" => want .truth "truth" (.says value)
  | "exit" => match value.toNat? with
    | some n => want .truth "truth" (.exits n)
    | none => throw "`exit` needs a number"
  | _ => throw "a row starts with do, ask, says, lacks, truth, shows or exit"

/-- The steps of a case. A question or a truth that says nothing to look for could not fail, so it is an error. The same goes for a
question with only `lacks`: when `mitos` stops with an error, it lacks everything. -/
def stepsOf (rows : List String) : Except String (List Step) := do
  let steps := (← (rows.filter (· != "")).foldlM add []).reverse
  for (k, name, wants) in [(Kind.ask, "ask", "says"), (.truth, "truth", "shows` or `exit")] do
    let mine := steps.filter (·.kind == k)
    if mine.isEmpty then throw s!"there is no `{name}`"
    if mine.any fun s => s.wants.all fun w => k == .ask && w matches .lacks _ then throw s!"`{name}` needs `{wants}` after it"
  return steps

private def fails (rows : List String) : Bool := !(stepsOf rows).isOk

#guard (stepsOf ["ask: mitos uses f", "says: c", "lacks: a: b", "truth: go run .", "exit: 2"]).toOption ==
  some [⟨.ask, "mitos uses f", [.says "c", .lacks "a: b"]⟩, ⟨.truth, "go run .", [.exits 2]⟩]
#guard fails []
#guard fails ["ask: mitos uses f", "says: f"]
#guard fails ["ask: mitos uses f", "truth: true", "exit: 0"]
#guard fails ["ask: mitos uses f", "lacks: f", "truth: true", "exit: 0"]
#guard fails ["ask: mitos uses f", "says: f", "truth: true"]
#guard fails ["ask: true", "says: f", "truth: true", "exit: 0"]
#guard fails ["ask: mitos uses f", "says: f", "exit: 0", "truth: true"]
#guard fails ["ask: mitos uses f", "says:", "truth: true", "exit: 0"]
#guard !(Want.exits 1).holds ⟨0, ""⟩ && (Want.lacks "b").holds ⟨0, "a"⟩ && !(Want.lacks "a").holds ⟨0, "a"⟩ && !(Want.says "b").holds ⟨0, "a"⟩

end Cli.Case
