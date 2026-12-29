module

public import Cli.Repo

public section

/-!
# The file `case`: what `mitos` says, and what is true
-/

namespace Cli.Trial

/-- What has to be so about the output of a command. -/
inductive Expect where
  | has (text : String)
  | lacks (text : String)
  | exit (code : Nat)
  deriving BEq, Repr

structure Case where
  /-- Commands before the question. -/
  first : List String := []
  ask : String := ""
  /-- What `mitos` prints and is wrong. -/
  wrong : List Expect := []
  /-- A command that shows what really happens. -/
  truth : String := ""
  shown : List Expect := []
  deriving BEq, Repr

def Case.form : String := "  do: <command>      none or more, before the question
  ask: mitos …       the question
  says: <text>       what mitos prints and is wrong, one or more
  lacks: <text>      what mitos leaves out, none or more
  truth: <command>   what shows the right answer
  shows: <text>      what that command prints, or `exit: <number>` for how it ends"

/-- The rows have one order, so that each expectation is about the command before it. -/
def Case.parse (text : String) : Except String Case := do
  let mut c : Case := {}
  for l in lines text do
    let key :: rest@(_ :: _) := l.splitOn ":" | throw s!"this row has no `key: value`: {l}"
    let v := (":".intercalate rest).trimAscii.copy
    -- An empty text is in each output.
    if v == "" then throw s!"`{key}:` is empty"
    let (asked, told) := (c.ask != "", c.truth != "")
    match key, asked, told with
    | "do", false, _ => c := { c with first := c.first ++ [v] }
    | "ask", false, _ =>
      unless v.startsWith "mitos " do throw "`ask:` has to start with mitos"
      c := { c with ask := v }
    | "says", true, false => c := { c with wrong := c.wrong ++ [.has v] }
    | "lacks", true, false => c := { c with wrong := c.wrong ++ [.lacks v] }
    | "truth", true, false => c := { c with truth := v }
    | "shows", _, true => c := { c with shown := c.shown ++ [.has v] }
    | "exit", _, true =>
      let some n := v.toNat? | throw s!"`exit:` needs a number, not {v}"
      c := { c with shown := c.shown ++ [.exit n] }
    | _, _, _ => throw s!"`{key}:` is unknown, or not in its place"
  -- Output that only lacks something can be an error of another kind.
  unless c.wrong.any (· matches .has _) do throw "`says:` is missing"
  if c.shown.isEmpty then throw "`truth:` with `shows:` or `exit:` is missing"
  return c

/-- What a command did. -/
structure Did where
  code : Nat
  out : String

def Expect.holds (d : Did) : Expect → Bool
  | .has t => (d.out.splitOn t).length > 1
  | .lacks t => (d.out.splitOn t).length == 1
  | .exit n => d.code == n

def Expect.text : Expect → String
  | .has t => s!"it says: {t}"
  | .lacks t => s!"it lacks: {t}"
  | .exit n => s!"it ends with {n}"

/-- What the case claims and what did not happen. If nothing is left, the case shows a wrong answer. -/
def Case.notSo (c : Case) (answer truth : Did) : List String :=
  let failed (command : String) (d : Did) (es : List Expect) := (es.filter (!·.holds d)).map fun e => s!"not so for `{command}`: {e.text}"
  failed c.ask answer c.wrong ++ failed c.truth truth c.shown

end Cli.Trial
