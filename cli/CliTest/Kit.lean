module

public import Lean.Data.Json
public import Cli.Repo
public import Cli.RuleBook

public section

/-!
# What a suite is made of

A suite records checks and prints nothing, so suites run side by side. It has the names of the repository's other
driver (`gate-test/MitosGateTest/Suite.lean`): `CheckM`, `expect`, `Suite`. That driver is a part of the gate, which
`mitos` does not use, so nothing is shared. New here are projects that a suite makes, changes and runs `mitos` in.

- **One case cannot hide or change another.** `Project.case` catches what a case throws, and puts the project back.
- **An edit that changes nothing is an error.** So a planted fault is really there when `mitos` runs.
- **A failed check shows the command and all that it printed.**
-/

namespace CliTest
open Lean (Json)
open System (FilePath)

structure Checked where
  name : String
  ok : Bool
  detail : String := ""

abbrev CheckM := StateRefT (Array Checked) IO

/-- What the driver gives to each suite. -/
structure Context where
  /-- The folder `cli/` of the checkout. -/
  cli : FilePath
  /-- An empty folder for this suite alone. -/
  tmp : FilePath

structure Suite where
  /-- The file `Suite/<name>.lean`. -/
  name : String
  run : Context → CheckM Unit

def expect (name : String) (ok : Bool) (detail : String := "") : CheckM Unit :=
  modify (·.push { name, ok, detail := if ok then "" else detail })

def expectEq {α : Type} [BEq α] [Repr α] (name : String) (got want : α) : CheckM Unit :=
  expect name (got == want) s!"got {repr got}\nwant {repr want}"

/-- The checks of `act` with its name in front. What it throws is a failed check, and the suite goes on. -/
def group (name : String) (act : CheckM Unit) : CheckM Unit := do
  let before ← getModify fun _ => #[]
  try
    act
    if (← get).isEmpty then expect "has a check" false "the case ended without one"
  catch e => expect "runs to its end" false (toString e)
  modify fun mine => before ++ mine.map fun c => { c with name := s!"{name}: {c.name}" }

/-! ### Programs -/

def has (text part : String) : Bool := (text.splitOn part).length > 1

/-- A program that ended. -/
structure Ran where
  command : String
  code : UInt32
  out : String
  err : String

def Ran.show (r : Ran) : String := s!"$ {r.command}\nexit {r.code}\n{r.out}{r.err}"

def Ran.code? (r : Ran) (want : UInt32) (name : String := "exit code") : CheckM Unit :=
  expect name (r.code == want) s!"exit {r.code}, not {want}\n{r.show}"

/-- Each part is somewhere in what the program printed. For wording that a user relies on, and for errors. -/
def Ran.says (r : Ran) (parts : List String) : CheckM Unit :=
  for p in parts do expect s!"says {p}" (has (r.out ++ r.err) p) r.show

/-- Whether an answer says that something can be missing. "None that TypeScript resolves" says so only if a place comes after it. -/
def openText (out : String) : Bool := has out "missing: can be" || has out "Not resolved, and" || has out "Links can be missing there"

/-- What `ask` and `uses` say when nothing can be missing, and when something can. Both are answers, so both end with 0. A walk through TypeScript nearly always meets a place that
is not resolved, so for `ask` only another hole counts. -/
def Ran.whole (r : Ran) (name : String := "nothing can be missing") : CheckM Unit := do
  r.code? 0; expect name (!openText (if r.command.startsWith "mitos ask" then r.out.replace "Not resolved, and" "" else r.out) && !has r.out "not known.") r.show
def Ran.opens (r : Ran) (name : String := "something can be missing") : CheckM Unit := do r.code? 0; expect name (openText r.out) r.show

def Ran.silent (r : Ran) (part : String) : CheckM Unit :=
  expect s!"does not say {part}" (!has (r.out ++ r.err) part) r.show

def exec (dir : FilePath) (cmd : String) (args : Array String) : IO Ran := do
  let o ← IO.Process.output { cmd, args, cwd := some dir }
  return ⟨" ".intercalate (cmd :: args.toList), o.exitCode, o.stdout, o.stderr⟩

/-- A step that has to work before there is anything to check. -/
def must (dir : FilePath) (cmd : String) (args : Array String) : IO String := do
  let r ← exec dir cmd args
  unless r.code == 0 do throw (.userError s!"a step of the test failed\n{r.show}")
  return r.out

/-! ### JSON

An answer that lacks a key is an error and not an empty list. -/

def key (j : Json) (k : String) : IO Json :=
  match j.getObjVal? k with
  | .ok v => return v
  | .error _ => throw (.userError s!"no key {k} in {j.compress.take 400}")

def flag (j : Json) (k : String) : IO Bool := do IO.ofExcept (← key j k).getBool?
def text (j : Json) (k : String) : IO String := do IO.ofExcept (← key j k).getStr?
def items (j : Json) (k : String) : IO (List Json) := do return (← IO.ofExcept (← key j k).getArr?).toList
def texts (j : Json) (k : String) : IO (List String) := do (← items j k).mapM fun x => IO.ofExcept x.getStr?

/-- What comes over HTTP stands apart in an answer. A test that asks for all of it sees both parts. -/
def overHttp (j : Json) : Option Json := (j.getObjVal? "over_http").toOption
def allItems (j : Json) (k : String) : IO (List Json) := do return (← items j k) ++ (← (overHttp j).toList.mapM (items · k)).flatten

/-! ### Projects -/

/-- A Git repository of the suite's own. -/
structure Project where
  dir : FilePath
  mitos : FilePath

def Project.git (p : Project) (args : Array String) : IO String := must p.dir "git" args

def Project.write (p : Project) (file text : String) : IO Unit := do
  let path := p.dir / file
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text

def Project.read (p : Project) (file : String) : IO String := IO.FS.readFile (p.dir / file)
def Project.append (p : Project) (file text : String) : IO Unit := do p.write file ((← p.read file) ++ text)
def Project.remove (p : Project) (file : String) : IO Unit := do
  if ← (p.dir / file).isDir then IO.FS.removeDirAll (p.dir / file) else IO.FS.removeFile (p.dir / file)

/-- Put `new` in the place of `old`, which has to be there exactly once. -/
def Project.edit (p : Project) (file old new : String) : IO Unit := do
  match (← p.read file).splitOn old with
  | [a, b] => p.write file (a ++ new ++ b)
  | parts => throw (.userError s!"{file} has {parts.length - 1} times, and not once: {old}")

/-- Put `new` in the place of all from `first` up to `last`, which stays. -/
def Project.editTo (p : Project) (file first last new : String) : IO Unit := do
  let [a, rest] := (← p.read file).splitOn first | throw (.userError s!"{file} does not have once: {first}")
  let _ :: more@(_ :: _) := rest.splitOn last | throw (.userError s!"{file} does not have {last} after {first}")
  p.write file (a ++ new ++ last ++ last.intercalate more)

def Project.commit (p : Project) : IO Unit := do
  discard <| p.git #["add", "-A"]
  discard <| p.git #["commit", "-qm", "test", "--allow-empty"]

private def Context.start (c : Context) (name : String) : IO Project := do
  let p : Project := ⟨c.tmp / name, c.cli / ".lake" / "build" / "bin" / "mitos"⟩
  IO.FS.createDirAll p.dir
  discard <| p.git #["init", "-q", "-b", "main"]
  discard <| p.git #["config", "user.name", "test"]
  discard <| p.git #["config", "user.email", "test@example.invalid"]
  return p

/-- A project with these files, all in its first commit. -/
def Context.project (c : Context) (name : String) (files : List (String × String)) : IO Project := do
  let p ← c.start name
  for (f, t) in files do p.write f t
  p.commit
  return p

/-- A project with the tracked files below `folder` of the checkout. `prepare` runs before the first commit. -/
def Context.copy (c : Context) (name : String) (folder : FilePath) (prepare : Project → IO Unit := fun _ => pure ()) :
    IO Project := do
  let p ← c.start name
  let tracked := ((← must folder "git" #["ls-files", "-z"]).splitOn "\x00").filter (· != "")
  if tracked.isEmpty then throw (.userError s!"Git tracks nothing in {folder}")
  for f in tracked do p.write f (← IO.FS.readFile (folder / f))
  prepare p
  p.commit
  return p

/-- One case. After it the project is again as the last commit, with its build output. -/
def Project.case (p : Project) (name : String) (act : CheckM Unit) : CheckM Unit := do
  group name act
  try
    discard <| p.git #["reset", "-q", "--hard"]
    discard <| p.git #["clean", "-fdq"]
  catch e => expect s!"{name}: the project is put back" false (toString e)

def Project.run (p : Project) (args : List String) (folder : String := ".") : IO Ran := do
  let r ← exec (p.dir / folder) p.mitos.toString args.toArray
  return { r with command := "mitos " ++ " ".intercalate args }

/-- The same with these variables, or without one of them. -/
def Project.runWith (p : Project) (env : Array (String × Option String)) (args : List String) : IO Ran := do
  let out ← IO.Process.output { cmd := p.mitos.toString, args := args.toArray, cwd := some p.dir, env }
  return { code := out.exitCode, out := out.stdout, err := out.stderr, command := "mitos " ++ " ".intercalate args }

/-- The same with this on standard input. -/
def Project.runGiven (p : Project) (input : String) (args : List String) : IO Ran := do
  let out ← IO.Process.output { cmd := p.mitos.toString, args := args.toArray, cwd := some p.dir } (some input)
  return { code := out.exitCode, out := out.stdout, err := out.stderr, command := "mitos " ++ " ".intercalate args }

/-- Run with `--json`, and give the answer. `code` is 0 if nothing can be missing, and 3 if something can be. `mitos checks` ends with it. `ask` and `uses` end with 0
for each answer, and say it in the answer. -/
def Project.answer (p : Project) (code : UInt32) (args : List String) : CheckM Json := do
  let r ← p.run (args ++ if ["ask", "uses"].contains (args.headD "") then ["--json", "--all"] else ["--json"])
  let asks := ["ask", "uses"].contains (args.headD "")
  r.code? (if asks then 0 else code)
  match Json.parse r.out with
  | .ok j =>
    let raw ← flag j "complete"
    -- What code outside of the project can give is a remark for a person. Here it counts as complete: nothing of the project can be missing.
    let complete := raw || (← match ← (key j "missing").toBaseIO with
      | .ok m => do
        if (m.getObjValAs? String "word").toOption != some "unless" then pure false else
          let held ← (← items m "unless").filterM fun u => return !(← texts u "reasons").isEmpty
          held.allM fun u => return [Cli.Book.strangers, Cli.Book.gives].contains (← text u "says")
      | .error _ => pure false)
    -- What a type checker resolves is never called all, so then it counts whether a place was not resolved.
    let missing := (key j "missing").toBaseIO
    let resolved ← match ← missing with
      | .ok m => pure ((m.getObjValAs? String "word").toOption == some "resolved")
      | .error _ => pure false
    let places ← if resolved then do pure !(← items (← key j "missing") "unless").isEmpty else pure false
    let opened := (← (overHttp j).mapM (text · "missing")) == some "can be"
    let http := (← (overHttp j).mapM (flag · "complete")).getD true
    -- A walk through TypeScript nearly always meets such a place. So there 0 says that no other hole is there, and 3 that at least a place is.
    let isWalk := args.headD "" == "ask" && !args.contains "--direct"
    expect s!"is {if code == 0 then "complete" else "open"}" (if resolved then !complete && (if isWalk then if code == 0 then !opened else places || !http else (places || !http) == (code != 0))
      else (complete && (http || code == 0 && !opened)) == (code == 0)) r.show
    -- The line for people and the field for programs have to say the same.
    if asks then
      if let .ok w := (← key j "missing").getObjValAs? String "word" then
        -- An answer that needs only sentences is open if one of them belongs to a hole.
        let held ← (← items (← key j "missing") "unless").anyM fun u => return !(← texts u "reasons").isEmpty && (← text u "says") != Cli.Book.strangers
        expect "`missing` agrees with `complete`" ((w == "can be" || w == "resolved" || w == "unless" && held) == !raw) r.show
    return j
  | .error e => throw (.userError s!"no JSON: {e}\n{r.show}")

/-- The answer is open, and one of its reasons has this text. -/
def openFor (j : Json) (why : String) : CheckM Unit := do
  let reasons := (← texts j "open_because") ++ (← (overHttp j).toList.mapM (texts · "open_because")).flatten
  expect s!"open because {why}" (reasons.any (has · why)) s!"{reasons}"

end CliTest
