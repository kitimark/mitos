module

public import Cli.Found
public import Cli.Routes
public import Cli.RuleBook
public import Cli.Lake
public import Mitos.Walk

public section

/-!
# What a project says about its own wiring

`mitos.toml` is the only place where it is written. Everything after this file sees a `Config`, so another
format would need a second parser and nothing else.
-/

namespace Cli
open Mitos

/-- A kind of thing that a walk can stand on, such as `operation`. -/
structure Point where
  name : String
  /-- Answers list these first. -/
  main : Bool := false
  /-- One of these that leads nowhere is a finding. -/
  mustLead : Bool := false
  deriving Repr

/-- A link that a person wrote. -/
structure Written where
  rel : String
  src : String
  dst : String
  /-- Where the link is in the project, if the person said so. -/
  place : Option String
  /-- The line of the row itself. -/
  row : Place
  deriving Repr

structure Rule where
  says : String
  start : String
  never : List String := []
  must : List String := []
  deriving Repr

structure Config where
  /-- Wirings that come with Mitos, such as `grpc`. -/
  uses : List String := []
  readers : List String := []
  /-- Folders of Lake packages with a reader of the project's own. -/
  extensions : List String := []
  wires : List Wire := []
  points : List Point := []
  links : List Written := []
  /-- Relations that have all their links in the file. A person vouches for that. -/
  complete : List String := []
  rules : List Rule := []
  deriving Repr

def Config.append (a b : Config) : Config :=
  ⟨a.uses ++ b.uses, (a.readers ++ b.readers).eraseDups, a.extensions ++ b.extensions, (a.wires ++ b.wires).eraseDups, a.points ++ b.points,
    a.links ++ b.links, a.complete ++ b.complete, a.rules ++ b.rules⟩

/-- What code outside of the project got, and a function of a library that the project calls. A walk does not list them, since nobody wants to hear of each
`fmt.Println`. A question can be about such a function. -/
def library := "library"
/-- From code to a function of a library that it calls. -/
def callsOut := "calls out"

/-- From an operation to a function that runs before its handler, and to what such a function runs. -/
def middleware := "runs first"
/-- From an operation to middleware that hands its request on to this handler. It stands around other handlers too, so no walk goes on from it: what it runs besides has links of its own. -/
def passes := "goes through"
/-- As `runs first`, where only the type says that this one can run. -/
def middlewareFits := "can run first"
/-- From an operation to what its middleware gives a library. -/
def middlewareGives := "gives first"

/-- The wires that lead through a library, for each kind of code. No person has to write them. -/
def Config.withLibrary (c : Config) : Config :=
  let kinds := ((c.wires.filter fun w => w.rel == "uses" || w.rel == "runs").map (·.target)).eraseDups
  { c with wires := (c.wires ++ kinds.flatMap fun k => ([⟨k ++ " at the start", "takes", false, library⟩, ⟨k, "gives", false, library⟩, ⟨library, "keeps", false, library⟩, ⟨library, if k == "declaration" then runsLean else "runs it", false, k⟩, ⟨k, callsOut, false, library⟩] ++
      -- Middleware is a step on the way from an operation to its handler, and serves nothing.
      (if k != "declaration" && c.wires.any (·.target == "operation") then [⟨"operation", middleware, false, k⟩, ⟨"operation", passes, false, k ++ " at the start"⟩, ⟨"operation", middlewareFits, false, k⟩, ⟨"operation", middlewareGives, false, library⟩] else []) : List Wire)).eraseDups }

/-- Whether what a client sends over HTTP is followed to the routes that can take it. -/
def Config.http (c : Config) : Bool := c.wires.contains ⟨"operation at the start", meets, false, "operation"⟩

/-- What a `NO` about Go or TypeScript is not about, or nothing. There a value can lead on without a call: one goroutine
sends it, and another one acts on it. Which one, no type says. Lean has no such thing. -/
def Config.notFollowed (c : Config) : Option String :=
  if c.readers.any (· != "lean") then
    some s!"This is about calls. What goes through {Book.away c.http} is not followed. A [[link]] in mitos.toml adds it."
  else none

def Config.keys : List Lean.Name := [`use, `extensions, `wire, `point, `link, `complete, `rule]

/-- The wirings that come with Mitos. They are written as a project would write them. -/
def builtIn : List (String × String) := [
  ("grpc", include_str ".." / "wiring" / "grpc.toml"), ("http", include_str ".." / "wiring" / "http.toml"), ("lean", include_str ".." / "wiring" / "lean.toml")]

/-- What each wiring reads, in the words that people type. `grpc` also follows code without gRPC, so its name alone misleads. -/
def languages : List (String × List String) := [("grpc", ["Go", "TypeScript", "JavaScript", "C", "C++"]), ("http", ["Go", "TypeScript", "JavaScript"]), ("lean", ["Lean"])]

/-- The wiring that a name in `use` means: its own name, or a language that it reads. -/
def wiringOf (asked : String) : Option String :=
  let a := asked.toLower
  if builtIn.any (·.1 == a) then some a else
    let a := ([("golang", "go"), ("ts", "typescript"), ("js", "javascript"), ("lean4", "lean"), ("cpp", "c++")].lookup a).getD a
    (languages.find? (·.2.any (·.toLower == a))).map (·.1)

#guard ["go", "Go", "golang", "typescript", "ts", "javascript", "JS", "grpc"].all (wiringOf · == some "grpc")
#guard ["lean", "Lean", "lean4"].all (wiringOf · == some "lean") && ["soap", "", "rust"].all (wiringOf · == none)
-- Each wiring says what it reads, and only the wirings that are there are named.
#guard languages.map (·.1) == builtIn.map (·.1)

/-- The names for `use`, each with its languages. -/
def wirings : String := " and ".intercalate (languages.map fun (n, ls) =>
  s!"`{n}` for {", ".intercalate ls}{if n == "grpc" then " (with or without gRPC)" else ""}")

/-! Each of these reads one key, and a value of another kind is an error. `Lake.lean` leaves such a value out, which is right for a
file that Lake has checked. Here a link would be lost without a word. -/

section Read
variable (file : String) (t : Lake.Toml.Table) (k : Lean.Name)

private def text? : Except String (Option String) := match t.find? k with
  | none => pure none
  | some (.string _ s) => pure (some s)
  | some _ => throw s!"{file}: `{k}` has to be a text in quotes"

private def flag : Except String Bool := match t.find? k with
  | none => pure false
  | some (.boolean _ b) => pure b
  | some _ => throw s!"{file}: `{k}` has to be true or false, without quotes"

private def texts : Except String (List String) := match t.find? k with
  | none => pure []
  | some (.string _ s) => pure [s]
  | some (.array _ xs) => xs.toList.mapM fun
    | .string _ s => pure s
    | _ => throw s!"{file}: `{k}` has something that is no text in quotes"
  | some _ => throw s!"{file}: `{k}` has to be a list of texts"

private def rows : Except String (List Lake.Toml.Table) := match t.find? k with
  | none => pure []
  | some (.array _ xs) => xs.toList.mapM fun
    | .table _ x => pure x
    | _ => throw s!"{file}: `{k}` has a row that is no table"
  | some _ => throw s!"{file}: `{k}` is a list, so each row starts with [[{k}]]"

end Read

/-- Read one file. `more` is the keys that belong to others. -/
def Config.ofToml (file text : String) (more : List Lean.Name) (t : Lake.Toml.Table) : Except String Config := do
  let only (what : String) (ks : List Lean.Name) (t : Lake.Toml.Table) : Except String Unit :=
    for k in t.keys do unless ks.contains k do throw s!"{file}: unknown key {k}{what}"
  only "" (keys ++ more) t
  let need (what : String) (t : Lake.Toml.Table) (k : Lean.Name) : Except String String :=
    do match ← text? file t k with
    | some "" | none => throw s!"{file}: {what} has no `{k}`"
    | some s => pure s
  let wires ← (← rows file t `wire).mapM fun x => do
    only " in a wire" [`from, `follow, `to, `back] x
    pure ({ source := ← need "a wire" x `from, rel := ← need "a wire" x `follow, target := ← need "a wire" x `to, back := ← flag file x `back } : Wire)
  let points ← (← rows file t `point).mapM fun x => do
    only " in a point" [`name, `show, `must_lead] x
    pure ({ name := ← need "a point" x `name, main := ← flag file x `show, mustLead := ← flag file x `must_lead } : Point)
  let links ← (← rows file t `link).mapM fun x => do
    only " in a link" [`rel, `from, `to, `at] x
    pure ({ rel := ← need "a link" x `rel, src := ← need "a link" x `from, dst := ← need "a link" x `to, place := ← text? file x `at, row := ⟨file, lineOf text x `from⟩ } : Written)
  let rules ← (← rows file t `rule).mapM fun x => do
    only " in a rule" [`says, `from, `never, `must] x
    let r : Rule := { says := ← need "a rule" x `says, start := ← need "a rule" x `from, never := ← texts file x `never, must := ← texts file x `must }
    if r.never.isEmpty == r.must.isEmpty then throw s!"{file}: the rule \"{r.says}\" needs `never` or `must`, and not both"
    pure r
  return { uses := ← texts file t `use, readers := ← texts file t `readers, extensions := (← texts file t `extensions).map clean, wires, points, links
           complete := ← texts file t `complete, rules }

private def parseConfig (file text : String) (more : List Lean.Name) : IO Config := do
  match ← parseToml file text with
  | .error e => throw (.userError e)
  | .ok t => match Config.ofToml file text more t with
    | .error e => throw (.userError e)
    | .ok c => pure c

/-- What the file itself says, without the wirings that it uses. -/
def Config.said (file text : String) : IO Config := parseConfig file text [`check, `skip, `ignore, `draft]

/-- The wiring that brings a reader. -/
def wiringFor (reader : String) : String := if reader == "lean" then "lean" else "grpc"

/-- The file, with the wirings that it uses. With `only` no other reader than these is in it, and no wiring that has none of them. -/
def Config.load (file text : String) (extra : List String := []) (only : List String := []) : IO Config := do
  let own ← Config.said file text
  let mut c := own
  let mut used := []
  let needed := only.map wiringFor
  for u in own.uses ++ extra ++ needed do
    if !needed.isEmpty && (wiringOf u).any (fun n => !needed.contains n && (n != "http" || !needed.contains "grpc")) then continue
    let some n := wiringOf u | throw (.userError s!"{file}: `use` names {u}. Mitos has {wirings}")
    -- The same readers find both, so whoever asks for gRPC gets the routes too. Without them each page would end at the operation that it sends.
    used := used ++ if n == "grpc" then ["grpc", "http"] else [n]
  for u in used.eraseDups do
    let some (_, text) := builtIn.find? (·.1 == u) | throw (.userError s!"{file}: no wiring is named {u}")
    c := (← parseConfig u text [`readers]).append c
  unless only.isEmpty do
    -- A link of a wiring that was left out on purpose is no slip of the pen.
    let all ← builtIn.flatMapM fun (u, text) => return (← parseConfig u text [`readers]).wires.map (·.rel)
    c := { c with readers := c.readers.filter only.contains, links := c.links.filter fun l => c.wires.any (·.rel == l.rel) || !all.contains l.rel }
  -- A row that no reader and no person can fill is a slip of the pen.
  for w in c.links do
    unless c.wires.any (·.rel == w.rel) do throw (.userError s!"{file}: a link says `{w.rel}`, which no wire follows. Here it can be {", ".intercalate (unique (c.wires.map (·.rel)))}")
  for r in c.complete do
    unless c.wires.any (·.rel == r) do throw (.userError s!"{file}: `complete` names `{r}`, which no wire follows")
  for p in c.points do
    unless c.wires.any fun w => w.source == p.name || w.target == p.name do
      throw (.userError s!"{file}: no wire touches the point `{p.name}`")
  return c

end Cli
