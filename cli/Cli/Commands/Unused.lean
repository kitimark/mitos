module

public import Cli.Commands.Known
public meta import Cli.Declared

public section

/-!
# `mitos unused`: to what does nobody come from these starting points

It follows who names what, so a type that only a signature has is used. An experiment. It never says that something can go: a name that it lists was not found.
-/

namespace Cli.Commands
open Mitos Decl

/-- What runs or is looked at without a use in the code. In Lean a theorem is there for a reader, and a declaration with an attribute or an instance can be taken by Lean itself. In Go
code outside of the repository can use what has a capital letter, but not in a program or under `internal/`. -/
def isStart (programs : Std.HashSet String) (d : Decl) (line : String) : Bool :=
  let last := lastPart (plain d.name)
  inTest d.file || ["main", "init"].contains last ||
    if d.file.endsWith ".lean" then ["@[", "instance", "theorem", "lemma", "example", "initialize", "syntax", "macro", "elab", "notation", "simproc"].any fun w => (line.splitOn w).length > 1
    else d.file.endsWith ".go" && !programs.contains (folderOf d.file) && !(d.file.splitOn "/").contains "internal" && -- A method of a type that has a small letter is not exported.
      ((((d.name.splitOn "/").getLastD "").splitOn ".").drop 1).all fun p => p.toList.head?.any Char.isUpper

/-- These rows, or with more than 40 of them each folder with its count and its first names. -/
def rowsByFolder (all : Bool) (ds : List Decl) : List String :=
  if all || ds.length ≤ 40 then ds.map fun d => s!"  {d.name}  {Commands.placeOf d}" else
    let folders := ds.foldl (init := (∅ : Std.HashMap String (List Decl))) fun m d => m.insert (folderOf d.file) (d :: m.getD (folderOf d.file) [])
    let sizes := (folders.toList.map fun (f, ds) => (f, ds.reverse)).mergeSort fun a b => a.2.length > b.2.length || a.2.length == b.2.length && a.1 ≤ b.1
    sizes.map fun (f, ds) =>
      let shown := if ds.length ≤ 6 then ds else ds.take 3
      s!"  {ds.length} in {if f == "" then "." else f}: {", ".intercalate (shown.map fun d => s!"{shortName d} {(d.file.splitOn "/").getLastD ""}:{d.first}")}{if ds.length > shown.length then ", …" else ""}"

/-- What a person looks at together. With names after `--from` a theorem of Lean is no start, so many are in the list, and somebody can want to keep them as what they say. -/
def groupOf (samples : Std.HashSet String) (name : String) (d : Decl) (line : String) : String :=
  if !d.file.endsWith ".lean" then "" else
    let words := line.splitOn " "
    if words.any ["theorem", "lemma"].contains then "theorems" else if samples.contains name then "only an example, a `#guard` or a command uses them" else
      if words.contains "instance" then "instances, which Lean can take by itself" else "the rest"

#guard groupOf ∅ "a" { name := "a", file := "A.lean", first := 1, last := 1 } "private theorem a : b" == "theorems" && groupOf ∅ "a" { name := "a", file := "a.go", first := 1, last := 1 } "func a()" == ""
#guard groupOf (.ofList ["a"]) "a" { name := "a", file := "A.lean", first := 1, last := 1 } "def a := 1" == "only an example, a `#guard` or a command uses them"

/-- What stands before the name without the comment in front, such as `@[simp] theorem a`. A word of a comment is no word of the code. -/
def behindComment (text : String) : String :=
  let t := text.trimAsciiStart.copy
  if t.startsWith "/--" then "-/".intercalate ((t.splitOn "-/").drop 1) else t

#guard behindComment "/-- Each instance. -/\n@[simp] def a" == "\n@[simp] def a" && behindComment "@[simp]\ndef a" == "@[simp]\ndef a"

/-- A theorem with a comment of its own (`/-- … -/`) is a promise to a reader, and not a step to another theorem. So it is a start, whatever else is named. `first` is the first line with the comment. -/
def isPromise (file head first : String) : Bool :=
  file.endsWith ".lean" && first.trimAsciiStart.startsWith "/--" && (head.splitOn " ").any ["theorem", "lemma"].contains

#guard isPromise "a.lean" "private theorem a : b" "/-- It holds. -/" && !isPromise "a.lean" "theorem a : b" "theorem a : b := c" && !isPromise "a.lean" "def a := 1" "/-- For the theorem. -/"

def unused (args : List String) : IO UInt32 := do
  let o ← options "unused" args
  if o.names.isEmpty then throw (.userError "unused takes folders or files")
  let root ← root
  let folders ← o.names.mapM (fromRoot root)
  let readers ← readersOf o.lang
  let known := (← files root).filter fun f => !aside f && ofLangs readers f && showers.any (·.reads f)
  let here := known.filter (inFolders folders)
  if here.isEmpty then throw (.userError s!"no code is in {", ".intercalate o.names}")
  let read := (spoken.map (·.1)).filter fun r => here.any (codeFor r)
  let w ← wired root (wiringsOf read) (direct := true) (only := read)
  unless w.lost.isEmpty do throw (.userError s!"not read: {reasons (w.lost.map (·.2))}")
  let (ps, unread) ← parse root (known.filter fun f => read.any (codeFor · f))
  let all := ps.flatMap fun p => (p.decls.filter (·.kind == .named)).map fun d => 
      let h := Head.of d.file false d.first (p.text.extract (d.first - 1) d.last).toList
      (d, h.text ++ " " ++ if d.file.endsWith ".lean" then behindComment ("\n".intercalate (p.text.extract (d.first - 1) h.line).toList) else p.text.getD (d.first - 1) "")
  let promises := (ps.flatMap fun p => (p.decls.filter (·.kind == .named)).filter fun d => isPromise d.file (Head.of d.file false d.first (p.text.extract (d.first - 1) d.last).toList).text (p.text.getD (d.first - 1) ""))
  let programs := Std.HashSet.ofList (all.filterMap fun (d, _) => if d.file.endsWith ".go" && lastPart d.name == "main" then some (folderOf d.file) else none)
  let k := Known.of w
  let (nameOf, whole) := (k.nameOf, k.whole)
  let starts ← if o.from_.isEmpty then pure ((all.filter fun (d, l) => isStart programs d l).map (nameOf ·.1) ++
      -- What a file does by itself: a `#guard` of Lean, and the code of a module of TypeScript at its margin, with what it imports.
      w.files ++ (w.files.filter (codeFor "ts")).map fun f => ".".intercalate (f.splitOn ".").dropLast) else
    pure <| promises.map (nameOf ·) ++ (← o.from_.mapM fun n => do
      -- A pattern, such as `Cli.Proofs.*_complete`.
      if n.contains '*' then
        let ds := (all.map fun (d, _) => nameOf d).filter (globMatch n ·)
        if ds.isEmpty then throw (.userError s!"no name fits {n}")
        return ds
      match w.look n with | [] => throw (.userError s!"nothing is named {n}") | ss => pure (ss.map (whole ·.name))).flatten
  let some seen := Mitos.ask w.graph { wires := w.config.wires } (k.states starts) | throw (.userError "the search did not pass its check")
  -- One part of a thing that is used uses the thing, and the rest of it is named there too.
  let wholes (ns : List String) := ns.foldl (init := (∅ : Std.HashSet String)) fun s n =>
    let ps := n.splitOn "."
    (List.range ps.length).foldl (fun s k => s.insert (".".intercalate (ps.take (k + 1)))) s
  let come := wholes (starts ++ seen.states.map (whole ·.name))
  let samples ← if o.from_.isEmpty then pure ∅ else
    let some s := Mitos.ask w.graph { wires := w.config.wires } (k.states (w.files.filter (·.endsWith ".lean"))) | throw (.userError "the search did not pass its check")
    pure (wholes (s.states.map (whole ·.name)))
  let groupOf (d : Decl) (l : String) := if o.from_.isEmpty then "" else groupOf samples (nameOf d) d l
  let mine := all.filter fun (d, _) => inFolders folders d.file && !inTest d.file
  let (there, dark) := mine.partition fun (d, _) => k.listed.contains (nameOf d)
  let lone := there.filter fun (d, _) => !come.contains (nameOf d)
  -- What goes with the type or the object around it needs no row of its own.
  let names := Std.HashSet.ofList (lone.map (·.1.name))
  let owner (d : Decl) := ".".intercalate (d.name.splitOn ".").dropLast
  let alone := lone.filter fun (d, _) => !names.contains (owner d)
  let parts := lone.length - alone.length
  -- They have to be deleted with it.
  let withIt (d : Decl) : Nat := (lone.filter fun (e, _) => e.name.startsWith (d.name ++ ".")).length
  -- A library calls a method through an interface, and a loop the functions of an object. Then nobody writes the name.
  let owners := Std.HashSet.ofList (all.map (·.1.name))
  let (quiet, lone) := alone.partition fun (d, l) => if d.file.endsWith ".go" then l.startsWith "func (" else codeFor "ts" d.file && owners.contains (owner d)
  let goes := if parts == 0 then "" else s!"{many parts "more name"} {if parts == 1 then "goes" else "go"} with these, such as the parts of a type. --json says how many for each."
  let open_ := unique (seen.holes.map (·.why))
  let text := s!"{lone.length} of {many there.length "name"} in {", ".intercalate o.names}: nobody was found who comes to them from {if o.from_.isEmpty then "a main, a test, a theorem, or what Go exports" else ", ".intercalate o.from_}"
  let promised := if o.from_.isEmpty then [] else promises.filter fun d => inFolders folders d.file && !inTest d.file
  if o.json then
    IO.println (Lean.Json.mkObj [("result", text), ("unused", .arr (lone.map fun (d, l) => Lean.Json.mkObj ([("name", Lean.Json.str d.name), ("at", .str (Commands.placeOf d)), ("lines", .num (d.last + 1 - d.first)), ("names_with_it", .num (withIt d))] ++ if groupOf d l == "" then [] else [("group", .str (groupOf d l))])).toArray), ("only_by_a_value", .arr (quiet.map fun (d, _) => Lean.Json.mkObj [("name", d.name), ("at", s!"{d.file}:{d.first}")]).toArray), ("not_known", .arr (dark.map fun (d, _) => Lean.Json.str d.name).toArray),
      ("promises", .arr (promised.map fun d => Lean.Json.mkObj [("name", .str d.name), ("at", .str (Commands.placeOf d))]).toArray), ("open_because", .arr ((unread ++ open_).map Lean.Json.str).toArray)]).pretty
    return 0
  IO.println text
  unless goes == "" do IO.println goes
  let groups := (lone.map fun (d, l) => groupOf d l).eraseDups.mergeSort
  for g in groups do
    let mine := (lone.filter fun (d, l) => groupOf d l == g).map (·.1)
    unless g == "" do IO.println s!"{many mine.length "name"}, {many ((mine.map fun d => d.last + 1 - d.first).sum) "line"}: {g}"
    for l in cutTo (if o.all then 1000000 else max 15 (60 / groups.length)) (rowsByFolder o.all mine) do IO.println l
  unless quiet.isEmpty do
    IO.println s!"{many quiet.length "more name"} that only an interface or a value can come to, such as a method of an interface that nobody calls:"
    for l in cutTo (if o.all then 1000000 else 10) (rowsByFolder o.all (quiet.map (·.1))) do IO.println l
  if max lone.length quiet.length > 40 && !o.all then IO.println "Each name: --all, or ask about one folder."
  unless promised.isEmpty do
    IO.println s!"{many promised.length "theorem"} with a doc comment {if promised.length == 1 then "counts" else "count"} as used{if o.all then ":" else ". --all names them"}"
    if o.all then for l in rowsByFolder true promised do IO.println l
  unless dark.isEmpty do IO.println s!"Not known, since no reader has them: {many dark.length "name"}, such as {", ".intercalate ((dark.take 3).map (·.1.name))}"
  unless open_.isEmpty do IO.println s!"Something can still come to them, at {many open_.length "place"}: {(open_.headD "")}"
  IO.println "Not seen: a use by a name that only a run knows, by a library that asks for a method, or by code outside. Ask `mitos uses` before you delete one."
  return 0

end Cli.Commands
