module

public import Cli.Commands.Ask
public import Cli.Commands.Show.Window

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
    else d.file.endsWith ".go" && !programs.contains (folderOf d.file) && !(d.file.splitOn "/").contains "internal" && last.toList.head?.any Char.isUpper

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
  let w ← wired root ((spoken.filter (read.contains ·.1)).map (·.2.2)).eraseDups (direct := true) (only := read)
  unless w.lost.isEmpty do throw (.userError s!"not read: {reasons (w.lost.map (·.2))}")
  let (ps, unread) ← parse root (known.filter fun f => read.any (codeFor · f))
  let all := ps.flatMap fun p => (p.decls.filter (·.kind == .named)).map fun d => (d, (Head.of d.file false d.first ((p.text.extract (d.first - 1) d.last).toList)).text ++ " " ++ (p.text.getD (d.first - 1) ""))
  let programs := Std.HashSet.ofList (all.filterMap fun (d, _) => if d.file.endsWith ".go" && lastPart d.name == "main" then some (folderOf d.file) else none)
  let code := w.written
  let whole (n : String) := code.whole n
  let listed := w.spots.foldl (init := (∅ : Std.HashMap String (List State))) fun m (k, n) => m.insert (whole n) (⟨k, n⟩ :: m.getD (whole n) [])
  -- A reader tells two things of one name apart, such as `a/Main.lean/main`, so a declaration is found by its place.
  let spans := w.spans.foldl (init := (∅ : Std.HashMap (String × String) (List Span))) fun m s => let k := (s.file, lastPart (((s.name.splitOn "/").getLastD s.name))); m.insert k (s :: m.getD k [])
  let nameOf (d : Decl) : String := if listed.contains d.name then d.name else
    ((spans.getD (d.file, lastPart (plain d.name)) []).find? fun s => d.first ≤ s.first && s.first ≤ d.last && listed.contains (whole s.name)).elim d.name (whole ·.name)
  let starts ← if o.from_.isEmpty then pure ((all.filter fun (d, l) => isStart programs d l).map (nameOf ·.1) ++
      -- What a file does by itself: a `#guard` of Lean, and the code of a module of TypeScript at its margin, with what it imports.
      w.files ++ (w.files.filter (codeFor "ts")).map fun f => ".".intercalate (f.splitOn ".").dropLast) else
    pure (← o.from_.mapM fun n => do match w.look n with | [] => throw (.userError s!"nothing is named {n}") | ss => pure (ss.map (whole ·.name))).flatten
  let some seen := Mitos.ask w.graph { wires := w.config.wires } (starts.flatMap (listed.getD · [])) | throw (.userError "the search did not pass its check")
  -- One part of a thing that is used uses the thing, and the rest of it is named there too.
  let come := (starts ++ seen.states.map (whole ·.name)).foldl (init := (∅ : Std.HashSet String)) fun s n =>
    let ps := n.splitOn "."
    (List.range ps.length).foldl (fun s k => s.insert (".".intercalate (ps.take (k + 1)))) s
  let mine := all.filter fun (d, _) => inFolders folders d.file && !inTest d.file
  let (there, dark) := mine.partition fun (d, _) => listed.contains (nameOf d)
  let lone := there.filter fun (d, _) => !come.contains (nameOf d)
  let open_ := unique (seen.holes.map (·.why))
  let text := s!"{lone.length} of {many there.length "name"} in {", ".intercalate o.names}: nobody was found who comes to them from {if o.from_.isEmpty then "a main, a test, a theorem, or what Go exports" else ", ".intercalate o.from_}"
  if o.json then
    IO.println (Lean.Json.mkObj [("result", text), ("unused", .arr (lone.map fun (d, _) => Lean.Json.mkObj [("name", d.name), ("at", Commands.placeOf d), ("lines", (d.last + 1 - d.first : Nat))]).toArray), ("not_known", .arr (dark.map fun (d, _) => Lean.Json.str d.name).toArray),
      ("open_because", .arr ((unread ++ open_).map Lean.Json.str).toArray)]).pretty
    return 0
  IO.println text
  for l in cutTo (if o.all then 1000000 else 100) (lone.map fun (d, _) => s!"  {d.name}  {Commands.placeOf d}") do IO.println l
  unless dark.isEmpty do IO.println s!"Not known, since no reader has them: {many dark.length "name"}, such as {", ".intercalate ((dark.take 3).map (·.1.name))}"
  unless open_.isEmpty do IO.println s!"Something can still come to them, at {many open_.length "place"}: {(open_.headD "")}"
  IO.println "Not seen: a use by a name that only a run knows, by a library that asks for a method, or by code outside. Ask `mitos uses` before you delete one."
  return 0

end Cli.Commands
