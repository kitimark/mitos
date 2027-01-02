module

public import Cli.Commands.Forms
public import Cli.Commands.At.Hit

public section

/-!
# `mitos outline`: what is in a file, without the code
-/

namespace Cli.Commands
open Decl

private def line (r : Row) : String :=
  let pad := String.ofList (List.replicate (2 + 2 * r.deep) ' ')
  s!"{pad}{rangeOf r.decl} {r.head.text}{if r.members > 0 then s!" ({many r.members "member"})" else ""}{if r.inside > 0 then s!" ({many r.inside "function"} inside)" else ""}{if r.decl.broken.isSome then " ?" else ""}{if r.head.comment == "" then "" else "  // " ++ r.head.comment}"

def rowJson (r : Row) : Lean.Json := .mkObj [("file", r.decl.file), ("first", r.decl.first), ("last", r.decl.last), ("line", r.head.line), ("kind", r.head.kind), ("names", .arr (r.names.map Lean.Json.str).toArray),
  ("signature", r.head.text), ("comment", r.head.comment), ("members", r.members), ("inside", r.inside), ("unsure", r.decl.broken.isSome)]

/-- How many functions are right inside of each long one. -/
private def counted (ds : List Decl) (rs : List Row) : List Row :=
  rs.map fun r => if r.decl.kind != .unnamed && r.decl.long then { r with inside := (rightIn r.decl ds).length } else r

/-- `a.ts:make` or `a.ts:120-900`, if there is no file with that name: the file, and the function or the lines. -/
private def partAsked (root a : String) : IO (Option (String × String)) := do
  let ps := a.splitOn ":"
  if ps.length < 2 || (← System.FilePath.pathExists s!"{root}/{← fromRoot root a}") then return none
  return some (":".intercalate ps.dropLast, ps.getLastD "")

/-- What is right inside of one function, or of the long one that these lines are in. -/
private def opened (root file part : String) (o : Options) : IO UInt32 := do
  let p ← fromRoot root file
  unless ← System.FilePath.pathExists s!"{root}/{p}" do throw (.userError s!"there is no file {file}")
  let (ps, unread) ← parse root [p] true
  let some f := ps.head? | throw (.userError s!"{file} cannot be read as text")
  let lines := (hitOf s!"{p}:{part}").map (·.2)
  let d ← match lines with
    | some (n, _) => match around (f.decls.filter (·.kind != .inner)) n with
      | some d => pure d
      | none => throw (.userError s!"{file} has no declaration in line {n}")
    | none => match meant [{ name := part }] f.decls with
      | [d] => pure d
      | [] => throw (.userError s!"{file} declares no {part}. `mitos outline {file}` says what is in it")
      | ds => throw (.userError ("\n".intercalate (s!"{ds.length} things are named {part} there. Give a line of the one that is meant:" :: (ds.take 20).map fun d => s!"  {file}:{d.first}  {d.name}")))
  -- The members of a class are there without this. What is in a method comes with its name.
  let inside := (rightIn d f.decls).filter fun e => lines.all fun (a, b) => a ≤ e.first && (a == b || e.first ≤ b)
  let rows := counted f.decls (rowsOf inside f.text true)
  let why := unread ++ brokenIn ps
  match o.form with
  | "name" => for r in rows do for n in r.names do IO.println n
              return ← sayOpen why
  | "line" => for r in rows do IO.println s!"{p}:{r.head.line}:{r.head.text}"
              return ← sayOpen why
  | "json" => IO.println (Lean.Json.mkObj [("rows", .arr (rows.map rowJson).toArray), ("open_because", .arr (why.map Lean.Json.str).toArray)]).pretty; return 0
  | _ => pure ()
  for w in why do IO.println s!"? {w}"
  IO.println s!"{d.name}  {d.file}:{d.first}-{d.last}  {if rows.isEmpty then "no function with a name" else many rows.length "function"} right inside of it{if lines.isSome then " in these lines" else ""}"
  let (shown, left) := cut (fun r => (line r).length / 50) (if o.all then 1000000 else o.max.getD 400) (if o.all then 100000000 else o.max.getD 400) rows
  for r in shown do IO.println (line r)
  if let some r := rows[shown.length]? then IO.println s!"… and {left} more: mitos outline {file}:{r.decl.first}-{d.last}"
  return 0

def outline (args : List String) : IO UInt32 := do
  let o ← options "outline" args
  if o.names.isEmpty then throw (.userError "outline takes files and folders")
  let root ← root
  if let [a] := o.names then if let some (file, part) := ← partAsked root a then return ← opened root file part o
  let readers ← readersOf o.lang
  let asked ← (unique o.names).mapM fun a => return (a, ← fromRoot root a)
  let mut known : List String := []
  let mut found : List String := []
  let mut others : List String := []
  for (a, p) in asked do
    if ← System.FilePath.isDir s!"{root}/{p}" then
      if known.isEmpty then known ← files root
      let here := known.filter (inFolders [p])
      let (code, rest) := here.partition fun f => showers.any (·.reads f) && ofLangs readers f
      if here.isEmpty then throw (.userError s!"Git knows no file in {a}")
      (found, others) := (found ++ code, others ++ rest)
    else if ← System.FilePath.pathExists s!"{root}/{p}" then
      unless showers.any (·.reads p) do throw (.userError s!"{a} is in no language that `mitos outline` reads: {shownLanguages}")
      found := found ++ [p]
    else throw (.userError s!"there is no file {a}")
  let named := Std.HashSet.ofList (asked.map (·.2))
  let (ps, unread) ← parse root (unique found) true
  let why := unread ++ brokenIn ps
  let rows := ps.map fun p => (p, counted p.decls (rowsOf (p.decls.filter (·.kind != .inner)) p.text o.all))
  match o.form with
  | "name" => for (_, rs) in rows do for r in rs do for n in r.names do IO.println n
              return ← sayOpen why
  | "line" => for (p, rs) in rows do for r in rs do IO.println s!"{p.file}:{r.head.line}:{r.head.text}"
              return ← sayOpen why
  | "json" => IO.println (Lean.Json.mkObj [("rows", .arr (rows.flatMap (·.2.map rowJson)).toArray), ("open_because", .arr (why.map Lean.Json.str).toArray)]).pretty; return 0
  | _ => pure ()
  for w in why do IO.println s!"? {w}"
  -- Why code is as it is stands there, and no list of names says it.
  let about := unique (← asked.filterMapM fun (_, p) => readmeOf root p)
  unless about.isEmpty do IO.println s!"How it works: {", ".intercalate (about.take 3)}"
  let most := if o.all then 1000000 else o.max.getD 400
  let mut room := most
  let mut left : Array (String × Nat × Nat) := #[]
  for (p, rs) in rows do
    let size := p.text.size - (if p.text.back? == some "" then 1 else 0)
    let isOther := inTest p.file && !named.contains p.file && !o.all
    -- 50 signs are a line, so 400 lines are never more than about 20,000 signs.
    let need := max (rs.length + 1) ((rs.map fun r => (line r).length + 1).sum / 50)
    if isOther || need > room then left := left.push (p.file, size, rs.length); continue
    room := room - need
    let quiet := if o.all then 0 else (p.decls.filter (·.kind == .unnamed)).length - (rs.filter (·.decl.kind == .unnamed)).length
    IO.println s!"{p.file}  {many size "line"}{if quiet > 0 then s!", {quiet} without a name not shown (--all)" else ""}"
    let mut space := ""
    for r in rs do
      if r.deep == 0 && p.file.endsWith ".lean" then if let some s := spaceOf r.decl.name r.head.text then
        if s != space then IO.println (if s == "" then "no namespace" else s!"namespace {s}")
        space := s
      IO.println (line r)
  let (tests, big) := left.toList.partition fun (f, _, _) => inTest f && !named.contains f
  unless big.isEmpty do
    IO.println s!"Not shown, for more than {most} lines (--max <lines>, or ask for one of them):"
    for (f, n, k) in big.take 60 do IO.println s!"  {f}  {n} lines, {k} declarations"
    -- Of very many files the folders say more.
    let rest := (big.drop 60).map fun (f, n, k) => (folderOf f, n, k)
    for d in unique (rest.map (·.1)) do
      let own := rest.filter (·.1 == d)
      IO.println s!"  {d}/  {many own.length "file"}, {(own.map (·.2.1)).sum} lines, {(own.map (·.2.2)).sum} declarations"
  unless tests.isEmpty do IO.println s!"Tests, not shown (--all, or ask for one): {", ".intercalate ((tests.take 8).map fun (f, n, k) => s!"{f} ({n} lines, {k} declarations)")}{if tests.length > 8 then s!" and {tests.length - 8} more files" else ""}"
  unless others.isEmpty do
    let ends := unique (others.map fun f => let n := (f.splitOn "/").getLastD ""; if (n.drop 1).contains '.' then "." ++ ending f else n)
    IO.println s!"Not read: {many others.length "file"} of other kinds ({", ".intercalate (ends.take 6)}{if ends.length > 6 then ", …" else ""})"
  return 0

end Cli.Commands
