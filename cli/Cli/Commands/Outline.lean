module

public import Cli.Commands.Forms

public section

/-!
# `mitos outline`: what is in a file, without the code
-/

namespace Cli.Commands
open Decl

private def line (r : Row) : String :=
  let pad := String.ofList (List.replicate (2 + 2 * r.deep) ' ')
  s!"{pad}{rangeOf r.decl} {r.head.text}{if r.members > 0 then s!" ({many r.members "member"})" else ""}{if r.decl.broken.isSome then " ?" else ""}{if r.head.comment == "" then "" else "  // " ++ r.head.comment}"

def rowJson (r : Row) : Lean.Json := .mkObj [("file", r.decl.file), ("first", r.decl.first), ("last", r.decl.last), ("line", r.head.line), ("kind", r.head.kind), ("names", .arr (r.names.map Lean.Json.str).toArray),
  ("signature", r.head.text), ("comment", r.head.comment), ("members", r.members), ("unsure", r.decl.broken.isSome)]

def outline (args : List String) : IO UInt32 := do
  let o ← options "outline" args
  if o.names.isEmpty then throw (.userError "outline takes files and folders")
  let root ← root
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
  let (ps, unread) ← parse root (unique found)
  let why := unread ++ brokenIn ps
  let rows := ps.map fun p => (p, rowsOf p.decls p.text o.all)
  match o.form with
  | "name" => for (_, rs) in rows do for r in rs do for n in r.names do IO.println n
              return ← sayOpen why
  | "line" => for (p, rs) in rows do for r in rs do IO.println s!"{p.file}:{r.head.line}:{r.head.text}"
              return ← sayOpen why
  | "json" => IO.println (Lean.Json.mkObj [("rows", .arr (rows.flatMap (·.2.map rowJson)).toArray), ("open_because", .arr (why.map Lean.Json.str).toArray)]).pretty; return 0
  | _ => pure ()
  for w in why do IO.println s!"? {w}"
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
    for r in rs do IO.println (line r)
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
