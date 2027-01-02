module

public import Cli.Commands.Outline
meta import Cli.Commands.At.Hit
public import Cli.Commands.At.Hit

public section

/-!
# `mitos at`: in which declaration each of these lines is

`rg -n word | mitos at`. The parser of the language says it, so a nested function or a method of a class is right, where "the last line with `func`" is a guess.
-/

namespace Cli.Commands
open Decl

def atLines (args : List String) : IO UInt32 := do
  let o ← options "at" args
  let root ← root
  let readers ← readersOf o.lang
  let mut given := o.names.filter (· != "-")
  -- `rg -n word a.go` writes no file, and then the lines are of this one.
  let only ← match given with
    | [f] => if (hitOf f).isNone && (← System.FilePath.pathExists s!"{root}/{((← (fromRoot root f).toBaseIO).toOption.getD f)}") then pure (some f) else pure none
    | _ => pure none
  if only.isSome then given := []
  if given.isEmpty || o.names.contains "-" then given := given ++ (lines (← (← IO.getStdin).readToEnd)).map fun l => only.elim l (ofFile · l)
  let mut hits : Array (String × Nat) := #[]
  let mut strange : Array String := #[]
  let mut names : Std.HashMap String String := {}
  for g in given do
    match hitOf g with
    | none => unless g == "--" || isAround g do strange := strange.push g
    | some (f, a, b) =>
      let file ← match names[f]? with
        | some p => pure p
        | none =>
          let here := (← (fromRoot root f).toBaseIO).toOption.getD f
          -- `git grep --full-name` and `mitos` write paths from the root.
          let isHere ← System.FilePath.pathExists s!"{root}/{here}"
          let isThere ← System.FilePath.pathExists s!"{root}/{f}"
          let p := if isHere then here else if isThere then f else ""
          names := names.insert f p; pure p
      if file == "" then strange := strange.push g else for n in [a : b + 1] do hits := hits.push (file, n)
  if hits.isEmpty && strange.isEmpty then throw (.userError "at takes lines such as a.go:120, or the output of `rg -n word` or `git grep -n word` on standard input")
  let all := unique (hits.toList.map (·.1))
  let (mine, other) := all.partition fun f => showers.any (·.reads f)
  let (mine, other) := (mine.filter (ofLangs readers), other ++ if readers.isEmpty then [] else mine.filter (!ofLangs readers ·))
  let (ps, unread) ← parse root mine true
  let mut out : Array (Parsed × List (Row × List Nat) × List Nat) := #[]
  for p in ps do
    let ns := ((hits.toList.filter (·.1 == p.file)).map (·.2)).mergeSort |>.eraseDups
    let rows := rowsOf p.decls p.text true
    let of := ns.map fun n => (n, (aroundIn p.decls n).bind fun d => rows.find? fun r => r.decl.place == d.place && r.decl.kind == d.kind)
    let rs := unique (of.filterMap fun (_, r) => r.map (·.decl.place))
    out := out.push (p, rs.filterMap fun pl => (rows.find? fun r => r.decl.place == pl && r.decl.kind != .part).map fun r => (r, (of.filter fun (_, x) => x.any (·.decl.place == pl)).map (·.1)), (of.filter (·.2.isNone)).map (·.1))
  let numbers (ns : List Nat) := " ".intercalate (ns.map toString)
  let hitsOf (f : String) := ((hits.toList.filter (·.1 == f)).map (·.2)).mergeSort.eraseDups
  let odd := if strange.isEmpty then [] else [s!"{many strange.size "line"} of the input {if strange.size == 1 then "is" else "are"} no `file:line`, or the file is not here (`rg -nH` writes the file too): {(strange[0]!.take 100).copy}"]
  let why := odd ++ unread ++ brokenIn ps
  let more := why ++ other.map (fun f => s!"{f} was not read, with the lines {numbers (hitsOf f)}") ++
    out.toList.filterMap fun (p, _, no) => if no.isEmpty then none else some s!"{p.file} has no declaration at {numbers no}"
  match o.form with
  | "name" => for (_, rs, _) in out do for (r, _) in rs do (for n in r.names.take 1 do IO.println n)
              sayOpen more
  | "line" => for (p, rs, _) in out do for (r, _) in rs do IO.println s!"{p.file}:{r.head.line}:{r.head.text}"
              sayOpen more
  | "json" =>
    IO.println (Lean.Json.mkObj [("rows", .arr (out.toList.flatMap fun (_, rs, _) => rs.map fun (r, ns) => (rowJson r).setObjVal! "hits" (Lean.toJson ns)).toArray), ("open_because", .arr (more.map Lean.Json.str).toArray)]).pretty
    return 0
  | _ =>
    for w in why do IO.println s!"? {w}"
    for (p, rs, no) in out do
      IO.println p.file
      for (r, ns) in rs do IO.println s!"  {rangeOf r.decl} {shortName r.decl}{if r.names.length > 1 then s!" and {r.names.length - 1} more" else ""}{if ns == (List.range (r.decl.last + 1 - r.decl.first)).map (· + r.decl.first) && ns.length > 1 then "" else s!"  @ {numbers ns}"}"
      unless no.isEmpty do IO.println s!"  in no declaration  @ {numbers no}"
    for f in other do IO.println s!"{f}\n  not read  @ {numbers (hitsOf f)}"
    return if why.isEmpty then 0 else 3

end Cli.Commands
