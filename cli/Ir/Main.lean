module

import Ir.Symbol
import Ir.Run
import Ir.Shared
import Ir.Solved
import Ir.Go
import Ir.Rows.All
import Ir.Rows.Rules

/-! # The program of the trial -/

open Ir Std
open Cli.Codec (encode decode writeNat)

def calls (us : List Ir.Unit) : List Call := us.flatMap fun u => u.steps.filterMap fun | .call c => some c | _ => none

/-- Does `a` lead to `b`? Only for the trial: reads the whole project. A call whose function is not known, and what a library gets, are marked. -/
def reach (prog root a b : String) : IO UInt32 := do
  -- More than one reader: `go,c` and `dir,dir`. Each has its own units, and `bySymbol` joins them.
  let pipes ← ((prog.splitOn ",").zip (root.splitOn ",")).mapM fun (p, r) => return (let q := (← start p [r] r); (q, q.stop))
  let stop := for (_, s) in pipes do s
  let only ← IO.getEnv "ONLY"
  let mut whose : List (Pipe × List String) := []
  for (p, _) in pipes do
    let .units ns _ ← p.send (.index []) | throw (.userError "no index")
    whose := (p, match only with | some w => ns.filter fun n => (w.splitOn ",").any (n.startsWith ·) | none => ns.filter (!·.endsWith " [test]")) :: whose
  let noRows := (← IO.getEnv "NOROWS").isSome
  let t0 ← IO.monoMsNow
  let read := (← whose.mapM fun (p, ns) => do match ← p.send (.read ns) with | .read r => return r | _ => throw (.userError "no units")).flatten
  let own := HashSet.ofList (whose.flatMap (·.2))
  let grown := if noRows then read else Rows.grown read own.contains
  -- This question is not about texts, and a large program has thousands of them in one place.
  let units := (grown ++ [bySymbol grown]).map (·.quiet.shared)
  stop
  let t1 ← IO.monoMsNow
  let loud := a == "--links" || (← IO.getEnv "STOP").isSome
  if loud then IO.eprintln s!"read {units.length} units, {units.foldl (fun n u => n + u.steps.length) 0} steps in {t1-t0} ms"
  let lib' := (← IO.getEnv "API").isSome
  let rules : Only.Rules := (Rows.Rules.of (units.map (·.name))).with' units
  let us := (units).map (·.quiet)
  let used := HashSet.ofList (us.flatMap fun u => u.impls.map (·.fn) ++ u.steps.filterMap fun | .call { callee := .known f, .. } | .is _ (.func f) => some f | _ => none)
  let rules := if lib' then { rules with api := fun F => !used.contains F.name } else rules
  let code := Only.Code.of us
  let stop := ((← IO.getEnv "STOP").bind String.toNat?).getD 1000000000
  let (X, facts) := Only.solved rules code us stop
  let t2 ← IO.monoMsNow
  if b == "edges" then  -- the same for the exact rule: where the value named by WHY is, and where it goes on from there
    let w := (← IO.getEnv "WHY").getD ""
    let some v := X.val.findIdx? fun v => (match v with | .obj o _ => o.text | .func f => f.text | .inst t => t | .any => "any" | _ => "") == w | throw (.userError "no such value")
    let inv := X.place.fold (fun (m : HashMap Nat Name) p i => m.insert i p) ∅
    let name (i : Nat) := ((inv[i]?).getD default).text
    for u in us do for x in u.steps do if let .is d v' := x then if X.val[v]? == some v' then IO.println s!"IS\t{((X.place[d]?).map name).getD d.text}"
    for i in [0:X.vals.size] do if X.vals[i]!.has v then IO.println s!"{name i}\t{String.intercalate "\t" (X.to[i]!.list.map name)}"
    return 0
  if (← IO.getEnv "STOP").isSome then
    let mut by' : HashMap String (Nat × Nat × Nat) := ∅
    let mut top : Array (Nat × Nat × Nat × String) := #[]
    let inv := X.place.fold (fun (m : HashMap Nat Name) p i => m.insert i p) ∅
    let tag : Only.Act → String
      | .load .. => "load" | .store .. => "store" | .call .. => "call" | .away .. => "away" | .lent .. => "lent" | .out => "out" | .ran .. => "ran"
      | .fill .. => "fill" | .first => "first" | .look .. => "look" | .gain .. => "gain" | .into .. => "into" | .dig .. => "dig" | .inside .. => "inside"
    for i in [0:X.vals.size] do
      let n := X.vals[i]!.size; let w := X.acts[i]!.list; let e := X.to[i]!.size
      if n == 0 && e == 0 then continue
      for k in w do let t := "act " ++ tag X.act[k]!; let (a, b, c) := by'.getD t (0, 0, 0); by' := by'.insert t (a + 1, b + n, c)
      let t := ((inv[i]?).getD default).text
      let kind := if t.endsWith "if full" then "if full" else if t.endsWith "box[*]" then "box" else if (t.splitOn " put ").length > 1 then "put" else if t.startsWith "inside " then "inside" else if t.endsWith "]" then "elements" else "place"
      let (a, b, c) := by'.getD kind (0, 0, 0); by' := by'.insert kind (a + 1, b + n, c + n * e)
      if n * (w.length + e) > 2000 then top := top.push (n, w.length, e, t)
    for (t, a, b, c) in by'.toList do IO.eprintln s!"{t}: {a}, {b} values, {c} along edges"
    if (← IO.getEnv "NAMES").isSome then
      for (q, i) in X.place.toList do IO.println s!"{X.vals[i]!.size}\t{X.acts[i]!.size}\t{X.to[i]!.size}\t{q.text}"
      return 0
    IO.eprintln s!"{X.place.size} names, {inv.size} places, {X.val.size} values, {X.goes.size} ways, {X.vals.foldl (· + ·.size) 0} values at places"
    for (n, w, e, t) in (top.qsort fun x y => x.1 * (x.2.1 + x.2.2.1) > y.1 * (y.2.1 + y.2.2.1)).toList.take 25 do IO.eprintln s!"{n} values, {w} acts, {e} out  {t}"
    let big := (List.range X.vals.size).foldl (fun b i => if (((inv[i]?).getD default).text.endsWith "box[*]") && X.vals[i]!.size > X.vals[b]!.size then i else b) 0
    let what := X.vals[big]!.list.take 60 |>.map fun v => (repr X.val[v]!).pretty 100000
    IO.eprintln s!"the largest box: {((inv[big]?).getD default).text}\n  {String.intercalate "\n  " what}"
    return 0
  if loud then IO.eprintln s!"solved in {t2-t1} ms, {facts} facts"
  let ok := Only.closed rules code X us
  if !ok then IO.eprintln "the check refuses it"
  let t3 ← IO.monoMsNow
  let mut next : HashMap String (List (String × String)) := ∅      -- from, to, why
  let mut holes : HashMap String (List String) := ∅
  for (a, b, w) in X.goes do
    if b == "?" then holes := holes.insert a (w :: holes.getD a []) else next := next.insert a ((b, w) :: next.getD a [])
  -- Here nobody joins the operations of a protocol, so each place that sends one is open. `mitos-rows ask` joins them.
  for c in calls us do if let .known f := c.callee then
    if f.unit == Rows.factUnit && f.word.startsWith "sends " && c.site.unit != Rows.factUnit then
      holes := holes.insert c.site.word (s!"{c.site.text} {f.word}, and this question does not join that" :: holes.getD c.site.word [])
  let all := units.flatMap fun u => u.fns.map (·.name.text)
  let abs := ((calls us).filterMap fun c => match c.callee with | .method _ m => some m.text | _ => none).eraseDups
  let bare (s : String) := String.join ((s.splitOn "[").zipIdx.map fun (p, i) => if i == 0 then p else String.intercalate "]" ((p.splitOn "]").drop 1))
  let typed := units.flatMap fun u => u.decls.map fun d => (d.shown, d.name.text)
  let shown (n : String) := typed.filterMap fun (s, t) =>
    let s := (s.takeWhile (· != '@')).copy
    if s == n || s.endsWith s!".{n}" || s.endsWith s!"/{n}" then some t else none
  let named (n : String) := if let [base, more] := n.splitOn "(of " then (all ++ abs).filter fun t => (shown base).any (· ++ "(of " ++ more == t) else
    (if !(shown n).isEmpty then shown n else (all ++ abs).filter fun t => t == n || t.endsWith s!".{n}" || t.endsWith s!"/{n}" || ((bare t).replace "(*" "" |>.replace "(" "" |>.replace ")" "").endsWith s!".{n}") |> fun ts => ts ++ abs.filter fun t => t.contains "(of " && ts.contains (t.splitOn "(of ").head!
  if (← IO.getEnv "ANY").isSome then -- where what is not known begins, and how far each of these gets
    let some any := X.valId[Val.any]? | return 0
    let has (i : Nat) := (Only.at' X.vals i).has any
    let inv := X.place.fold (fun (m : HashMap Nat Name) p i => m.insert i p) ∅
    let mut back : Array Nat := .replicate X.vals.size 0
    for i in [0:X.to.size] do if has i then for j in X.to[i]!.list do if has j then back := back.modify j (· + 1)
    IO.println s!"{((List.range X.vals.size).filter has).length} places of {X.vals.size}"
    let why := HashMap.ofList (us.flatMap fun u => u.steps.filterMap fun | .dark d w => (X.place[d]?).map (·, s!"{d.text}: {w}") | _ => none)
    let mut rows : Array (Nat × String) := #[]
    for i in [0:X.vals.size] do if has i && (back[i]! == 0 || why.contains i) then
      let mut seen : HashSet Nat := {i}
      let mut todo := [i]
      repeat
        let p :: r := todo | break
        todo := r
        for q in X.to[p]!.list do unless seen.contains q do seen := seen.insert q; todo := q :: todo
      rows := rows.push (seen.size, (why[i]?).getD s!"{((inv[i]?).getD default).text}: no step says it")
    for (n, t) in (rows.qsort fun a b => a.1 > b.1).toList.take 40 do IO.println s!"{n}  {t}"
    return 0
  if let some w := ← IO.getEnv "SHOW" then
    for (n, i) in X.place.toList do if (w.splitOn ";").contains n.text then
      IO.println s!"{n.text} = {String.intercalate "\n  " ((Only.at' X.vals i).list.map fun v => (repr X.val[v]!).pretty 100000)}"
    return 0
  if a == "--links" then
    IO.eprintln s!"{units.length} units, {units.foldl (fun n u => n + u.steps.length) 0} steps, {all.length} functions, {holes.size} with an open place, {facts} facts, read {t1-t0} ms, solve {t2-t1} ms, check {t3-t2} ms: {ok}"
    for (f, ts) in next.toList do for (t, w) in ts.eraseDups do IO.println s!"{f}\t{t}\t{w}"
    for (f, hs) in holes.toList do for h in hs.eraseDups do IO.println s!"{f}\t?\t{h}"
    return 0
  let as := named a
  let bs := named b
  if as.isEmpty || (bs.isEmpty && b != "*") then IO.println s!"NAME {a} {as.length} {b} {bs.length}"; return 2
  let mut seen : HashSet String := HashSet.ofList as
  -- The language calls each init before main.
  let inits := if a == "main" then all.filter fun t => (t.splitOn ".init").length > 1 else []
  seen := seen.insertMany inits
  let mut todo := as ++ inits
  let mut hs : List String := ((calls us).filterMap fun c => c.callee.static.bind fun f => if Rows.Rules.wild f then some s!"{c.site.text} calls {f}, which can change each value" else none).take 1
  for _ in [0:100000] do
    match todo with
    | [] => break
    | x :: r =>
      todo := r
      hs := holes.getD x [] ++ hs
      for (y, _) in next.getD x [] do unless seen.contains y do
        seen := seen.insert y; todo := y :: todo
  if b == "*" then
    for x in (all.filter seen.contains).eraseDups do IO.println x
    IO.println s!"{hs.eraseDups.length} holes, check {ok}"
    if (← IO.getEnv "IR_EDGES").isSome then for (x, ys) in next do for (y, _) in ys.eraseDups do IO.println s!"EDGE {x} {y}"
    for h in hs.eraseDups.take 12 do IO.println s!"  {h}"
    return 0
  let yes := bs.any seen.contains
  IO.println s!"{if yes then "YES" else if hs.isEmpty then "NO" else "OPEN"} check {ok} {if yes then "" else (hs.eraseDups.take 2).toString}"
  return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["schema"] => IO.print Sch.goFile; return 0
  | ["reach", prog, root, a, b] => reach prog root a b
  | _ => IO.eprintln "usage: mitos-ir reach <reader> <project> <a> <b>"; return 2
