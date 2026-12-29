import LineProto
import Cli.Found
/-! `Found.parse` as it is, and one made from `Line.ofJson`, on real output of the three readers. -/
namespace Cli
open Mitos
/-- `Found.parse` by `Line.ofJson`. -/
def Found.parse' (name : String) (_rels : List String) (text : String) : Except String Found := do
  let mut f : Found := {}
  let mut (links, holes, read) := (#[], #[], #[])
  let mut (calls, lost, names, spans) := (#[], #[], #[], #[])
  let whole (g : String) := s!"{name}: {g}"
  let named : Region → Region | .group g => .group (whole g) | r => r
  for l in lines text do
    let j ← Lean.Json.parse l
    if Line.isOn j "call" && (Line.text? j "hole").isNone then calls := calls.push j; continue
    match ← Line.ofJson j with
    | .lostCall to why => lost := lost.push (to, why)
    | .group g who =>
      if f.groups.contains (whole g) then throw s!"the group {g} is described twice"
      let of ← match who.of with
        | some o => match f.groups[whole o]? with | some o => pure o | none => throw s!"the group {g} is made of {o}, which is not described before it"
        | none => pure {}
      f := { f with groups := f.groups.insert (whole g) {
        under := who.under.toList ++ of.under, files := (who.files.map Std.HashSet.ofList).or of.files, registered := who.registered, loosely := who.loosely
        words := who.words.map fun ws => .ofList (if who.loosely then ws.map spelling else ws) } }
    | .name _ rel n home registered text =>
      names := names.push (rel, n)
      if let some h := home then f := { f with homes := f.homes.insert n h }
      if registered then f := { f with registered := f.registered.insert n }
      if let some t := text then spans := spans.push ⟨n, t.file, t.first, t.last, t.of⟩
    | .hole unit rel why src dst => holes := holes.push (unit, (⟨rel, named src, named dst, why⟩ : Hole))
    | .read unit rel reader => read := read.push (unit, rel, reader.getD name)
    | .link unit rel a b at_ => links := links.push (unit, (⟨rel, a, b, at_⟩ : Link))
  let whos := (read.toList.map fun (u, _, who) => (u, who)).eraseDups
  let parts := whos.map fun (unit, who) =>
    let rs := ((read.toList.filter fun (u, _, w) => u == unit && w == who).map (·.2.1)).eraseDups
    { unit, who := [who], read := rs, links := rs.flatMap fun r => ((links.filter fun (u, l) => u == unit && l.rel == r).map (·.2)).toList
      holes := rs.flatMap fun r => ((holes.filter fun (u, l) => u == unit && l.rel == r).map (·.2)).toList : Part }
  return { f with parts, calls := calls.toList, lostCalls := lost.toList, names := names.toList, spans := spans.toList }

def same (name : String) (rels : List String) (file : String) : IO Unit := do
  let text ← IO.FS.readFile file
  let a ← IO.ofExcept (Found.parse name rels text)
  let b ← IO.ofExcept (Found.parse' name rels text)
  let on (f : Found) := (f.links, f.holes, f.names, f.lostCalls, f.calls.map (·.compress), f.parts.map fun p => (p.unit, p.who, p.read))
  let rest (f : Found) := (f.homes.toList.mergeSort (·.1 ≤ ·.1), f.registered.toList.mergeSort, f.spans.map fun s => (s.name, s.file, s.first, s.last, s.of))
  let gs (f : Found) := (f.groups.toList.mergeSort (·.1 ≤ ·.1)).map fun (k, g) => (k, g.under, g.files.map (fun (s : Std.HashSet String) => s.toList), g.registered, g.words.map (fun (s : Std.HashSet String) => s.toList), g.loosely)
  IO.println s!"{file.splitOn "/" |>.getLast!}: {a.links.length} links, {a.holes.length} holes, {a.names.length} names: {on a == on b && rest a == rest b && gs a == gs b}"
end Cli
#eval Cli.same "lean" ["states", "computes", "proves", "names"] "/tmp/claude-0/s/454364024775/scratchpad/readers-lean/build.out"
#eval Cli.same "ts" ["uses", "can-be", "sends", "serves"] "/tmp/claude-0/s/454364024775/scratchpad/readers-lean/shop/.git/mitos-read/ts-9176785318993811444"
#eval Cli.same "go" ["uses", "can-be", "sends", "serves"] "/tmp/claude-0/s/454364024775/scratchpad/readers-lean/shop/.git/mitos-read/go-16355210483319504242"
