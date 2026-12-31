module

public import Cli.Direct

public section

/-!
# What `mitos uses` prints
-/

namespace Cli
open Mitos

def Direct.complete (d : Direct) : Bool := d.doubts.isEmpty

def Direct.words (d : Direct) : List String := unique ((d.start :: d.through).map (word ·.name))

def Direct.code (d : Direct) (w : Wired) (root : String) : IO Code := do
  let places := d.hops.map (·.link.place)
  let own := (w.spans.find? (·.name == d.start.name)).map (·.file)
  let c ← codeOf root w.spans (own.toList ++ places.map (·.path))
  if !d.back then return c
  c.found root d.words d.blind (.ofList places)

/-- Reasons that differ only in their first word, such as a file, as one line with these words. -/
private def together (xs : List String) : List String :=
  let split := xs.map fun x => match x.splitOn " " with | f :: rest => (" ".intercalate rest, f) | [] => ("", x)
  let own := split.foldl (init := (∅ : Std.HashMap String (Array String))) fun m (k, f) => m.insert k ((m.getD k #[]).push f)
  (unique (split.map (·.1))).map fun k =>
    let fs := (own.getD k #[]).toList
    s!"{", ".intercalate (fs.take 6)}{if fs.length > 6 then s!" and {fs.length - 6} more (--all)" else ""} {k}"

/-- `limit` is how many uses have their line of code. All of them are there with their place. -/
def Direct.text (d : Direct) (c : Code) (limit : Nat) : String :=
  let all := limit > 1000
  let cut (n : Nat) (xs : List String) := xs.take n ++ if xs.length > n && !all then [s!"  … and {xs.length - n} more (--all)"] else xs.drop n
  let here := if d.scope.at_ == "" then "" else s!" in {d.scope.at_}"
  let what := if d.back then "direct uses" else "what it uses directly"
  let head := if d.doubts.isEmpty then s!"COMPLETE for {what}{here}{givenText d.given}" else s!"OPEN: there can be more {what}{here}."
  let place := (c.spans[d.start.name]?).elim "" fun s => s!" ({s.file}:{((c.head d.start.name 1).headD "").splitOn ":" |>.getLastD ""})"
  let listed := if d.signature then d.same else d.same.filter fun (s, _) => d.through.contains s
  let same := if listed.isEmpty then [] else
    (if d.signature then "With the same signature, so these count as one with it:" else "A use of one of these can be one of it:") :: cut 20 (listed.map fun (s, p) => s!"  {s.name}{if p.path == "" then "" else "  " ++ p.text}")
  let beyond := if d.beyond.isEmpty then [] else
    ["Also behind this, and not of this repository, so its uses are not listed: " ++ ", ".intercalate ((d.beyond.take 4).map fun (s, n) => s!"{s.name} ({many n "use"}{here})") ++
      if d.beyond.length > 4 then s!" and {d.beyond.length - 4} more" else ""]
  -- The file is above it, so a name does not have to say the folder again.
  let bare (n f : String) : String := ([folderOf f, stem f].findSome? fun d => (n.dropPrefix? (d ++ ".")).map (·.copy)).getD n
  let row (h : Hop) : String × Place := (if h.after.point == d.start.point then bare h.after.name h.link.place.path else s!"{h.after.point} {h.after.name}",
    if d.back then c.place h.before.name h.after.name h.link.place else h.link.place)
  let every := unique (d.hops.map row)
  -- Lean does not say where a use is that nobody wrote. The head of its user is not worth a line.
  let unwritten := Std.HashSet.ofList ((d.hops.filter fun h => c.spans.contains h.after.name && !(c.line (row h).2).any (hasWord (word h.before.name))).map row)
  -- A name is there once, with the other lines behind the first one.
  let more := every.foldl (init := (∅ : Std.HashMap (String × String) (List Nat))) fun m (n, p) => m.insert (n, p.path) (m.getD (n, p.path) [] ++ [p.line])
  let rows := every.filter fun (n, p) => (more.getD (n, p.path) []).head? == some p.line
  let also (n : String) (p : Place) := match (more.getD (n, p.path) []).drop 1 with | [] => "" | ls => s!" (and {", ".intercalate (ls.map toString)})"
  let n := rows.length
  let size := if d.back then (if n == 0 then s!"Nothing uses {d.start.name}{place} directly" else s!"{n} use {d.start.name}{place} directly")
    else (if n == 0 then s!"{d.start.name}{place} uses nothing directly" else s!"{d.start.name}{place} uses {n} directly")
  -- A name of Go has its folder and not its file, and the place of a link need not be in its user. So such a row stays, and it says so.
  let away := if d.back && d.scope.isFile then (rows.filter fun (_, p) => p.path.endsWith ".go" && !d.scope.hasFile p.path).length else 0
  let notHere := if away == 0 then [] else
    [s!"The line of {if away == n then "each" else toString away} is in another file. The name of a function of Go has its folder and not its file, so these may not be in this one."]
  let first := (rows.take limit).foldl (init := (#[], "")) fun (out, f) (n, p) =>
    let out := if p.path == f then out else out.push s!"  {p.path}"
    (out.push (s!"    {p.line} {n}{also n p}" ++ if unwritten.contains (n, p) then "" else (c.line p).elim "" ("   " ++ short · 100)), p.path)
  let anywhere := if d.anywhere.isEmpty then [] else
    ["In no file, so they count for each folder:"] ++ cut 10 (unique (d.anywhere.map (·.after)) |>.map fun s =>
      s!"  {s.point} {s.name}  " ++ ", ".intercalate ((d.anywhere.filter (·.after == s)).map (·.link.place.text)))
  let others := (unique (d.siblings.map (·.after))).length
  let siblings := if others == 0 then [] else
    [s!"{others} more {if others == 1 then "uses" else "use"} something else with the same signature. They matter only if you change the signature (--signature)."]
  let text := match c.text with
    | none => []
    | some [] => []
    | some ps => s!"Text in files that open the answer. It is not proved:" :: (ps.take (min limit 5)).map (fun (p, line) => s!"  {p.text}  {line}") ++
        cut 8 (perFile ((ps.drop (min limit 5)).map fun (p, _) => ("", p)))
  "\n".intercalate <| head :: d.note.toList ++ cut 5 ((if all then d.doubts else together d.doubts).map ("  ? " ++ ·)) ++ same ++ beyond ++
    [size ++ (if here == "" then "" else here) ++ if n == 0 then "." else ":"] ++ notHere ++ first.1.toList ++ cut 100 (perFile (every.filter fun r => !(rows.take limit).any fun x => x.1 == r.1 && x.2.path == r.2.path)) ++ anywhere ++ siblings ++ text

def Direct.json (d : Direct) : Lean.Json :=
  let s (s : State) : List (String × Lean.Json) := [("kind", s.point), ("name", s.name)]
  let strs (xs : List String) : Lean.Json := .arr (xs.map Lean.Json.str).toArray
  let row (h : Hop) : Lean.Json := .mkObj (s h.after ++ [("of", .str h.before.name), ("rel", .str h.link.rel), ("at", .str h.link.at_)])
  .mkObj [("question", if !d.back then "what it uses" else if d.signature then "what has to change with the signature" else "who uses it"), ("complete", d.complete), ("open_because", strs d.doubts), ("given", strs d.given), ("not_followed", strs d.note.toList), ("start", .mkObj (s d.start)), ("back", d.back),
    ("direct", true), ("in", d.scope.at_), ("same_signature", .arr (d.same.map fun (x, p) => .mkObj (s x ++ [("at", .str p.text)])).toArray),
    ("not_listed", .arr (d.beyond.map fun (x, n) => .mkObj (s x ++ [("uses", (n : Lean.Json))])).toArray),
    ("uses", .arr ((d.hops ++ d.anywhere).map row).toArray),
    ("only_same_signature", .arr (d.siblings.map row).toArray)]

end Cli
