import Say

/-! # The same facts as lines of JSON, as `mitos` reads them until it has the bytes -/

set_option autoImplicit false

open Lean

namespace Lines

def rels : List String := ["states", "computes", "proves", "names", "runs"]

/-- What is said is put together on many cores, and printed in order. -/
abbrev Out := StateM String

def line (fields : List (String × Json)) : Out Unit := modify fun s => s ++ (Json.mkObj (("unit", "lean") :: fields)).compress ++ "\n"

def names (ns : List Ir.Name) : Json := .arr (ns.map fun n => Json.str n.text).toArray

def question : Ir.Question → List (String × Json)
  | .file p => [("unit", "lean"), ("asked", "file"), ("path", p)]
  | .there p => [("asked", "there"), ("path", p)]
  | .folder p es => [("asked", "folder"), ("path", p), ("ends", toJson es)]
  | .real p => [("asked", "real"), ("path", p)]
  | .command r => [("asked", "command"), ("run", toJson r)]

def start (asked : List Ir.Question) : String := (run : Out Unit).run "" |>.2
where run := do
  for q in asked do modify fun s => s ++ (Json.mkObj (question q)).compress ++ "\n"
  for rel in rels do line [("rel", rel), ("read", true)]

def unit (u : Ir.Unit) : String := (run : Out Unit).run "" |>.2
where
  run := do
    let mut groups : Std.HashMap (List Ir.Name) String := ∅
    for d in u.decls do
      line ([("rel", ("states" : Json)), ("name", d.name.text), ("registered", d.registered)] ++ (if d.note == "" then [] else [("note", Json.str d.note)]) ++ (if d.file == "" then [] else [("in", Json.str d.file)]) ++
        if d.first == 0 then [] else [("file", Json.str d.file), ("of", Json.str u.of), ("first", d.first), ("last", d.last)])
    for r in u.refs do line [("rel", r.how), ("from", r.src.text), ("to", r.dst.text), ("at", r.at')]
    -- One line for all that have the same reason and the same ends.
    let mut same : Std.HashMap (String × List Ir.Name) (List Ir.Name) := ∅
    for g in u.gaps do same := same.alter (g.why, g.dst) fun l => some (g.src :: l.getD [])
    for ((_, dst), srcs) in same do for ns in [dst, srcs] do
      if ns.length > 1 && !groups.contains ns && ns.all (·.text != "") then
        let g := s!"{u.name} {groups.size}"
        groups := groups.insert ns g
        line [("group", g), ("names", names ns)]
    for ((why, dst), srcs) in same do
      let to := match dst with | [] => [] | [n] => [("to", Json.str n.text)] | ns => [("among", Json.str (groups.getD ns ""))]
      if srcs.any (·.text == "") then
        let g := s!"names of {u.name}"
        line [("group", g), ("in", .arr #[Json.str u.name])]
        for rel in rels do
          line ([("rel", (rel : Json)), ("from-among", g), ("hole", why)] ++ to)
          for n in srcs do if n.text != "" then line ([("rel", (rel : Json)), ("from", n.text), ("hole", why)] ++ to)
      else
        let from_ := match srcs with | [n] => [("from", Json.str n.text)] | ns => [("from-among", Json.str (groups.getD ns ""))]
        for rel in if (why.splitOn "not built").length > 1 then rels else ["names"] do line ([("rel", (rel : Json))] ++ from_ ++ [("hole", (why : Json))] ++ to)

end Lines
