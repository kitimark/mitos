import Say

/-! # The same facts as lines of JSON, as `mitos` reads them until it has the bytes -/

set_option autoImplicit false

open Lean

namespace Lines

def rels : List String := ["states", "computes", "proves", "names", "runs"]

def line (fields : List (String × Json)) : IO Unit := do (← IO.getStdout).putStrLn (Json.mkObj (("unit", "lean") :: fields)).compress

def names (ns : List Ir.Name) : Json := .arr (ns.map fun n => Json.str n.text).toArray

def question : Ir.Question → List (String × Json)
  | .file p => [("unit", "lean"), ("asked", "file"), ("path", p)]
  | .there p => [("asked", "there"), ("path", p)]
  | .folder p es => [("asked", "folder"), ("path", p), ("ends", toJson es)]
  | .real p => [("asked", "real"), ("path", p)]
  | .command r => [("asked", "command"), ("run", toJson r)]

def all (units : Array Ir.Unit) (asked : List Ir.Question) : IO Unit := do
  for q in asked do (← IO.getStdout).putStrLn (Json.mkObj (question q)).compress
  for rel in rels do line [("rel", rel), ("read", true)]
  let groups ← IO.mkRef (∅ : Std.HashMap (List Ir.Name) String)
  let group (ns : List Ir.Name) : IO String := do
    if let some g := (← groups.get)[ns]? then return g
    let g := s!"group {(← groups.get).size}"
    groups.modify (·.insert ns g)
    line [("group", g), ("names", names ns)]
    return g
  for u in units do
    for d in u.decls do
      line ([("rel", ("states" : Json)), ("name", d.name.text), ("registered", d.registered)] ++ (if d.note == "" then [] else [("note", Json.str d.note)]) ++ (if d.file == "" then [] else [("in", Json.str d.file)]) ++
        if d.first == 0 then [] else [("file", Json.str d.file), ("of", Json.str u.of), ("first", d.first), ("last", d.last)])
    for r in u.refs do line [("rel", r.how), ("from", r.src.text), ("to", r.dst.text), ("at", r.at')]
    -- One line for all that have the same reason and the same ends.
    let mut same : Std.HashMap (String × List Ir.Name) (List Ir.Name) := {}
    for g in u.gaps do same := same.insert (g.why, g.dst) (g.src :: same.getD (g.why, g.dst) [])
    for ((why, dst), srcs) in same do
      let to ← match dst with | [] => pure [] | [n] => pure [("to", Json.str n.text)] | ns => pure [("among", Json.str (← group ns))]
      let some from_ ← (match srcs with
        | [n] => if n.text == "" then pure none else pure (some [("from", Json.str n.text)])
        | ns => if ns.any (·.text == "") then pure none else return some [("from-among", Json.str (← group ns))] : IO (Option (List (String × Json))))
        | do
          let g := s!"names of {u.name}"
          line [("group", g), ("in", .arr #[Json.str u.name])]
          for rel in rels do
            line ([("rel", (rel : Json)), ("from-among", g), ("hole", why)] ++ to)
            for n in srcs do if n.text != "" then line ([("rel", (rel : Json)), ("from", n.text), ("hole", why)] ++ to)
      for rel in if why.contains "not built" then rels else ["names"] do line ([("rel", (rel : Json))] ++ from_ ++ [("hole", (why : Json))] ++ to)

end Lines
