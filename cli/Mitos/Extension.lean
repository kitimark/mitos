module

public import Mitos.Extension.Basic
public import Lean.Data.Json.Parser
public import Lean.Data.Json.Printer
public import Lean.Data.Json.FromToJson.Basic

@[expose] public section

/-!
# How `mitos` talks to the program of an extension
-/

namespace Mitos

open Lean (Json)

def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k

def Input.ofJson (j : Json) : Except String Input := do
  let files ← (← j.getObjValAs? (Array Json) "files").mapM fun f => return ⟨← str f "path", ← str f "text"⟩
  let calls ← (← j.getObjValAs? (Array Json) "calls").mapM fun c => do
    -- A function that is named and not called has no arguments.
    let args ← (← match c.getObjVal? "args" with | .ok _ => c.getObjValAs? (Array Json) "args" | .error _ => pure #[]).mapM fun a =>
      return match a.getObjValAs? String "text", a.getObjValAs? String "name" with
        | .ok t, _ => Arg.text t | _, .ok n => .name n | _, _ => .other
    return ⟨← str c "unit", ← str c "from", ← str c "to", args.toList, s!"{← str c "path"}:{← c.getObjValAs? Nat "line"}"⟩
  return ⟨files.toList, calls.toList⟩

def Region.fields (one among : String) : Region → List (String × Json)
  | .any => [] | .name n => [(one, n)] | .group g => [(among, g)]

/-- The lines of a reader, as `cli/readers/README.md` says. -/
def Part.lines (p : Part) : List Json :=
  let unit := ("unit", Json.str p.unit)
  p.links.map (fun l => .mkObj [unit, ("rel", l.rel), ("from", l.src), ("to", l.dst), ("at", l.at_)]) ++
  p.holes.map (fun h => .mkObj ([unit, ("rel", h.rel), ("hole", Json.str h.why)] ++
    h.src.fields "from" "from-among" ++ h.dst.fields "to" "among")) ++
  p.read.map fun r => .mkObj [unit, ("rel", r), ("reader", ", ".intercalate p.who), ("read", true)]

def serve (e : Extension) (who : String) (args : List String) : IO UInt32 := do
  match args with
  | ["wants"] =>
    let strs (xs : List String) : Json := .arr (xs.map Json.str).toArray
    IO.println (Json.mkObj [("name", e.name), ("files", strs e.files), ("calls", strs e.calls), ("rels", strs e.rels), ("newCode", e.newCode)]).compress
    return 0
  | ["read", file] =>
    let text ← IO.FS.readFile file
    match Json.parse text >>= Input.ofJson with
    | .ok i => for l in (e.part who i).lines do IO.println l.compress
               return 0
    | .error m => IO.eprintln s!"the input is not understood: {m}"; return 1
  | _ => IO.eprintln "`mitos ask` runs this program"; return 1

/-- `def main := extension.main`. An answer then names it as tested only by its author. -/
def Extension.main (e : Extension) : List String → IO UInt32 := serve e s!"{e.name} (not proved)"

/-- `def main := extension.main`. An answer then names it as proved. -/
def Proved.main (p : Proved) : List String → IO UInt32 := serve p.toExtension s!"{p.name} (proved)"

end Mitos
