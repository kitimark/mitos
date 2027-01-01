module

public import Ir.Facts

public section

/-! # Until the readers and the rows say it themselves (deleted then)

The names that a person types for Go, and what Go's library keeps and runs later. -/

namespace Ir.Trial
open Std

/-- `(*m/server/app.Server[T]).Get$Get$1` as `server/app.Server.Get`. `mods` has each module with its folder. -/
def goName (mods : List (String × String)) (unit text : String) : String :=
  let bare := (text.splitOn "$").headD "" |>.replace "(*" "" |>.replace "(" "" |>.replace ")" ""
  let bare := (bare.splitOn " ").headD ""
  let bare := String.join ((bare.splitOn "[").zipIdx.map fun (p, i) => if i == 0 then p else String.intercalate "]" ((p.splitOn "]").drop 1))
  let bare := (bare.splitOn "#").headD ""
  let best := (mods.filter fun (m, _) => unit == m || unit.startsWith (m ++ "/")).mergeSort (fun a b => a.1.length ≥ b.1.length)
  match best with
  | [] => bare
  | (m, dir) :: _ =>
    if !bare.startsWith unit then bare else
    let folder := [dir, (unit.drop (m.length + 1)).toString].filter (· != "") |> "/".intercalate
    let rest := (bare.drop (unit.length + 1)).toString
    if folder == "" then rest else s!"{folder}.{rest}"

#guard goName [("m", "")] "m/server/app" "(*m/server/app.Server[T]).Get$Get$1" == "server/app.Server.Get"
#guard goName [("m", "")] "m" "m.start$1" == "start" && goName [("m", "")] "io" "(io.Closer).Close" == "io.Closer.Close"

def withDecls (mods : List (String × String)) (u : Unit) : Unit :=
  let calls := u.fns.filterMap fun F => if F.name.text == u.name ++ ".main" then u.fns.findSome? fun (G : Fn) =>
    if G.name.text == u.name ++ ".init" then some (Step.call { site := ⟨u.name, F.name.text, F.line⟩, callee := .known G.name, args := [], outs := [] }) else none else none
  { u with
    steps := u.steps ++ calls
    asked := .file "go.mod" :: ((u.fns.map fun F => (F.line.splitOn ":").headD "").eraseDups.filter (· != "")).map .file
    decls := u.fns.map fun F =>
      let (file, line) := match F.line.splitOn ":" with | [f, n] => (f, n.toNat?.getD 0) | _ => ("", 0)
      { name := F.name, shown := goName mods u.name F.name.text, file, first := line, last := line, kind := "part", test := false, registered := false, note := "" } }

private def keepRows : List (String × List String × Nat) :=
  [("flag.Var", ["flag.", "(*flag."], 0), ("(*flag.FlagSet).Var", ["flag.", "(*flag."], 1), ("flag.Func", ["flag.", "(*flag."], 2), ("flag.BoolFunc", ["flag.", "(*flag."], 2),
   ("log/slog.SetDefault", ["log/slog.", "log."], 0)]

def goOuter (calls : List Call) : Outer :=
  let keep : List (String × Name) := calls.flatMap fun c => match c.callee with
    | .known f => if f.text.startsWith "set " then c.args.map ((f.text.drop 4).toString, ·) else keepRows.filterMap fun (put, _, i) => if put == f.text then c.args[i]?.map (put, ·) else none
    | _ => []
  let held := keep.foldl (fun (h : HashMap String (List Name)) (k, a) => h.insert k (a :: h.getD k [])) ∅
  let all := held.toList.map fun (k, as) => (match keepRows.find? (fun (r : String × List String × Nat) => r.1 == k) with | some (_, g, _) => g | none => if k.endsWith "." then [k, "*" ++ k] else [s!"(*{k}).", s!"({k})."], as)
  { wild := fun f => ["(reflect.Value).Set", "(reflect.Value).SetPointer", "(reflect.Value).SetMapIndex", "(reflect.Value).Call"].contains f.text
    later := fun f => if f.text.startsWith "set " then [] else all.flatMap fun (gets, as) => if gets.any (f.text.startsWith ·) then as else [] }

end Ir.Trial
