module

public import Cli.Commands.Options
public import Cli.Lead
public import Cli.Spelled
public import Cli.Ask
public import Cli.DirectText

public section

/-!
# `mitos ask` and `mitos uses`
-/

namespace Cli.Commands

/-- Why nothing is found under a name. -/
def nothing (w : Wired) (root name : String) : IO String := do
  -- With a reader that read nothing, nobody knows what is there.
  unless w.failed.isEmpty do return s!"it is not known if anything is named {name}: {"; ".intercalate w.failed}"
  -- A file that cannot be read can only have it if its text has each part of the name.
  let parts := (((name.splitOn ":").getLastD "").splitOn "/").flatMap (·.splitOn ".") |>.filter (· != "")
  let mut doubts := []
  let holes := w.graph.ledger.parts.flatMap (·.holes)
  -- The file says more than a group with its names.
  let filed := Std.HashSet.ofList (holes.filterMap fun h => h.src.name?.map fun _ => h.why)
  for h in holes.filter fun h => h.src.name?.isSome || !filed.contains h.why do
    let file := h.src.name?.getD ""
    if doubts.length < 5 && !doubts.contains h.why then
      let text ← (IO.FS.readFile (root / file)).toBaseIO
      if name.contains '*' || (match text with | .ok t => parts.all (hasWord · t) | .error _ => h.src.name?.isNone) then
        doubts := doubts ++ [h.why]
  let hint := match w.near name with
    | [] => if (name.splitOn ":").getLast?.any (·.isNat) then ["A line is no name. Ask about a function or a type that is there."] else
        ["A name is a folder, a type and a function, as in `server/app.Server.Get`, or the end of that. In TypeScript the file stands for the folder: `web/src/orders.Page.submit`."]
    | near => s!"Named alike:" :: (near.take 5).map (fun s => s!"  {s.point}:{s.name}") ++ if near.length > 5 then [s!"  … and {near.length - 5} more"] else []
  return "\n".intercalate (s!"nothing is named {name}" :: doubts.map ("  ? " ++ ·) ++ if name.contains '*' then [] else hint)

def which (name : String) (found : List Mitos.State) (all : Bool) : String :=
  "\n".intercalate <| s!"{found.length} things are named {name}. Which one?" ::
    (found.take (if all then found.length else 20)).map (fun s => s!"  {s.point}:{s.name}") ++
    if found.length > 20 && !all then [s!"  … and {found.length - 20} more (--all)"] else []

/-- The reader for Lean gives the name of a file to its commands, such as `#guard`. Nothing uses these, and who imports the
file is no link. So "nothing uses it" would be true and would mislead. In TypeScript an import is a link. -/
def refuseFile (w : Wired) (s : Mitos.State) : IO Unit := do
  if s.name.endsWith ".lean" && w.files.contains s.name && w.read.any (·.names.any (·.2 == s.name)) then
    throw (.userError s!"{s.name} is a file, and who imports it is not followed here. `mitos checks {s.name}` counts the files that import it. \
      Or ask about a name in it")

def askNamed (args : List String) : IO UInt32 := do
  let o ← options ["--use", "--back", "--to", "--direct", "--signature", "--in", "--json", "--all"] args {}
  let [name] := o.names | throw (.userError "ask takes one name")
  let root ← root
  if o.to.isSome && (o.direct || o.within.isSome) then throw (.userError "--to asks about each way, so --direct and --in do not go with it")
  if o.signature && !(o.back && o.direct) then throw (.userError "--signature belongs to `mitos uses`")
  let folder ← o.within.mapM (fromRoot root)
  let w ← wired root o.use
  let scope : Scope := { at_ := folder.getD "", isFile := folder.any w.files.contains }
  unless w.files.any scope.hasFile do throw (.userError s!"no file of this repository is in {folder.getD ""}")
  -- With the name as `mitos` writes it, since a `*` in `(*T).M` is no pattern.
  let find (n : String) (several : Bool) : IO (String × List Mitos.State) := do
    match w.look n with
    | [] =>
      let mods ← (w.files.filter fun f => (f.splitOn "/").getLast! == "go.mod").filterMapM fun (f : String) =>
        return (modulePath (← IO.FS.readFile (root / f))).map (·, folderOf f)
      match w.others (← w.homes root) mods n with
      | [] => throw (.userError (← nothing w root n))
      | [s] => return (s.name, [s])
      | many => throw (.userError (which n many o.all))
    | [s] => return (n, [s])
    | many => if several && n.contains '*' then return (n, many) else throw (.userError (which n many o.all))
  if let some goal := o.to then
    let ((name, starts), (goal, goals)) := (← find name true, ← find goal true)
    -- Nobody asks if a thing leads to itself, so a pattern stands for the others.
    let (starts, goals) := if let [g] := goals then (starts.filter (· != g), goals)
      else if let [s] := starts then (starts, goals.filter (· != s)) else (starts, goals)
    if let [g] := if o.back then starts else goals then unless (if o.back then name else goal).contains '*' do refuseFile w g
    if starts.isEmpty || goals.isEmpty then throw (.userError s!"{name} and {goal} are the same thing")
    if let some s := starts.find? goals.contains then
      throw (.userError s!"{name} and {goal} both have {s.name}. Ask about names that only one of them has")
    let l ← w.lead name goal starts goals o.back
    let code ← l.code w root
    IO.println (if o.json then l.json.pretty else l.text code (if o.all then 100000 else 5))
    return l.exit
  let (_, [s]) ← find name false | return 1
  if o.back then refuseFile w s
  if o.direct then
    let d ← w.direct root s o.back o.signature scope
    let code ← if o.json then pure {} else d.code w root
    IO.println (if o.json then d.json.pretty else d.text code (if o.all then 100000 else 10))
    return if d.complete then 0 else 3
  let a ← w.walk s o.back
  let homes ← w.homes root
  let a := { a with within := fun n => scope.at_ == "" || homes.inScope scope n, folder := scope.at_ }
  let code ← if o.json then pure {} else w.code root a
  IO.println (if o.json then a.json.pretty else a.text w.config code (if o.all then 100000 else 10))
  return if a.answer.complete then 0 else 3

end Cli.Commands
