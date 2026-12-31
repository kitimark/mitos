module

public import Cli.Commands.Options
public import Cli.Unread
public import Cli.Lead
public import Cli.Spelled
public import Cli.Ask
public import Cli.DirectText
public import Cli.Near

public section

/-!
# `mitos ask` and `mitos uses`
-/

namespace Cli.Commands

/-- Languages that are here and that no wiring of `mitos.toml` follows. A name of one of them is not found, whatever it is. -/
def notRead (w : Wired) : List String :=
  spoken.filterMap fun (reader, language, use) =>
    if w.config.readers.contains reader || !(readers.filter (·.name == reader)).any (fun r => w.files.any (named r)) then none
    else some s!"{language} is here, and mitos.toml does not follow it. Add --use {use}, or `use = [\"{use}\"]` to mitos.toml"

/-- Why nothing is found under a name. With `unsaid`, code that no reader reads counts too. -/
def nothing (w : Wired) (root name : String) (unsaid : Bool) : IO String := do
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
  -- Those with the same last part come first, for a wrong folder or type. Then come those that are a letter or two away.
  let asked : String := (w.part (withDots (tidy name))).2
  let line : Bool := (name.splitOn ":").getLast?.any (·.isNat)
  let far (s : Mitos.State) : Nat := (far? asked s.name).getD asked.length
  let same := (w.near name).mergeSort fun a b => far a ≤ far b
  let within := if line then [] else inside asked w.spots
  let near : List Mitos.State := if line then same else unique (same ++ (nearestNames 5 asked w.spots).map fun (k, n) => ⟨k, n⟩)
  let hint := if !within.isEmpty then
      s!"It has {many within.length "name"} in it, so it is a type or a package. Ask about these:" :: ((within.take 10).map fun (k, n) => s!"  {k}:{n}") ++
        (if within.length > 10 then [s!"  … and {within.length - 10} more"] else []) ++
        [s!"Who uses {lastPart asked} itself: `mitos uses {asked}` for a type of Go, else git grep -nw {lastPart asked}"] else match near with
    | [] => if line then ["A line is no name. Ask about a function or a type that is there."] else
        ["A name is a folder, a type and a function, as in `server/app.Server.Get`, or the end of that. In TypeScript the file stands for the folder: `web/src/orders.Page.submit`."]
    | near => s!"Named alike:" :: (near.take 5).map (fun s => s!"  {s.point}:{s.name}") ++ if same.length > 5 then [s!"  … and {same.length - 5} more"] else []
  let off := stopped w.files
  let dark ← if !unsaid || name.contains '*' then pure [] else do
    let files := w.files.filter fun f => (whyNot off f).isSome
    if files.isEmpty then pure [] else
      let has ← having root (word asked) allEnds
      pure (files.filter fun f => has.all (·.contains f))
  let dark := (dark.take 5).map (fun f => s!"  ? {f} has the word {word asked}, and was not read: {reasons (whyNot off f).toList}") ++
    if dark.length > 5 then [s!"  … and {dark.length - 5} more files"] else []
  let head := if dark.isEmpty then s!"nothing is named {name}" else s!"it is not known if anything is named {name}"
  return "\n".intercalate (head :: dark ++ doubts.map ("  ? " ++ ·) ++ (if name.contains '*' then [] else hint) ++ notRead w)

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

/-- What was asked for, read once for all names. -/
private structure Asking where
  o : Options
  w : Wired
  root : String
  scope : Scope
  homes : Homes
  /-- Nobody said which languages are meant. A folder after `--in` leaves that open too, if several are read. -/
  unsaid : Bool

/-- What a name means here. It comes back as `mitos` writes it, since a `*` in `(*T).M` is no pattern. -/
private def Asking.find (a : Asking) (n : String) (several : Bool) : IO (String × List Mitos.State) := do
  -- A test has names of its own, and few questions are about them.
  let first (all : List Mitos.State) := if !(a.o.direct && a.o.back) then all else match all.filter fun s => !a.w.inTest s.name with | [] => all | own => own
  match first (a.w.look n ++ if a.unsaid || !a.o.within.isEmpty then a.w.hidden n else []) with
  | [] =>
    let mods ← (a.w.files.filter fun f => (f.splitOn "/").getLast! == "go.mod").filterMapM fun (f : String) =>
      return (modulePath (← IO.FS.readFile (a.root / f))).map (·, folderOf f)
    match first (a.w.others a.homes mods n) with
    | [] => throw (.userError (← nothing a.w a.root n a.unsaid))
    | [s] => return (s.name, [s])
    | many => throw (.userError (which n many a.o.all))
  | [s] => return (n, [s])
  | many => if several && n.contains '*' then return (n, many) else throw (.userError (which n many a.o.all))

/-- The answer about one name, for people and for programs. -/
private def Asking.answer (a : Asking) (name : String) : IO (Report × Lean.Json) := do
  let (o, w, root) := (a.o, a.w, a.root)
  if let some goal := o.to then
    let ((name, starts), (goal, goals)) := (← a.find name true, ← a.find goal true)
    -- Nobody asks if a thing leads to itself, so a pattern stands for the others.
    let (starts, goals) := if let [g] := goals then (starts.filter (· != g), goals)
      else if let [s] := starts then (starts, goals.filter (· != s)) else (starts, goals)
    if let [g] := if o.back then starts else goals then unless (if o.back then name else goal).contains '*' do refuseFile w g
    if starts.isEmpty || goals.isEmpty then throw (.userError s!"{name} and {goal} are the same thing")
    if let some s := starts.find? goals.contains then
      throw (.userError s!"{name} and {goal} both have {s.name}. Ask about names that only one of them has")
    let l ← (← w.lead name goal starts goals o.back).sure w root starts goals
    let r := l.report w.config (← l.code w root)
    return (r, l.json r)
  let (_, [s]) ← a.find name false | throw (.userError s!"{name} is not one thing")
  -- Who names a folder asks about its code. If nobody reads that, the answer is no plain `none`.
  -- An extension of the project can read any language.
  let w ← if o.within.isEmpty || !w.config.extensions.isEmpty then pure w else do
    let has ← having root (word s.name) allEnds
    pure (w.blind (unreadIn w.dark w.files a.scope.folders (word s.name) (has.getD w.files)))
  if o.back then refuseFile w s
  if o.direct then
    let d ← w.direct root s o.back o.signature a.scope
    let code ← d.code w root
    let r := d.report w.config code o.all
    return (r, d.json code r)
  let walked ← w.walk s o.back
  let walked := { walked with within := fun n => a.homes.inScope a.scope n, folder := a.scope.text }
  let code ← w.code root walked
  let walked := walked.judged w code.writes
  let r := walked.report w.config code o.all
  return (r, walked.json r)

/-- `mitos uses` is `mitos ask --back --direct`. -/
def askNamed (command : String) (args : List String) : IO UInt32 := do
  let uses := command == "uses"
  let o ← options command args { back := uses, direct := uses } (also := if uses then ["--back", "--direct", "--to"] else ["--signature"])
  if o.names.isEmpty then throw (.userError s!"{command} takes a name")
  let root ← root
  if o.to.isSome && (o.direct || !o.within.isEmpty) then throw (.userError "--to asks about each way, so --direct and --in do not go with it")
  if o.signature && !(o.back && o.direct) then throw (.userError "--signature belongs to `mitos uses`")
  let folders := (← o.within.mapM (fromRoot root)).eraseDups
  let took ← tookAt root o.use fun f => folders.any fun d => (⟨d, false⟩ : Area).hasFile f
  let w ← wired root (took.elim o.use (·.uses)) (direct := o.direct && o.back)
  -- A name that is not there can be one of a language that was not read. One with a `*` stands for names of each.
  let more := took.any fun t => !t.rest.isEmpty && (o.names ++ o.to.toList).any fun n => n.contains '*' || (w.look n).isEmpty
  -- Else it can still have the same name, or use it. Then the line on stderr says so, and nobody waits.
  let seen ← match took with
    | some t => if more || t.rest.isEmpty then pure (some []) else
        (unique ((o.names ++ o.to.toList).map word)).mapM (m := OptionT IO) (fun x => do return (x, ← OptionT.mk (having root x t.ends))) |>.run
    | none => pure (some [])
  let more := more || seen.isNone
  let took := if more then took.map (·.all) else took
  let use := took.elim o.use (·.uses)
  let w ← if more then wired root use (direct := o.direct && o.back) else pure w
  -- What a test uses is a fair question too, and only then its facts are needed.
  let w ← if o.direct && !o.back && o.names.any (w.look · |>.isEmpty) then wired root use (direct := true) else pure w
  if let some t := took then IO.eprintln s!"mitos: {t.said w (seen.getD [])}"
  let folders := folders.map fun f => { at_ := f, isFile := w.files.contains f : Area }
  for f in folders do unless w.files.any f.hasFile do throw (.userError s!"no file of this repository is in {f.at_}")
  let scope := Scope.of folders
  let asking : Asking := { o, w, root, scope, homes := ← w.homes root, unsaid := took.isSome }
  if let [name] := o.names then
    let (r, j) ← asking.answer name
    IO.println (if o.json then j.pretty else r.text o.all)
    return 0
  -- With several names, one that is not there takes no answer away from the others.
  let mut (reports, all, lost) := (#[], #[], false)
  for name in unique o.names do
    match ← (asking.answer name).toBaseIO with
    | .ok (r, j) => (reports, all) := (reports.push (.ok r), all.push (j.setObjVal! "asked" name))
    | .error e => (reports, all, lost) := (reports.push (.error (toString e)), all.push (.mkObj [("asked", name), ("error", toString e)]), true)
  IO.println (if o.json then (Lean.Json.arr all).pretty else together reports.toList o.all)
  return if lost then 1 else 0

end Cli.Commands
