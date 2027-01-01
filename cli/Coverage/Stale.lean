module

public import Coverage.Run

public section

/-!
# Does an answer stay when the project changed?

`mitos` keeps what its readers found, and asks the disk again what they asked. A question that a reader does not list makes an old answer possible, and nobody sees it.
So a project changes here by chance, one step after the other. After each step the answers have to be those of a `mitos` that knows nothing of before.

A project is a list of places, and each has a few texts that can be there, or nothing. The first one is there at the start. A place that begins with `../` is outside of the
repository, and a text that begins with `link:` is a link. A difference is made as small as it gets, so that it says what was forgotten.
-/

namespace Coverage.Stale
open System (FilePath)

abbrev Texts := List (String × Option String)

structure World where
  language : String
  places : List (String × Texts)
  /-- Commands that a person runs, such as a build. They run at the start too, and the last one of them after each step of `small`. -/
  acts : List (String × List String) := []
  env : Array (String × Option String) := #[]
  questions : List (List String)

/-- What is at each place, with its name. -/
abbrev State := List (String × String × Option String)

inductive Step where
  | put (all : State)
  | act (name : String) (run : List String)
  | branch

/-- What a person calls the text at this place. One that was moved here has no name. -/
private def World.named (w : World) (path : String) (text : Option String) : String :=
  match ((w.places.lookup path).getD []).find? (·.2 == text) with
  | some (n, _) => n
  | none => match text with
    | none => "gone"
    | some t => ((w.places.flatMap (·.2)).find? (·.2 == some t)).elim "another text" (·.1 ++ ", moved")

def State.text (s : State) : String := ", ".intercalate (s.map fun (p, n, _) => s!"{p} ({n})")

def World.start (w : World) : State := w.places.filterMap fun (p, ts) => ts.head?.map fun (n, t) => (p, n, t)

/-! ### The next step -/

abbrev Dice := StateM StdGen

private def roll (n : Nat) : Dice Nat := modifyGet fun g => randNat g 0 (n - 1)
private def pick {α : Type} [Inhabited α] (xs : List α) : Dice α := do return xs[← roll xs.length]!

private def ending (p : String) : String := ((p.splitOn "/").getLastD "" |>.splitOn ".").getLastD ""

private def World.other (w : World) (s : State) : Dice State := do
  let (p, ts) ← pick w.places
  let now := (s.lookup p).bind (·.2)
  let left := ts.filter (·.2 != now)
  if left.isEmpty then return [] else let (n, t) ← pick left; return [(p, n, t)]

/-- Mostly one file gets another text, comes or goes. Else it moves, two change at once, somebody runs a command, or Git goes to the other branch. -/
def World.next (w : World) (s : State) : Dice Step := do
  let k ← roll 100
  if k < (if w.acts.isEmpty then 0 else 35) then let (n, run) ← pick w.acts; return .act n run
  let k ← roll 100
  if k < 8 then return .branch
  if k < 16 then
    let (p, _, t) ← pick (s.filter (·.2.2.isSome))
    let free := s.filter fun (q, _, u) => u.isNone && ending q == ending p
    unless free.isEmpty do
      let (q, _) ← pick free
      return .put [(p, "gone", none), (q, w.named q t, t)]
  if k < 24 then
    let (a, b) := (← w.other s, ← w.other s)
    return .put (a ++ b.filter fun x => a.all (·.1 != x.1))
  return .put (← w.other s)

/-! ### The disk -/

structure Place where
  /-- The repository. What is kept apart is not beside it, since a new file there counts as an edit. -/
  root : FilePath
  store : FilePath
  mitos : String
  world : World

private def Place.sh (p : Place) (cmd : String) (args : List String) : IO Bool := do
  let env := p.world.env.map fun (k, v) => (k, v.map (·.replace "@" p.root.toString))
  return (← IO.Process.output { cmd, args := args.toArray, cwd := some p.root, env }).exitCode == 0

private def Place.link (p : Place) (path : String) : IO (Option String) := do
  let o ← IO.Process.output { cmd := "readlink", args := #[(p.root / path).toString] }
  return if o.exitCode == 0 then some o.stdout.trimAscii.copy else none

private def Place.put (p : Place) (all : State) : IO Unit := do
  for (path, _, text) in all do
    let f := p.root / path
    if (← f.pathExists) || (← p.link path).isSome then IO.FS.removeFile f
    if let some t := text then
      if let some d := f.parent then IO.FS.createDirAll d
      match t.dropPrefix? "link:" with
      | some to => discard <| p.sh "ln" ["-s", to.copy, f.toString]
      | none => IO.FS.writeFile f t

private def Place.look (p : Place) : IO State := p.world.places.mapM fun (path, _) => do
  let text ← match ← (if path.contains '.' then pure none else p.link path) with
    | some to => pure (some s!"link:{to}")
    | none => try some <$> IO.FS.readFile (p.root / path) catch _ => pure none
  return (path, p.world.named path text, text)

private def Place.step (p : Place) : Step → IO Unit
  | .put all => p.put all
  | .act _ run => do discard <| p.sh (run.headD "true") (run.drop 1)
  | .branch => do
    discard <| p.sh "git" ["add", "-A"]
    discard <| p.sh "git" ["commit", "-qm", "x", "--allow-empty"]
    unless ← p.sh "git" ["checkout", "-q", "-"] do discard <| p.sh "git" ["checkout", "-qb", "other"]

private def place (dir : FilePath) (mitos : String) (w : World) (s : State) : IO Place := do
  let p : Place := { root := dir / "in" / "app", store := dir / "kept", mitos, world := w }
  IO.FS.createDirAll p.root
  p.put s
  for args in [["init", "-q", "-b", "main"], ["config", "user.name", "test"], ["config", "user.email", "test@example.invalid"], ["add", "-A"], ["commit", "-qm", "x", "--allow-empty"]] do
    unless ← p.sh "git" args do throw (.userError s!"git {args} failed")
  for (_, run) in w.acts do p.step (.act "" run)
  return p

/-! ### The same question, twice -/

abbrev Answers := List String

private def Place.ask (p : Place) : IO Answers := p.world.questions.mapM fun q => do
  let env := p.world.env.map fun (k, v) => (k, v.map (·.replace "@" p.root.toString))
  let o ← IO.Process.output { cmd := p.mitos, args := (q ++ ["--all"]).toArray, cwd := some p.root, env }
  return s!"{o.stdout}{if o.stdout.isEmpty then o.stderr else ""}exit {o.exitCode}\n"

private def dropStore (p : FilePath) : IO Unit := do if ← p.pathExists then IO.FS.removeDirAll p

/-- The answers with what is kept, and the ones without. What was kept stays if the two agree. Then an old fault is not counted twice. -/
private def Place.both (p : Place) : IO (Answers × Answers) := do
  let kept ← p.ask
  let store := p.root / ".mitos"
  dropStore p.store
  if ← store.pathExists then IO.FS.rename store p.store
  let fresh ← p.ask
  if kept == fresh then
    dropStore store
    if ← p.store.pathExists then IO.FS.rename p.store store
  return (kept, fresh)

structure Difference where
  seed : Nat
  /-- What is not as at the start, and then the edit. -/
  before : State
  edit : String
  question : List String
  kept : String
  fresh : String
  /-- It came also in a new project with only this edit. -/
  small : Bool

/-- The lines of an answer that the other one does not have. -/
private def only (a b : String) : List String := let ls := b.splitOn "\n"; (a.splitOn "\n").filter fun l => l != "" && !ls.contains l

/-- The old answer says that nothing is missing, or that a name is not there, and the new one has a name more or is open. This is the worst kind. -/
def Difference.worst (d : Difference) : Bool :=
  (["missing: none", "othing is named"].any fun s => (d.kept.splitOn s).length > 1) && (only d.fresh d.kept).any fun l => ["    ", "missing: can", "  ?"].any (l.startsWith ·)

private def differ (w : World) (seed : Nat) (before : State) (edit : String) (small : Bool) (r : Answers × Answers) : Option Difference :=
  ((w.questions.zip (r.1.zip r.2)).find? fun (_, k, f) => k != f).map fun (question, kept, fresh) => { seed, before, edit, question, kept, fresh, small }

/-- Only this edit, in a new project. -/
private def try1 (mitos : String) (w : World) (seed : Nat) (before edit : State) : IO (Option Difference) := IO.FS.withTempDir fun dir => do
  let p ← place dir mitos w before
  discard <| p.ask
  let was := edit.map fun (q, _) => ((before.lookup q).map (fun (x : String × Option String) => x.1)).getD "gone"
  p.put edit
  let old : State := before.filter fun (q, n, _) => (w.start.lookup q).map (fun x => x.1) != some n && edit.all (·.1 != q)
  return differ w seed old ("; ".intercalate ((edit.zip was).map fun ((q, n, _), o) => s!"{q}: {o} → {n}")) true (← p.both)

/-- Put back to the start what makes no difference, one place after the other. -/
private def small (mitos : String) (w : World) (seed : Nat) (before edit : State) : IO (Option Difference) := do
  let some d ← try1 mitos w seed before edit | return none
  let w := { w with questions := [d.question] }
  let mut (best, before, edit) := (d, before, edit)
  for e in edit do
    if edit.length > 1 then
      let less := edit.filter (·.1 != e.1)
      if let some d ← try1 mitos w seed before less then (best, edit) := (d, less)
  for (q, t) in w.start do
    if before.lookup q != some t && edit.all (·.1 != q) then
      let less := before.map fun x => if x.1 == q then (q, t) else x
      if let some d ← try1 mitos w seed less edit then (best, before) := (d, less)
  return some best

structure History where
  steps : Nat := 0
  /-- After how many of them an answer is another one than before. An edit that changes nothing tests less. -/
  mattered : Nat := 0
  found : List Difference := []
  /-- Two new runs did not say the same, so the difference says nothing of what is kept. -/
  unsteady : List String := []

/-- `smaller`: look for the smallest edit that shows each difference. That takes many runs. -/
def follow (mitos : String) (w : World) (seed steps : Nat) (smaller : Bool) : IO History := IO.FS.withTempDir fun dir => do
  let p ← place dir mitos w w.start
  let mut (dice, h) := (mkStdGen seed, ({ steps } : History))
  let mut last ← p.ask
  let mut did := []
  for _ in List.range steps do
    let before ← p.look
    let (step, g) := (w.next before).run dice
    dice := g
    p.step step
    let after ← p.look
    let edit := after.filter fun x => before.lookup x.1 != some x.2
    let name := match step with | .act n _ => n | .branch => s!"another branch: {State.text edit}" | .put _ => State.text edit
    did := did ++ [name]
    let r ← p.both
    if r.2 != last then h := { h with mattered := h.mattered + 1 }
    last := r.2
    if r.1 != r.2 then
      dropStore (p.root / ".mitos")
      if (← p.ask) != r.2 then h := { h with unsteady := h.unsteady ++ [s!"seed {seed}: {"; ".intercalate did}"] }
      else
        let one ← if edit.isEmpty || !smaller then pure none else small mitos w seed before edit
        h := { h with found := h.found ++ (one <|> differ w seed [] ("; ".intercalate did) false r).toList }
  return h

/-- `count` projects with `steps` steps each. -/
def tryAll (mitos : String) (w : World) (seed count steps : Nat) (smaller : Bool := true) : IO (List History) := do
  needTools mitos [w.language]
  -- The first one builds the reader.
  let one (n : Nat) := follow mitos w n steps smaller
  return (← one seed) :: (← pool 4 ((List.range (count - 1)).map (seed + 1 + ·)) one)

/-- Each edit once, the worst first, with the steps to see it. -/
def report (language : String) (hs : List History) : String :=
  let all := hs.flatMap (·.found)
  let edits := (all.map (·.edit)).eraseDups.map fun e => all.filter (·.edit == e)
  let edits := edits.mergeSort fun a b => let k (ds : List Difference) := ((ds.countP (·.worst)) > 0, ds.length); (k a).1 && !(k b).1 || (k a).1 == (k b).1 && (k a).2 ≥ (k b).2
  let one (ds : List Difference) := match ds.mergeSort fun a b => a.before.length ≤ b.before.length with
    | [] => []
    | d :: _ =>
      [s!"\n### {d.edit}\n", s!"{Cli.many ds.length "time"}{if ds.any (·.worst) then ", and the old answer says that nothing is missing" else ""}. Seed {d.seed}.{if d.small then "" else " Only after all of these steps."}"] ++
      (if d.before.isEmpty then [] else [s!"Before: {d.before.text}"]) ++ ["```", s!"$ mitos {" ".intercalate d.question}"] ++
      ((only d.kept d.fresh).take 6).map ("old  " ++ ·) ++ ((only d.fresh d.kept).take 6).map ("new  " ++ ·) ++ ["```"]
  let unsteady := hs.flatMap (·.unsteady)
  "\n".intercalate ([s!"## {language}\n", s!"{(hs.map (·.steps)).sum} steps in {Cli.many hs.length "project"}, and {(hs.map (·.mattered)).sum} of them changed an answer. \
    After {all.length} an old answer stayed ({all.countP (·.worst)} say that nothing is missing), from {Cli.many edits.length "edit"}."] ++
    unsteady.map (s!"Two new runs differ: {·}") ++ edits.flatMap one) ++ "\n"

end Coverage.Stale
