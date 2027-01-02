module

public import Cli.Store
public import Ir.Run

public section

/-!
# What is kept of the readers that speak the contract

In the folder `.mitos` of the repository, which ignores itself. A unit is kept as the reader sent it, beside each question that the reader asked the disk for it
(`Asks.same_answers`). Only a unit with another answer is read again, and if nothing changed no reader starts. What the commands need of all units is kept
too, so that a question solves nothing twice and loads no unit.
-/

namespace Cli
open Std

/-- One unit that is kept in a file of its own. -/
structure Row where
  name : String
  /-- The hash of its bytes, and the name of the file. -/
  key : UInt64
  /-- Each word that it rests on, with the units that have it. -/
  rests : List (String × List String)
  asked : List (Question × UInt64)
  deriving DecidableEq

/-- All that is kept of one reader. -/
structure Shelf where
  names : List String := []
  asked : List (Question × UInt64) := []
  rows : List Row := []
  deriving DecidableEq

namespace Shelf
open Codec

def answers' : Codec (List (Question × UInt64)) := list (pair Kept.question Kept.answer)
def row : Codec Row := (pair text (pair Kept.answer (pair (list (pair text (list text))) answers'))).of (fun r => (r.name, r.key, r.rests, r.asked)) (fun (n, k, r, a) => ⟨n, k, r, a⟩) fun _ => rfl
def shelf : Codec Shelf := (pair (list text) (pair answers' (list row))).of (fun s => (s.names, s.asked, s.rows)) (fun (n, a, r) => ⟨n, a, r⟩) fun _ => rfl

def save (s : Shelf) : ByteArray := Sealed.close (encode shelf s)
def load (b : ByteArray) : Option Shelf := (Sealed.open? b).bind (decode shelf)

/-- What is kept is read back as it was. -/
theorem load_save (s : Shelf) : load (save s) = some s := by rw [load, save, Sealed.open?_iff.2 rfl, Option.bind_some, decode_encode]

/-- What was asked has the same answers. Who asked nothing is not kept, since it would be right for ever. -/
def same (asked : List (Question × UInt64)) (disk : Question → UInt64) : Bool := !asked.isEmpty && unchanged id asked disk

/-- The units that can be used as they are. `having`: which units have a word now. It is only asked for if something changed. -/
def good (s : Shelf) (names : List String) (disk : Question → UInt64) (having : String → List String) : List Row :=
  let there := HashSet.ofList names
  s.rows.filter fun r => there.contains r.name && same r.asked disk && r.rests.all fun (w, us) => having w == us

/-- **A unit is used only if each answer that it rests on is the one of now.** -/
theorem good_same {s : Shelf} {names disk having r} (h : r ∈ s.good names disk having) :
    r ∈ s.rows ∧ r.name ∈ names ∧ r.asked ≠ [] ∧ unchanged id r.asked disk = true ∧ ∀ x ∈ r.rests, having x.1 = x.2 := by
  simp only [good, same, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, HashSet.contains_ofList, List.contains_iff_mem, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1, h.2.1.1, h.2.1.2.1, h.2.1.2.2, h.2.2⟩

end Shelf

/-- `.mitos` with its own `.gitignore`, so that Git shows nothing of it. -/
def shelves (root : String) : IO System.FilePath := do
  let dir := System.FilePath.mk root / ".mitos"
  IO.FS.createDirAll dir
  let own := dir / ".gitignore"
  unless ← own.pathExists do IO.FS.writeFile own "*\n"
  return dir

/-- The units of one reader. They are loaded only if somebody needs them. -/
structure KeptUnits where
  keys : List (String × UInt64)
  load : IO (List Ir.Unit)
  /-- What changed each time while it was read. Then the units can be of two states of the project. -/
  moved : List String := []

private def Question.name : Question → String
  | .file p | .there p | .folder p _ | .beside p | .real p => if p == "" then "." else p
  | .variable n => n
  | .command run _ => " ".intercalate run

private def unitOf (dir : System.FilePath) (r : Row) : IO (Option Ir.Unit) := do
  try
    let some b := Sealed.open? (← IO.FS.readBinFile (dir / s!"{r.key}")) | return none
    return Codec.decode Ir.unitc b
  catch _ => return none

/-- What other versions of this reader left, if nobody wrote there for a day. Another `mitos` can still work with a newer one. `who` ends with `-` and its version. -/
private def forgetOld (dir : System.FilePath) (who : String) : IO Unit := do
  try
    let some all := dir.parent | return
    let front := "-".intercalate (who.splitOn "-").dropLast ++ "-"
    let now := (← timeAt all).sec
    for e in ← all.readDir do
      if e.fileName != who && e.fileName.startsWith front && now - (← e.path.metadata).modified.sec > 86400 then IO.FS.removeDirAll e.path
  catch _ => pure ()

/-- All units of a project, by this reader. `who` names the reader with its version, and `start` runs it. What is damaged is read again.

What changed while it was read is read once more, up to `more` times, so that all units are of one state. `known` is what the reading before asked. -/
partial def unitsOf (root who : String) (start : IO Ir.Pipe) (more : Nat := 2) (known : List Question := []) : IO KeptUnits := do
  let dir ← try pure (some ((← shelves root) / who)) catch e => do
    IO.eprintln s!"mitos: what the reader found could not be kept, so the next question reads it again: {e}"
    pure none
  let some dir := dir | do
    let p ← start
    let us ← try p.all finally p.stop
    return { keys := us.2.map fun u => (u.name, hash (Codec.encode Ir.unitc u)), load := pure us.2 }
  unless ← dir.pathExists do forgetOld dir who
  -- The facts are kept under these keys, so units with others must not answer for them.
  let again (r : Row) (keys : List (String × UInt64)) : IO (List Ir.Unit) := do
    try IO.FS.removeFile (dir / "shelf") catch _ => pure ()
    let k ← unitsOf root who start
    unless HashSet.ofList k.keys == HashSet.ofList keys do throw (.userError s!"what is kept of {r.name} is damaged, and the project changed since. Ask again")
    k.load
  let (units, asked) ← alone dir "units" do
    -- Before any look at the project, so that each later edit counts.
    -- To make `.mitos` gives the folder above a new time, and the clock of a disk is slow. Without a wait the first reading looks as if somebody had changed something while it ran.
    let first ← try
        for _ in [0:20] do
          if (← (System.FilePath.mk root).metadata).modified < (← timeAt dir) then break
          IO.sleep 5
        some <$> timeAt dir
      catch _ => pure none
    let old := ((← try some <$> IO.FS.readBinFile (dir / "shelf") catch _ => pure none).bind Shelf.load).getD {}
    let qs := unique ((old.asked ++ old.rows.flatMap (·.asked)).map (·.1) ++ known)
    let disk := HashMap.ofList (qs.zip (← answers root qs))
    let at' (q : Question) := disk.getD q 0
    let pipe ← IO.mkRef (none : Option Ir.Pipe)
    let run : IO Ir.Pipe := do
      if let some p := ← pipe.get then return p
      let p ← start
      pipe.set (some p)
      -- A reader looks for the units first, and can only then say more of them.
      return p
    try
      let index := Shelf.same old.asked at'
      -- If each file is as it was, so is each word. If not, the reader runs, and has to look for the units first: that list is the newer one, since a file can
      -- name another unit now.
      let still := index && old.rows.length == old.names.length && old.rows.all fun r => Shelf.same r.asked at'
      let (names, asked) ← if still then pure (old.names, old.asked.map (·.1)) else (← run).index
      let words := unique (old.rows.flatMap fun r => r.rests.map (·.1))
      let had := HashMap.ofList (old.rows.flatMap (·.rests))
      let ask (ws : List String) : IO (String → List String) := do
        if ws.isEmpty then return fun _ => []
        let p ← run
        if still then discard p.index
        let rows ← p.having ws
        -- Each unit can have a word of its own, so no list is looked through for each word.
        let m := rows.foldr (init := (∅ : HashMap String (List String))) fun (u, has) m => (unique has).foldl (init := m) fun m w => m.insert w (u :: m.getD w [])
        return fun w => m.getD w []
      let having ← if still then pure fun w => had.getD w [] else ask words
      let good := old.good names at' having
      -- A file that was cut or changed is as if it were not there.
      let good ← good.filterM fun r => (dir / s!"{r.key}").pathExists
      -- What was kept and what is new come in the order of the reader, or the same project has two answers.
      let turn := HashMap.ofList names.zipIdx
      let inTurn {α : Type} (name : α → String) (xs : List α) : List α := xs.mergeSort fun a b => turn.getD (name a) 0 ≤ turn.getD (name b) 0
      let good := inTurn (·.name) good
      let has := HashSet.ofList (good.map (·.name))
      let todo := names.filter (!has.contains ·)
      if todo.isEmpty && still then
        let keys := good.map fun r => (r.name, r.key)
        let load := do
          let us ← good.mapM fun r => return (r, ← unitOf dir r)
          match us.find? (·.2.isNone) with
          | none => return inTurn (·.name) (us.filterMap (·.2))
          | some (r, _) => again r keys
        return (({ keys, load } : KeptUnits), [])
      let new ← if todo.isEmpty then pure [] else do
        let p ← run
        if still then discard p.index
        p.read todo
      let rested ← ask (unique (new.flatMap (·.rests)))
      let files := new.map fun u => let b := Codec.encode Ir.unitc u; (u, hash b, b)
      -- What was written while the reader ran can be read or not, and nobody knows. That counts also for what was kept: the new units are of a later state.
      let all := unique (asked ++ good.flatMap (·.asked.map (·.1)) ++ new.flatMap (·.asked))
      let now := HashMap.ofList (all.zip (← answers root all))
      let moved ← match first, ← try some <$> timeAt dir catch _ => pure none with
        | some a, some b => movedIn root disk now all a b
        | _, _ => pure [] -- and then nothing is kept
      let isMoved := HashSet.ofList moved
      let stays (qs : List Question) : Bool := !qs.any isMoved.contains
      let keys := inTurn (·.1) (good.map (fun r => (r.name, r.key)) ++ files.map fun (u, k, _) => (u.name, k))
      if first.isSome then
        try
          for (u, k, b) in files do if stays u.asked then IO.FS.writeBinFile (dir / s!"{k}") (Sealed.close b)
          let rows := good.filter (fun r => stays (r.asked.map (·.1))) ++ files.filterMap fun (u, k, _) =>
            if u.asked.isEmpty || !stays u.asked then none else some ⟨u.name, k, u.rests.map fun w => (w, rested w), u.asked.map fun q => (q, now.getD q 0)⟩
          -- A list without a question is never used.
          putNewest dir "shelf" "shelf" (Shelf.save { names, asked := if stays asked then asked.map fun q => (q, now.getD q 0) else [], rows })
          let live := HashSet.ofList (rows.map fun r => s!"{r.key}")
          for e in ← dir.readDir do
            if e.fileName.all Char.isDigit && !live.contains e.fileName then IO.FS.removeFile e.path
        catch e => IO.eprintln s!"mitos: what the reader found could not be kept: {e}"
      return ({ keys, moved := unique (moved.map Question.name), load := do
                let us ← good.mapM fun r => return (r, ← unitOf dir r)
                match us.find? (·.2.isNone) with
                | none => return inTurn (·.name) (us.filterMap (·.2) ++ new)
                | some (r, _) => again r keys }, all)
    finally if let some p := ← pipe.get then p.stop
  if units.moved.isEmpty || more == 0 then return units
  unitsOf root who start (more - 1) asked

/-- Keep the facts of these units. -/
def keptFacts (root name : String) (keys : List (String × UInt64)) (make : IO (List Fact)) : IO (List Fact) := do
  let some dir := ← try some <$> shelves root catch _ => pure none | make
  -- Another build of this program can say something else of the same units.
  let self ← (← IO.appPath).metadata
  let file := s!"{name}-{hash (keys, self.byteSize, self.modified.sec, self.modified.nsec)}"
  let saved : IO (Option (List Fact)) := try return (Snapshot.load (← IO.FS.readBinFile (dir / file))).map (·.facts) catch _ => pure none
  if let some x ← saved then return x
  let x ← make
  putNewest dir name file (Snapshot.save { facts := x })
  return x

end Cli
