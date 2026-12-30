import Links
import Cli.Registered.Quiet

/-! # What `simp` uses and leaves no name of

It writes nothing down of a theorem that holds by `rfl`, and nothing of a `simproc`. Which file and which place can have used one is in
`Cli/Registered/Quiet.lean`, and the proofs are next to it. -/

set_option autoImplicit false

open Lean Registered

/-- Where a declaration of this file starts. -/
def File.quietAt (u : File) (n : Name) : Registered.Quiet := ⟨n, (u.spans[n]?).map fun d => (d.range.pos.line, d.range.pos.column)⟩

/-- The theorems that hold by `rfl`, also those that `dsimp` only takes with an option. -/
def holdsByRfl (mod : ModuleData) : Array Name := silent mod ++ entriesNamed Name `Lean.backwardDefeqAttr mod

/-- The simprocs of a file, and its theorems that hold by `rfl` and that a set of `simp` can have. The set can be one of the project, so each
attribute counts that is not known to be of another kind. -/
def Project.quietIn (p : Project) (u : File) (loose : Array (String × Nat)) (byRfl : Std.HashSet Name) : List Name :=
  let others := ["ext", "grind", "instance", "refl", "csimp"]
  let inSet (n : Name) : Bool :=
    let text := u.textOf n
    ["simp", "norm_cast", "push_cast"].any (has text) ||
      ((text.splitOn "@[").tail.flatMap attributesIn).any fun (a, _) => !idle.contains a && !others.contains (firstWord a)
  let mine := (holdsByRfl u.r.mod).toList.filter fun n => p.known.contains n && inSet n
  -- An `attribute` can name one of another file.
  let named := (loose.toList.map (·.1.toName)).filter fun n => p.known.contains n && byRfl.contains n
  ((entries Meta.Simp.simprocDeclExt u.r.mod).toList.map (p.known.owner ·.declName) ++ mine ++ named).eraseDups

/-- All that `simp` can use without a trace. -/
structure Silents where
  /-- By the number of the file that declares it. -/
  byFile : Std.HashMap Nat (List Registered.Quiet) := {}
  byRfl : Std.HashSet Name
  /-- Those that `dsimp` only takes with the option `backward.defeqAttrib.useBackward`. -/
  backward : Std.HashSet Name
  /-- Whether a lakefile has this option, for each file. -/
  always : Bool

/-- What the option has in each file that sets it. -/
def useBackward : String := "useBackward"

def Project.silents (p : Project) (files : Array (File × Usages)) (always : Bool) : Silents := Id.run do
  let byRfl := files.foldl (init := (∅ : Std.HashSet Name)) fun s (u, _) => s.insertMany (holdsByRfl u.r.mod)
  let mut all : Std.HashSet Name := {}
  for (u, w) in files do all := all.insertMany (p.quietIn u w.loose byRfl)
  let mut byFile := {}
  for (u, _) in files do
    let mine := (u.named.toList.filter fun n => all.contains n && (p.homes.getD n #[]).contains u.i).map u.quietAt
    unless mine.isEmpty do byFile := byFile.insert u.i mine
  let strict := files.foldl (init := (∅ : Std.HashSet Name)) fun s (u, _) => s.insertMany (silent u.r.mod)
  return { byFile, byRfl, backward := byRfl.filter (!strict.contains ·), always }

/-- Who can have used one of them: what has a proof. -/
def Project.sayQuiet (p : Project) (quiet : Silents) (u : File) : IO Unit := do
  let proofs := u.r.mod.constants.foldl (init := (∅ : Std.HashSet Name)) fun s c =>
    -- Lean makes equations such as `f.eq_1` without a tactic, and `f._proof_1` from a proof inside of `f`.
    if c matches .thmInfo _ && (p.known.owner c.name == c.name || has (toString c.name) "._proof_") then s.insert (p.known.owner c.name) else s
  let provers := (u.named.toList.filter fun n => proofs.contains n || has (u.textOf n) "by").map u.quietAt
  if provers.isEmpty then return
  let took := (tookFrom u.r.mod).map fun ms =>
    let ms := ms.foldl (init := (∅ : Std.HashSet String)) fun s m => s.insert (toString m)
    fun f => ((p.nodes[f]?).bind (·.2.2.1)).any fun m => ms.contains (toString m)
  let hole (q : Registered.Quiet) (users : List (String × Json)) : IO Unit := do
    let what := if quiet.byRfl.contains q.name then "a simp theorem that holds by rfl" else "a simproc"
    say ([("rel", ("proves" : Json)), ("to", (p.shown u q.name : Json)), ("hole", s!"{p.shown u q.name} is {what}, and simp leaves no trace of it")] ++ users)
  let isOn := quiet.always || has u.r.code useBackward
  let ofFile (i : Nat) := (quiet.byFile.getD i []).filter fun q => isOn || !quiet.backward.contains q.name
  let elsewhere := quietElsewhere ofFile (u.below.toList.filter (· != u.i)) u.below.contains took
  unless elsewhere.isEmpty do
    let g := s!"proofs of {u.r.path}"
    say [("group", g), ("names", .arr (provers.map fun q => (p.shown u q.name : Json)).toArray)]
    for q in elsewhere do hole q [("from-among", g)]
  for q in ofFile u.i do
    match q.users provers with
    | [] => pure ()
    | [x] => hole q [("from", p.shown u x.name)]
    | xs =>
      let g := s!"proofs below {p.shown u q.name}"
      say [("group", g), ("names", .arr (xs.map fun q => (p.shown u q.name : Json)).toArray)]
      hole q [("from-among", g)]
