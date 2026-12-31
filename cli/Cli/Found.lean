module

public import Cli.Found.Line

public section

/-!
# The lines that a reader prints, as what it found

First each line is a fact (`Cli/Found/Line.lean`), and then all facts are put together here. `Cli/Proofs/Found.lean` proves that no line is lost, and
that lines which tell the truth give parts that do.
-/

namespace Cli
open Mitos Std

/-- The values of each key, in their order. -/
def bucket {κ ν : Type} [BEq κ] [Hashable κ] (xs : List (κ × ν)) : HashMap κ (Array ν) :=
  xs.foldl (fun m (k, v) => m.alter k fun o => some ((o.getD #[]).push v)) ∅

def Fact.link? : Fact → Option ((String × String) × Link) | .link u l => some ((u, l.rel), l) | _ => none
def Fact.hole? : Fact → Option ((String × String) × Hole) | .hole u h => some ((u, h.rel), h) | _ => none
def Fact.read? : Fact → Option (String × String × String) | .read u r w => some (u, r, w) | _ => none
def Fact.call? : Fact → Option String | .call j => some j | _ => none

/-- One part for each unit and each one who read in it. -/
def partsOf (fs : List Fact) : Except String (List Part) := do
  let links := bucket (fs.filterMap Fact.link?)
  let holes := bucket (fs.filterMap Fact.hole?)
  let read := fs.filterMap Fact.read?
  let done : HashSet (String × String) := .ofList (read.map fun (u, r, _) => (u, r))
  match fs.findSome? (fun f => ((f.link?.map (·.1)).or (f.hole?.map (·.1))).filter (!done.contains ·)) with
  | some k => throw s!"no line says that {k.2} was read in {k.1}"
  | none => return (read.map fun (u, _, who) => (u, who)).eraseDups.map fun (unit, who) =>
    let rs := ((read.filter fun (u, _, w) => u == unit && w == who).map (·.2.1)).eraseDups
    { unit, who := [who], read := rs, links := rs.flatMap fun r => (links.getD (unit, r) #[]).toList
      holes := rs.flatMap fun r => (holes.getD (unit, r) #[]).toList }

def groupsOf (fs : List Fact) : Except String (HashMap String Group) :=
  fs.foldlM (init := ∅) fun m f => match f with
    | .group g => do
      if m.contains g.name then throw s!"the group {g.name} is described twice"
      let of ← match g.of with
        | some o => match m[o]? with | some o => pure o | none => throw s!"the group {g.name} is made of {o}, which is not described before it"
        | none => pure {}
      return m.insert g.name { g.alone with under := g.alone.under ++ of.under, files := g.alone.files.or of.files, own := g.own || of.own }
    | _ => pure m

/-- Where a reader lists a name and says of no relation that it read it, nothing was read. -/
def unreadUnits (fs : List Fact) : List Part :=
  let read : HashSet String := .ofList (fs.filterMap fun | .read u .. => some u | _ => none)
  (unique (fs.filterMap fun | .name u .. => some u | _ => none)).filterMap fun u => if read.contains u then none else some { unit := u, read := [] }

/-- The file of each name, and the other ones of a name with more. -/
def filesOf (fs : List Fact) : HashMap String String × HashMap String (List String) :=
  fs.foldl (init := (∅, ∅)) fun (homes, also) f => match f with
    | .name _ _ n (some file) .. => match homes[n]? with
      | none => (homes.insert n file, also)
      | some other => if other == file || (also.getD n []).contains file then (homes, also) else (homes, also.insert n (file :: also.getD n []))
    | _ => (homes, also)

/-- The units that some file was read for. -/
def groundOf (fs : List Fact) : HashSet String := .ofList (fs.filterMap fun | .asked (some u) (.file _) => some u | _ => none)

/-- Why a unit counts as not read. -/
def groundless (u : String) : String := s!"the reader says that it read {u}, and it asked for no file of it"

/-- A reader that says of a unit that it read it, and asked for no file of it, can have missed all of it. So that is a hole, and it opens every answer. -/
def grounded (fs : List Fact) : List Fact :=
  let ground := groundOf fs
  fs ++ fs.filterMap fun | .read u rel _ => if ground.contains u then none else some (.hole u { rel, why := groundless u }) | _ => none

/-- What a question that is not about direct uses has of these facts. The holes for direct uses go, and of the lines of a link the first one stays. -/
def forWalk (fs : List Fact) : List Fact :=
  let gone : HashSet String := .ofList (fs.flatMap fun | .unless _ hs _ true => hs | _ => [])
  fs.filterMap fun
    | .hole u h => if gone.contains h.why then none else some (.hole u h)
    | .link u l => some (.link u (if l.at_.contains ',' then { l with at_ := (Place.of l.at_).text } else l))
    | f => some f

/-- **A walk loses no link and no other hole.** Each link has its ends, and a hole goes only if its reason is said to be for direct uses. -/
theorem forWalk_keeps {fs : List Fact} :
    (∀ u l, .link u l ∈ fs → ∃ l', .link u l' ∈ forWalk fs ∧ l'.rel = l.rel ∧ l'.src = l.src ∧ l'.dst = l.dst) ∧
    ∀ u h, .hole u h ∈ fs → (∀ s hs d, .unless s hs d true ∈ fs → h.why ∉ hs) → .hole u h ∈ forWalk fs := by
  constructor
  · intro u l hl
    refine ⟨if l.at_.contains ',' then { l with at_ := (Place.of l.at_).text } else l, List.mem_filterMap.2 ⟨_, hl, rfl⟩, ?_⟩
    split <;> simp
  · intro u h hh hn
    refine List.mem_filterMap.2 ⟨_, hh, ?_⟩
    have : (HashSet.ofList (fs.flatMap fun | .unless _ hs _ true => hs | _ => [])).contains h.why = false := by
      rw [HashSet.contains_ofList, Bool.eq_false_iff]
      intro hc
      obtain ⟨f, hf, hw⟩ := List.mem_flatMap.1 (List.contains_iff_mem.1 hc)
      split at hw
      · next s hs d => exact hn s hs d hf hw
      · cases hw
    simp only [this]; rfl

def Found.ofFacts (fs : List Fact) : Except String Found := do
  let (homes, also) := filesOf fs
  return { parts := (← partsOf fs) ++ unreadUnits fs, groups := ← groupsOf fs, homes, also
           calls := ← (fs.filterMap Fact.call?).mapM Lean.Json.parse
           lostCalls := fs.filterMap fun | .lostCall to why => some (to, why) | _ => none
           names := fs.filterMap fun | .name _ r n .. => some (r, n) | _ => none
           spans := fs.filterMap fun | .name _ _ _ _ _ _ s => s | _ => none
           files := fs.flatMap fun | .files r => r | _ => []
           notes := fs.foldl (init := ∅) fun m f => match f with | .name _ _ n _ (some t) .. => m.insert n t | _ => m
           apart := fs.foldl (init := ∅) fun m f => match f with | .apart why ns => ns.foldl (·.insert · why) m | _ => m
           sentences := fs.foldl (init := ∅) fun m f => match f with | .unless s hs false _ => hs.foldl (·.insertIfNew · s) m | _ => m
           directSentences := fs.foldl (init := ∅) fun m f => match f with | .unless s hs true _ => hs.foldl (·.insertIfNew · s) m | _ => m
           resolves := fs.findSome? fun | .resolves b => some b | _ => none
           alone := fs.filterMap fun | .alone rels files => some { rels, files := .ofList files } | _ => none
           programs := fs.filterMap fun | .program name rels without => some { name, rels, without := .ofList without } | _ => none
           registered := fs.foldl (init := ∅) fun s f => match f with | .name _ _ n _ _ true _ => s.insert n | _ => s }

/-- Every line is a link, a hole, a name, a group or "I read this relation". A line that is none of them is an error. -/
def Fact.parse (name : String) (rels : List String) (text : String) : Except String (List Fact) :=
  (lines text).mapM fun l => do Fact.ofJson name rels (← Lean.Json.parse l)

def Found.parse (name : String) (rels : List String) (text : String) : Except String Found := do Found.ofFacts (← Fact.parse name rels text)

end Cli
