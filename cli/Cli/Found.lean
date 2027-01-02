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

/-- What a reader says if files changed each time while it read them. Its own line of what it read comes with each hole: a hole of a unit that nobody read is refused. -/
def unsettled (name : String) (rels moved : List String) : List Fact :=
  if moved.isEmpty then [] else
  let why := s!"{", ".intercalate (moved.take 3)}{if moved.length > 3 then s!" and {moved.length - 3} more" else ""} changed each time while it was read, so this can be of two states. Ask again"
  rels.flatMap fun rel => [.read name rel name, .hole name ⟨rel, .any, .any, why⟩]

/-- The names that no other language has for itself alone, and those that stand in Go beside C. -/
def notStrange := "what C has a name for"
def besideC := "what Go and C can both name"
/-- Whether this is the hole of a file of C that does not compile. One with assembly, or that looks for a function by its name, has a hole of its own for the
words in it, since a symbol there can be one that C has no word for. -/
def ofBrokenC (h : Hole) : Bool := h.dst == .any && (h.why.splitOn " it does not compile: ").length > 1

/-- **C can name a function of Go only by a symbol that Go gives it**, and Go a function of C only as `C.name`. So a file of C that does not compile opens no question about another name
of Go. `words` are those of the two: none of them is left out, also if only Go has the name. `wordOf` gives the word of a group that has each name with one word. The reader of C lists
there only the names that it knows, and assembly in such a file can mean one of Go, so the group gets every name with that word. -/
def forC (wordOf : String → Option String) (words : List String) (fs : List Fact) : List Fact :=
  if !fs.any (fun | .hole _ h => ofBrokenC h | _ => false) then fs else
  .group { name := notStrange, own := true } :: .group { name := besideC, words := some words } :: fs.flatMap fun
    | .hole u h => if ofBrokenC h then [.hole u { h with dst := .group notStrange }, .hole u { h with dst := .group besideC }] else [.hole u h]
    | .group g => [.group (match wordOf g.name with | some w => { g with words := some (w :: g.words.getD []) } | none => g)]
    | f => [f]

/-- The words of `C.name` in Go, and of the lines in which Go gives a symbol to other code. Each word counts, also one of a longer name: `//go:linkname local a/b.remote`. -/
def symbolsOfGo (lines : String) : List String :=
  unique <| ((lines.splitOn "\n").flatMap fun l => (if l.startsWith "//" then (l.splitOn " ").drop 1 else [l]).flatMap fun w => [w, lastPart w].map fun w => w.trimAscii.copy).filter (· != "")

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
           aside := fs.foldl (init := ∅) fun m f => match f with | .unless s hs true true => hs.foldl (·.insertIfNew · s) m | _ => m
           resolves := fs.findSome? fun | .resolves b => some b | _ => none
           alone := fs.filterMap fun | .alone rels files => some { rels, files := .ofList files } | _ => none
           programs := fs.filterMap fun | .program name rels without => some { name, rels, without := .ofList without } | _ => none
           registered := fs.foldl (init := ∅) fun s f => match f with | .name _ _ n _ _ true _ => s.insert n | _ => s }

/-- Every line is a link, a hole, a name, a group or "I read this relation". A line that is none of them is an error. -/
def Fact.parse (name : String) (rels : List String) (text : String) : Except String (List Fact) :=
  (lines text).mapM fun l => do Fact.ofJson name rels (← Lean.Json.parse l)

def Found.parse (name : String) (rels : List String) (text : String) : Except String Found := do Found.ofFacts (← Fact.parse name rels text)

end Cli
