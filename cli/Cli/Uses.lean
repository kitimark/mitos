module

public import Cli.Code
public import Cli.Repo
public import Std.Data.HashSet

public section

/-!
# Which files use what changed

An import says that a file can be affected. This says which of them name something that changed, so those can be shown
first. It never takes a check away: a use can leave no trace, and then the import is all that is known.
-/

namespace Cli
open Mitos

/-- What is known of each file that imports a changed one. -/
structure Uses where
  /-- They use something that changed, also through a definition in between. -/
  using_ : Std.HashSet String := {}
  /-- They may use it: not built, edited since, or with a use that leaves no trace. -/
  unsure : Std.HashSet String := {}
  /-- The first use in each of the nearest files, with its line. -/
  first : List String := []
  /-- Why nothing at all is known. -/
  failed : Option String := none

/-- A name as the source writes it is the end of the whole one, or of one with its file in front. -/
def Span.called (s : Span) (n : String) : Bool := s.name == n || s.name.endsWith ("." ++ n) || s.name.endsWith ("/" ++ n)

/-- Lines that differ: the first and how many, before and after. -/
structure Hunk where
  old : Nat × Nat
  new : Nat × Nat
  deriving BEq, Repr

def Hunk.parse (line : String) : Option Hunk := do
  let "@@" :: a :: b :: "@@" :: _ := line.splitOn " " | none
  let side (s : String) : Option (Nat × Nat) := match ((s.drop 1).copy).splitOn "," with
    | [n] => return (← n.toNat?, 1)
    | [n, k] => return (← n.toNat?, ← k.toNat?)
    | _ => none
  return ⟨← side a, ← side b⟩

#guard Hunk.parse "@@ -3 +4,2 @@ def x" == some ⟨(3, 1), (4, 2)⟩

private def modifiers := ["private", "protected", "public", "noncomputable", "partial", "@[expose]"]

/-- The name that a line at the margin declares, if nothing can be affected by it that does not name it. An instance, a
notation or a theorem with an attribute such as `simp` acts without being named. -/
def declares (line : String) : Option String :=
  match (line.splitOn " ").dropWhile modifiers.contains with
  | kind :: name :: _ => if ["def", "abbrev", "theorem", "lemma", "structure", "inductive"].contains kind
      then some (String.ofList (name.toList.takeWhile fun c => ![':', '(', '{', '['].contains c)) else none
  | _ => none

#guard declares "@[expose] def two : Nat := 2" == some "two"
#guard declares "@[simp] theorem two_eq : two = 2 := rfl" == none
#guard declares "instance : Inhabited Box := ⟨⟨0⟩⟩" == none

private def blank (s : String) : Bool := s.trimAscii.isEmpty
private def margin (s : String) : Bool := !blank s && !s.startsWith " "

/-- The declarations that these lines change, or `none` if the change can matter to more than who names them. `built` is
the text that the compiled file was made from and `other` the text on the other side of the difference. -/
def touched (spans : List Span) (built other : List String) (hunks : List ((Nat × Nat) × (Nat × Nat))) : Option (List String) := do
  let part (t : List String) (x : Nat × Nat) := (t.drop (x.1 - 1)).take x.2
  -- A function after `where` has lines in those of another one. The one around it has the signature.
  let spans := spans.mergeSort fun a b => b.last - b.first ≤ a.last - a.first
  let mut out := []
  for (here, there) in hunks do
    let lines := part built here
    -- Each name on the other side has to be there or be new, or its users would not be found.
    for l in (if there.2 == 0 then [] else part other there).filter margin do
      let n ← declares l
      -- On the built side the name is known, or nothing could use it yet.
      guard (spans.any (·.called n) || here.2 == 0)
    if here.2 == 0 then
      -- Lines were only added or removed after this one.
      if let some s := spans.find? fun s => s.first ≤ here.1 && here.1 < s.last then out := s.name :: out
      else guard ((part other there).any margin || (part other there).all blank)
    for (l, i) in lines.zipIdx here.1 do
      unless blank l do
        let s ← spans.find? fun s => s.first ≤ i && i ≤ s.last
        out := s.name :: out
  out := out.eraseDups
  for s in spans do
    if out.contains s.name then
      let own := (part built (s.first, s.last + 1 - s.first)).filter margin
      guard ((own.any fun l => (declares l).isSome) && !own.any fun l => l.startsWith "@[" && (declares l).isNone)
  return out

private def spansT : List Span := [⟨"N.a", "f", 1, 2, ""⟩, ⟨"N.b", "f", 4, 4, ""⟩]
private def textT := ["def a :=", "  1", "", "theorem b : a = 1 := rfl"]
#guard touched spansT textT textT [((2, 1), (2, 1))] == some ["N.a"]
#guard touched spansT textT ["def a :=", "  1", "", "theorem c : a = 1 := rfl"] [((4, 1), (4, 1))] == none
#guard touched spansT textT (textT ++ ["def new := 1"]) [((4, 0), (5, 1))] == some []
#guard touched spansT textT (textT ++ ["instance : X := y"]) [((4, 0), (5, 1))] == none
#guard touched spansT textT ["open Nat"] [((3, 0), (1, 1))] == none

/-- The lines of these names in a text that no reader gives lines for, or `none` if a line can mean two of them. -/
def spansIn (names : List String) (f : String) (text : List String) : Option (List Span) :=
  let at_ := (text.zipIdx 1).filter fun (l, _) => margin l
  let last (i : Nat) :=
    let lines := (text.zipIdx 1).filter fun (l, k) => i ≤ k && !blank l && !(at_.any fun (_, m) => i < m && m ≤ k)
    (lines.getLast?.map (·.2)).getD i
  (at_.filterMap fun (l, i) => (declares l).map (·, i)).mapM fun (n, i) => match names.filter fun m => (⟨m, f, 0, 0, ""⟩ : Span).called n with
    | [m] => some ⟨m, f, i, last i, ""⟩
    | _ => none

#guard (spansIn ["N.a", "N.b"] "f" textT).map (·.map fun s => (s.name, s.first, s.last)) == some [("N.a", 1, 2), ("N.b", 4, 4)] && (spansIn ["N.a", "M.a", "N.b"] "f" textT).isNone

/-- What changed in a file since `base`, in the names of its compiled file. `none` stands for all of it. -/
private def changedIn (root base : String) (spans : List Span) (names : List String) (f : String) : IO (Option (List String)) := do
  let now ← try IO.FS.readFile s!"{root}/{f}" catch _ => return none
  let git (args : Array String) : IO String := sh "git" (#["-c", "core.quotePath=false"] ++ args) root
  let before ← try git #["show", s!"{base}:{f}"] catch _ => return none
  let hunks := (lines (← git #["diff", "--no-ext-diff", "--no-renames", "-U0", base, "--", f])).filterMap Hunk.parse
  -- Before an edit, the question is about the whole file.
  if hunks.isEmpty then return none
  let (now', before') := (now.splitOn "\n", before.splitOn "\n")
  -- The reader gives lines only for the text that was built. After an edit that is the one of `base`, as far as anybody knows.
  -- The lines of a function after `where` are those of the declaration around it too, and a theorem can speak of it alone.
  let within (spans : List Span) (changed : List String) : List String :=
    let lined := Std.HashMap.ofList (spans.map fun s => (s.name, s))
    changed ++ (names.filter fun n => changed.any fun c => n.startsWith (c ++ ".") && match lined[n]?, lined[c]? with
      | some i, some o => o.first ≤ i.first && i.last ≤ o.last
      | _, _ => true)
  return if !spans.isEmpty then
      -- A name that was removed is in no compiled file, so `touched` sees it on the other side.
      if (hunks.all fun h => ((before'.drop (h.old.1 - 1)).take h.old.2).all fun l => !margin l || (declares l).any fun n =>
        spans.any (·.called n))
      then (touched spans now' before' (hunks.map fun h => (h.new, h.old))).map (within spans) else none
    else (spansIn names f before').bind fun spans => (touched spans before' now' (hunks.map fun h => (h.old, h.new))).map (within spans)

/-- The users of these names, and one use in each file as name, user and place, the nearest first. Who only proves something with a name ends the
way: what it says stays the same, so its own users see no difference. -/
def usersOf (links : List Link) (changed : List String) : Std.HashSet String × Array (String × String × Place) := Id.run do
  let back := links.foldl (init := (∅ : Std.HashMap String (List (String × String × Place)))) fun m l =>
    m.insert l.dst ((l.src, l.rel, l.place) :: m.getD l.dst [])
  let mut seen := Std.HashSet.ofList changed
  let mut files : Std.HashSet String := {}
  let mut found := #[]
  let mut now := changed
  for _ in [0:links.length + 1] do
    if now.isEmpty then break
    let mut next := []
    for d in now do
      for (s, rel, place) in back.getD d [] do
        unless files.contains place.path do
          files := files.insert place.path
          found := found.push (d, s, place)
        if rel != "proves" && !seen.contains s then
          seen := seen.insert s
          next := s :: next
    now := next
  return (seen, found)

private def groupOf : Region → Option String | .group g => some g | _ => none

/-- The files in which something may use one of the `seen` names, by the holes that say to what they can lead. `places` has the file of each name, and
what has none is a file itself. A hole that can lead to everything says nothing of these names. -/
def mayUse (inside : Groups) (places : Std.HashMap String String) (seen : Std.HashSet String) (holes : List Hole) : List String :=
  -- Many holes lead to one group.
  let groups := Std.HashSet.ofList (holes.filterMap (groupOf ·.dst))
  let hit := Std.HashSet.ofList (groups.toList.filter fun g => seen.toList.any (inside g))
  (holes.filter fun h => match h.dst with | .any => false | .name d => seen.contains d | .group g => hit.contains g).flatMap fun h =>
    match h.src with
    | .name n => [places.getD n n]
    | r => (places.toList.filter fun (n, _) => r.has inside n).map (·.2)

/-- Ask the compiled files who uses what changed. -/
def usesOf (root base : String) (changed : List String) : IO Uses := do
  let changed := changed.filter (·.endsWith ".lean")
  if changed.isEmpty then return {}
  let some r := readers.find? (·.name == "lean") | return {}
  let onDisk ← files root
  unless onDisk.any (named r) do return { failed := "there is no lean-toolchain" }
  let read ← r.found root onDisk
  if read.spans.isEmpty then
    let why := read.holes.find? fun h => h.src == .any && h.dst == .any
    return { failed := (why.map (·.why)).getD "no Lean file is built" }
  let base ← try pure (← sh "git" #["merge-base", base, "HEAD"] root).trimAscii.copy catch _ => pure "HEAD"
  let byFile := read.spans.foldl (init := (∅ : Std.HashMap String (List Span))) fun m s => m.insert s.file (s :: m.getD s.file [])
  let mut names := []
  let has := read.homes.toList.foldl (init := (∅ : Std.HashMap String (List String))) fun m (n, f) => m.insert f (n :: m.getD f [])
  for f in changed do
    let (spans, own) := (byFile.getD f [], has.getD f [])
    names := (← changedIn root base spans own f).getD own ++ names
  let (seen, found) := usersOf read.links (unique names)
  -- A name that is a file stands for itself.
  let places := Std.HashMap.ofList (read.homes.toList.filter fun (n, f) => n != f)
  let mut unsure := Std.HashSet.ofList (mayUse read.inside places seen read.holes)
  -- A changed file that is not built has names that nobody knows.
  let known := changed.all byFile.contains
  for h in read.holes do
    -- A file that was not read stands for all that is in it.
    if let some src := h.src.name?.or (match h.src with | .group g => read.parts.findSome? (fun p => if g == Ir.Told.inUnit p.unit then some p.unit else none) | _ => none) then
      -- A file built before a change above it still has its own uses, because its own text is the same.
      if (!known || h.dst == .any) && !places.contains src && src.endsWith ".lean" && !h.why.startsWith s!"{src} was built before" then unsure := unsure.insert src
  let first := (found.toList.filter (!changed.contains ·.2.2.path)).take 4
  let code ← codeOf root read.spans (first.map (·.2.2.path))
  return { using_ := .ofList (found.toList.map (·.2.2.path)), unsure, first := first.map fun (d, s, p) => code.use d s p "  " }

end Cli
