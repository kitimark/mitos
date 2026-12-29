module

public import Cli.Ask
public import Mitos.Direct
meta import Cli.Repo
meta import Cli.Found
meta import Cli.Reader

public section

/-!
# `mitos uses A --in folder`: each direct use, from one part of the code

Before an edit, the question is who has to change with it. That is one step and not all of a walk, so a file elsewhere
that nobody could read does not matter. `Mitos/Direct.lean` has the proof. This file says which names are in a folder.
-/

namespace Cli
open Mitos

/-- A folder or a file, from the root of the repository. The empty name is all of it. -/
structure Scope where
  at_ : String := ""
  isFile : Bool := false
  deriving Repr

def Scope.hasFile (c : Scope) (f : String) : Bool := f == c.at_ || below c.at_ f

/-- Whether something right in this folder can be in the scope. In TypeScript the file without its ending is the folder. -/
def Scope.hasFolder (c : Scope) (d : String) : Bool :=
  c.at_ == "" || d == c.at_ || below c.at_ d ||
    c.isFile && (c.at_.startsWith (d ++ ".") || d == "/".intercalate (c.at_.splitOn "/").dropLast)

/-- The same for something in the folder or below it. -/
def Scope.meets (c : Scope) (d : String) : Bool := c.hasFolder d || d == "" || below d c.at_

#guard (⟨"a/b", false⟩ : Scope).hasFile "a/b/c.go" && !(⟨"a/b", false⟩ : Scope).hasFile "a/bc/c.go"
#guard (⟨"a/b", false⟩ : Scope).meets "a" && !(⟨"a/b", false⟩ : Scope).hasFolder "a" && !(⟨"a/b", false⟩ : Scope).meets "a/c"
#guard (⟨"a/b.go", true⟩ : Scope).hasFolder "a" && !(⟨"a/b.go", true⟩ : Scope).hasFolder ""
#guard (⟨"b.go", true⟩ : Scope).hasFolder "" && (⟨"a/b.ts", true⟩ : Scope).hasFolder "a/b"

/-- What says where a name is. -/
structure Homes where
  read : List Found
  files : Std.HashSet String
  /-- Folders with a file right in them, and files without their ending. -/
  folders : Std.HashSet String
  /-- What the names of a Go package at the root start with: the end of its path. -/
  top : Option String

private def stem (f : String) : String :=
  let parts := f.splitOn "/"
  let name := ((parts.getLastD "").splitOn ".")
  "/".intercalate (parts.dropLast ++ [if name.length > 1 then ".".intercalate name.dropLast else name.headD ""])

private def folderOf (f : String) : String := "/".intercalate (f.splitOn "/").dropLast

def Wired.homes (w : Wired) (root : String) : IO Homes := do
  let top ← if w.files.contains "go.mod" then do
      let rows := lines (← IO.FS.readFile s!"{root}/go.mod")
      pure <| ((rows.map (·.replace "\t" " ")).find? (·.startsWith "module ")).map fun l =>
        let path := ((((l.splitOn "//").headD "").trimAscii.copy.splitOn " ").getLastD "").replace "\"" ""
        (path.splitOn "/").getLastD ""
    else pure none
  -- Git can ignore code that was made here. The readers read it all the same.
  let known := Std.HashSet.ofList (w.files.flatMap fun f => [folderOf f, stem f])
  let seen := w.read.foldl (init := (∅ : Std.HashSet String)) fun s f => f.links.foldl (fun s l => s.insert l.place.path) s
  let made ← (unique (seen.toList.map folderOf)).filterM fun d =>
    if d == "" || d.startsWith "/" || known.contains d then pure false else System.FilePath.isDir s!"{root}/{d}"
  return { read := w.read, files := .ofList w.files, folders := known.insertMany made, top }

/-- The files or folders that can have a name. Two names can look alike, so it can be more than one, and none if nobody knows. -/
inductive Home where
  | file (f : String)
  | folder (d : String)

def Homes.of (h : Homes) (n : String) : List Home :=
  if h.files.contains n then [.file n] else
  match h.read.filterMap (·.homes[n]?) with
  | f :: fs => (f :: fs).map .file
  | [] =>
    let parts := n.splitOn "."
    let starts := (List.range parts.length).map fun i => ".".intercalate (parts.take (i + 1))
    (starts.filter fun d => d != "" && h.folders.contains d).map .folder ++ if h.top.any fun t => n.startsWith (t ++ ".") then [.folder ""] else []

/-- Nobody knows a file for it: code of a library, or a thing that is no code. -/
def Homes.unknown (h : Homes) (n : String) : Bool := (h.of n).isEmpty

/-- Whether a name can be in the scope. One whose file nobody knows can. -/
def Homes.inScope (h : Homes) (c : Scope) (n : String) : Bool :=
  c.at_ == "" || match h.of n with
    | [] => true
    | hs => hs.any fun | .file f => c.hasFile f | .folder d => c.hasFolder d

/-- Whether a region can have a name of the scope. For a group the program knows its files or its folders. -/
def Homes.region (h : Homes) (c : Scope) : Region → Bool
  | .any => true
  | .name n => h.inScope c n
  | .group g => c.at_ == "" || match h.read.findSome? (·.groups[g]?) with
    | none => true
    | some g => g.files.all (·.any c.hasFile) && g.under.all (·.any fun d =>
        !(h.folders.contains d || h.files.any (below d)) || h.top == some d || c.meets d)

/-- This relation joins things with one signature: a method with that of an interface, and a function with the field or
the parameter that it is put into. -/
private def oneSignature := "can-be"

structure Direct where
  start : State
  back : Bool
  scope : Scope
  /-- What has to have the same signature, with its place if a link has it. -/
  same : List (State × Place)
  /-- The same outside of the repository, with the number of its uses in the scope. -/
  beyond : List (State × Nat)
  /-- One for each user and place, in the order of the files. -/
  hops : List Hop
  /-- Users that no file has, such as an operation. They count in every folder. -/
  anywhere : List Hop
  doubts : List String
  /-- Files that open the answer. -/
  blind : List String
  given : List String
  /-- What a reader says of the start, if the answer is complete. -/
  note : Option String := none

/-- The word that a source has to write to use this. For a parameter, `pkg.Run(f)`, it is the function. -/
private def word (n : String) : String := lastPart ((n.splitOn "(").headD "")

#guard word "a/b.T.Get" == "Get" && word "a/b.Run(f)" == "Run"

/-- How the files of each reader end. -/
private def sources : List (String × List String) :=
  [("go", ["go"]), ("lean", ["lean"]), ("ts", ["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs"])]

#guard readers.all fun r => sources.any (·.1 == r.name)

/-- Files that look like those that were read, and of which no reader says anything: tests, and code for another system. -/
private def Wired.unread (w : Wired) (c : Scope) : List String :=
  let ending (f : String) := (((f.splitOn "/").getLastD "").splitOn ".").getLastD ""
  let told := w.read.foldl (init := (∅ : Std.HashSet String)) fun s f =>
    let s := f.links.foldl (fun s l => s.insert l.place.path) s
    let s := f.holes.foldl (fun s h => h.src.name?.elim s s.insert) s
    f.homes.fold (fun s _ file => s.insert file) s
  let files := w.files.filter told.contains
  let endings := Std.HashSet.ofList (files.map ending)
  -- Code without a single link has no file that a reader names. Then each file of its language is one of which nobody says anything.
  let ran := sources.filter fun (r, es) => w.config.readers.contains r && (readers.filter (·.name == r)).any (w.files.any <| named ·) && !es.any endings.contains
  let endings := endings.insertMany (ran.flatMap (·.2))
  w.files.filter fun f => c.hasFile f && !told.contains f && endings.contains (ending f)

def Wired.direct (w : Wired) (root : String) (start : State) (back : Bool) (scope : Scope) : IO Direct := do
  let homes ← w.homes root
  let q : Query := { wires := w.config.wires }
  let (alike, others) := q.wires.partition (·.rel == oneSignature)
  -- A type of a library cannot change with this one, so what else fits it does not matter.
  let same : Query := if !back || homes.unknown start.name then { wires := [] } else
    { wires := alike ++ alike.map (·.flip), skip := fun s => homes.unknown s.name }
  let q := if !back then q else if same.wires.isEmpty then q.flip else ({ q with wires := others } : Query).flip
  -- Who uses a field of a structure uses the structure.
  let code : Code := { spans := .ofList (w.spans.map fun s => (s.name, s)) }
  let file := (code.spans[start.name]?).map (·.file)
  let parts := (w.spans.filter fun s => some s.file == file && s.name != start.name && s.name.startsWith (start.name ++ ".") && code.whole s.name == code.whole start.name).map fun s => { start with name := s.name }
  let starts := w.config.begin (start :: parts)
  let lost {α : Type} : IO α := throw (.userError "the search did not pass its check")
  let some a := ask w.graph same starts | lost
  let mut holes := #[]
  -- Go lets only the same folder use a name that starts with a small letter.
  let usable (n f text : String) : Bool := !f.endsWith ".go" || !((word n).startsWith "_" || ((word n).toList.head?.any Char.isLower)) ||
    (homes.of n).isEmpty || (homes.of n).any (fun | .folder d => d == folderOf f | _ => true) || (text.splitOn "go:linkname").length > 1
  if back then
    for f in w.unread scope do
      if let some text ← (try some <$> IO.FS.readFile s!"{root}/{f}" catch _ => pure none) then
        let words := unique ((a.states.filter fun s => usable s.name f text).map (word ·.name))
        if let some x := words.find? fun x => (text.splitOn x).length > 1 && (text.splitOn "\n").any (mentions f [x]) then
          holes := holes.push fun rel => ({ rel, src := .name f, why := s!"{f} has the word {x}, and no reader says anything of it" } : Hole)
  let more : Part := { unit := "files that were not read", holes := holes.toList.flatMap fun h => q.rels.map h }
  let G := w.graph.more more rfl
  let some a := ask G same starts | lost
  let region := homes.region scope
  let steps := a.steps q region
  -- One line can use two of the names that count as one. Then it is a use of the one that was asked for.
  let (asked, others) := steps.partition fun (s, _, _) => shownState s == start
  let steps := asked ++ others
  let whole (s : State) : State := { s with name := code.whole s.name }
  let users := steps.foldl (init := ((∅ : Std.HashSet (State × String)), #[])) fun (seen, out) (s, l, t) =>
    let own := starts.contains (shownState t)
    let (s, t) := (shownState s, whole (shownState t))
    -- What a declaration does with its own parts is no use of it. For a part, such as a function after `where`, the one around it is a user.
    if seen.contains (t, l.at_) || (own || t == start) && starts.contains s then (seen, out) else (seen.insert (t, l.at_), out.push (⟨s, l, t⟩ : Hop))
  let hops := users.2.toList
  -- A function without a name is a part of the one around it, which has the same line.
  let lines := Std.HashSet.ofList (hops.map fun h => (h.after.name, h.link.at_))
  let hops := hops.filter fun h => match h.after.name.splitOn ".func" with
    | [_] => true
    | ps => !lines.contains (".func".intercalate ps.dropLast, h.link.at_)
  let hops := hops.mergeSort fun a b => let (p, r) := (a.link.place, b.link.place); p.path < r.path || p.path == r.path && p.line ≤ r.line
  let places := a.states.foldl (init := (∅ : Std.HashMap String Place)) fun m s => (w.graph.next { same with skip := fun _ => false } s).foldl (fun m (l, _) => m.insert l.dst l.place) m
  let near := unique (a.states.flatMap fun s => ((w.graph.next { same with skip := fun _ => false } s).map (·.2)).filter (homes.unknown ·.name))
  let missing := a.directHoles q region
  let (anywhere, hops) := hops.partition fun h => scope.at_ != "" && homes.unknown h.after.name
  return { start, back, scope, hops, anywhere
           same := ((a.states.filter fun s => !starts.contains s).map fun s => (s, places.getD s.name ⟨"", 0⟩)).mergeSort fun a b => a.1.name ≤ b.1.name
           beyond := (near.map fun s => (s, (unique (((w.graph.next q s).map (·.2)).filter (region <| .name ·.name))).length)).mergeSort fun a b => a.2 ≥ b.2
           doubts := unique (missing.map (·.why)), blind := unique (missing.filterMap (·.src.name?))
           given := unique ((G.ledger.given (same.rels ++ q.rels)).flatMap (·.who)), note := w.note start back missing.isEmpty }

def Direct.complete (d : Direct) : Bool := d.doubts.isEmpty

def Direct.words (d : Direct) : List String := unique ((d.start :: d.same.map (·.1)).map (word ·.name))

def Direct.code (d : Direct) (w : Wired) (root : String) : IO Code := do
  let places := d.hops.map (·.link.place)
  let own := (w.spans.find? (·.name == d.start.name)).map (·.file)
  let c ← codeOf root w.spans (own.toList ++ places.map (·.path))
  if !d.back then return c
  c.found root d.words d.blind (.ofList places)

/-- Reasons that differ only in their first word, such as a file, as one line with these words. -/
private def together (xs : List String) : List String :=
  let split := xs.map fun x => match x.splitOn " " with | f :: rest => (" ".intercalate rest, f) | [] => ("", x)
  let own := split.foldl (init := (∅ : Std.HashMap String (Array String))) fun m (k, f) => m.insert k ((m.getD k #[]).push f)
  (unique (split.map (·.1))).map fun k =>
    let fs := (own.getD k #[]).toList
    s!"{", ".intercalate (fs.take 6)}{if fs.length > 6 then s!" and {fs.length - 6} more (--all)" else ""} {k}"

/-- `limit` is how many uses have their line of code. All of them are there with their place. -/
def Direct.text (d : Direct) (c : Code) (limit : Nat) : String :=
  let all := limit > 1000
  let cut (n : Nat) (xs : List String) := xs.take n ++ if xs.length > n && !all then [s!"  … and {xs.length - n} more (--all)"] else xs.drop n
  let here := if d.scope.at_ == "" then "" else s!" in {d.scope.at_}"
  let what := if d.back then "direct uses" else "what it uses directly"
  let head := if d.doubts.isEmpty then s!"COMPLETE for {what}{here}{givenText d.given}" else s!"OPEN: there can be more {what}{here}."
  let place := (c.spans[d.start.name]?).elim "" fun s => s!" ({s.file}:{((c.head d.start.name 1).headD "").splitOn ":" |>.getLastD ""})"
  let same := if d.same.isEmpty then [] else
    s!"With the same signature, so these count as one with it:" :: cut 20 (d.same.map fun (s, p) => s!"  {s.name}{if p.path == "" then "" else "  " ++ p.text}")
  let beyond := if d.beyond.isEmpty then [] else
    ["Also behind this, and not of this repository, so its uses are not listed: " ++ ", ".intercalate ((d.beyond.take 4).map fun (s, n) => s!"{s.name} ({many n "use"}{here})") ++
      if d.beyond.length > 4 then s!" and {d.beyond.length - 4} more" else ""]
  -- The file is above it, so a name does not have to say the folder again.
  let bare (n f : String) : String := ([folderOf f, stem f].findSome? fun d => (n.dropPrefix? (d ++ ".")).map (·.copy)).getD n
  let row (h : Hop) : String × Place := (if h.after.point == d.start.point then bare h.after.name h.link.place.path else s!"{h.after.point} {h.after.name}",
    if d.back then c.place h.before.name h.after.name h.link.place else h.link.place)
  let every := unique (d.hops.map row)
  -- Lean does not say where a use is that nobody wrote. The head of its user is not worth a line.
  let unwritten := Std.HashSet.ofList ((d.hops.filter fun h => c.spans.contains h.after.name && !(c.line (row h).2).any (hasWord (word h.before.name))).map row)
  -- A name is there once, with the other lines behind the first one.
  let more := every.foldl (init := (∅ : Std.HashMap (String × String) (List Nat))) fun m (n, p) => m.insert (n, p.path) (m.getD (n, p.path) [] ++ [p.line])
  let rows := every.filter fun (n, p) => (more.getD (n, p.path) []).head? == some p.line
  let also (n : String) (p : Place) := match (more.getD (n, p.path) []).drop 1 with | [] => "" | ls => s!" (and {", ".intercalate (ls.map toString)})"
  let n := rows.length
  let size := if d.back then (if n == 0 then s!"Nothing uses {d.start.name}{place} directly" else s!"{n} use {d.start.name}{place} directly")
    else (if n == 0 then s!"{d.start.name}{place} uses nothing directly" else s!"{d.start.name}{place} uses {n} directly")
  -- A name of Go has its folder and not its file, and the place of a link need not be in its user. So such a row stays, and it says so.
  let away := if d.back && d.scope.isFile then (rows.filter fun (_, p) => p.path.endsWith ".go" && !d.scope.hasFile p.path).length else 0
  let notHere := if away == 0 then [] else
    [s!"The line of {if away == n then "each" else toString away} is in another file. The name of a function of Go has its folder and not its file, so these may not be in this one."]
  let first := (rows.take limit).foldl (init := (#[], "")) fun (out, f) (n, p) =>
    let out := if p.path == f then out else out.push s!"  {p.path}"
    (out.push (s!"    {p.line} {n}{also n p}" ++ if unwritten.contains (n, p) then "" else (c.line p).elim "" ("   " ++ short · 100)), p.path)
  let anywhere := if d.anywhere.isEmpty then [] else
    ["In no file, so they count for each folder:"] ++ cut 10 (unique (d.anywhere.map (·.after)) |>.map fun s =>
      s!"  {s.point} {s.name}  " ++ ", ".intercalate ((d.anywhere.filter (·.after == s)).map (·.link.place.text)))
  let text := match c.text with
    | none => []
    | some [] => []
    | some ps => s!"Text in files that open the answer. It is not proved:" :: (ps.take (min limit 5)).map (fun (p, line) => s!"  {p.text}  {line}") ++
        cut 8 (perFile ((ps.drop (min limit 5)).map fun (p, _) => ("", p)))
  "\n".intercalate <| head :: d.note.toList ++ cut 5 ((if all then d.doubts else together d.doubts).map ("  ? " ++ ·)) ++ same ++ beyond ++
    [size ++ (if here == "" then "" else here) ++ if n == 0 then "." else ":"] ++ notHere ++ first.1.toList ++ cut 100 (perFile (every.filter fun r => !(rows.take limit).any fun x => x.1 == r.1 && x.2.path == r.2.path)) ++ anywhere ++ text

def Direct.json (d : Direct) : Lean.Json :=
  let s (s : State) : List (String × Lean.Json) := [("kind", s.point), ("name", s.name)]
  let strs (xs : List String) : Lean.Json := .arr (xs.map Lean.Json.str).toArray
  .mkObj [("complete", d.complete), ("open_because", strs d.doubts), ("given", strs d.given), ("not_followed", strs d.note.toList), ("start", .mkObj (s d.start)), ("back", d.back),
    ("direct", true), ("in", d.scope.at_), ("same_signature", .arr (d.same.map fun (x, p) => .mkObj (s x ++ [("at", .str p.text)])).toArray),
    ("not_listed", .arr (d.beyond.map fun (x, n) => .mkObj (s x ++ [("uses", (n : Lean.Json))])).toArray),
    ("uses", .arr ((d.hops ++ d.anywhere).map fun h => .mkObj (s h.after ++ [("of", .str h.before.name), ("rel", .str h.link.rel), ("at", .str h.link.at_)])).toArray)]

end Cli
