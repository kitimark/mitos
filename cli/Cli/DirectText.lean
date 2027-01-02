module

public import Cli.Ask
public import Cli.Direct
meta import Cli.Direct
meta import Cli.Names
meta import Cli.Found.Basic

public section

/-!
# What `mitos uses` prints
-/

namespace Cli
open Mitos

def Direct.doubts (d : Direct) : List String := unique (d.holes.map (·.why))

/-- An answer about code that only a type checker resolves is never complete. -/
def Direct.complete (d : Direct) : Bool := d.holes.isEmpty && d.resolves.isEmpty

/-- **An answer about an operation is complete only if each answer about generated code that stands for it is.** So `uses_complete` holds for each of these parts, and a use that the whole does
not list is one of none of them. -/
theorem Direct.withStandIns_complete {d : Direct} {parts : List Direct} {made : State → Bool} (h : (d.withStandIns parts made).complete = true) :
    d.complete = true ∧ ∀ e ∈ parts, e.complete = true := by
  unfold Direct.withStandIns at h
  split at h
  · next he => exact ⟨h, fun e he' => by simp_all⟩
  · simp only [Direct.complete, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨h1, h2⟩ := h
    have h1 := List.flatMap_eq_nil_iff.1 h1
    have h2 : ∀ e ∈ d :: parts, e.resolves = [] := fun e he => List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have := mem_unique.2 (List.mem_flatMap.2 ⟨e, he, hx⟩)
      rw [h2] at this
      cases this
    have all : ∀ e ∈ d :: parts, e.complete = true := fun e he => by simp [Direct.complete, h1 e he, h2 e he]
    exact ⟨all d List.mem_cons_self, fun e he => all e (List.mem_cons_of_mem _ he)⟩

def Direct.words (d : Direct) : List String := unique ((d.start :: d.through).map (word ·.name))

def Direct.code (d : Direct) (w : Wired) (root : String) : IO Code := do
  let places := d.hops.flatMap (Place.all ·.link.at_)
  let own := (w.spans.find? (·.name == d.start.name)).map (·.file)
  let c ← codeOf root w.spans (own.toList ++ places.map (·.path))
  if !d.back then return c
  (← c.found root d.words d.blind (.ofList places)).spell root d.words d.doubts

/-- A use of the start is as sure as the way from the start to what the line uses, and as this use itself. -/
def Direct.gradeOf (d : Direct) (grades : Std.HashMap Link Book.Grade) (h : Hop) : Book.Grade := (grades.getD h.link .wide).with (d.member h.before)

def Direct.asks (d : Direct) : Book.Asks := if !d.back then .usedBy else if d.signature then .signature else .uses

/-- Whether a bare `said` in this file and this user can be `Took.said` of Lean: in its namespace, or where that is open. Elsewhere it stands behind a dot, and a bare one is a name
of its own, such as a variable. -/
def bareIn (name user : String) (file : Array String) : Bool :=
  let owner := ".".intercalate (name.splitOn ".").dropLast
  owner == "" || user.startsWith (owner ++ ".") || file.any fun l => (l.splitOn "open ").length > 1 && hasWord (lastPart owner) l

/-- Whether this line of a user of `name` can be one more use of it. -/
def usesAgain (name : String) (bare : Bool) (path line : String) : Bool :=
  let x := word name
  mentions path [x] line && (bare || ((line.splitOn ("." ++ x)).drop 1).any fun rest => !(rest.toList.head?.any fun c => c.isAlphanum || c == '_' || c == '\''))

#guard usesAgain "A.said" false "a.lean" "t.said w" && !usesAgain "A.said" false "a.lean" "said := said ++ x" && !usesAgain "A.said" false "a.lean" "said t.saidAll" && usesAgain "A.said" true "a.lean" "said x"
#guard bareIn "A.B.f" "A.B.g" #[] && !bareIn "A.B.f" "A.g" #["namespace A"] && bareIn "A.B.f" "C.g" #["open A B"] && bareIn "f" "g" #[]

/-- The places that have no row, by file. All of them if that is no page, since who edits needs each one. -/
def restOf (ps : List Place) : String :=
  let files := unique (ps.map (·.path))
  if ps.length ≤ 100 then ", ".intercalate (files.map fun f => s!"{f}:{",".intercalate ((unique ((ps.filter (·.path == f)).map (·.line))).map toString)}")
  else s!"{if files.length ≤ 3 then ", ".intercalate files else s!"{files.length} files"} (--all)"

#guard restOf [⟨"a.go", 1⟩, ⟨"b.go", 2⟩, ⟨"a.go", 3⟩] == "a.go:1,3, b.go:2"

/-- The functions of Lean after `where`, and other parts of a declaration with lines of their own, by file, for the files of these places. -/
def partsIn (c : Code) (ps : List Place) : Std.HashMap String (List Span) :=
  let files := Std.HashSet.ofList ((ps.map (·.path)).filter (·.endsWith ".lean"))
  if files.isEmpty then ∅ else c.spans.fold (init := ∅) fun m n s => if files.contains s.file && c.whole n != n then m.alter s.file fun l => some (s :: l.getD []) else m

/-- The smallest part of this user that has the line, by the end of its name: a user is a whole declaration, and who edits goes to the part. -/
def partAt (parts : Std.HashMap String (List Span)) (user : String) (p : Place) : Option String :=
  let fits := ((parts[p.path]?).getD []).filter fun s => s.name.startsWith (user ++ ".") && s.first ≤ p.line && p.line ≤ s.last
  (fits.foldl (init := none) fun (best : Option Span) s => if best.any fun b => b.last - b.first ≤ s.last - s.first then best else some s).map fun s => (s.name.drop (user.length + 1)).copy

#guard let parts := Std.HashMap.ofList [("a.lean", [(⟨"f.go", "a.lean", 3, 6, ""⟩ : Span), ⟨"f.go.in", "a.lean", 5, 5, ""⟩])]
  partAt parts "f" ⟨"a.lean", 4⟩ == some "go" && partAt parts "f" ⟨"a.lean", 5⟩ == some "go.in" && partAt parts "f" ⟨"a.lean", 2⟩ == none && partAt parts "g" ⟨"a.lean", 4⟩ == none

/-- The results and variables that have it as a value, with no call of them in the list. Whoever calls it out of there writes no name, and to find out takes longer, so it is a question of its own. -/
def Direct.keptIn (d : Direct) : List Name := if !d.back || d.signature then [] else
  unique ((d.same.map (·.1.name)).filter fun n => n.endsWith ")" && n.contains '(' && (n.splitOn "(of ").length == 1 && !d.hops.any (·.before.name == n))

def Direct.report (d : Direct) (conf : Config) (c : Code) (all : Bool) : Report :=
  let grades := d.grades c.writes
  let grade := d.gradeOf grades
  let here := if d.scope.all then "" else s!" in {d.scope.text}"
  let place := (c.spans[d.start.name]?).elim "" fun s => s!" ({s.file}:{((c.head d.start.name 1).headD "").splitOn ":" |>.getLastD ""})"
  let name (s : State) := if s.point == d.start.point then s.name else s!"{s.point} {s.name}"
  -- One row for each user and file. The other lines of it stand behind the first one, and it is as sure as the surest of them.
  let place? (h : Hop) (p : Place) := if d.back then c.place h.before.name h.after.name p else p
  -- Lean gives one place for each user. The other lines of that one with the word are of the same use, and who edits needs them.
  let also_ (h : Hop) (p : Place) : List Place := if !d.back || !p.path.endsWith ".lean" then [] else match c.spans[h.after.name]?, c.files[p.path]? with
    | some s, some ls => if s.file != p.path || !(c.whole? p).any (hasWord (word h.before.name)) then [] else
        let bare := bareIn h.before.name h.after.name ls
        (List.range (s.last + 1 - p.line)).filterMap fun i => if i > 0 && usesAgain h.before.name bare p.path (ls.getD (p.line + i - 1) "") then some ⟨p.path, p.line + i⟩ else none
    | _, _ => []
  let every := d.hops.flatMap fun h => (Place.all h.link.at_).flatMap fun p => let q := place? h p; (q :: also_ h q).map fun q => (h, name h.after, q)
  let lines := every.foldl (init := (∅ : Std.HashMap (String × String) (List Nat))) fun m (_, n, p) =>
    let ls := m.getD (n, p.path) []
    if ls.contains p.line then m else m.insert (n, p.path) (ls ++ [p.line])
  let sure := every.foldl (init := (∅ : Std.HashMap (String × String) Book.Grade)) fun m (h, n, p) =>
    m.insert (n, p.path) (match m[(n, p.path)]? with | some g => if (grade h).rank < g.rank then grade h else g | none => grade h)
  let rows := every.filter fun (_, n, p) => (lines.getD (n, p.path) []).head? == some p.line
  let rows := (unique (rows.map fun (_, n, p) => (n, p))).filterMap fun (n, p) => rows.find? fun (_, m, q) => m == n && q == p
  let parts := if d.back then partsIn c (rows.map (·.2.2)) else ∅
  let line : Hop × String × Place → String := fun (h, n, p) =>
    let others := (lines.getD (n, p.path) []).drop 1
    let shown := if all then others else others.take 40
    let more := if others.length > shown.length then s!" and {others.length - shown.length} more lines" else ""
    let also := if others.isEmpty then "" else s!" (and {", ".intercalate (shown.map toString)}{more})"
    -- Lean does not say where a use is that nobody wrote. The head of its user is not worth a line.
    let unwritten := p.path.endsWith ".lean" && c.spans.contains h.after.name && !(c.whole? p).any fun l => hasWord (word h.before.name) l || l.startsWith "deriving "
    let sure := sure.getD (n, p.path) .wide
    let mark := if d.inTest h.after && sure != .written then s!" [{sure.word}]" else ""
    let part := (partAt parts h.after.name p).elim "" fun x => s!"  in its {x}"
    s!"  {n}  {p.text}{also}{part}{mark}" ++ if unwritten then (if d.back && c.unnamed h.before.name h.after.name then s!"   only in the compiled code, no line of it has the word {word h.before.name}" else "") else (c.whole? p).elim "" ("   " ++ near (word h.before.name) ·)
  -- A person edits the program first, so the tests come after it, and they are one group.
  let (tests, own) := rows.partition fun (h, _, _) => d.inTest h.after
  let of (g : Book.Grade) := own.filter fun (_, n, p) => sure.getD (n, p.path) .wide == g
  let (written, fits, wide) := (of .written, of .fits, of .wide)
  let group (g : Book.Grade) (rs : List (Hop × String × Place)) (room : Nat) : List Graded := if rs.isEmpty then [] else
    let hidden := rs.drop room
    [{ grade := g, names := rs.map (·.2.1), lines := (rs.take room).map line ++
        if hidden.isEmpty then [] else [s!"  … and {hidden.length} more in {restOf (hidden.flatMap fun (_, n, p) => (lines.getD (n, p.path) [p.line]).map fun l => ⟨p.path, l⟩)}"] }]
  let room (n : Nat) := if all then rows.length else n
  let hubs := counted (wide.map (·.1.before.name))
  let wideGroup := (group .wide wide (if all then wide.length else 3)).map fun g =>
    { g with through := s!"{many wide.length "name"} through one of many that fit: {", ".intercalate ((hubs.take 3).map fun (n, k) => s!"{n} ({k})")}" }
  let itself := if !d.back || d.itself.isEmpty then [] else [s!"It also uses itself{here}: {", ".intercalate (perFile (d.itself.map ("", ·)) |>.map (·.trimAscii.copy))}"]
  let testGroup := (group .written tests (if all then tests.length else 5)).map fun g => { g with tests := true }
  let count (g : Book.Grade) := (rows.filter fun (_, n, p) => sure.getD (n, p.path) .wide == g).length
  let at_ (s : State) (p : Place) := s!"{s.name}{if p.path != "" then "  " ++ p.text else (c.spans[s.name]?).elim "" fun x => s!"  {x.file}:{x.first}"}"
  let same := if d.same.isEmpty then [] else if !d.signature then
      -- What stands behind a method of an interface is often the next question.
      if !d.back then [] else [s!"The same signature: {", ".intercalate ((d.same.take 5).map fun (s, p) => at_ s p)}{if d.same.length > 5 then s!" and {d.same.length - 5} more (--signature)" else ""}"]
    else "With the same signature, so they have to change too:" :: cutTo (if all then 100000 else 20) (d.same.map fun (s, p) => "  " ++ at_ s p)
  let beyond := if d.beyond.isEmpty then [] else
    ["Also behind this, and not of this repository, so its uses are not listed: " ++ ", ".intercalate ((d.beyond.take 4).map fun (s, n) => s!"{s.name} ({many n "use"}{here})") ++
      if d.beyond.length > 4 then s!" and {d.beyond.length - 4} more" else ""]
  -- A name of Go has its folder and not its file, and the place of a link need not be in its user. So such a row stays, and it says so.
  let away := if d.back && d.scope.folders.any (·.isFile) then (rows.filter fun (_, _, p) => p.path.endsWith ".go" && !d.scope.hasFile p.path).length else 0
  let notHere := if away == 0 then [] else
    [s!"The line of {if away == rows.length then "each" else toString away} is in another file. The name of a function of Go has its folder and not its file, so these may not be in this one."]
  let anywhere := if d.anywhere.isEmpty then [] else
    ["In no file, so they count for each folder:"] ++ cutTo (if all then 100000 else 10) (unique (d.anywhere.map (·.after)) |>.map fun s =>
      s!"  {s.point} {s.name}  " ++ ", ".intercalate ((d.anywhere.filter (·.after == s)).map (·.link.place.text)))
  let others := (unique (d.siblings.map (·.after))).length
  let siblings := if others == 0 then [] else
    [s!"{others} more {if others == 1 then "uses" else "use"} something else with the same signature. They matter only if you change the signature (--signature)."]
  let kept := d.keptIn
  let kept := if kept.isEmpty then [] else
    [s!"It is a value in {", ".intercalate (kept.take 3)}{if kept.length > 3 then s!" and {kept.length - 3} more" else ""}. Who calls it out of there does not write its name, and is not in this list: `mitos uses {d.start.name} --signature` has them"]
  let text := match c.text with
    | none | some [] => []
    | some ps => "Found as text in files that open the answer:" :: (ps.take 5).map (fun (p, line) => s!"  {p.text}  {line}") ++
        cutTo (if all then 100000 else 8) (perFile ((ps.drop 5).map fun (p, _) => ("", p)))
  let callers := if d.standsIn.isEmpty then [] else [s!"Through generated code: {", ".intercalate ((d.standsIn.take 5).map fun s => at_ s ⟨"", 0⟩)}{if d.standsIn.length > 5 then s!" and {d.standsIn.length - 5} more" else ""}"]
  let n := rows.length
  let countOf (what : String) := Book.counts rowsShown written.length (fits.length + wide.length) (many own.length what) (many written.length what) (many (fits.length + wide.length) what)
  let weak : Book.Weak := { by_ := Book.sureBy conf.readers, of_ := n, fits := count .fits, wide := count .wide, library := d.hops.any (ofLibrary ·.link), routes := d.hops.any fun h => h.link.rel == meets && grade h == .fits }
  { asks := d.asks, values := d.values.map (·.text), head := s!"{d.start.name}{place}, {d.asks.text}{here}: {if n == 0 then (if d.back then "nobody" else "nothing") else if !d.back && tests.isEmpty then countOf "name" else if !d.back then many n "name" else if tests.isEmpty then countOf "user" else if own.isEmpty then s!"nobody but {many n "test"}" else s!"{countOf "user"}, and {tests.length} in tests"}"
    lacks := some ((lacks d.ruleOf d.holes (if d.note.isSome then [Book.noTrace] else []) d.resolves).sorted (c.far d.words)), weak := if n == 0 then none else some (weak, weak.text)
    groups := group .written written (room (roomOf fits.length wide.length)) ++ group .fits fits (room (roomLeft written.length wide.length)) ++ wideGroup ++ testGroup
    more := itself ++ notHere ++ anywhere ++ same ++ beyond ++ siblings ++ kept ++ callers ++ text, basis := Book.basis (said d.given (d.start.point :: (d.hops ++ d.anywhere).flatMap fun h => [h.before.point, h.after.point]) ((d.hops ++ d.anywhere).flatMap (Place.all ·.link.at_)) (d.doubts.map placeOf)) false }

def Direct.json (d : Direct) (c : Code) (r : Report) : Lean.Json :=
  let grades := d.grades c.writes
  let grade := d.gradeOf grades
  let s (s : State) : List (String × Lean.Json) := [("kind", s.point), ("name", s.name)]
  let strs (xs : List String) : Lean.Json := .arr (xs.map Lean.Json.str).toArray
  -- One for each place.
  let parts := if d.back then partsIn c (d.hops.flatMap (Place.all ·.link.at_)) else ∅
  let rows (more : Hop → List (String × Lean.Json)) (hs : List Hop) : List Lean.Json := hs.flatMap fun h => (Place.all h.link.at_).map fun p => .mkObj (s h.after ++ [("test", .bool (d.inTest h.after)), ("of", .str h.before.name), ("rel", .str h.link.rel), ("at", .str p.text)] ++ ((partAt parts h.after.name p).map fun x => ("part", Lean.Json.str x)).toList ++ more h)
  .mkObj (r.json ++ ([("complete", d.complete), ("open_because", strs d.doubts), ("given", strs d.given), ("not_followed", strs d.note.toList), ("start", .mkObj (s d.start)), ("back", d.back),
    ("direct", true), ("in", match d.scope.folders with | [f] => .str f.at_ | fs => strs (fs.map (·.at_))), ("itself", .arr (d.itself.map fun p => .mkObj (s d.start ++ [("at", .str p.text)])).toArray), ("same_signature", .arr (d.same.map fun (x, p) => .mkObj (s x ++ [("at", .str p.text)])).toArray),
    ("not_listed", .arr (d.beyond.map fun (x, n) => .mkObj (s x ++ [("uses", (n : Lean.Json))])).toArray),
    ("uses", .arr (rows (fun h => [("grade", .str (grade h).word)]) (d.hops ++ d.anywhere)).toArray),
    ("through", .arr (d.standsIn.map fun t => .mkObj (s t)).toArray), ("value_in", strs d.keptIn), ("calls_of_values", strs (d.values.map (·.text))), ("only_same_signature", .arr (rows (fun _ => []) d.siblings).toArray)] : List (String × Lean.Json)))

end Cli
