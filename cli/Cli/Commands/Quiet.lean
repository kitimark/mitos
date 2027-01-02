module

public import Cli.Unread
public import Cli.RuleBook
public import Cli.Report
public import Mitos.Direct
meta import Cli.RuleBook

public section

/-!
# Reasons that say less than one line each

After an edit, each file of Lean that is not built again is a reason why a use can be missing, also if it does not have the name. Fifty such lines hide the one that matters.
So those without the name have one reason together, and it says what can still be there. No hole goes away and none gets smaller (`reword_covers`), so an answer is as open as before.
-/

namespace Cli.Commands
open Mitos

/-- Other words for holes, and nothing else. -/
def reword (words : String → String) (p : Part) : Part := { p with holes := p.holes.map fun h => { h with why := words h.why } }

theorem reword_links {words : String → String} {L : Ledger} : ({ L with parts := L.parts.map (reword words) } : Ledger).links = L.links := by
  simp only [Ledger.links, List.flatMap_map]; rfl

/-- **What a hole covers, it still covers.** -/
theorem reword_covers {words : String → String} {p : Part} {g : Groups} {l : Link} :
    (∃ h ∈ (reword words p).holes, h.covers g l = true) ↔ ∃ h ∈ p.holes, h.covers g l = true := by
  constructor
  · rintro ⟨h, hh, hc⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hh
    exact ⟨k, hk, hc⟩
  · rintro ⟨k, hk, hc⟩
    exact ⟨_, List.mem_map.2 ⟨k, hk, rfl⟩, hc⟩

def rewordGraph (words : String → String) (G : Graph) : Graph :=
  { G with
    ledger := { G.ledger with parts := G.ledger.parts.map (reword words) }
    idx_ok := by intro x r e n; rw [reword_links]; exact G.idx_ok
    keys_ok := G.keys_ok }

/-- The file that a reason is about, if the reason is that it has to be built again. -/
def staleFile (why : String) : Option String :=
  if (Book.ofReason why).id == "not-built" then some ((why.splitOn " ").headD "") else none

#guard staleFile "a/b.lean changed since it was built" == some "a/b.lean" && staleFile "a/b.lean was built before c.lean changed" == some "a/b.lean" && staleFile "a.go:3 calls something" == none

/-- The one reason for all of these files. It says what can use a name without the word. -/
def staleText (files : List String) (word : String) : String :=
  s!"{match files with | [f] => s!"{f} is not built as the source is now, and does not have" | fs => s!"each of {fs.length} files is not built as the source is now, and none of them has"} the word {word}. There only a macro, a notation, an instance, `simp` or an inferred type can use it"

#guard [["a.lean"], ["a.lean", "b.lean"]].all fun fs => (Book.ofReason (staleText fs "x")).id == "not-built"

/-- These facts with one reason for all files that have to be built again and do not have the word. `inScope` are files that the question is about. -/
def quiet (w : Wired) (word : String) (inScope has : String → Bool) : Wired :=
  let whys := w.graph.ledger.parts.foldl (init := (∅ : Std.HashSet String)) fun s p => p.holes.foldl (fun s h => s.insert h.why) s
  let stale := whys.toList.filterMap fun why => (staleFile why).bind fun f => if f.endsWith ".lean" && !has f then some (why, f) else none
  let files := unique ((stale.map (·.2)).filter inScope)
  if files.isEmpty then w else
    let of_ := Std.HashSet.ofList (stale.map (·.1))
    let text := staleText files word
    let words (why : String) := if of_.contains why then text else why
    { w with graph := rewordGraph words w.graph, still := w.still.map (rewordGraph words) }

/-- Reasons that differ only in their name, if they are more than three: one line with the first names and how many there are. -/
def gather (reasons : List String) : List String :=
  let unfolds := " can have an instance that Lean unfolds, and then nothing says so"
  let one (is : String → Bool) (name : String → String) (say : Nat → String → String) (rs : List String) : List String :=
    let (mine, _) := rs.partition is
    if mine.length ≤ 3 then rs else
      let text := say mine.length (", ".intercalate ((mine.map name).mergeSort.take 2))
      (rs.foldl (init := (false, #[])) fun (done, out) r => if !is r then (done, out.push r) else if done then (done, out) else (true, out.push text)).2.toList
  let first (r : String) := (r.splitOn " ").headD ""
  one (fun r => (staleFile r).any (·.endsWith ".lean")) first (fun n some_ => s!"{n} files of Lean are not built as the source is now: {some_}, … (--all)") <|
    one (·.endsWith unfolds) first (fun n some_ => s!"{n} declarations{unfolds}: {some_}, … (--all)") reasons

private def five (e : String) := (List.range 5).map fun i => s!"a{i}{e}"
#guard gather (five ".lean is not built" ++ ["b"]) == ["5 files of Lean are not built as the source is now: a0.lean, a1.lean, … (--all)", "b"]
#guard (gather ("b" :: five " can have an instance that Lean unfolds, and then nothing says so")).length == 2 && gather ((five ".lean is not built").take 3) == (five ".lean is not built").take 3

/-- The same answer for people, with these reasons gathered. -/
def gathered (r : Report) : Report :=
  let less (l : Book.Lacks) : Book.Lacks := { l with opens := l.opens.map fun d => { d with reasons := gather d.reasons } }
  { r with lacks := r.lacks.map less, alone := r.alone.map fun a => ⟨less a.lacks, gather a.opens, gather a.rest⟩ }

/-! ### The answer for programs -/

/-- Each step and each group: nobody asks for them by chance, and they are nine tenths of a large answer. -/
def heavy : List String := ["hops", "groups", "files_not_read"]

/-- The place of each name in `reached`, and without `all` nothing of `heavy`, which `left_out` then says. -/
partial def forPrograms (w : Wired) (all : Bool) (j : Lean.Json) : Lean.Json :=
  let places := Std.HashMap.ofList (w.spans.map fun s => (s.name, s!"{s.file}:{s.first}"))
  go places j
where
  go (places : Std.HashMap String String) (j : Lean.Json) : Lean.Json := match j with
    | .obj m =>
      let fields := m.toList.map fun (k, v) => match k, v with
        | "reached", .arr xs => (k, .arr (xs.map fun x => match (x.getObjValAs? String "name").toOption.bind (places[·]?) with | some p => x.setObjVal! "at" p | none => x))
        | "over_http", v => (k, go places v)
        | _, _ => (k, v)
      let (big, rest) := fields.partition fun (k, _) => !all && heavy.contains k
      let sizes := big.filterMap fun (k, v) => match v with | .arr xs => if xs.isEmpty then none else some s!"{k}: {xs.size} (--all)" | _ => none
      .mkObj (rest ++ if sizes.isEmpty then [] else [("left_out", .arr (sizes.map Lean.Json.str).toArray)])
    | j => j

/-! ### One line of code once -/

/-- The place and the code of a row: what stands behind the first two spaces after the name. -/
private def codeOfRow (l : String) : Option (String × String) :=
  let bare := l.trimAsciiStart.copy
  match bare.splitOn "   " with
  | front :: rest@(_ :: _) => match front.splitOn "  " with
    | _ :: place@(_ :: _) => some ("  ".intercalate place, "   ".intercalate rest)
    | _ => none
  | _ => none

/-- Two names can stand on one line. Its code is there for the first of them. -/
def onceEach (rows : List String) : List String := (rows.foldl (init := ((∅ : Std.HashSet (String × String)), #[])) fun (seen, out) l =>
  match codeOfRow l with
  | some k => if seen.contains k then (seen, out.push (l.dropEnd (k.2.length + 3)).copy) else (seen.insert k, out.push l)
  | none => (seen, out.push l)).2.toList

#guard onceEach ["  a.f  a.go:3   x()", "  a.g  a.go:3   x()", "  a.h  a.go:4   x()", "  b"] == ["  a.f  a.go:3   x()", "  a.g  a.go:3", "  a.h  a.go:4   x()", "  b"]

/-- No row is lost. -/
theorem onceEach_length (rows : List String) : (onceEach rows).length = rows.length := by
  unfold onceEach
  suffices ∀ (s : Std.HashSet (String × String)) (out : Array String), (rows.foldl (init := (s, out)) fun (seen, out) l =>
      match codeOfRow l with
      | some k => if seen.contains k then (seen, out.push (l.dropEnd (k.2.length + 3)).copy) else (seen.insert k, out.push l)
      | none => (seen, out.push l)).2.size = out.size + rows.length by simpa using this ∅ #[]
  induction rows with
  | nil => simp
  | cons l ls ih =>
    intro s out
    simp only [List.foldl_cons, List.length_cons]
    split
    · split <;> rw [ih] <;> simp <;> omega
    · rw [ih]; simp; omega

end Cli.Commands
