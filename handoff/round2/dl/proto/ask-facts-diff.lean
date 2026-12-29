module

import all Cli.Found
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
public import Cli.Found
public import Std.Data.TreeMap.Raw.Lemmas
public import Mitos.Extension

/-!
Prototype for the slice `ask`: `Found.parse` as two steps, and a proof that the second one loses nothing.

1. `Fact.ofJson`: one line is one fact, or an error. No state.
2. `Found.ofFacts`: all facts at once. The theorems are about this step.

It accepts and refuses the same as `Found.parse` (compared at the end), so it can be a PR that changes nothing.
-/

namespace Cli
open Mitos Std

/-- What a line says of a group, before `of` is looked up. -/
structure GroupLine where
  name : String
  own : Group
  of : Option String

inductive Fact where
  | link (unit : String) (l : Link)
  | hole (unit : String) (h : Hole)
  | read (unit rel who : String)
  | name (rel name : String) (file : Option String) (note : Option String) (registered : Bool) (span : Option Span)
  | group (g : GroupLine)
  | call (j : Lean.Json)
  | lostCall (to why : String)

/-! ### Step 1: one line -/

private def get (j : Lean.Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
private def yes (j : Lean.Json) (k : String) : Bool := (j.getObjValAs? Bool k).toOption == some true

def GroupLine.ofJson (whole : String → String) (g : String) (j : Lean.Json) : Except String GroupLine := do
  let list (k : String) : Except String (Option (List String)) := match j.getObjVal? k with
    | .ok v => return some (← Lean.fromJson? (α := Array String) v).toList
    | .error _ => return none
  let under ← list "under"
  for f in under.getD [] do
    if f == "" || f == "." || f.startsWith "/" || f.startsWith "./" || f.endsWith "/" || f.contains '*' then
      throw s!"the group {g} is under {repr f}, and a folder is written as in `api/client`. Leave `under` out for every name"
  let loosely := yes j "loosely"
  return { name := whole g, of := (get j "of").map whole
           own := { under := under.toList, files := (← list "in").map Std.HashSet.ofList, registered := yes j "registered", loosely, names := (← list "names").map .ofList
                    words := (← list "words").map fun ws => .ofList (if loosely then ws.map spelling else ws) } }

def Fact.ofJson (name : String) (rels : List String) (j : Lean.Json) : Except String Fact := do
  let whole (g : String) := s!"{name}: {g}"
  let l := j.compress
  if yes j "call" then
    let some why := get j "hole" | return .call j
    let some to := get j "to" | throw s!"a call that can be missing has no `to`: {l}"
    return .lostCall to why
  if let some g := get j "group" then return .group (← GroupLine.ofJson whole g j)
  let some unit := get j "unit" | throw s!"a line has no unit: {l}"
  let some rel := get j "rel" | throw s!"a line has no relation: {l}"
  unless rels.contains rel do throw s!"a line has an unknown relation: {l}"
  if let some n := get j "name" then
    return .name rel n (get j "in") (get j "note") (yes j "registered") <| do
      return ⟨n, ← get j "file", ← (j.getObjValAs? Nat "first").toOption, ← (j.getObjValAs? Nat "last").toOption, ← get j "of"⟩
  if let some why := get j "hole" then
    let side (one among : String) : Region := match get j one, get j among with | some n, _ => .name n | _, some g => .group (whole g) | _, _ => .any
    return .hole unit ⟨rel, side "from" "from-among", side "to" "among", why⟩
  if yes j "read" then return .read unit rel ((get j "reader").getD name)
  let (some a, some b) := (get j "from", get j "to") | throw s!"a link has no end: {l}"
  return .link unit ⟨rel, a, b, (get j "at").getD ""⟩

/-! ### Step 2: all facts -/

/-- The values of each key, in their order. -/
def bucket {κ ν : Type} [BEq κ] [Hashable κ] (xs : List (κ × ν)) : HashMap κ (Array ν) :=
  xs.foldl (fun m (k, v) => m.alter k fun o => some ((o.getD #[]).push v)) ∅

def Fact.link? : Fact → Option ((String × String) × Link) | .link u l => some ((u, l.rel), l) | _ => none
def Fact.hole? : Fact → Option ((String × String) × Hole) | .hole u h => some ((u, h.rel), h) | _ => none
def Fact.read? : Fact → Option (String × String × String) | .read u r w => some (u, r, w) | _ => none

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
      return m.insert g.name { g.own with under := g.own.under ++ of.under, files := g.own.files.or of.files }
    | _ => pure m

def Found.ofFacts (fs : List Fact) : Except String Found := do
  return { parts := ← partsOf fs, groups := ← groupsOf fs
           calls := fs.filterMap fun | .call j => some j | _ => none
           lostCalls := fs.filterMap fun | .lostCall to why => some (to, why) | _ => none
           names := fs.filterMap fun | .name r n .. => some (r, n) | _ => none
           spans := fs.filterMap fun | .name _ _ _ _ _ s => s | _ => none
           homes := fs.foldl (init := ∅) fun m f => match f with | .name _ n (some file) .. => m.insert n file | _ => m
           notes := fs.foldl (init := ∅) fun m f => match f with | .name _ n _ (some t) .. => m.insert n t | _ => m
           registered := fs.foldl (init := ∅) fun s f => match f with | .name _ n _ _ true _ => s.insert n | _ => s }

def Found.parse' (name : String) (rels : List String) (text : String) : Except String Found := do
  Found.ofFacts (← (lines text).mapM fun l => do Fact.ofJson name rels (← Lean.Json.parse l))

/-! ### Nothing is lost -/

theorem mem_bucket {κ ν : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] [LawfulHashable κ] {xs : List (κ × ν)} {k : κ} {v : ν} :
    v ∈ ((bucket xs).getD k #[]).toList ↔ (k, v) ∈ xs := by
  suffices ∀ m : HashMap κ (Array ν), v ∈ ((xs.foldl (fun m (k, v) => m.alter k fun o => some ((o.getD #[]).push v)) m).getD k #[]).toList ↔
      v ∈ (m.getD k #[]).toList ∨ (k, v) ∈ xs by simpa [bucket] using this ∅
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro m
    obtain ⟨a, b⟩ := x
    rw [List.foldl_cons, ih, HashMap.getD_alter, List.mem_cons, Prod.mk.injEq]
    split
    · next h => cases eq_of_beq h; simp [HashMap.getD_eq_getD_getElem?, or_assoc]
    · next h => simp [show ¬ k = a from fun h' => h (by simp [h'])]

theorem partsOf_ok {fs ps} (h : partsOf fs = .ok ps) :
    (∀ u l, .link u l ∈ fs → ∃ w, .read u l.rel w ∈ fs) ∧ (∀ u o, .hole u o ∈ fs → ∃ w, .read u o.rel w ∈ fs) ∧
    (∀ u r w, .read u r w ∈ fs → ∃ p ∈ ps, p.unit = u ∧ p.who = [w] ∧ r ∈ p.read) ∧
    ∀ p ∈ ps, (∀ r ∈ p.read, ∃ w, .read p.unit r w ∈ fs) ∧ (∀ l, l ∈ p.links ↔ .link p.unit l ∈ fs ∧ l.rel ∈ p.read) ∧
      ∀ o, o ∈ p.holes ↔ .hole p.unit o ∈ fs ∧ o.rel ∈ p.read := by
  have hl : ∀ {f k l}, Fact.link? f = some (k, l) ↔ f = .link k.1 l ∧ k.2 = l.rel := by
    intro f k l; cases f <;> simp [Fact.link?, Prod.ext_iff] <;> grind
  have ho : ∀ {f k l}, Fact.hole? f = some (k, l) ↔ f = .hole k.1 l ∧ k.2 = l.rel := by
    intro f k l; cases f <;> simp [Fact.hole?, Prod.ext_iff] <;> grind
  have hr : ∀ {f u r w}, Fact.read? f = some (u, r, w) ↔ f = .read u r w := by
    intro f u r w; cases f <;> simp [Fact.read?]
  simp only [partsOf] at h
  split at h
  · cases h
  · next hn =>
    simp only [List.findSome?_eq_none_iff, Option.filter_eq_none_iff] at hn
    cases h
    refine ⟨fun u l h => ?_, fun u o h => ?_, fun u r w h => ?_, ?_⟩
    · have := hn _ h (u, l.rel) (by simp [Fact.link?])
      simpa [hr] using this
    · have := hn _ h (u, o.rel) (by simp [Fact.link?, Fact.hole?])
      simpa [hr] using this
    · refine ⟨_, List.mem_map.2 ⟨(u, w), ?_, rfl⟩, rfl, rfl, ?_⟩
      · simp only [List.mem_eraseDups, List.mem_map, List.mem_filterMap, hr]; exact ⟨(u, r, w), ⟨_, h, rfl⟩, rfl⟩
      · simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, List.mem_filterMap, hr]; exact ⟨(u, r, w), ⟨⟨_, h, rfl⟩, by simp⟩, rfl⟩
    · rintro p hp
      obtain ⟨⟨u, w⟩, -, rfl⟩ := List.mem_map.1 hp
      refine ⟨?_, fun l => ?_, fun o => ?_⟩
      · intro r h
        simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, List.mem_filterMap, hr, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨u', r', w'⟩, ⟨⟨f, hf, rfl⟩, rfl, rfl⟩, rfl⟩ := h
        exact ⟨_, hf⟩
      · simp only [List.mem_flatMap, mem_bucket, List.mem_filterMap, hl]
        grind
      · simp only [List.mem_flatMap, mem_bucket, List.mem_filterMap, ho]
        grind

/-- **The trusted sentence, for the lines of a reader** and not for what we made of them: in a unit that it says it has read, each
true link has its own line or is under the hole of a line. -/
def Tells (fs : List Fact) (g : Groups) (u : String) (W : World) : Prop :=
  ∀ l, W l → (∃ w, .read u l.rel w ∈ fs) → .link u l ∈ fs ∨ ∃ h, .hole u h ∈ fs ∧ h.covers g l = true

/-- If the lines tell the truth, so does each part. This is what `Ledger.accounted` asks for. -/
theorem Found.part_true {fs : List Fact} {f : Found} (h : Found.ofFacts fs = .ok f) {g : Groups} {W : World} {p : Part}
    (hp : p ∈ f.parts) (ht : Tells fs g p.unit W) : p.True g W := by
  simp only [Found.ofFacts, bind, Except.bind] at h
  split at h
  · cases h
  · next ps hps =>
    split at h
    · cases h
    · cases h
      obtain ⟨-, -, -, hall⟩ := partsOf_ok hps
      obtain ⟨h1, h2, h3⟩ := hall p hp
      intro l hl hr
      refine (ht l hl (h1 _ hr)).imp (fun h => (h2 l).2 ⟨h, hr⟩) fun ⟨o, ho, hc⟩ => ⟨o, (h3 o).2 ⟨ho, ?_⟩, hc⟩
      have : o.rel = l.rel := by simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1
      exact this ▸ hr

/-- And each link and each hole that a line has is in the ledger. -/
theorem Found.keeps {fs : List Fact} {f : Found} (h : Found.ofFacts fs = .ok f) :
    (∀ u l, .link u l ∈ fs → l ∈ f.links) ∧ ∀ u o, .hole u o ∈ fs → o ∈ f.holes := by
  simp only [Found.ofFacts, bind, Except.bind] at h
  split at h
  · cases h
  · next ps hps =>
    split at h
    · cases h
    · cases h
      obtain ⟨hl, ho, hr, hall⟩ := partsOf_ok hps
      constructor
      · intro u l h
        obtain ⟨w, hw⟩ := hl u l h
        obtain ⟨p, hp, rfl, -, hm⟩ := hr _ _ _ hw
        exact List.mem_flatMap.2 ⟨p, hp, ((hall p hp).2.1 l).2 ⟨h, hm⟩⟩
      · intro u o h
        obtain ⟨w, hw⟩ := ho u o h
        obtain ⟨p, hp, rfl, -, hm⟩ := hr _ _ _ hw
        exact List.mem_flatMap.2 ⟨p, hp, ((hall p hp).2.2 o).2 ⟨h, hm⟩⟩

theorem mapM_mem {α β : Type} {g : α → Except String β} : ∀ {xs : List α} {ys : List β}, xs.mapM g = .ok ys →
    ∀ x ∈ xs, ∃ y ∈ ys, g x = .ok y
  | [], _, _, _, h => by cases h
  | x :: xs, ys, h, z, hz => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · next y hy =>
      split at h
      · cases h
      · next ys' hys =>
        cases h
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨y, List.mem_cons_self, hy⟩
        · obtain ⟨w, hw, hg⟩ := mapM_mem hys z hz
          exact ⟨w, List.mem_cons_of_mem _ hw, hg⟩

/-- **No line is skipped**: each one is a fact of the result, or there is no result. -/
theorem Found.parse_lines {name rels text f} (h : Found.parse' name rels text = .ok f) :
    ∃ fs, Found.ofFacts fs = .ok f ∧ ∀ l ∈ lines text, ∃ x ∈ fs, (Lean.Json.parse l).bind (Fact.ofJson name rels) = .ok x := by
  simp only [Found.parse', bind, Except.bind] at h
  split at h
  · cases h
  · next fs hfs => exact ⟨fs, h, fun l hl => by simpa [bind, Except.bind] using mapM_mem hfs l hl⟩





/-! ### A line that the core writes is read back as what it was -/

open Lean (Json)

theorem getObjValD_mkObj {xs : List (String × Json)} {k : String} (hd : (xs.map (·.1)).Nodup) :
    (Json.mkObj xs).getObjValD k = (xs.lookup k).getD .null := by
  have hd' : xs.Pairwise fun a b => ¬ compare a.1 b.1 = .eq := by
    simpa [List.Nodup, List.pairwise_map] using hd
  simp only [Json.mkObj, Json.getObjValD, Json.getObjVal?]
  cases h : xs.lookup k with
  | none =>
    have : (xs.map (·.1)).contains k = false := by
      simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and]
      rintro x hx rfl
      simpa using List.lookup_eq_none_iff.1 h x hx
    have := TreeMap.Raw.getElem?_ofList_of_contains_eq_false (cmp := compare) (l := xs) this
    simp only [TreeMap.Raw.get?_eq_getElem?, this]; rfl
  | some v =>
    obtain ⟨l1, l2, rfl, -⟩ := List.lookup_eq_some_iff.1 h
    have := TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare) (k := k) (k' := k) (v := v) (by simp) hd' (by simp)
    simp only [TreeMap.Raw.get?_eq_getElem?, this]; rfl

private theorem noBool : (Lean.fromJson? Json.null : Except String Bool).toOption = none := rfl
private theorem noText : (Lean.fromJson? Json.null : Except String String).toOption = none := rfl
private theorem isBool (b : Bool) : (Lean.fromJson? (Json.bool b) : Except String Bool).toOption = some b := rfl
private theorem isText (s : String) : (Lean.fromJson? (Json.str s) : Except String String).toOption = some s := rfl

/-- **Each line that `Part.lines` writes for an extension is read back as the fact that it was**: a link, -/
theorem ofJson_link {name rels u l} (hr : rels.contains l.rel = true) :
    Fact.ofJson name rels (.mkObj [("unit", .str u), ("rel", .str l.rel), ("from", .str l.src), ("to", .str l.dst), ("at", .str l.at_)]) = .ok (.link u l) := by
  simp_all [Fact.ofJson, get, yes, Json.getObjValAs?, getObjValD_mkObj, List.lookup, noBool, noText, isText, pure, Except.pure]

/-- that a relation was read, -/
theorem ofJson_read {name rels u r who} (hr : rels.contains r = true) :
    Fact.ofJson name rels (.mkObj [("unit", .str u), ("rel", .str r), ("reader", .str who), ("read", .bool true)]) = .ok (.read u r who) := by
  simp_all [Fact.ofJson, get, yes, Json.getObjValAs?, getObjValD_mkObj, List.lookup, noBool, noText, isText, isBool, pure, Except.pure]

/-- The groups of a reader have its name in front. -/
def inside (name : String) : Region → Region | .group g => .group s!"{name}: {g}" | r => r

/-- and a hole, with both of its ends. -/
theorem ofJson_hole {name rels u} {h : Hole} (hr : rels.contains h.rel = true) :
    Fact.ofJson name rels (.mkObj ([("unit", .str u), ("rel", .str h.rel), ("hole", .str h.why)] ++ h.src.fields "from" "from-among" ++ h.dst.fields "to" "among"))
      = .ok (.hole u { h with src := inside name h.src, dst := inside name h.dst }) := by
  obtain ⟨rel, src, dst, why⟩ := h
  cases src <;> cases dst <;>
    simp_all [Fact.ofJson, get, yes, Json.getObjValAs?, getObjValD_mkObj, List.lookup, noBool, noText, isText, pure, Except.pure, inside, Region.fields]

/-- So a proof about an extension is one about the lines that `mitos` reads from it. -/
theorem lines_read_back {name rels} {p : Part} (hl : ∀ l ∈ p.links, rels.contains l.rel = true) (hh : ∀ h ∈ p.holes, rels.contains h.rel = true) :
    (∀ l ∈ p.links, ∃ j ∈ p.lines, Fact.ofJson name rels j = .ok (.link p.unit l)) ∧
    ∀ h ∈ p.holes, ∃ j ∈ p.lines, Fact.ofJson name rels j = .ok (.hole p.unit { h with src := inside name h.src, dst := inside name h.dst }) := by
  constructor
  · intro l h; exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨l, h, rfl⟩)), ofJson_link (hl l h)⟩
  · intro o h; exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨o, h, rfl⟩)), ofJson_hole (hh o h)⟩

#print axioms Found.part_true
#print axioms Found.keeps
#print axioms Found.parse_lines
#print axioms lines_read_back
end Cli

/-! Differential check against the real `Found.parse`: the samples, and changed copies of them. -/
open Cli Mitos

def tell (f : Found) : List String :=
  let gs := (f.groups.toList.map fun (n, g) => s!"{n} {g.under} {(g.files.map fun s => s.toList.mergeSort)} {g.registered} {(g.names.map fun s => s.toList.mergeSort)} {(g.words.map fun s => s.toList.mergeSort)} {g.loosely}").mergeSort
  f.parts.map (fun p => s!"{p.unit} {p.who} {p.read} {repr p.links} {repr p.holes}") ++ f.calls.map (·.compress) ++
  f.lostCalls.map toString ++ f.names.map toString ++ f.spans.map (fun s => s!"{s.name} {s.file} {s.first} {s.last} {s.of}") ++
  (f.homes.toList.map toString).mergeSort ++ (f.notes.toList.map toString).mergeSort ++ f.registered.toList.mergeSort ++ gs

def next (s : UInt64) : UInt64 := let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)

/-- Change one line: drop it, say it twice, swap it with the next, take a field away, change a value, or take the field of another line. -/
def change (ls : Array String) (s : UInt64) : Array String := Id.run do
  let i := s.toNat % ls.size
  let r := (s >>> 20).toNat
  let k := ls[(s >>> 30).toNat % ls.size]!
  let l := ls[i]!
  let fields (l : String) : List (String × Lean.Json) := match Lean.Json.parse l with | .ok (.obj m) => m.toList | _ => []
  let out (fs : List (String × Lean.Json)) := (Lean.Json.mkObj fs).compress
  let fs := fields l
  let j := (r / 8) % (max 1 fs.length)
  match r % 8 with
  | 0 => ls.eraseIdx! i
  | 1 => ls.insertIdx! i l
  | 2 => (ls.set! i k).set! ((s >>> 30).toNat % ls.size) l
  | 3 | 4 => ls.set! i (out (fs.eraseIdx j))
  | 5 => ls.set! i (out (fs.zipIdx.map fun ((a, b), n) => if n == j then (a, [Lean.Json.num 3, .bool true, .bool false, "x", "", .arr #["a"]][(r / 64) % 6]!) else (a, b)))
  | 6 => ls.set! i (out (fs ++ (fields k).drop ((r / 64) % 5)))
  | _ => ls.set! i (l.take (r % (l.length + 1))).copy

public def main (args : List String) : IO UInt32 := do
  let mut (same, oks, errs, texts, bad) := (0, 0, 0, 0, 0)
  for file in args.drop 1 do
    let ls := (lines (← IO.FS.readFile file)).toArray
    let ls := if ls.size > 400 then ls.extract 0 200 ++ ls.extract (ls.size - 200) ls.size else ls
    let rels := ["uses", "can-be", "takes", "sends", "serves", "states", "computes", "proves", "names"]
    let mut s : UInt64 := 88172645463325252
    for i in [0:(args.headD "1").toNat!] do
      let mut t := ls
      for _ in [0:i % 4] do
        s := next s; if t.size > 0 then t := change t s
      let text := "\n".intercalate t.toList
      match Found.parse "go" rels text, Found.parse' "go" rels text with
      | .ok a, .ok b => if tell a == tell b then same := same + 1; oks := oks + 1 else bad := bad + 1; IO.println s!"DIFFERENT {file} {i}"
      | .error a, .error b => same := same + 1; errs := errs + 1; if a != b then texts := texts + 1; if texts < 4 then IO.println s!"  {a}\n  {b}"
      | a, b => bad := bad + 1; IO.println s!"DIFFERENT {file} {i}: {a.toBool} {b.toBool}"
  IO.println s!"{same} the same ({oks} read, {errs} refused, {texts} of these with another reason), {bad} different"
  -- The whole of the largest sample, once with each.
  return if bad == 0 then 0 else 1
