module

public import MitosGate.Accept
public import MitosGate.Base.Lookup
public import MitosGate.Base.Text
public import MitosGate.Sandbox
public import MitosGate.Util
public import MitosGate.Worker
import all Init.Data.List.SplitOn.Basic

@[expose] public section

/-!
# Gate 7: the corpus

A model's corpus is its folder `Models/<M>/Corpus/`: `pins.tsv` names each case and the path it
has in its repository, `expected.tsv` lists the facts the real tool reports in each case, by fact
kind, identity kind and key, and `triage.tsv` lists the keys of a case that the model is known to
miss or to add, each with its issue. `cases/<case>` holds a case's bytes, and `licences/<case>/`
its licence files.

Gate 7 runs after gate 6, in the same judging directory. It reads the corpus from gate 0's copy of
the model files, builds the worker of `MitosGate.Worker` there against the judged build, asks the
model's `reads` about every pinned path, runs the plugin's compiled code on every case under the
worker policy, and compares the keys it emits with `expected.tsv` after the triage lines.
-/

namespace MitosGate.Corpus

open Base.Text (splitStr)
open Worker (Fact Status FileResult)
open System (FilePath)

/-! ## Keys -/

/-- The fact kinds a corpus lists. `binds` is not one yet (plan, Deferred: anchoring of a `binds`
target). -/
inductive Tag where
  | provides
  | requires
  deriving DecidableEq, Repr

def Tag.text : Tag → String
  | .provides => "provides"
  | .requires => "requires"

def Tag.all : List Tag := [.provides, .requires]

def Tag.ofText? (s : String) : Option Tag := Tag.all.find? (·.text == s)

theorem Tag.ofText?_eq_some_iff {s : String} {t : Tag} : Tag.ofText? s = some t ↔ s = t.text := by
  unfold Tag.ofText? Tag.all
  by_cases h1 : "provides" = s <;> by_cases h2 : "requires" = s <;> cases t <;>
    simp [List.find?, Tag.text, h1, h2, eq_comm] <;> grind

/-- One line of a corpus, less its case: what gate 7 compares. -/
structure Key where
  tag : Tag
  identKind : String
  key : String
  deriving DecidableEq, Repr

def Key.describe (k : Key) : String := s!"{k.tag.text} {k.identKind} {k.key}"

/-- The key of a fact that the worker's marks and the case's bytes give. `none` for `binds`. -/
def keyOf (f : Fact) : Option Key :=
  match f.kind with
  | .provides => some ⟨.provides, f.identKind, f.key⟩
  | .requires => some ⟨.requires, f.identKind, f.key⟩
  | .binds .. => none

theorem keyOf_provides {f : Fact} (h : f.kind = .provides) :
    keyOf f = some ⟨.provides, f.identKind, f.key⟩ := by simp [keyOf, h]

theorem keyOf_requires {f : Fact} (h : f.kind = .requires) :
    keyOf f = some ⟨.requires, f.identKind, f.key⟩ := by simp [keyOf, h]

theorem keyOf_binds {f : Fact} {k v : String} (h : f.kind = .binds k v) : keyOf f = none := by
  simp [keyOf, h]

inductive Direction where
  | missing
  | extra
  deriving DecidableEq, Repr

def Direction.text : Direction → String
  | .missing => "missing"
  | .extra => "extra"

def Direction.ofText? (s : String) : Option Direction :=
  [Direction.missing, .extra].find? (·.text == s)

theorem Direction.ofText?_eq_some_iff {s : String} {d : Direction} :
    Direction.ofText? s = some d ↔ s = d.text := by
  unfold Direction.ofText?
  by_cases h1 : "missing" = s <;> by_cases h2 : "extra" = s <;> cases d <;>
    simp [List.find?, Direction.text, h1, h2, eq_comm] <;> grind

/-! ## Cells -/

def caseChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c == '.'

/-- A case name, which is also a file name under `cases/` and a folder name under `licences/`. -/
def validCase (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c != '.' && (c :: cs).all caseChar

def validIssue (s : String) : Bool :=
  let ds := match s.toList with
    | '#' :: ds => ds
    | ds => ds
  !ds.isEmpty && ds.all Char.isDigit

/-- A path that `reads` judges. `Worker.runReads` separates paths with NUL. -/
def validPath (s : String) : Bool := !s.isEmpty && !s.toList.contains '\x00'

example : ["deps", "no-final-newline", "a.b_c", ".hidden", "", "a/b", "..", "é"].map validCase =
    [true, true, true, false, false, false, false, false] := by decide

example : ["#985", "997", "#", "", "#1a", "x"].map validIssue =
    [true, true, false, false, false, false] := by decide

example : ["deps.toy", "", "a\x00b"].map validPath = [true, false, false] := by decide

/-! ## Rows -/

structure Pin where
  case : String
  path : String
  repository : String
  revision : String
  licence : String
  deriving DecidableEq, Repr

def Pin.cells (p : Pin) : List String := [p.case, p.path, p.repository, p.revision, p.licence]

def Pin.Valid (p : Pin) : Prop := validCase p.case = true ∧ validPath p.path = true

def Pin.ofCells : List String → Except String Pin
  | [c, p, r, v, l] =>
    if !validCase c then .error s!"`{c}` is not a case name"
    else if !validPath p then .error s!"case {c}: `{p}` is not a path"
    else .ok ⟨c, p, r, v, l⟩
  | cs => .error s!"{cs.length} cells, not 5"

theorem Pin.ofCells_eq_ok_iff {cs : List String} {p : Pin} :
    Pin.ofCells cs = .ok p ↔ cs = p.cells ∧ p.Valid := by
  rcases p with ⟨c', p', r', v', l'⟩
  match cs with
  | [c, p, r, v, l] =>
    simp only [Pin.ofCells, Pin.cells, Pin.Valid, List.cons.injEq, and_true]
    by_cases hc : validCase c <;> by_cases hp : validPath p <;> simp [hc, hp] <;> grind
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [Pin.ofCells, Pin.cells]

structure ExpectedRow where
  case : String
  key : Key
  deriving DecidableEq, Repr

def ExpectedRow.cells (r : ExpectedRow) : List String :=
  [r.case, r.key.tag.text, r.key.identKind, r.key.key]

def ExpectedRow.Valid (r : ExpectedRow) : Prop := validCase r.case = true ∧ r.key.identKind ≠ ""

def ExpectedRow.ofCells : List String → Except String ExpectedRow
  | [c, t, i, k] =>
    if !validCase c then .error s!"`{c}` is not a case name"
    else match Tag.ofText? t with
      | none => .error s!"case {c}: `{t}` is not a fact kind (provides or requires)"
      | some tag => if i.isEmpty then .error s!"case {c}: the identity kind is empty"
        else .ok ⟨c, ⟨tag, i, k⟩⟩
  | cs => .error s!"{cs.length} cells, not 4"

theorem ExpectedRow.ofCells_eq_ok_iff {cs : List String} {r : ExpectedRow} :
    ExpectedRow.ofCells cs = .ok r ↔ cs = r.cells ∧ r.Valid := by
  rcases r with ⟨c', ⟨tag', i', k'⟩⟩
  match cs with
  | [c, t, i, k] =>
    simp only [ExpectedRow.ofCells, ExpectedRow.cells, ExpectedRow.Valid, List.cons.injEq, and_true]
    by_cases hc : validCase c
    · cases ht : Tag.ofText? t with
      | none =>
        have : t ≠ tag'.text := fun h => by simp [Tag.ofText?_eq_some_iff.mpr h] at ht
        simp [hc, this]
      | some tag =>
        have := Tag.ofText?_eq_some_iff.mp ht
        subst this
        by_cases hi : i = "" <;> cases tag <;> cases tag' <;> simp [hc, hi, Tag.text] <;> grind
    · simp [hc]; grind
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [ExpectedRow.ofCells, ExpectedRow.cells]

structure TriageRow where
  case : String
  dir : Direction
  key : Key
  issue : String
  deriving DecidableEq, Repr

def TriageRow.cells (r : TriageRow) : List String :=
  [r.case, r.dir.text, r.key.tag.text, r.key.identKind, r.key.key, r.issue]

def TriageRow.Valid (r : TriageRow) : Prop :=
  validCase r.case = true ∧ r.key.identKind ≠ "" ∧ validIssue r.issue = true

def TriageRow.ofCells : List String → Except String TriageRow
  | [c, d, t, i, k, n] =>
    if !validCase c then .error s!"`{c}` is not a case name"
    else match Direction.ofText? d, Tag.ofText? t with
      | none, _ => .error s!"case {c}: `{d}` is neither missing nor extra"
      | _, none => .error s!"case {c}: `{t}` is not a fact kind (provides or requires)"
      | some dir, some tag =>
        if i.isEmpty then .error s!"case {c}: the identity kind is empty"
        else if !validIssue n then .error s!"case {c}: `{n}` is not an issue number"
        else .ok ⟨c, dir, ⟨tag, i, k⟩, n⟩
  | cs => .error s!"{cs.length} cells, not 6"

theorem TriageRow.ofCells_eq_ok_iff {cs : List String} {r : TriageRow} :
    TriageRow.ofCells cs = .ok r ↔ cs = r.cells ∧ r.Valid := by
  rcases r with ⟨c', dir', ⟨tag', i', k'⟩, n'⟩
  match cs with
  | [c, d, t, i, k, n] =>
    simp only [TriageRow.ofCells, TriageRow.cells, TriageRow.Valid, List.cons.injEq, and_true]
    by_cases hc : validCase c
    · cases hd : Direction.ofText? d with
      | none =>
        have : d ≠ dir'.text := fun h => by simp [Direction.ofText?_eq_some_iff.mpr h] at hd
        simp [hc, this]
      | some dir =>
        have := Direction.ofText?_eq_some_iff.mp hd
        subst this
        cases ht : Tag.ofText? t with
        | none =>
          have : t ≠ tag'.text := fun h => by simp [Tag.ofText?_eq_some_iff.mpr h] at ht
          simp [hc, this]
        | some tag =>
          have := Tag.ofText?_eq_some_iff.mp ht
          subst this
          by_cases hi : i = "" <;> by_cases hn : validIssue n <;> cases tag <;> cases tag' <;>
            cases dir <;> cases dir' <;> simp [hc, hi, hn, Tag.text, Direction.text] <;> grind
    · simp [hc]; grind
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] |
    _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [TriageRow.ofCells, TriageRow.cells]

/-! ## Tables -/

def pinsHeader : String := "# case\tpath\trepository\trevision\tlicence (SPDX)"
def expectedHeader : String := "# case\tfact kind\tidentity kind\tkey"
def triageHeader : String := "# case\tmissing|extra\tfact kind\tidentity kind\tkey\tissue"

/-- The rows of a table file: the header line exactly, then rows of `n` tab-separated cells, each
line ending in a newline, no line twice. An empty line has one cell, so it fails the count. -/
def table (header : String) (n : Nat) (text : String) : Except String (List (List String)) :=
  match splitStr '\n' text with
  | [] => .error "the file is empty"
  | h :: rest =>
    if h != header then .error s!"the first line is not `{header}`"
    else if rest.getLast? != some "" then .error "the file does not end in a newline"
    else
      let rows := rest.dropLast
      match rows.find? (fun l => (splitStr '\t' l).length != n) with
      | some l => .error s!"the line `{l}` has {(splitStr '\t' l).length} cells, not {n}"
      | none => if rows.Nodup then .ok (rows.map (splitStr '\t')) else .error "a line appears twice"

def render (header : String) (rows : List (List String)) : String :=
  header ++ "\n" ++ String.join (rows.map fun r => "\t".intercalate r ++ "\n")

theorem not_mem_intercalate {α : Type} {x : α} {sep : List α} {ls : List (List α)}
    (hs : x ∉ sep) (hl : ∀ l ∈ ls, x ∉ l) : x ∉ sep.intercalate ls := by
  induction ls with
  | nil => simp [List.intercalate_nil]
  | cons l tl ih =>
    by_cases ht : tl = []
    · subst ht; simpa [List.intercalate_singleton] using hl l (by simp)
    · rw [List.intercalate_cons_of_ne_nil ht]
      simp only [List.mem_append, not_or]
      exact ⟨⟨hl l (by simp), hs⟩, ih fun l' hl' => hl l' (by simp [hl'])⟩

theorem mem_intercalate_of_mem {α : Type} {x : α} {sep l : List α} {ls : List (List α)}
    (hl : l ∈ ls) (hx : x ∈ l) : x ∈ sep.intercalate ls := by
  induction ls with
  | nil => simp at hl
  | cons l' tl ih =>
    by_cases ht : tl = []
    · subst ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      simpa [List.intercalate_singleton] using hx
    · rw [List.intercalate_cons_of_ne_nil ht]
      rcases List.mem_cons.mp hl with rfl | h
      · simp [hx]
      · simp [ih h]

theorem splitOn_terminated {sep : Char} {ls : List (List Char)} (h : ∀ l ∈ ls, sep ∉ l) :
    (ls.flatMap (· ++ [sep])).splitOn sep = ls ++ [[]] := by
  induction ls with
  | nil => simp
  | cons l tl ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append]
    rw [List.splitOn_append_cons_self_of_not_mem (h l (by simp)), List.nil_append,
      ih (fun l' hl' => h l' (by simp [hl']))]

theorem intercalate_terminated {sep : Char} (a : List Char) (bs : List (List Char)) :
    [sep].intercalate (a :: (bs ++ [[]])) = a ++ sep :: bs.flatMap (· ++ [sep]) := by
  induction bs generalizing a with
  | nil => simp [List.intercalate_cons_cons]
  | cons b bs ih =>
    rw [List.cons_append, List.intercalate_cons_cons, ih]
    simp

theorem splitStr_intercalate {r : List String} (hr : r ≠ []) (ht : ∀ c ∈ r, '\t' ∉ c.toList) :
    splitStr '\t' ("\t".intercalate r) = r := by
  unfold splitStr
  rw [String.toList_intercalate, show "\t".toList = ['\t'] from rfl,
    List.splitOn_intercalate _ (by simpa using ht) (by simpa using hr)]
  simp [Function.comp_def]

theorem intercalate_splitStr (l : String) : "\t".intercalate (splitStr '\t' l) = l := by
  apply String.toList_inj.mp
  simp [splitStr, Function.comp_def, show "\t".toList = ['\t'] from rfl]

theorem line_splitStr (l : String) :
    ['\t'].intercalate ((splitStr '\t' l).map String.toList) = l.toList := by
  simp [splitStr, Function.comp_def]

theorem ofList_line (r : List String) :
    String.ofList (['\t'].intercalate (r.map String.toList)) = "\t".intercalate r := by
  apply String.toList_inj.mp
  simp [show "\t".toList = ['\t'] from rfl]

theorem toList_render (header : String) (rows : List (List String)) :
    (render header rows).toList =
      header.toList ++ '\n' :: (rows.map fun r => ("\t".intercalate r).toList).flatMap (· ++ ['\n']) := by
  simp [render, String.toList_join, List.flatMap_map]

theorem table_eq_ok_iff {header text : String} {n : Nat} {rows : List (List String)}
    (hh : '\n' ∉ header.toList) (hn : 0 < n) :
    table header n text = .ok rows ↔
      text = render header rows ∧ rows.Nodup ∧
        ∀ r ∈ rows, r.length = n ∧ ∀ c ∈ r, '\t' ∉ c.toList ∧ '\n' ∉ c.toList := by
  constructor
  · intro h
    unfold table at h
    cases hsplit : splitStr '\n' text with
    | nil => rw [hsplit] at h; cases h
    | cons hd rest =>
      rw [hsplit] at h
      simp only at h
      by_cases hhd : (hd != header) = true
      · simp [hhd] at h
      have hhd : hd = header := by simpa using hhd
      by_cases hl : (rest.getLast? != some "") = true
      · simp [hhd, hl] at h
      have hl : rest.getLast? = some "" := by simpa using hl
      cases hf : rest.dropLast.find? (fun l => (splitStr '\t' l).length != n) with
      | some l => simp [hhd, hl, hf] at h
      | none =>
        by_cases hnd : rest.dropLast.Nodup
        · simp [hhd, hl, hf, hnd] at h
          have e : (List.map (splitStr '\t') rest).dropLast = rest.dropLast.map (splitStr '\t') := by
            simp
          rw [e] at h
          subst h
          have hrest : rest = rest.dropLast ++ [""] :=
            (List.dropLast_append_getLast? _ (by simp [hl])).symm
          have hL : text.toList.splitOn '\n' = (hd :: rest).map String.toList := by
            have := congrArg (List.map String.toList) hsplit
            simpa [splitStr, Function.comp_def] using this
          have hpieces : ∀ l ∈ rest.dropLast, '\n' ∉ l.toList := by
            intro l hl'
            have : l.toList ∈ text.toList.splitOn '\n' := by
              rw [hL]; exact List.mem_map.mpr ⟨l, List.mem_cons_of_mem _ (List.dropLast_subset _ hl'), rfl⟩
            exact Base.Text.sep_not_mem_split _ _ _ this
          refine ⟨?_, ?_, ?_⟩
          · apply String.toList_inj.mp
            rw [toList_render, ← List.intercalate_splitOn (xs := text.toList) '\n', hL, hrest]
            simp only [List.map_cons, List.map_append, List.map_nil, String.toList_empty, hhd]
            rw [intercalate_terminated]
            simp [Function.comp_def, line_splitStr]
          · refine hnd.map_on ?_
            intro x _ y _ hxy
            rw [← intercalate_splitStr x, ← intercalate_splitStr y, hxy]
          · intro r hr
            obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hr
            have hlen := List.find?_eq_none.mp hf l hl'
            refine ⟨by simpa using hlen, fun c hc => ?_⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
            refine ⟨by simpa using Base.Text.sep_not_mem_split '\t' l.toList p hp, ?_⟩
            intro hx
            apply hpieces l hl'
            rw [← List.intercalate_splitOn (xs := l.toList) '\t']
            exact mem_intercalate_of_mem hp (by simpa using hx)
        · simp [hhd, hl, hf, hnd] at h
  · rintro ⟨rfl, hnd, hrows⟩
    have hline : ∀ r ∈ rows, '\n' ∉ ("\t".intercalate r).toList := by
      intro r hr
      rw [String.toList_intercalate]
      exact not_mem_intercalate (by decide) (by
        intro l hl
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
        exact ((hrows r hr).2 c hc).2)
    have hsplit : splitStr '\n' (render header rows) =
        header :: (rows.map ("\t".intercalate ·) ++ [""]) := by
      unfold splitStr
      rw [toList_render, List.splitOn_append_cons_self_of_not_mem hh,
        splitOn_terminated (by simpa using hline)]
      simp [Function.comp_def, ofList_line]
    have hback : ∀ r ∈ rows, splitStr '\t' ("\t".intercalate r) = r := fun r hr =>
      splitStr_intercalate (by
        intro h0; have := (hrows r hr).1; rw [h0] at this; simp at this; omega)
        (fun c hc => ((hrows r hr).2 c hc).1)
    have hfind : (rows.map ("\t".intercalate ·)).find?
        (fun l => (splitStr '\t' l).length != n) = none := by
      rw [List.find?_eq_none]
      intro l hl
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      simp [hback r hr, (hrows r hr).1]
    have hnd' : (rows.map ("\t".intercalate ·)).Nodup := by
      refine hnd.map_on ?_
      intro x hx y hy hxy
      rw [← hback x hx, ← hback y hy, hxy]
    have hmap : (rows.map ("\t".intercalate ·)).map (splitStr '\t') = rows := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id rows]
      exact List.map_congr_left fun r hr => hback r hr
    unfold table
    rw [hsplit]
    simp [hfind, hnd', hmap]

example : (table expectedHeader 4 (expectedHeader ++ "\ndeps\trequires\ttoy\tleft-pad\n")).toOption =
    some [["deps", "requires", "toy", "left-pad"]] := by decide
example : (table expectedHeader 4 (expectedHeader ++ "\ndeps\trequires\ttoy\tleft-pad")).toOption
    = none := by decide
example : (table expectedHeader 4 (expectedHeader ++ "\n\n")).toOption = none := by decide
example : (table expectedHeader 4
    (expectedHeader ++ "\na\trequires\ttoy\tk\na\trequires\ttoy\tk\n")).toOption = none := by decide
example : (table expectedHeader 4 "# case\tkind\n").toOption = none := by decide
example : (table triageHeader 6 (triageHeader ++ "\n")).toOption = some [] := by decide

/-! ## The layout -/

/-- The files of `data` under the folder `dir` (which ends in `/`), by their names under it. -/
def under (dir : String) (data : List (String × String)) : List (String × String) :=
  data.filterMap fun (p, t) =>
    if dir.toList.isPrefixOf p.toList then some (String.ofList (p.toList.drop dir.length), t)
    else none

theorem mem_under {dir r t : String} {data : List (String × String)} :
    (r, t) ∈ under dir data ↔ (dir ++ r, t) ∈ data := by
  simp only [under, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq, Prod.exists, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨p, t', hm, hpre, hr, rfl⟩
    have e := List.prefix_iff_eq_append.mp hpre
    have hp : dir ++ r = p := by
      apply String.toList_inj.mp
      rw [String.toList_append, ← hr, String.toList_ofList, ← String.length_toList]
      exact e
    rw [hp]; exact hm
  · intro h
    refine ⟨dir ++ r, t, h, ?_, ?_, rfl⟩
    · simp [String.toList_append]
    · apply String.toList_inj.mp
      simp [String.toList_append, ← String.length_toList]

def allowed (cases : List String) (r : String) : Bool :=
  ["pins.tsv", "expected.tsv", "triage.tsv", ".gitattributes"].contains r ||
    cases.any fun c => r == "cases/" ++ c || r == "licences/" ++ c ++ "/LICENSE" ||
      r == "licences/" ++ c ++ "/NOTICE"

structure Case where
  pin : Pin
  /-- `cases/<case>` as gate 0 read it, so its bytes are `text.toUTF8`. -/
  text : String
  expected : List Key
  missing : List Key
  extra : List Key
  deriving Repr

def Case.of (pin : Pin) (text : String) (e : List ExpectedRow) (t : List TriageRow) : Case :=
  { pin, text,
    expected := (e.filter (·.case == pin.case)).map (·.key)
    missing := ((t.filter fun r => r.case == pin.case && r.dir == .missing)).map (·.key)
    extra := ((t.filter fun r => r.case == pin.case && r.dir == .extra)).map (·.key) }

theorem Case.mem_expected {p : Pin} {s : String} {e : List ExpectedRow} {t : List TriageRow}
    {k : Key} : k ∈ (Case.of p s e t).expected ↔ ⟨p.case, k⟩ ∈ e := by
  simp only [Case.of, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨r, ⟨hr, hc⟩, rfl⟩; cases r; simp_all
  · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem Case.mem_missing {p : Pin} {s : String} {e : List ExpectedRow} {t : List TriageRow}
    {k : Key} : k ∈ (Case.of p s e t).missing ↔ ∃ n, ⟨p.case, .missing, k, n⟩ ∈ t := by
  simp only [Case.of, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r, ⟨hr, hc, hd⟩, rfl⟩; cases r; simp_all; exact ⟨_, hr⟩
  · rintro ⟨n, h⟩; exact ⟨_, ⟨h, rfl, rfl⟩, rfl⟩

theorem Case.mem_extra {p : Pin} {s : String} {e : List ExpectedRow} {t : List TriageRow}
    {k : Key} : k ∈ (Case.of p s e t).extra ↔ ∃ n, ⟨p.case, .extra, k, n⟩ ∈ t := by
  simp only [Case.of, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r, ⟨hr, hc, hd⟩, rfl⟩; cases r; simp_all; exact ⟨_, hr⟩
  · rintro ⟨n, h⟩; exact ⟨_, ⟨h, rfl, rfl⟩, rfl⟩

/-- The corpus folder of a model module (`Models.ToyRequire` ↦ `Models/ToyRequire/Corpus/`); the
gate takes the module with `Accept.modelModule`. -/
def corpusDir (modelModule : String) : String :=
  "/".intercalate (splitStr '.' modelModule) ++ "/Corpus/"


theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem mapM_ok_map {ε α β : Type} {f : α → Except ε β} {g : β → α}
    (hf : ∀ a b, f a = .ok b → g b = a) :
    ∀ {l : List α} {ys : List β}, l.mapM f = .ok ys → ys.map g = l
  | [], ys, h => by
    simp [pure, Except.pure] at h; subst h; rfl
  | a :: l, ys, h => by
    rw [List.mapM_cons, bind_eq_ok] at h
    obtain ⟨b, hb, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨bs, hbs, h⟩ := h
    simp [pure, Except.pure] at h; subst h
    simp [hf a b hb, mapM_ok_map hf hbs]

theorem mapM_ok_mem {ε α β : Type} {f : α → Except ε β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = .ok ys → ∀ b ∈ ys, ∃ a ∈ l, f a = .ok b
  | [], ys, h => by
    simp [pure, Except.pure] at h; subst h; simp
  | a :: l, ys, h => by
    rw [List.mapM_cons, bind_eq_ok] at h
    obtain ⟨b, hb, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨bs, hbs, h⟩ := h
    simp [pure, Except.pure] at h; subst h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, by simp, hb⟩
    · obtain ⟨a', ha', h'⟩ := mapM_ok_mem hbs y hy
      exact ⟨a', by simp [ha'], h'⟩

def getFile (dir : String) (files : List (String × String)) (name : String) : Except String String :=
  match files.lookup name with
  | some t => .ok t
  | none => .error s!"{dir}{name} is missing"

theorem getFile_ok {dir name s : String} {data : List (String × String)}
    (h : getFile dir (under dir data) name = .ok s) : (dir ++ name, s) ∈ data := by
  unfold getFile at h
  split at h
  · rename_i t ht
    cases h
    exact mem_under.mp (Base.Lookup.mem_of_lookup_eq_some ht)
  · cases h

def need (b : Bool) (why : String) : Except String Unit := if b then .ok () else .error why

theorem need_ok {b : Bool} {why : String} {u : Unit} (h : need b why = .ok u) : b = true := by
  unfold need at h; split at h <;> simp_all

def needAll {α : Type} (l : List α) (p : α → Bool) (why : α → String) : Except String Unit :=
  match l.find? (!p ·) with
  | some x => .error (why x)
  | none => .ok ()

theorem needAll_ok {α : Type} {l : List α} {p : α → Bool} {why : α → String} {u : Unit}
    (h : needAll l p why = .ok u) : ∀ x ∈ l, p x = true := by
  unfold needAll at h
  split at h
  · cases h
  · rename_i hn
    intro x hx
    simpa using List.find?_eq_none.mp hn x hx

def caseOf (dir : String) (files : List (String × String)) (e : List ExpectedRow)
    (t : List TriageRow) (p : Pin) : Except String Case :=
  match files.lookup ("cases/" ++ p.case) with
  | some text => .ok (Case.of p text e t)
  | none => .error s!"case {p.case}: pins.tsv names it, and {dir}cases/{p.case} is missing"

theorem caseOf_ok {dir : String} {data : List (String × String)} {e : List ExpectedRow}
    {t : List TriageRow} {p : Pin} {c : Case} (h : caseOf dir (under dir data) e t p = .ok c) :
    c.pin = p ∧ (dir ++ ("cases/" ++ p.case), c.text) ∈ data ∧ c = Case.of p c.text e t := by
  unfold caseOf at h
  split at h
  · rename_i text ht
    cases h
    exact ⟨rfl, mem_under.mp (Base.Lookup.mem_of_lookup_eq_some ht), rfl⟩
  · cases h

/-- The corpus whose folder is `dir`, from gate 0's files that are not modules, `data`. Every
refusal is the submitter's input, so gate 7 judges it. -/
def read (dir : String) (data : List (String × String)) : Except String (List Case) := do
  let files := under dir data
  let pins ← (← table pinsHeader 5 (← getFile dir files "pins.tsv")).mapM Pin.ofCells
  let expected ← (← table expectedHeader 4 (← getFile dir files "expected.tsv")).mapM
    ExpectedRow.ofCells
  let triage ← (← table triageHeader 6 (← getFile dir files "triage.tsv")).mapM TriageRow.ofCells
  let names := pins.map (·.case)
  need (!names.isEmpty) s!"{dir}pins.tsv names no case"
  need (decide names.Nodup) s!"{dir}pins.tsv names a case twice"
  needAll files (allowed names ·.1) fun f => s!"{dir}{f.1}: a corpus holds no such file"
  needAll expected (names.contains ·.case) fun r =>
    s!"{dir}expected.tsv: case {r.case} is not pinned"
  needAll triage (names.contains ·.case) fun r => s!"{dir}triage.tsv: case {r.case} is not pinned"
  pins.mapM (caseOf dir files expected triage)

/-- The ok direction only: a refusal costs a false rejection, which the fixtures of `Suite.Corpus`
on every acme corpus and the accepted records catch. -/
theorem read_ok {dir : String} {data : List (String × String)} {cs : List Case}
    (h : read dir data = .ok cs) :
    cs ≠ [] ∧ (cs.map (·.pin.case)).Nodup ∧
      (∃ s rows, (dir ++ "pins.tsv", s) ∈ data ∧ table pinsHeader 5 s = .ok rows ∧
        rows.mapM Pin.ofCells = .ok (cs.map (·.pin))) ∧
      (∀ r t, (dir ++ r, t) ∈ data → allowed (cs.map (·.pin.case)) r = true) ∧
      ∃ (e : List ExpectedRow) (t : List TriageRow),
        (∃ s rows, (dir ++ "expected.tsv", s) ∈ data ∧ table expectedHeader 4 s = .ok rows ∧
          rows.mapM ExpectedRow.ofCells = .ok e) ∧
        (∃ s rows, (dir ++ "triage.tsv", s) ∈ data ∧ table triageHeader 6 s = .ok rows ∧
          rows.mapM TriageRow.ofCells = .ok t) ∧
        (∀ r ∈ e, r.case ∈ cs.map (·.pin.case)) ∧ (∀ r ∈ t, r.case ∈ cs.map (·.pin.case)) ∧
        ∀ c ∈ cs, c.pin.Valid ∧ (dir ++ ("cases/" ++ c.pin.case), c.text) ∈ data ∧
          c = Case.of c.pin c.text e t := by
  unfold read at h
  simp only [bind_eq_ok] at h
  obtain ⟨sp, hsp, rp, hrp, pins, hpins, se, hse, re, hre, e, he, st, hst, rt, hrt, t, ht,
    u1, h1, u2, h2, u3, h3, u4, h4, u5, h5, hcs⟩ := h
  have hpin : cs.map (·.pin) = pins := mapM_ok_map (fun _ _ hc => (caseOf_ok hc).1) hcs
  have hnames : cs.map (·.pin.case) = pins.map (·.case) := by
    rw [← hpin, List.map_map]; rfl
  refine ⟨?_, ?_, ⟨sp, rp, getFile_ok hsp, hrp, hpin ▸ hpins⟩, ?_, e, t,
    ⟨se, re, getFile_ok hse, hre, he⟩, ⟨st, rt, getFile_ok hst, hrt, ht⟩, ?_, ?_, ?_⟩
  · intro hnil
    have := need_ok h1
    rw [← hpin, hnil] at this
    simp at this
  · rw [hnames]; simpa using need_ok h2
  · intro r s hm
    rw [hnames]
    exact needAll_ok h3 (r, s) (mem_under.mpr hm)
  · intro r hr; rw [hnames]; simpa using needAll_ok h4 r hr
  · intro r hr; rw [hnames]; simpa using needAll_ok h5 r hr
  · intro c hc
    obtain ⟨p, hp, hcp⟩ := mapM_ok_mem hcs c hc
    obtain ⟨hpc, hmem, heq⟩ := caseOf_ok hcp
    obtain ⟨cells, hcells, hpc'⟩ := mapM_ok_mem hpins p hp
    refine ⟨hpc ▸ (Pin.ofCells_eq_ok_iff.mp hpc').2, hpc ▸ hmem, hpc ▸ heq⟩

/-! ## The compare -/

inductive Finding where
  /-- In `expected.tsv`, not emitted, with no `missing` line. -/
  | missing (case : String) (k : Key)
  /-- Emitted, not in `expected.tsv`, with no `extra` line. -/
  | extra (case : String) (k : Key)
  /-- A triage line that is not used. -/
  | stale (case : String) (d : Direction) (k : Key)
  deriving DecidableEq, Repr

def Finding.describe : Finding → String
  | .missing c k => s!"case {c}: missing {k.describe}: in expected.tsv, not emitted, no triage line"
  | .extra c k => s!"case {c}: extra {k.describe}: emitted, not in expected.tsv, no triage line"
  | .stale c d k => s!"case {c}: the triage line {d.text} {k.describe} explains no difference"

/-- What is wrong with the keys `A` that a worker emitted on case `c`, in the corpus's order. -/
def findings (c : Case) (A : List Key) : List Finding :=
  (c.expected.filter fun k => k ∉ A ∧ k ∉ c.missing).map (.missing c.pin.case) ++
  (A.eraseDups.filter fun k => k ∉ c.expected ∧ k ∉ c.extra).map (.extra c.pin.case) ++
  (c.missing.filter fun k => ¬(k ∈ c.expected ∧ k ∉ A)).map (.stale c.pin.case .missing) ++
  (c.extra.filter fun k => ¬(k ∈ A ∧ k ∉ c.expected)).map (.stale c.pin.case .extra)

/-- The plan's sentence: the emitted set equals `expected.tsv` after the triage lines, and every
triage line is used. -/
theorem findings_eq_nil_iff {c : Case} {A : List Key} :
    findings c A = [] ↔
      (∀ k, k ∈ A ↔ (k ∈ c.expected ∧ k ∉ c.missing) ∨ k ∈ c.extra) ∧
      (∀ k ∈ c.missing, k ∈ c.expected ∧ k ∉ A) ∧
      (∀ k ∈ c.extra, k ∈ A ∧ k ∉ c.expected) := by
  simp only [findings, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    List.mem_eraseDups, decide_eq_true_eq, not_and, Classical.not_not, Classical.not_imp]
  constructor
  · rintro ⟨⟨⟨hE, hA⟩, hM⟩, hX⟩
    refine ⟨fun k => ⟨fun hk => ?_, fun hk => ?_⟩, fun k hk => hM k hk, fun k hk => hX k hk⟩
    · by_cases he : k ∈ c.expected
      · exact .inl ⟨he, fun hm => ((hM k hm).2 hk).elim⟩
      · exact .inr (hA k hk he)
    · rcases hk with ⟨he, hm⟩ | hx
      · exact Classical.byContradiction fun ha => hm (hE k he ha)
      · exact (hX k hx).1
  · rintro ⟨hA, hM, hX⟩
    refine ⟨⟨⟨fun k he => ?_, fun k ha he => ?_⟩, fun k hm => hM k hm⟩, fun k hx => hX k hx⟩
    · intro hka
      exact Classical.byContradiction fun hm =>
        hka ((hA k).2 (.inl ⟨he, hm⟩))
    · rcases (hA k).1 ha with ⟨he', _⟩ | hx
      · exact (he he').elim
      · exact hx

theorem findings_eq_nil_of_no_triage {c : Case} {A : List Key} (hm : c.missing = [])
    (hx : c.extra = []) : findings c A = [] ↔ ∀ k, k ∈ A ↔ k ∈ c.expected := by
  rw [findings_eq_nil_iff, hm, hx]
  simp

def Finding.Holds (c : Case) (A : List Key) : Finding → Prop
  | .missing n k => n = c.pin.case ∧ k ∈ c.expected ∧ k ∉ A ∧ k ∉ c.missing
  | .extra n k => n = c.pin.case ∧ k ∈ A ∧ k ∉ c.expected ∧ k ∉ c.extra
  | .stale n .missing k => n = c.pin.case ∧ k ∈ c.missing ∧ ¬(k ∈ c.expected ∧ k ∉ A)
  | .stale n .extra k => n = c.pin.case ∧ k ∈ c.extra ∧ ¬(k ∈ A ∧ k ∉ c.expected)

theorem mem_findings {c : Case} {A : List Key} {f : Finding} :
    f ∈ findings c A ↔ f.Holds c A := by
  rcases f with ⟨n, k⟩ | ⟨n, k⟩ | ⟨n, _ | _, k⟩ <;>
    simp [findings, Finding.Holds, List.mem_eraseDups] <;> grind

/-! ## One case -/

/-- Why gate 7 stops on a case before the compare. -/
inductive Stop where
  /-- The worker did not end well; `refused` is the sandbox's, not the plugin's. -/
  | ended (s : Status)
  /-- A mark's span does not read in the case's bytes. -/
  | unread (why : String)
  /-- A `binds` fact: gate 7 compares no `binds` target yet. -/
  | binds
  deriving Repr

/-- `true` when the stop is the plugin's or the model's, so gate 7 judges it. -/
def Stop.judged : Stop → Bool
  | .ended (.refused _) => false
  | _ => true

def Stop.describe : Stop → String
  | .ended s => s!"the worker ended: {s.tag}"
  | .unread why => why
  | .binds => "a binds fact: gate 7 compares no binds target yet"

def emittedKeys (text : String) (r : FileResult) : Except Stop (List Key) :=
  match r.status with
  | .ok =>
    match Worker.readFacts text.toUTF8 r.marks with
    | .error why => .error (.unread why)
    | .ok fs =>
      match fs.toList.mapM keyOf with
      | some ks => .ok ks
      | none => .error .binds
  | s => .error (.ended s)

theorem emittedKeys_eq_ok_iff {text : String} {r : FileResult} {ks : List Key} :
    emittedKeys text r = .ok ks ↔
      r.status = .ok ∧ ∃ fs, Worker.readFacts text.toUTF8 r.marks = .ok fs ∧
        fs.toList.mapM keyOf = some ks := by
  unfold emittedKeys
  rcases r with ⟨s, marks⟩
  cases s <;> simp only [reduceCtorEq, false_and]
  simp only [true_and]
  cases h : Worker.readFacts text.toUTF8 marks with
  | error e => simp
  | ok fs =>
    cases hm : fs.toList.mapM keyOf with
    | none => simp [hm]
    | some ks' => simp [hm, eq_comm]

def notRead (cases : List Case) (answers : List Bool) : List Case :=
  (cases.zip answers).filterMap fun (c, b) => if b then none else some c

theorem notRead_eq_nil_iff {cases : List Case} {answers : List Bool} :
    notRead cases answers = [] ↔ ∀ p ∈ cases.zip answers, p.2 = true := by
  simp [notRead, List.filterMap_eq_nil_iff]

/-- A failed worker build is judged when Lake reports an error in the generated `WorkerMain.lean`,
in the first 2000 characters of its output that `Worker.failureText` keeps. -/
def buildJudged (out : String) : Bool := (out.splitOn "WorkerMain.lean:").length > 1

/-! ## The gate -/

open Accept (GateM atGate report)

/-- The `.lake/build/ir` folders of core's packages, by package name. Lake keeps there each
module's C file and, once compiled, its native object, which a program that imports the module
links. -/
def packageIrs (packages : FilePath) : IO (List (String × FilePath)) := do
  let mut out := #[]
  for e in ← packages.readDir do
    let ir := e.path / ".lake" / "build" / "ir"
    if ← ir.isDir then out := out.push (e.fileName, ir)
  return (out.qsort (·.1 < ·.1)).toList

/-- `bwrap`'s arguments for the worker build: those of `Accept.lakeArgv`, with each `(name, copy)`
of `irs` bound writable at `packages/<name>/.lake/build/ir`, over core's read-only packages. The
shared build of core stays read-only: it holds the native objects of core's modules. -/
def buildArgv (dir : FilePath) (b : Builds) (irs : List (String × FilePath)) : Array String :=
  let v := Accept.lakeArgv dir b Accept.lakeState #["build", "worker"]
  let binds := irs.foldl (fun a (n, copy) =>
    a ++ #["--bind", copy.toString, (dir / "packages" / n / ".lake" / "build" / "ir").toString]) #[]
  v.extract 0 6 ++ binds ++ v.extract 6 v.size

/-- Builds the worker in the judging directory `dir` as `Worker.build` does, except that a
writable copy of each package's `ir` folder is bound over core's read-only packages. A plugin that
imports a library module outside the closure that core's build compiled needs that module's native
object, which Lake then compiles from its C file into the copy. -/
def build (dir : FilePath) (b : Builds) : IO (Except String FilePath) := do
  let scratch ← IO.FS.createTempDir
  try
    let mut irs := #[]
    for (n, ir) in ← packageIrs b.packages do
      let copy := scratch / n
      let (code, out) ← run "cp" #["-a", "--", ir.toString, copy.toString]
      unless code == 0 do throw <| IO.userError s!"could not copy {ir}: {oneLine out}"
      irs := irs.push (n, copy)
    let argv := #["--kill-after=10", toString Worker.buildSeconds, "bwrap"] ++
      buildArgv dir b irs.toList
    let r ← runOutput "timeout" argv dir
    if r.exitCode != 0 then return .error (Worker.failureText (r.stdout ++ r.stderr))
    return .ok (← IO.FS.realPath (dir / ".lake" / "build" / "bin" / "worker"))
  finally
    IO.FS.removeDirAll scratch

/-- Writes the worker into the judging directory and builds it there, against the build that
gates 2 to 6 judged: the hashes of `.lake/build/lib/lean` before and after the build must agree on
every file that existed before. -/
def buildWorker (c : Accept.Config) (i : Accept.Inputs) (dir : FilePath) (b : Builds) :
    GateM FilePath := do
  let before ← atGate .corpus (Accept.buildOutputs dir).run
  atGate .corpus do
    IO.FS.writeFile (dir / "WorkerMain.lean") (Worker.source c.plugin i.models.model)
    IO.FS.writeFile (dir / "lakefile.toml") (Worker.lakefile i.lake.lakefile)
  match ← atGate .corpus (build dir b) with
  | .error out =>
    let judged := buildJudged out
    report .corpus false
      (if judged then "the worker does not build" else "no judgment: the worker does not build")
    Accept.showExcerpt out
    throw (.corpus, if judged then .judged else .noJudgment)
  | .ok program =>
    match before, ← atGate .corpus (Accept.buildOutputs dir).run with
    | .ok b, .ok a =>
      let changed := Accept.changedOutputs b a
      unless changed.isEmpty do
        report .corpus false
          s!"no judgment: the worker's build changed {", ".intercalate (changed.toList.take 5)}"
        throw (.corpus, .noJudgment)
      return program
    | .error e, _ | _, .error e =>
      report .corpus false s!"no judgment: {e}"
      throw (.corpus, .noJudgment)

def gate : Accept.CorpusCheck := fun c i dir b => do
  let cases ← match read (corpusDir (Accept.modelModule i.models.model)) i.models.data.toList with
    | .ok cs => pure cs
    | .error why => do
      report .corpus false why
      throw (.corpus, .judged)
  let program ← buildWorker c i dir b
  let prog := program.toString
  let policy ← atGate .corpus (Worker.policyFor program Worker.defaultSeconds)
  if let rs@(_ :: _) ← atGate .corpus (Sandbox.refusals prog (Sandbox.argv policy prog #["run"])) then
    report .corpus false s!"no judgment: the sandbox refuses the worker: {Sandbox.Refusal.describe rs}"
    throw (.corpus, .noJudgment)
  match ← atGate .corpus (Worker.runReads policy prog (cases.map (·.pin.path)).toArray) with
  | .error why =>
    report .corpus false s!"the model's reads: {why}"
    throw (.corpus, .judged)
  | .ok answers =>
    let refused := notRead cases answers.toList
    unless refused.isEmpty do
      let shown := (refused.take 5).map fun cs => s!"{cs.pin.case} ({cs.pin.path})"
      report .corpus false
        s!"the model's reads refuses the path of {refused.length} case(s): {", ".intercalate shown}"
      throw (.corpus, .judged)
  let mut found : Array Finding := #[]
  let mut lines : Array String := #[]
  for cs in cases do
    let r ← atGate .corpus (Worker.runFile policy prog cs.text.toUTF8)
    match emittedKeys cs.text r with
    | .error s =>
      report .corpus false s!"case {cs.pin.case}: {s.describe}"
      throw (.corpus, if s.judged then .judged else .noJudgment)
    | .ok ks =>
      found := found ++ (findings cs ks).toArray
      lines := lines.push s!"  case {cs.pin.case}: {r.marks.size} fact(s), {ks.eraseDups.length} key(s)"
  unless found.isEmpty do
    report .corpus false s!"{found.size} finding(s)"
    for f in found.toList.take 50 do IO.println (ciLine s!"  {f.describe}")
    throw (.corpus, .judged)
  let keys := cases.foldl (· + ·.expected.length) 0
  let triaged := cases.foldl (fun n cs => n + cs.missing.length + cs.extra.length) 0
  report .corpus true (s!"{cases.length} case(s), {keys} key(s) in expected.tsv, " ++
    s!"{triaged} triage line(s), at most {Worker.defaultSeconds} s per case")
  for l in lines do IO.println (ciLine l)

end MitosGate.Corpus
