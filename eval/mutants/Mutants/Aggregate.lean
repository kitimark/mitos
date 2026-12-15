module

public import Mutants.Verdict
public import MitosGate.Base.Text
public import MitosGate.DecideList
public import MitosGate.IndexMod
public import MitosGate.ShardAggregate
public import MitosGate.Util
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# The shards of a judging run, and their aggregate

`mitos-mutants --shard I/N` judges the cases at the positions `I mod N` of the sorted case list
(`MitosGate.IndexMod.byMod`) and writes what it judged to a shard record. `mitos-mutants
--aggregate <record>...` reads the records of the `N` shards and gives the verdict that the
unsharded run gives, including the check that every Challenge theorem is broken by a refuted case,
which no shard can make alone (`Scope.shard`).

What is proved here:
- `decode_encode`: a record reads back as it was written.
- `aggregate_honest`: when the records are those of the `N` shards of one run, given in any order,
  the aggregate holds every case once, in the order of the case list, with the record its shard
  wrote for it. So its verdict is the unsharded run's (`aggregate_pass_honest`), and so is what it
  prints, which is a function of the aggregate.
- `aggregate_sound`: whatever the records, a returned aggregate holds the cases of the case list
  once each and in its order, nothing that no record holds, and one record per shard, each the
  `byMod` share of its shard.
- `unbroken_shards`: the whole-set check is a function of the case list and of how each case was
  judged: not of the shard split, nor of the order in which results arrive.

The records are checked with `MitosGate.ShardAggregate.verify`, the check that `mitos-gate suites
verify` and the cheat shards use: one slot per shard, each the `byMod` share, no case twice, and
the shards together the whole case list.
-/

namespace Mutants.Aggregate

open MitosGate.Base.Text (splitStr)
open MitosGate.IndexMod (Shard byMod byMod_join_perm byMod_sublist byMod_nonempty_of_length
  parseCanonNat parseCanonNat_repr char_not_mem_repr)
open MitosGate.ShardAggregate (ShardPolicy AggregateReject verify verify_accept_iff)
open MitosGate.DecideList (firstDup sameNames firstDup_none_iff_nodup sameNames_iff)

/-! ## Records -/

/-- One judged case, as its run prints it: the result, the milliseconds its judging took, the
workspaces it kept (`--keep`) and the evidence lines read from its logs. -/
structure CaseRecord where
  result   : Result
  ms       : Nat
  kept     : List String
  evidence : List String
  deriving Repr, DecidableEq

instance : Inhabited CaseRecord :=
  ⟨{ result := { name := "", judged := .invalid "" }, ms := 0, kept := [], evidence := [] }⟩

def CaseRecord.name (c : CaseRecord) : String := c.result.name

/-- What one shard run writes: its shard, whether it ran with `--paranoid`, its wall time in
seconds, its control, the Challenge theorems it read, the whole case list it was cut from, and the
cases it judged, in the order it judged them. -/
structure ShardRecord where
  shard    : Shard
  paranoid : Bool
  secs     : Nat
  control  : Run
  theorems : List String
  cases    : List String
  results  : List CaseRecord
  deriving Repr, DecidableEq

/-! ## Text form

A record is lines of tab-separated fields, each line ended by a newline. A text field is
`MitosGate.oneLine`, which escapes every character that is not printable, so it holds no tab, no
newline and no `listSep`; `unfield` reads it back. A list field is its elements' text fields, each
ended by `listSep`. -/

def recordVersion : String := "mitos-mutants shard record 1"

def listSep : Char := '\x1f'

def field (s : String) : String := MitosGate.oneLine s

def unfield (s : String) : String := String.ofList (MitosGate.unescape s.toList)

theorem unfield_field (s : String) : unfield (field s) = s := by
  simp [unfield, field, MitosGate.unescape_oneLine]

/-- `xs`, each followed by `sep`. -/
def joinEnded (sep : Char) (xs : List String) : String :=
  (String.singleton sep).intercalate (xs ++ [""])

/-- The pieces of `s` that `sep` ends, or `none` when `s` does not end in `sep`. -/
def splitEnded (sep : Char) (s : String) : Option (List String) :=
  let ps := splitStr sep s
  if ps.getLast? == some "" then some ps.dropLast else none

def listField (xs : List String) : String := joinEnded listSep (xs.map field)

def unlistField (s : String) : Option (List String) := (splitEnded listSep s).map (·.map unfield)

theorem mem_of_mem_intercalate {sep : List Char} {ls : List (List Char)} {c : Char}
    (h : c ∈ sep.intercalate ls) : c ∈ sep ∨ ∃ l ∈ ls, c ∈ l := by
  induction ls with
  | nil => simp [List.intercalate_nil] at h
  | cons l tl ih =>
    cases tl with
    | nil => exact .inr ⟨l, by simp, by simpa [List.intercalate_singleton] using h⟩
    | cons l' tl' =>
      rw [List.intercalate_cons_cons] at h
      simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · exact .inr ⟨l, by simp, h⟩
      · exact .inl h
      · rcases ih h with h | ⟨m, hm, hc⟩
        · exact .inl h
        · exact .inr ⟨m, List.mem_cons_of_mem _ hm, hc⟩

theorem splitStr_intercalate {sep : Char} {ls : List String} (hne : ls ≠ [])
    (h : ∀ l ∈ ls, sep ∉ l.toList) : splitStr sep ((String.singleton sep).intercalate ls) = ls := by
  unfold splitStr
  rw [String.toList_intercalate, String.toList_singleton,
    List.splitOn_intercalate sep (by simpa using h) (by simpa using hne)]
  simp [Function.comp_def]

theorem splitEnded_joinEnded {sep : Char} {xs : List String} (h : ∀ x ∈ xs, sep ∉ x.toList) :
    splitEnded sep (joinEnded sep xs) = some xs := by
  have h' : ∀ l ∈ xs ++ [""], sep ∉ l.toList := by
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact h l hl
    · simp at hl; simp [hl]
  simp [splitEnded, joinEnded, splitStr_intercalate (by simp) h']

/-- A character that a text field never holds. -/
theorem not_mem_field {c : Char} (hp : MitosGate.printable c = false) (hb : c ≠ '\\')
    (s : String) : c ∉ (field s).toList := fun hc => by
  rcases MitosGate.oneLine_printable s c hc with h | h
  · rw [hp] at h; cases h
  · exact hb h

theorem unlistField_listField (xs : List String) : unlistField (listField xs) = some xs := by
  have h : ∀ x ∈ xs.map field, listSep ∉ x.toList := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact not_mem_field (by decide) (by decide) y
  simp [unlistField, listField, splitEnded_joinEnded h, Function.comp_def, unfield_field]

/-- A character that a list field never holds: one that no text field holds, other than
`listSep`. -/
theorem not_mem_listField {c : Char} (hp : MitosGate.printable c = false) (hb : c ≠ '\\')
    (hs : c ≠ listSep) (xs : List String) : c ∉ (listField xs).toList := fun hc => by
  simp only [listField, joinEnded, String.toList_intercalate, String.toList_singleton] at hc
  rcases mem_of_mem_intercalate hc with h | ⟨l, hl, h⟩
  · exact hs (List.mem_singleton.1 h)
  · simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.mem_append,
      List.mem_map, Function.comp_apply, List.mem_singleton] at hl
    rcases hl with ⟨y, -, rfl⟩ | rfl
    · exact not_mem_field hp hb y h
    · simp at h

/-- A field that may sit in a line: it holds no tab and no newline. -/
def Fits (f : String) : Prop := '\t' ∉ f.toList ∧ '\n' ∉ f.toList

instance : DecidablePred Fits := fun f =>
  inferInstanceAs (Decidable ('\t' ∉ f.toList ∧ '\n' ∉ f.toList))

theorem fits_field (s : String) : Fits (field s) :=
  ⟨not_mem_field (by decide) (by decide) s, not_mem_field (by decide) (by decide) s⟩

theorem fits_listField (xs : List String) : Fits (listField xs) :=
  ⟨not_mem_listField (by decide) (by decide) (by decide) xs,
    not_mem_listField (by decide) (by decide) (by decide) xs⟩

theorem fits_repr (n : Nat) : Fits (Nat.repr n) :=
  ⟨char_not_mem_repr (by decide), char_not_mem_repr (by decide)⟩

theorem fits_render (s : Shard) : Fits s.render := by
  simp only [Fits, Shard.render, String.toList_append, List.mem_append]
  exact ⟨by rintro ((h | h) | h) <;> first | exact (fits_repr _).1 h | simp at h,
    by rintro ((h | h) | h) <;> first | exact (fits_repr _).2 h | simp at h⟩

def line (fields : List String) : String := (String.singleton '\t').intercalate fields

/-- The text of the lines `rows`. -/
def text (rows : List (List String)) : String := joinEnded '\n' (rows.map line)

def rowsOf (s : String) : Option (List (List String)) :=
  (splitEnded '\n' s).map (·.map (splitStr '\t'))

theorem rowsOf_text {rows : List (List String)} (hne : ∀ r ∈ rows, r ≠ [])
    (hf : ∀ r ∈ rows, ∀ f ∈ r, Fits f) : rowsOf (text rows) = some rows := by
  have hl : ∀ x ∈ rows.map line, '\n' ∉ x.toList := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    intro hc
    simp only [line, String.toList_intercalate, String.toList_singleton] at hc
    rcases mem_of_mem_intercalate hc with h | ⟨l, hl, h⟩
    · simp at h
    · obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hl
      exact (hf r hr f hf').2 h
  simp only [rowsOf, text, splitEnded_joinEnded hl, Option.map_some, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id rows]
  apply List.map_congr_left
  intro r hr
  exact splitStr_intercalate (hne r hr) fun f hf' => (hf r hr f hf').1

/-! ### Fields of a case and of a record -/

def runTag : Run → String
  | .accepted => "accepted"
  | .rejected => "rejected"
  | .failed => "failed"

def runOfTag? : String → Option Run
  | "accepted" => some .accepted
  | "rejected" => some .rejected
  | "failed" => some .failed
  | _ => none

/-- A missing value is `-`, which no tag spells. -/
def optTag {α : Type} (tag : α → String) : Option α → String
  | none => "-"
  | some a => tag a

def ofOptTag? {α : Type} (of? : String → Option α) (s : String) : Option (Option α) :=
  if s == "-" then some none else (of? s).map some

theorem ofOptTag?_optTag {α : Type} {tag : α → String} {of? : String → Option α}
    (h : ∀ a, of? (tag a) = some a) (hd : ∀ a, tag a ≠ "-") (o : Option α) :
    ofOptTag? of? (optTag tag o) = some o := by
  cases o with
  | none => rfl
  | some a => simp [ofOptTag?, optTag, h, hd]

theorem runOfTag?_runTag (r : Run) : runOfTag? (runTag r) = some r := by cases r <;> rfl

theorem runTag_ne (r : Run) : runTag r ≠ "-" := by cases r <;> decide

theorem stage_ofString?_name (s : Stage) : Stage.ofString? s.name = some s := by cases s <;> rfl

theorem stage_name_ne (s : Stage) : s.name ≠ "-" := by cases s <;> decide

def boolTag (b : Bool) : String := if b then "paranoid" else "plain"

def ofBoolTag? (s : String) : Option Bool :=
  if s == "paranoid" then some true else if s == "plain" then some false else none

theorem ofBoolTag?_boolTag (b : Bool) : ofBoolTag? (boolTag b) = some b := by cases b <;> rfl

def expectFields : Expect → List String
  | .breaks ts => ["breaks", listField ts]
  | .survives g => ["survives", field g]

def ofExpectFields : List String → Option Expect
  | [k, arg] =>
    if k == "breaks" then (unlistField arg).map .breaks
    else if k == "survives" then some (.survives (unfield arg))
    else none
  | _ => none

def judgedFields : Judged → List String
  | .invalid why => ["invalid", field why]
  | .ran e s x =>
    ["ran", optTag Stage.name s, optTag runTag x.holes, optTag runTag x.approved,
      optTag runTag x.refutation, listField x.lint] ++ expectFields e

def ofJudgedFields : List String → Option Judged
  | [k, why] => if k == "invalid" then some (.invalid (unfield why)) else none
  | k :: s :: h :: a :: r :: lint :: e =>
    if k != "ran" then none else do
    let s ← ofOptTag? Stage.ofString? s
    let h ← ofOptTag? runOfTag? h
    let a ← ofOptTag? runOfTag? a
    let r ← ofOptTag? runOfTag? r
    let lint ← unlistField lint
    let e ← ofExpectFields e
    some (.ran e s { lint, holes := h, approved := a, refutation := r })
  | _ => none

def caseFields (c : CaseRecord) : List String :=
  ["case", field c.result.name, Nat.repr c.ms, listField c.kept, listField c.evidence] ++
    judgedFields c.result.judged

def ofCaseFields : List String → Option CaseRecord
  | k :: name :: ms :: kept :: evidence :: j =>
    if k != "case" then none else do
    let ms ← parseCanonNat ms
    let kept ← unlistField kept
    let evidence ← unlistField evidence
    let judged ← ofJudgedFields j
    some { result := { name := unfield name, judged }, ms, kept, evidence }
  | _ => none

def headerFields (r : ShardRecord) : List String :=
  [recordVersion, r.shard.render, boolTag r.paranoid, Nat.repr r.secs, runTag r.control,
    listField r.theorems, listField r.cases]

def encode (r : ShardRecord) : String :=
  text (headerFields r :: r.results.map caseFields)

def decode (s : String) : Option ShardRecord := do
  let rows ← rowsOf s
  match rows with
  | [v, sh, p, secs, c, ts, cs] :: cases =>
    if v != recordVersion then none else do
    let shard ← Shard.parse sh
    let paranoid ← ofBoolTag? p
    let secs ← parseCanonNat secs
    let control ← runOfTag? c
    let theorems ← unlistField ts
    let cases' ← unlistField cs
    let results ← cases.mapM ofCaseFields
    some { shard, paranoid, secs, control, theorems, cases := cases', results }
  | _ => none

theorem ofExpectFields_expectFields (e : Expect) : ofExpectFields (expectFields e) = some e := by
  cases e <;> simp [expectFields, ofExpectFields, unlistField_listField, unfield_field]

theorem ofJudgedFields_judgedFields (j : Judged) : ofJudgedFields (judgedFields j) = some j := by
  cases j with
  | invalid why => simp [judgedFields, ofJudgedFields, unfield_field]
  | ran e s x =>
    obtain ⟨lint, h, a, r⟩ := x
    rcases e with ts | g <;>
      simp [judgedFields, expectFields, ofJudgedFields, ofExpectFields,
        ofOptTag?_optTag stage_ofString?_name stage_name_ne,
        ofOptTag?_optTag runOfTag?_runTag runTag_ne, unlistField_listField, unfield_field]

theorem ofCaseFields_caseFields (c : CaseRecord) : ofCaseFields (caseFields c) = some c := by
  obtain ⟨⟨name, j⟩, ms, kept, evidence⟩ := c
  simp [caseFields, ofCaseFields, parseCanonNat_repr, unlistField_listField, unfield_field,
    ofJudgedFields_judgedFields]

theorem fits_expectFields (e : Expect) : ∀ f ∈ expectFields e, Fits f := by
  cases e <;> simp [expectFields, fits_field, fits_listField] <;> decide

theorem fits_optTag {α : Type} {tag : α → String} (h : ∀ a, Fits (tag a)) (o : Option α) :
    Fits (optTag tag o) := by
  cases o with
  | none => show Fits "-"; decide
  | some a => exact h a

theorem fits_runTag (r : Run) : Fits (runTag r) := by cases r <;> decide

theorem fits_stage (s : Stage) : Fits s.name := by cases s <;> decide

theorem fits_judgedFields (j : Judged) : ∀ f ∈ judgedFields j, Fits f := by
  cases j with
  | invalid why => simp [judgedFields, fits_field]; decide
  | ran e s x =>
    intro f hf
    simp only [judgedFields, List.cons_append, List.mem_cons, List.nil_append] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | hf
    · decide
    · exact fits_optTag fits_stage s
    · exact fits_optTag fits_runTag _
    · exact fits_optTag fits_runTag _
    · exact fits_optTag fits_runTag _
    · exact fits_listField _
    · exact fits_expectFields e f hf

theorem fits_caseFields (c : CaseRecord) : ∀ f ∈ caseFields c, Fits f := by
  intro f hf
  simp only [caseFields, List.cons_append, List.mem_cons, List.nil_append] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | hf
  · decide
  · exact fits_field _
  · exact fits_repr _
  · exact fits_listField _
  · exact fits_listField _
  · exact fits_judgedFields _ f hf

theorem fits_headerFields (r : ShardRecord) : ∀ f ∈ headerFields r, Fits f := by
  intro f hf
  simp only [headerFields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · exact fits_render _
  · cases r.paranoid <;> decide
  · exact fits_repr _
  · exact fits_runTag _
  · exact fits_listField _
  · exact fits_listField _

theorem mapM_ofCaseFields (cs : List CaseRecord) :
    cs.mapM (ofCaseFields ∘ caseFields) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ofCaseFields_caseFields, ih]

/-- A record reads back as it was written. -/
theorem decode_encode (r : ShardRecord) : decode (encode r) = some r := by
  have hrows : rowsOf (encode r) = some (headerFields r :: r.results.map caseFields) := by
    apply rowsOf_text
    · intro row hrow
      simp only [List.mem_cons, List.mem_map] at hrow
      rcases hrow with rfl | ⟨c, -, rfl⟩
      · simp [headerFields]
      · simp [caseFields]
    · intro row hrow
      simp only [List.mem_cons, List.mem_map] at hrow
      rcases hrow with rfl | ⟨c, -, rfl⟩
      · exact fits_headerFields r
      · exact fits_caseFields c
  obtain ⟨shard, paranoid, secs, control, theorems, cases, results⟩ := r
  simp only [decode, hrows, headerFields]
  simp [Shard.parse_render, ofBoolTag?_boolTag, parseCanonNat_repr, runOfTag?_runTag,
    unlistField_listField, mapM_ofCaseFields]

/-! ## The aggregate -/

/-- The control of the whole run: accepted when every shard's control was; otherwise no judgment
when a shard's control had none, and rejected when one was rejected. It does not depend on the
order of the shards (`combine_perm`). -/
def combine (controls : List Run) : Run :=
  if controls.contains .failed then .failed
  else if controls.contains .rejected then .rejected
  else .accepted

theorem combine_perm {cs cs' : List Run} (h : cs.Perm cs') : combine cs = combine cs' := by
  simp only [combine, List.contains_iff_mem, h.mem_iff]

theorem combine_eq_accepted_iff {cs : List Run} :
    combine cs = .accepted ↔ ∀ c ∈ cs, c = .accepted := by
  constructor
  · intro h c hc
    cases c with
    | accepted => rfl
    | rejected =>
      have : cs.contains .rejected := List.contains_iff_mem.2 hc
      unfold combine at h; split at h <;> simp_all
    | failed =>
      have : cs.contains .failed := List.contains_iff_mem.2 hc
      unfold combine at h; simp_all
  · intro h
    have hf : Run.failed ∉ cs := fun hc => absurd (h _ hc) (by decide)
    have hr : Run.rejected ∉ cs := fun hc => absurd (h _ hc) (by decide)
    simp [combine, hf, hr]

theorem combine_replicate {m : Nat} (hm : 0 < m) (c : Run) : combine (List.replicate m c) = c := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  cases c <;> simp [combine, List.replicate_succ]

/-- The records `cases` names, in its order: for each case the first record of `xs` that is
for it. -/
def arrange (cases : List String) (xs : List CaseRecord) : List CaseRecord :=
  cases.filterMap fun c => xs.find? (·.name == c)

theorem find?_eq_of_unique {α : Type} {l : List α} {p : α → Bool} {b : α} (hb : b ∈ l)
    (hp : p b = true) (hu : ∀ a ∈ l, p a = true → a = b) : l.find? p = some b := by
  cases h : l.find? p with
  | none => exact absurd hp (by simpa using List.find?_eq_none.1 h b hb)
  | some a => rw [hu a (List.mem_of_find?_eq_some h) (List.find?_some h)]

theorem filterMap_eq_map_of {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.filterMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, h a (by simp), List.map_cons,
      filterMap_eq_map_of fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- `arrange` puts back the records of a list that holds, in any order, one record for each case,
each from `g`. -/
theorem arrange_eq_map {cases : List String} {xs : List CaseRecord} {g : String → CaseRecord}
    (hg : ∀ c ∈ cases, (g c).name = c) (h : xs.Perm (cases.map g)) :
    arrange cases xs = cases.map g := by
  apply filterMap_eq_map_of
  intro c hc
  apply find?_eq_of_unique (h.mem_iff.2 (List.mem_map_of_mem hc)) (by simp [hg c hc])
  intro a ha hp
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 (h.mem_iff.1 ha)
  have : c' = c := by simpa [hg c' hc'] using hp
  rw [this]

/-- When the records of `xs` are for distinct cases, and are for the cases of `cases`, `arrange`
puts them in the order of `cases`, and drops and adds none. -/
theorem arrange_perm {cases : List String} {xs : List CaseRecord}
    (hnd : (xs.map CaseRecord.name).Nodup) (hp : (xs.map CaseRecord.name).Perm cases) :
    (arrange cases xs).map CaseRecord.name = cases ∧ (arrange cases xs).Perm xs := by
  let g (c : String) : CaseRecord := (xs.find? (·.name == c)).getD default
  have hg : ∀ c ∈ cases, (g c).name = c ∧ g c ∈ xs := by
    intro c hc
    obtain ⟨x, hx, hxc⟩ := List.mem_map.1 (hp.mem_iff.2 hc)
    cases hf : xs.find? (·.name == c) with
    | none => exact absurd (List.find?_eq_none.1 hf x hx) (by simp [hxc])
    | some y =>
      simp only [g, hf, Option.getD_some]
      exact ⟨by simpa using List.find?_some hf, List.mem_of_find?_eq_some hf⟩
  have hself : ∀ x ∈ xs, g x.name = x := by
    intro x hx
    have hxc : x.name ∈ cases := hp.mem_iff.1 (List.mem_map_of_mem hx)
    obtain ⟨hn, hmem⟩ := hg x.name hxc
    exact (List.inj_on_of_nodup_map hnd) hmem hx hn
  have hxs : xs.Perm (cases.map g) := by
    have : xs = (xs.map CaseRecord.name).map g := by
      rw [List.map_map]
      conv => lhs; rw [← List.map_id xs]
      exact (List.map_congr_left fun x hx => (hself x hx).symm)
    rw [this]
    exact hp.map g
  have harr := arrange_eq_map (fun c hc => (hg c hc).1) hxs
  refine ⟨?_, ?_⟩
  · rw [harr, List.map_map]
    conv => rhs; rw [← List.map_id cases]
    exact List.map_congr_left fun c hc => (hg c hc).1
  · rw [harr]; exact hxs.symm

/-- The records in the order of their shards. -/
def bySlot (recs : List ShardRecord) : List ShardRecord :=
  recs.mergeSort fun a b => decide (a.shard.residue ≤ b.shard.residue)

/-- The check of the record in slot `k` of `n`: it is the record of shard `k/n`, it ran as the first
record did, read the same Challenge theorems and was cut from the same case list, and it judged
the cases `expected`, the `byMod` share of shard `k`, in their order. -/
def checkRecord (r0 : ShardRecord) (expected : List String) (k n : Nat) (r : ShardRecord) :
    Except String (List String) :=
  if r.shard.residue != k || r.shard.modulus != n then
    .error s!"no record of shard {k}/{n}: the record in its place is shard {r.shard.render}"
  else if r.paranoid != r0.paranoid then
    .error s!"shards {r0.shard.render} and {r.shard.render} differ on --paranoid"
  else if r.theorems != r0.theorems then
    .error s!"shards {r0.shard.render} and {r.shard.render} read different Challenge theorems"
  else if r.cases != r0.cases then
    .error s!"shards {r0.shard.render} and {r.shard.render} were cut from different case lists"
  else if r.results.map CaseRecord.name == expected then .ok expected
  else .error s!"shard {r.shard.render} judged other cases than its share of the case list"

def policy (r0 : ShardRecord) : ShardPolicy String ShardRecord String where
  itemId := id
  checkSlot expected k n r := checkRecord r0 expected k n r

def rejectText (count n : Nat) : AggregateReject String → String
  | .failedJob name _ => s!"job {name} failed"
  | .badCount => s!"{count} record(s), and the shards are {n}: give one record per shard"
  | .emptyInventory => "the case list is empty"
  | .duplicateInventoryId c => s!"the case list names {c} twice"
  | .emptyShard k => s!"shard {k}/{n} holds no case"
  | .slotFault _ f => f
  | .duplicateRecorded c => s!"two shards judged {c}"
  | .incompleteCoverage => "the shards together did not judge the case list"

/-- What the aggregate of a run's shards holds: what the unsharded run holds when it ends. -/
structure Aggregated where
  paranoid : Bool
  theorems : List String
  cases    : List String
  control  : Run
  results  : List CaseRecord
  deriving Repr, DecidableEq

/-- The verdict: the unsharded run's, over the whole case list. -/
def Aggregated.pass (a : Aggregated) : Bool :=
  runPasses .corpus a.control a.cases (a.results.map (·.result)) a.theorems

def aggregate : List ShardRecord → Except String Aggregated
  | [] => .error "no shard record"
  | r0 :: rest =>
    let n := r0.shard.modulus
    let slots := bySlot (r0 :: rest)
    match verify (policy r0) { jobs := [], count := n, inventory := r0.cases, shards := slots } with
    | .reject why => .error (rejectText (rest.length + 1) n why)
    | .accept _ =>
      .ok { paranoid := r0.paranoid, theorems := r0.theorems, cases := r0.cases,
            control := combine ((r0 :: rest).map (·.control)),
            results := arrange r0.cases (slots.flatMap (·.results)) }

/-! ## What the aggregate gives -/

/-- The results of `n` shards that each judged their `byMod` share of `cases`, as one list, are the
results of judging `cases`, up to order. -/
theorem shards_perm {α : Type} {n : Nat} (hn : 0 < n) (cases : List String) (f : String → α) :
    ((List.range n).flatMap fun k => (byMod cases n k).map f).Perm (cases.map f) := by
  rw [← List.map_flatMap]
  exact (byMod_join_perm cases hn).map f

/-- The whole-set check (which Challenge theorems no refuted case breaks) is a function of the case
list and of how each case was judged: not of the shard split `n`, nor of the order in which the
shards' results arrive. -/
theorem unbroken_shards {n : Nat} (hn : 0 < n) {cases theorems : List String}
    {judge : String → Result} {rs : List Result}
    (h : rs.Perm ((List.range n).flatMap fun k => (byMod cases n k).map judge)) :
    unbroken theorems rs = unbroken theorems (cases.map judge) :=
  unbroken_perm (h.trans (shards_perm hn cases judge))

/-- The shards `0/n`, …, `(n-1)/n`. -/
def allShards (n : Nat) : List Shard := (List.range n).filterMap (Shard.mk? n)

theorem mem_allShards {n : Nat} {s : Shard} : s ∈ allShards n ↔ s.modulus = n := by
  simp only [allShards, List.mem_filterMap, List.mem_range, Shard.mk?_eq_some_iff]
  constructor
  · rintro ⟨k, -, hm, -⟩; exact hm
  · intro hm; exact ⟨s.residue, hm ▸ s.residue_lt, hm, rfl⟩

theorem allShards_residues (n : Nat) : (allShards n).map Shard.residue = List.range n := by
  have h : ∀ k ∈ List.range n, (Shard.mk? n k).map Shard.residue = some (id k) := by
    intro k hk
    have hk' := List.mem_range.1 hk
    simp [Shard.mk?, hk', Nat.lt_of_le_of_lt (Nat.zero_le k) hk']
  rw [allShards, List.map_filterMap, filterMap_eq_map_of h, List.map_id]

/-- The records of an honest run cut into `n` shards: every shard ran as the others did, read the
same Challenge theorems and the same case list, judged its `byMod` share, and each case judged as
`judge` says, whichever shard judged it. -/
def honest (n : Nat) (paranoid : Bool) (theorems cases : List String) (control : Run)
    (secs : Nat → Nat) (judge : String → CaseRecord) : List ShardRecord :=
  (allShards n).map fun s =>
    { shard := s, paranoid, secs := secs s.residue, control, theorems, cases,
      results := (byMod cases n s.residue).map judge }

theorem honest_residues (n : Nat) (paranoid : Bool) (theorems cases : List String) (control : Run)
    (secs : Nat → Nat) (judge : String → CaseRecord) :
    (honest n paranoid theorems cases control secs judge).map (·.shard.residue) = List.range n := by
  rw [honest, List.map_map]
  exact allShards_residues n

theorem bySlot_honest {n : Nat} {paranoid : Bool} {theorems cases : List String} {control : Run}
    {secs : Nat → Nat} {judge : String → CaseRecord} {recs : List ShardRecord}
    (hp : recs.Perm (honest n paranoid theorems cases control secs judge)) :
    bySlot recs = honest n paranoid theorems cases control secs judge := by
  let le (a b : ShardRecord) : Prop := a.shard.residue ≤ b.shard.residue
  apply List.Perm.eq_of_pairwise (le := le)
  · intro a b ha hb hab hba
    have ha' := hp.mem_iff.1 ((List.mergeSort_perm _ _).mem_iff.1 ha)
    obtain ⟨sa, hsa, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨sb, hsb, rfl⟩ := List.mem_map.1 hb
    have hres : sa.residue = sb.residue := Nat.le_antisymm hab hba
    have hmod : sa.modulus = sb.modulus := (mem_allShards.1 hsa).trans (mem_allShards.1 hsb).symm
    have : sa = sb := by
      cases sa; cases sb; simp only at hres hmod; subst hres hmod; rfl
    rw [this]
  · exact (List.pairwise_mergeSort (fun a b c hab hbc => by simp at *; omega)
      (fun a b => by simp; omega) recs).imp (by simp [le])
  · rw [← List.pairwise_map (f := fun r : ShardRecord => r.shard.residue) (R := (· ≤ ·)),
      honest_residues]
    exact List.pairwise_le_range
  · exact (List.mergeSort_perm _ _).trans hp

theorem mem_honest {n : Nat} {paranoid : Bool} {theorems cases : List String} {control : Run}
    {secs : Nat → Nat} {judge : String → CaseRecord} {r : ShardRecord}
    (h : r ∈ honest n paranoid theorems cases control secs judge) :
    r.shard.modulus = n ∧ r.paranoid = paranoid ∧ r.control = control ∧ r.theorems = theorems ∧
      r.cases = cases ∧ r.results = (byMod cases n r.shard.residue).map judge := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  exact ⟨mem_allShards.1 hs, rfl, rfl, rfl, rfl, rfl⟩

/-- **Shards aggregate to the unsharded run.** When the records are those of an honest run cut
into `n` shards, given in any order, the aggregate holds every case of the case list once, in its
order, with the record its shard wrote. It does not depend on `n`, nor on the order of the
records. -/
theorem aggregate_honest {n : Nat} (hn : 0 < n) {paranoid : Bool} {theorems cases : List String}
    {control : Run} {secs : Nat → Nat} {judge : String → CaseRecord}
    (hnd : cases.Nodup) (hlen : n ≤ cases.length) (hname : ∀ c ∈ cases, (judge c).name = c)
    {recs : List ShardRecord} (hp : recs.Perm (honest n paranoid theorems cases control secs judge)) :
    aggregate recs = .ok { paranoid, theorems, cases, control, results := cases.map judge } := by
  have hlenH : (honest n paranoid theorems cases control secs judge).length = n := by
    simpa using congrArg List.length (honest_residues n paranoid theorems cases control secs judge)
  cases recs with
  | nil => have := hp.length_eq; simp at this; omega
  | cons r0 rest =>
    obtain ⟨hm0, hp0, -, ht0, hc0, -⟩ := mem_honest (hp.mem_iff.1 List.mem_cons_self)
    have hslots := bySlot_honest hp
    -- the shards' results, as one list, are the cases' records in some order
    have hflat : ((honest n paranoid theorems cases control secs judge).flatMap (·.results)).Perm
        (cases.map judge) := by
      have : (allShards n).flatMap (fun s => (byMod cases n s.residue).map judge) =
          (List.range n).flatMap (fun k => (byMod cases n k).map judge) := by
        rw [← allShards_residues n, List.flatMap_map]
      rw [honest, List.flatMap_map]
      simp only
      rw [this]
      exact shards_perm hn cases judge
    have hnames : ∀ k, ((byMod cases n k).map judge).map CaseRecord.name = byMod cases n k := by
      intro k
      rw [List.map_map]
      conv => rhs; rw [← List.map_id (byMod cases n k)]
      exact List.map_congr_left fun c hc => hname c ((byMod_sublist cases n k).subset hc)
    have hcover : ((List.range n).map (byMod cases n)).flatten.Perm cases := by
      rw [← List.flatMap_def]
      exact byMod_join_perm cases hn
    have hid : (policy r0).itemId = id := rfl
    have haccept : ∃ covered, verify (policy r0)
        { jobs := [], count := r0.shard.modulus, inventory := r0.cases,
          shards := bySlot (r0 :: rest) } = .accept covered := by
      rw [verify_accept_iff]
      simp only [hm0, hc0, hslots, hid, List.map_id]
      refine ⟨by simp, hn, hlenH, ?_, hnd, fun k hk => byMod_nonempty_of_length
        cases n hn hlen k hk, (List.range n).map (byMod cases n), by simp, ?_, ?_, ?_⟩
      · intro h; rw [h] at hlen; simp at hlen; omega
      · intro k hk
        have hk' : k < (honest n paranoid theorems cases control secs judge).length := by
          rw [hlenH]; exact hk
        refine ⟨_, List.getElem?_eq_getElem hk', ?_⟩
        have hres := List.getElem_of_eq
          (honest_residues n paranoid theorems cases control secs judge) (i := k) (by simpa using hk')
        simp only [List.getElem_map, List.getElem_range] at hres
        obtain ⟨hm, hpk, -, htk, hck, hrk⟩ := mem_honest (List.getElem_mem hk')
        simp only [policy, checkRecord, hres, hm, hpk, htk, hck, hrk, hp0, ht0, hc0, hnames,
          bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          List.getElem_map, List.getElem_range]
      · exact (firstDup_none_iff_nodup _).2 (hcover.symm.nodup hnd)
      · exact (sameNames_iff _ _).2 ⟨hcover.symm.nodup hnd, hnd, fun x => hcover.mem_iff⟩
    obtain ⟨covered, hv⟩ := haccept
    have hcontrol : combine ((r0 :: rest).map (·.control)) = control := by
      have : ((r0 :: rest).map (·.control)).Perm (List.replicate n control) := by
        have hH : (honest n paranoid theorems cases control secs judge).map (·.control) =
            List.replicate n control := by
          rw [List.eq_replicate_iff]
          refine ⟨by simp [hlenH], fun c hc => ?_⟩
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
          exact (mem_honest hr).2.2.1
        rw [← hH]; exact hp.map _
      rw [List.perm_replicate.1 this, combine_replicate hn]
    simp only [aggregate]
    rw [hv]
    simp only [hcontrol, hp0, ht0, hc0, hslots, arrange_eq_map hname hflat]

/-- The verdict of the aggregate of an honest run's shards is the unsharded run's verdict: the one
`mitos-mutants` gives when it judges the whole case directory (`Scope.ofRun [] false`). -/
theorem aggregate_pass_honest {n : Nat} (hn : 0 < n) {paranoid : Bool}
    {theorems cases : List String} {control : Run} {secs : Nat → Nat}
    {judge : String → CaseRecord} (hnd : cases.Nodup) (hlen : n ≤ cases.length)
    (hname : ∀ c ∈ cases, (judge c).name = c) {recs : List ShardRecord}
    (hp : recs.Perm (honest n paranoid theorems cases control secs judge)) :
    (aggregate recs).map Aggregated.pass =
      .ok (runPasses (Scope.ofRun [] false) control cases ((cases.map judge).map (·.result))
        theorems) := by
  rw [aggregate_honest hn hnd hlen hname hp]
  rfl

theorem checkRecord_ok {r0 r : ShardRecord} {expected names : List String} {k n : Nat}
    (h : checkRecord r0 expected k n r = .ok names) :
    r.shard.residue = k ∧ r.shard.modulus = n ∧ r.paranoid = r0.paranoid ∧
      r.theorems = r0.theorems ∧ r.cases = r0.cases ∧
      r.results.map CaseRecord.name = expected ∧ names = expected := by
  unfold checkRecord at h
  by_cases h1 : (r.shard.residue != k || r.shard.modulus != n) = true
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : (r.paranoid != r0.paranoid) = true
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : (r.theorems != r0.theorems) = true
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : (r.cases != r0.cases) = true
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  by_cases h5 : (r.results.map CaseRecord.name == expected) = true
  · rw [ite_eq_left h5] at h
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at h1 h2 h3 h4
    exact ⟨h1.1, h1.2, h2, h3, h4, beq_iff_eq.1 h5, (Except.ok.inj h).symm⟩
  · rw [ite_eq_right h5] at h; cases h

/-- **What a returned aggregate guarantees**, whatever the records: its results are the case list's
cases, once each and in its order; they are the records' results, nothing dropped or added; its
control is the shards' combined, which does not depend on their order (`combine_perm`); there is
one record per shard; and every record is its shard's
`byMod` share of the same case list, read with the same Challenge theorems and flags. -/
theorem aggregate_sound {recs : List ShardRecord} {a : Aggregated} (h : aggregate recs = .ok a) :
    a.results.map CaseRecord.name = a.cases ∧
    a.results.Perm (recs.flatMap (·.results)) ∧
    a.control = combine (recs.map (·.control)) ∧
    (recs.map (·.shard.residue)).Perm (List.range recs.length) ∧
    ∀ r ∈ recs, r.shard.modulus = recs.length ∧ r.paranoid = a.paranoid ∧
      r.theorems = a.theorems ∧ r.cases = a.cases ∧
      r.results.map CaseRecord.name = byMod a.cases recs.length r.shard.residue := by
  cases recs with
  | nil => simp [aggregate] at h
  | cons r0 rest =>
    simp only [aggregate] at h
    cases hv : verify (policy r0)
        { jobs := [], count := r0.shard.modulus, inventory := r0.cases,
          shards := bySlot (r0 :: rest) } with
    | reject why => rw [hv] at h; cases h
    | accept covered =>
      rw [hv] at h
      cases h
      obtain ⟨-, -, hlen, -, -, -, rec, hrl, hslot, hdup, hsame⟩ :=
        (verify_accept_iff _ _).1 ⟨covered, hv⟩
      have hperm : (bySlot (r0 :: rest)).Perm (r0 :: rest) := List.mergeSort_perm _ _
      have hcount : (r0 :: rest).length = r0.shard.modulus := hperm.length_eq.symm.trans hlen
      generalize bySlot (r0 :: rest) = slots at hlen hslot hperm
      -- what the check says of the record in each slot
      have hk : ∀ k (hk : k < slots.length), slots[k].shard.residue = k ∧
          slots[k].shard.modulus = r0.shard.modulus ∧ slots[k].paranoid = r0.paranoid ∧
          slots[k].theorems = r0.theorems ∧ slots[k].cases = r0.cases ∧
          slots[k].results.map CaseRecord.name = byMod r0.cases r0.shard.modulus k := by
        intro k hk
        obtain ⟨slot, hs, hc⟩ := hslot k (hlen ▸ hk)
        rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hs
        subst hs
        obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := checkRecord_ok hc
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      have hrec : rec = slots.map fun r => r.results.map CaseRecord.name := by
        apply List.ext_getElem (by simp [hrl, hlen])
        intro k h1 h2
        have hk' : k < slots.length := by simpa using h2
        obtain ⟨slot, hs, hc⟩ := hslot k (hlen ▸ hk')
        rw [List.getElem?_eq_getElem hk', Option.some.injEq] at hs
        subst hs
        rw [List.getElem_map, (checkRecord_ok hc).2.2.2.2.2.1, (checkRecord_ok hc).2.2.2.2.2.2]
      have hflatnames : (slots.flatMap (·.results)).map CaseRecord.name = rec.flatten := by
        rw [hrec, List.map_flatMap, List.flatMap_def]
      have hnd : ((slots.flatMap (·.results)).map CaseRecord.name).Nodup := by
        rw [hflatnames]; exact (firstDup_none_iff_nodup _).1 hdup
      obtain ⟨hnd1, hnd2, hmem⟩ := (sameNames_iff _ _).1 hsame
      have hid : (policy r0).itemId = id := rfl
      rw [hid, List.map_id] at hnd2 hmem
      have hp1 : ((slots.flatMap (·.results)).map CaseRecord.name).Perm r0.cases := by
        rw [hflatnames]
        exact (List.perm_ext_iff_of_nodup hnd1 hnd2).2 hmem
      obtain ⟨harr1, harr2⟩ := arrange_perm hnd hp1
      refine ⟨harr1, harr2.trans (hperm.flatMap_right _), rfl, ?_, ?_⟩
      · have hres : slots.map (·.shard.residue) = List.range r0.shard.modulus := by
          apply List.ext_getElem (by simp [hlen])
          intro k h1 h2
          simp only [List.getElem_map, List.getElem_range]
          exact (hk k (by simpa using h1)).1
        rw [hcount, ← hres]
        exact (hperm.map _).symm
      · intro r hr
        obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem (hperm.mem_iff.2 hr)
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk k hk'
        rw [hcount]
        exact ⟨h2, h3, h4, h5, by rw [h1]; exact h6⟩

/-! ## Fixtures -/

namespace Fixture

def refuted (n : String) (ts : List String) : CaseRecord :=
  { result := { name := n, judged := (.ran (.breaks ts) none
      { holes := some .accepted, approved := some .rejected, refutation := some .accepted }) },
    ms := 1500, kept := [], evidence := [] }

/-- A known gap whose fields hold a tab, a newline and a backslash, which a record escapes. -/
def survived (n : String) : CaseRecord :=
  { result := { name := n, judged := (.ran (.survives "a gap\twith a tab") none
      { holes := some .accepted, approved := some .accepted }) },
    ms := 900, kept := ["  (workspace kept: /tmp/x)"], evidence := ["error: x.lean:1:1: \\ oops\n"] }

def invalid (n : String) : CaseRecord :=
  { result := { name := n, judged := .invalid "uncaught exception: a\nb" }, ms := 0, kept := [],
    evidence := [] }

def cases : List String := ["a", "b", "c", "d"]

def judge (c : String) : CaseRecord :=
  if c == "a" then refuted "a" ["t1"] else if c == "b" then refuted "b" ["t2", "t1"]
  else if c == "c" then survived "c" else refuted c ["t2"]

/-- The record that shard `k/3` of an honest run of `cases` writes. -/
def shardOf (k : Nat) (h : k < 3 := by decide) : ShardRecord :=
  { shard := ⟨3, k, by decide, h⟩, paranoid := true, secs := 10 * k, control := .accepted,
    theorems := ["t1", "t2"], cases, results := (byMod cases 3 k).map judge }

theorem roundTrip : decode (encode (shardOf 0)) = some (shardOf 0) := decode_encode _

theorem roundTripEscapes :
    decode (encode { shardOf 1 with results := [invalid "b", survived "x"] }) =
      some { shardOf 1 with results := [invalid "b", survived "x"] } :=
  decode_encode _

end Fixture

end Mutants.Aggregate
