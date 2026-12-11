module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup
import all Init.Data.List.SplitOn.Basic

@[expose] public section

/-!
Sketch of `run/MitosRun/Tables.lean`: the two table files the runner reads, `run/repos.tsv` and a
corpus's `pins.tsv`, and the pinned pairs file. Each reader checks that its rows render back to
its input, so its theorem says what it accepted, byte for byte.
-/

namespace MitosRun

/-! ## Cells -/

def nameChar (c : Char) : Bool := (c.isAlphanum && c.toNat < 128) || c == '-' || c == '_'

/-- A repository name, which is also a folder name under the clones directory and a corpus case
name: `[A-Za-z0-9][A-Za-z0-9_-]*`, at most 64 characters, so `.`, `..`, `a/b` and `-x` are
refused. Every untrusted string graph.md prints is one (`shown`). -/
def validName (s : String) : Bool :=
  !s.isEmpty && decide (s.length ≤ 64) && s.all nameChar && s.front.isAlphanum

def hexChar (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- A full SHA-1 object id: 40 lowercase hex digits, so no branch or tag can move a pin. -/
def validOid (s : String) : Bool := s.length == 40 && s.all hexChar

def urlChar (c : Char) : Bool := 0x21 ≤ c.toNat && c.toNat ≤ 0x7e

/-- A URL git fetches over: `https://`, or an absolute `file:///` for the suite's fixture
repositories, with no space or control character and at most 2048 characters. -/
def validUrl (s : String) : Bool :=
  (s.startsWith "https://" || s.startsWith "file:///") && s.all urlChar && decide (s.length ≤ 2048)

def licenceChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '.' || c == '+'

/-- An SPDX identifier's characters: `[A-Za-z0-9.+-]+` with a leading alphanumeric, at most 64. -/
def validLicence (s : String) : Bool :=
  !s.isEmpty && decide (s.length ≤ 64) && s.all licenceChar && s.front.isAlphanum

theorem isEmpty_eq_false_iff' {s : String} : s.isEmpty = false ↔ s ≠ "" := by
  rw [Bool.eq_false_iff]; simp [String.isEmpty_iff]

theorem validName_iff {s : String} : validName s = true ↔ s ≠ "" ∧ s.length ≤ 64 ∧
    (∀ c ∈ s.toList, c.isAlphanum = true ∧ c.toNat < 128 ∨ c = '-' ∨ c = '_') ∧
      s.front.isAlphanum = true := by
  simp only [validName, nameChar, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    String.all_bool_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, isEmpty_eq_false_iff']
  grind

theorem validOid_iff {s : String} : validOid s = true ↔ s.length = 40 ∧
    ∀ c ∈ s.toList, c.isDigit = true ∨ ('a' ≤ c ∧ c ≤ 'f') := by
  simp only [validOid, hexChar, Bool.and_eq_true, beq_iff_eq, String.all_bool_eq, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]

theorem validUrl_iff {s : String} : validUrl s = true ↔
    (s.startsWith "https://" = true ∨ s.startsWith "file:///" = true) ∧
      (∀ c ∈ s.toList, 0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7e) ∧ s.length ≤ 2048 := by
  simp only [validUrl, urlChar, Bool.and_eq_true, Bool.or_eq_true, String.all_bool_eq,
    List.all_eq_true, decide_eq_true_eq]
  grind

theorem validLicence_iff {s : String} : validLicence s = true ↔ s ≠ "" ∧ s.length ≤ 64 ∧
    (∀ c ∈ s.toList, c.isAlphanum = true ∨ c = '-' ∨ c = '.' ∨ c = '+') ∧
      s.front.isAlphanum = true := by
  simp only [validLicence, licenceChar, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    String.all_bool_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, isEmpty_eq_false_iff']
  grind

#guard ["argo-cd", "rsc-quote", "a_c", ".", "..", "", "a/b", "-x", "é", "a b", "a.b"].map validName ==
    [true, true, true, false, false, false, false, false, false, false, false]

/-! ## Rows of `run/repos.tsv` -/

structure Repo where
  name : String
  url : String
  commit : String
  licence : String
  deriving DecidableEq, Repr

def Repo.cells (r : Repo) : List String := [r.name, r.url, r.commit, r.licence]

def Repo.Valid (r : Repo) : Prop :=
  validName r.name = true ∧ validUrl r.url = true ∧ validOid r.commit = true ∧
    validLicence r.licence = true

def Repo.ofCells : List String → Except String Repo
  | [n, u, c, l] =>
    if !validName n then .error s!"`{n}` is not a repository name"
    else if !validUrl u then .error s!"{n}: `{u}` is not an https:// or file:// URL"
    else if !validOid c then .error s!"{n}: `{c}` is not a 40-digit lowercase commit id"
    else if !validLicence l then .error s!"{n}: `{l}` is not an SPDX licence id"
    else .ok ⟨n, u, c, l⟩
  | cs => .error s!"{cs.length} cells, not 4"

theorem Repo.ofCells_eq_ok_iff {cs : List String} {r : Repo} :
    Repo.ofCells cs = .ok r ↔ cs = r.cells ∧ r.Valid := by
  rcases r with ⟨n', u', c', l'⟩
  match cs with
  | [n, u, c, l] =>
    simp only [Repo.ofCells, Repo.cells, Repo.Valid, List.cons.injEq, and_true]
    by_cases hn : validName n <;> by_cases hu : validUrl u <;> by_cases hc : validOid c <;>
      by_cases hl : validLicence l <;> simp [hn, hu, hc, hl] <;> grind
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [Repo.ofCells, Repo.cells]

/-! ## Rows of a corpus's `pins.tsv` (the format `plan/phase-3.md` fixes) -/

structure Pin where
  case : String
  path : String
  repository : String
  revision : String
  licence : String
  deriving DecidableEq, Repr

def Pin.cells (p : Pin) : List String := [p.case, p.path, p.repository, p.revision, p.licence]

/-- What `Pin.ofCells` checks: the case is a name and the path is not empty. It does not check the
repository, revision and licence cells: `joinPin` compares them against `repos.tsv` (URL, commit
and licence all equal), so a bad pin fails closed there. -/
def Pin.Valid (p : Pin) : Prop := validName p.case = true ∧ p.path ≠ ""

def Pin.ofCells : List String → Except String Pin
  | [c, p, r, v, l] =>
    if !validName c then .error s!"`{c}` is not a case name"
    else if p.isEmpty then .error s!"case {c}: the path is empty"
    else .ok ⟨c, p, r, v, l⟩
  | cs => .error s!"{cs.length} cells, not 5"

theorem Pin.ofCells_eq_ok_iff {cs : List String} {p : Pin} :
    Pin.ofCells cs = .ok p ↔ cs = p.cells ∧ p.Valid := by
  rcases p with ⟨c', p', r', v', l'⟩
  match cs with
  | [c, p, r, v, l] =>
    simp only [Pin.ofCells, Pin.cells, Pin.Valid, List.cons.injEq, and_true]
    by_cases hc : validName c <;> by_cases hp : p = "" <;> simp [hc, hp, String.isEmpty_iff] <;>
      grind
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [Pin.ofCells, Pin.cells]

/-! ## Table files -/

def reposHeader : String := "# name\turl\tcommit\tlicence (SPDX)"
def pinsHeader : String := "# case\tpath\trepository\trevision\tlicence (SPDX)"
def pairsHeader : String := "# requiring\tproviding"

/-- `List.splitOn` on the characters, which the kernel reduces, so a `decide` fixture can read a
table. The same one line as `MitosGate.Base.Text.splitStr`, which `run/` cannot import. -/
def splitStr (sep : Char) (s : String) : List String :=
  (s.toList.splitOn sep).map String.ofList

/-- Copied from `MitosGate.Base.Text.sep_not_mem_split`, which `run/` cannot import. -/
theorem sep_not_mem_split (sep : Char) (cs : List Char) :
    ∀ p ∈ cs.splitOn sep, sep ∉ p := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨q, qs, h⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil sep cs)
    rw [List.splitOn_cons_eq_ite_modifyHead, h]
    rw [h] at ih
    split <;> simp_all [Ne.symm]

/-- `table`, `render` and `table_eq_ok_iff` with its lemmas are copied from
`MitosGate.Corpus` (gate 7's reader of the same tables), which `run/` cannot import
(`RunBoundary`: `run/` requires only `mitos-core`). -/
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
            exact sep_not_mem_split _ _ _ this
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
            refine ⟨by simpa using sep_not_mem_split '\t' l.toList p hp, ?_⟩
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



#guard (table pairsHeader 2 "# requiring\tproviding\nweb\tsdk\n").toOption == some [["web", "sdk"]]
#guard (table pairsHeader 2 "# requiring\tproviding\nweb\tsdk").toOption == none
#guard (table pairsHeader 2 "# requiring\tproviding\nweb\tsdk\nweb\tsdk\n").toOption == none
#guard (table pairsHeader 2 "# requiring\tproviding\n\n").toOption == none
#guard (table pairsHeader 2 "# requiring\tproviding\nweb\tsdk\tx\n").toOption == none
#guard (table pairsHeader 2 "# requiring\tproviding\n").toOption == some []
#guard (table pairsHeader 2 "#requiring\tproviding\n").toOption == none

theorem mapM_ofCells {α : Type} {f : List String → Except String α} {cells : α → List String}
    {P : α → Prop} (hf : ∀ cs a, f cs = .ok a → cs = cells a ∧ P a) :
    ∀ {rows : List (List String)} {as : List α}, rows.mapM f = .ok as →
      rows = as.map cells ∧ ∀ a ∈ as, P a
  | [], as, h => by
    simp only [List.mapM_nil, pure, Except.pure] at h
    cases h; simp
  | r :: rows, as, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i a ha
      split at h
      · cases h
      · rename_i as' has
        cases h
        obtain ⟨h1, h2⟩ := hf r a ha
        obtain ⟨h3, h4⟩ := mapM_ofCells hf has
        refine ⟨by simp [h1, h3], ?_⟩
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h2
        · exact h4 b hb

/-- Each result of an `Except` `mapM` that succeeded is the result of one input. -/
theorem mem_of_mapM_ok {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure] at h
    cases h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i a ha
      split at h
      · cases h
      · rename_i as' has
        cases h
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨x, List.mem_cons_self .., ha⟩
        · obtain ⟨x', hx', hf⟩ := mem_of_mapM_ok has y hy
          exact ⟨x', List.mem_cons_of_mem _ hx', hf⟩

/-- A cell `table` can carry: no tab and no newline. -/
def CleanCells (cs : List String) : Prop := ∀ c ∈ cs, '\t' ∉ c.toList ∧ '\n' ∉ c.toList

theorem clean_of_forall {s : String} {p : Char → Prop} (h : ∀ c ∈ s.toList, p c)
    (h1 : ¬ p '\t') (h2 : ¬ p '\n') : '\t' ∉ s.toList ∧ '\n' ∉ s.toList :=
  ⟨fun hm => h1 (h _ hm), fun hm => h2 (h _ hm)⟩

theorem validName_clean {s : String} (h : validName s = true) :
    '\t' ∉ s.toList ∧ '\n' ∉ s.toList :=
  clean_of_forall (validName_iff.1 h).2.2.1 (by decide) (by decide)

theorem validOid_clean {s : String} (h : validOid s = true) :
    '\t' ∉ s.toList ∧ '\n' ∉ s.toList :=
  clean_of_forall (validOid_iff.1 h).2 (by decide) (by decide)

theorem validUrl_clean {s : String} (h : validUrl s = true) :
    '\t' ∉ s.toList ∧ '\n' ∉ s.toList :=
  clean_of_forall (validUrl_iff.1 h).2.1 (by decide) (by decide)

theorem validLicence_clean {s : String} (h : validLicence s = true) :
    '\t' ∉ s.toList ∧ '\n' ∉ s.toList :=
  clean_of_forall (validLicence_iff.1 h).2.2.1 (by decide) (by decide)

theorem Repo.cells_clean {r : Repo} (h : r.Valid) : CleanCells r.cells := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro c hc
  simp only [Repo.cells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  exacts [validName_clean h1, validUrl_clean h2, validOid_clean h3, validLicence_clean h4]

/-- The rows of a table that `mapM f` read from their cells came from those cells. -/
theorem mapM_cells {α β : Type} {f : β → Except String α} {cells : α → β}
    {as : List α} (h : ∀ a ∈ as, f (cells a) = .ok a) : (as.map cells).mapM f = .ok as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.mapM_cons, h a (List.mem_cons_self ..), bind, Except.bind,
      pure, Except.pure]
    rw [ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- `run/repos.tsv`: the rows, each valid, with no name and no URL twice. -/
def readRepos (text : String) : Except String (List Repo) := do
  let rs ← (← table reposHeader 4 text).mapM Repo.ofCells
  if !decide (rs.map (·.name)).Nodup then throw "a repository name appears twice"
  if !decide (rs.map (·.url)).Nodup then throw "a URL appears twice"
  return rs

theorem readRepos_eq_ok {text : String} {rs : List Repo} (h : readRepos text = .ok rs) :
    text = render reposHeader (rs.map Repo.cells) ∧ (∀ r ∈ rs, r.Valid) ∧
      (rs.map (·.name)).Nodup ∧ (rs.map (·.url)).Nodup := by
  unfold readRepos at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i rows hrows
    split at h
    · cases h
    · rename_i rs' hrs
      split at h
      · cases h
      · rename_i hn
        split at h
        · cases h
        · rename_i hu
          cases h
          simp only [Bool.not_eq_true'] at hn hu
          obtain ⟨ht, -, -⟩ := (table_eq_ok_iff (by decide) (by decide)).1 hrows
          obtain ⟨hc, hv⟩ := mapM_ofCells (fun cs a h => Repo.ofCells_eq_ok_iff.1 h) hrs
          exact ⟨by rw [ht, hc], hv, by simpa using hn, by simpa using hu⟩

theorem Repo.cells_inj_name {rs : List Repo} (h : (rs.map (·.name)).Nodup) :
    (rs.map Repo.cells).Nodup := by
  have : rs.map (·.name) = (rs.map Repo.cells).map (fun cs => cs.headD "") := by
    simp [Function.comp_def, Repo.cells]
  rw [this] at h
  exact h.of_map _

theorem readRepos_eq_ok_iff {text : String} {rs : List Repo} :
    readRepos text = .ok rs ↔ text = render reposHeader (rs.map Repo.cells) ∧
      (∀ r ∈ rs, r.Valid) ∧ (rs.map (·.name)).Nodup ∧ (rs.map (·.url)).Nodup := by
  refine ⟨readRepos_eq_ok, fun ⟨ht, hv, hn, hu⟩ => ?_⟩
  have htab : table reposHeader 4 text = .ok (rs.map Repo.cells) := by
    refine (table_eq_ok_iff (by decide) (by decide)).2 ⟨ht, Repo.cells_inj_name hn, ?_⟩
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    exact ⟨rfl, Repo.cells_clean (hv q hq)⟩
  have hrs : (rs.map Repo.cells).mapM Repo.ofCells = .ok rs :=
    mapM_cells fun a ha => Repo.ofCells_eq_ok_iff.2 ⟨rfl, hv a ha⟩
  unfold readRepos
  simp only [bind, Except.bind, pure, Except.pure, htab, hrs, hn, hu, decide_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- A corpus's `pins.tsv`. -/
def readPins (text : String) : Except String (List Pin) := do
  (← table pinsHeader 5 text).mapM Pin.ofCells

theorem readPins_eq_ok {text : String} {ps : List Pin} (h : readPins text = .ok ps) :
    text = render pinsHeader (ps.map Pin.cells) ∧ ∀ p ∈ ps, p.Valid := by
  unfold readPins at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i rows hrows
    obtain ⟨hc, hv⟩ := mapM_ofCells (fun cs a h => Pin.ofCells_eq_ok_iff.1 h) h
    exact ⟨by rw [((table_eq_ok_iff (by decide) (by decide)).1 hrows).1, hc], hv⟩

theorem readPins_eq_ok_iff {text : String} {ps : List Pin} :
    readPins text = .ok ps ↔ text = render pinsHeader (ps.map Pin.cells) ∧
      (ps.map Pin.cells).Nodup ∧ ∀ p ∈ ps, p.Valid ∧ CleanCells p.cells := by
  constructor
  · intro h
    obtain ⟨ht, hv⟩ := readPins_eq_ok h
    unfold readPins at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i rows hrows
      obtain ⟨-, hnd, hrw⟩ := (table_eq_ok_iff (by decide) (by decide)).1 hrows
      obtain ⟨hc, -⟩ := mapM_ofCells (fun cs a h => Pin.ofCells_eq_ok_iff.1 h) h
      subst hc
      refine ⟨ht, hnd, fun p hp => ⟨hv p hp, ?_⟩⟩
      exact (hrw _ (List.mem_map_of_mem hp)).2
  · rintro ⟨ht, hnd, hp⟩
    have htab : table pinsHeader 5 text = .ok (ps.map Pin.cells) := by
      refine (table_eq_ok_iff (by decide) (by decide)).2 ⟨ht, hnd, ?_⟩
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      exact ⟨rfl, (hp q hq).2⟩
    unfold readPins
    simp only [bind, Except.bind, htab]
    exact mapM_cells fun a ha => Pin.ofCells_eq_ok_iff.2 ⟨rfl, (hp a ha).1⟩

def pairOfCells : List String → Except String (String × String)
  | [a, b] => if validName a && validName b then .ok (a, b) else .error s!"`{a}` or `{b}` is not a name"
  | cs => .error s!"{cs.length} cells, not 2"

theorem pairOfCells_eq_ok_iff {cs : List String} {p : String × String} :
    pairOfCells cs = .ok p ↔ cs = [p.1, p.2] ∧ validName p.1 = true ∧ validName p.2 = true := by
  obtain ⟨a, b⟩ := p
  match cs with
  | [x, y] =>
    simp only [pairOfCells, List.cons.injEq, and_true]
    by_cases hx : validName x <;> by_cases hy : validName y <;> simp [hx, hy] <;> grind
  | [] | [_] | _ :: _ :: _ :: _ => simp [pairOfCells]

/-- The pinned pairs file: requiring and providing repository names. -/
def readPairs (text : String) : Except String (List (String × String)) := do
  (← table pairsHeader 2 text).mapM pairOfCells

theorem readPairs_eq_ok_iff {text : String} {ps : List (String × String)} :
    readPairs text = .ok ps ↔ text = render pairsHeader (ps.map fun p => [p.1, p.2]) ∧
      ps.Nodup ∧ ∀ p ∈ ps, validName p.1 = true ∧ validName p.2 = true := by
  constructor
  · intro h
    unfold readPairs at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i rows hrows
      obtain ⟨ht, hnd, -⟩ := (table_eq_ok_iff (by decide) (by decide)).1 hrows
      obtain ⟨hc, hv⟩ := mapM_ofCells (cells := fun p : String × String => [p.1, p.2])
        (P := fun p => validName p.1 = true ∧ validName p.2 = true)
        (fun cs a h => by
          obtain ⟨h1, h2, h3⟩ := pairOfCells_eq_ok_iff.1 h
          exact ⟨h1, h2, h3⟩) h
      subst hc
      refine ⟨ht, ?_, fun p hp => (hv p hp)⟩
      refine List.Nodup.of_map _ hnd
  · rintro ⟨ht, hnd, hv⟩
    have htab : table pairsHeader 2 text = .ok (ps.map fun p => [p.1, p.2]) := by
      refine (table_eq_ok_iff (by decide) (by decide)).2 ⟨ht, hnd.map (fun a b h => ?_), ?_⟩
      · simpa [Prod.ext_iff] using h
      · intro r hr
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
        have h1 := validName_clean (hv q hq).1
        have h2 := validName_clean (hv q hq).2
        refine ⟨rfl, ?_⟩
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        exacts [h1, h2]
    unfold readPairs
    simp only [bind, Except.bind, htab]
    exact mapM_cells fun a ha => pairOfCells_eq_ok_iff.2 ⟨rfl, hv a ha⟩

theorem splitOn_of_not_mem {sep : Char} : ∀ l : List Char, sep ∉ l → l.splitOn sep = [l]
  | [], _ => List.splitOn_nil _
  | c :: cs, h => by
    have hc : c ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    rw [List.splitOn_cons_eq_ite_modifyHead, splitOn_of_not_mem cs (fun hm => h (List.mem_cons_of_mem _ hm))]
    simp [hc]

theorem splitStr_append {sep : Char} {a b s : String} (hs : s.toList = [sep])
    (h : sep ∉ a.toList) : splitStr sep (a ++ s ++ b) = a :: splitStr sep b := by
  unfold splitStr
  rw [String.toList_append, String.toList_append, hs, List.append_assoc, List.singleton_append,
    List.splitOn_append_cons_self_of_not_mem h]
  simp [String.ofList_toList]

/-- Two pieces split at a tab: the line is the two joined by the tab, and the first has no tab. -/
theorem splitStr_two {l p q : String} (h : splitStr '\t' l = [p, q]) :
    l = p ++ "\t" ++ q ∧ '\t' ∉ p.toList := by
  refine ⟨?_, ?_⟩
  · have e := intercalate_splitStr l
    rw [h, String.intercalate_cons_cons, String.intercalate_singleton] at e
    simpa using e.symm
  · unfold splitStr at h
    have hm : p ∈ (l.toList.splitOn '\t').map String.ofList := by rw [h]; simp
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
    have := sep_not_mem_split '\t' l.toList x hx
    subst hxe
    simpa using this

/-! ## Pinned files: a corpus's pins joined to the repositories by URL -/

/-- A file of a corpus that sits in a repository of the run: its case, its repository row and its
path there. -/
structure Pinned where
  case : String
  repo : Repo
  path : String
  deriving DecidableEq, Repr

/-- The row of `repos` with the pin's URL, which must pin the same commit and licence. -/
def joinPin (repos : List Repo) (p : Pin) : Except String Pinned :=
  match repos.find? (·.url == p.repository) with
  | none => .error s!"case {p.case}: no repository row has the URL {p.repository}"
  | some r =>
    if r.commit != p.revision then
      .error s!"case {p.case}: {r.name} is pinned at {r.commit} and the corpus at {p.revision}"
    else if r.licence != p.licence then
      .error s!"case {p.case}: {r.name} has the licence {r.licence} and the corpus {p.licence}"
    else .ok ⟨p.case, r, p.path⟩

def pinJoin (repos : List Repo) (pins : List Pin) : Except String (List Pinned) :=
  pins.mapM (joinPin repos)

theorem joinPin_eq_ok_iff {repos : List Repo} {p : Pin} {q : Pinned} :
    joinPin repos p = .ok q ↔ repos.find? (·.url == p.repository) = some q.repo ∧
      q.repo.commit = p.revision ∧ q.repo.licence = p.licence ∧ q.case = p.case ∧
        q.path = p.path := by
  unfold joinPin
  split
  · rename_i h; simp [h]
  · rename_i r h
    rcases q with ⟨c, r', path⟩
    by_cases h1 : r.commit = p.revision <;> by_cases h2 : r.licence = p.licence <;>
      simp [h, h1, h2] <;> grind

theorem pinJoin_eq_ok_iff {repos : List Repo} {pins : List Pin} {qs : List Pinned} :
    pinJoin repos pins = .ok qs ↔ List.Forall₂ (fun p q => joinPin repos p = .ok q) pins qs := by
  unfold pinJoin
  induction pins generalizing qs with
  | nil =>
    cases qs <;> simp [List.mapM_nil, pure, Except.pure]
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure]
    cases hp : joinPin repos p with
    | error e =>
      cases qs with
      | nil => simp
      | cons q qs => simp [hp]
    | ok q' =>
      cases hps : ps.mapM (joinPin repos) with
      | error e =>
        cases qs with
        | nil => simp
        | cons q qs =>
          simp only [List.forall₂_cons, hp, Except.ok.injEq, reduceCtorEq, false_iff, not_and]
          intro hq hf
          have := ih.2 hf
          rw [hps] at this
          cases this
      | ok qs' =>
        cases qs with
        | nil => simp
        | cons q qs =>
          simp only [List.forall₂_cons, hp, Except.ok.injEq, List.cons.injEq]
          rw [← ih, hps, Except.ok.injEq]

end MitosRun
