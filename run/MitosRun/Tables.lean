module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Forall2
public import MitosTable
import all Init.Data.List.SplitOn.Basic

@[expose] public section

/-!
`run/MitosRun/Tables.lean`: `run/repos.tsv`, which the runner reads, and what the evaluation of a scan
reads, a corpus's `pins.tsv` and the pinned pairs file. Each reader checks that its rows render back to
its input, so its theorem says what it accepted, byte for byte.
-/

namespace MitosRun

open MitosTable

/-! ## Cells -/

def nameChar (c : Char) : Bool := (c.isAlphanum && c.toNat < 128) || c == '-' || c == '_'

/-- A repository name, which is also a folder name under the clones directory and a corpus case
name: `[A-Za-z0-9][A-Za-z0-9_-]*`, at most 64 characters, so `.`, `..`, `a/b` and `-x` are
refused. Every untrusted string report.md prints is one (`shown`). -/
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

/-! ## Rows of a corpus's `pins.tsv` (`docs/plugin-author.md`, The corpus format) -/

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

/-! `splitStr`, `table`, `render` and `table_eq_ok_iff` with its lemmas are `MitosTable`'s
(`core/MitosTable.lean`), the reader gate 7 (`MitosGate.Corpus`) reads the same tables with. -/

example : (table pairsHeader 2 "# requiring\tproviding\nweb\tsdk\n").toOption = some [["web", "sdk"]] := by decide
example : (table pairsHeader 2 "# requiring\tproviding\nweb\tsdk").toOption = none := by decide
example : (table pairsHeader 2 "# requiring\tproviding\nweb\tsdk\nweb\tsdk\n").toOption = none := by decide
example : (table pairsHeader 2 "# requiring\tproviding\n\n").toOption = none := by decide
example : (table pairsHeader 2 "# requiring\tproviding\nweb\tsdk\tx\n").toOption = none := by decide
example : (table pairsHeader 2 "# requiring\tproviding\n").toOption = some [] := by decide
example : (table pairsHeader 2 "#requiring\tproviding\n").toOption = none := by decide

/-- Each result of an `Except` `mapM` that succeeded is the result of one input. -/
theorem mem_of_mapM_ok {α β : Type} {f : α → Except String β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.1 (List.mapM_eq_ok_iff_forall₂.1 h)
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
  exact ⟨xs[i], List.getElem_mem _, hg i (hl ▸ hi) hi⟩

theorem mapM_ofCells {α : Type} {f : List String → Except String α} {cells : α → List String}
    {P : α → Prop} (hf : ∀ cs a, f cs = .ok a → cs = cells a ∧ P a)
    {rows : List (List String)} {as : List α} (h : rows.mapM f = .ok as) :
    rows = as.map cells ∧ ∀ a ∈ as, P a := by
  have h2 := (List.mapM_eq_ok_iff_forall₂.1 h).imp fun r a h => (hf r a h).1
  refine ⟨List.forall₂_eq_eq_eq ▸ List.forall₂_map_right_iff.2 h2, fun a ha => ?_⟩
  obtain ⟨r, -, hr⟩ := mem_of_mapM_ok h a ha
  exact (hf r a hr).2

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
    {as : List α} (h : ∀ a ∈ as, f (cells a) = .ok a) : (as.map cells).mapM f = .ok as :=
  List.mapM_eq_ok_iff_forall₂.2 (List.forall₂_map_left_iff.2 (List.forall₂_same.2 h))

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

/-- The header of a fetched fixture's `pins.tsv`, the table `eval/oracle/trace/fetch-pins.sh` reads,
such as `eval/oracle/testdata/upstream/GoMod/pins.tsv`. -/
def fetchedPinsHeader : String := "# repository\turl\tcommit\tpath\tblob\tlicence (SPDX)"

/-- A row of a fetched fixture as a pin, with its blob. Its repository column is the case, which is also
the folder of the fixture's `repos/` that holds the fetched file. -/
def Pin.ofFetched : List String → Except String (Pin × String)
  | [r, u, c, p, b, l] => do
    if !validOid b then throw s!"case {r}: `{b}` is not a 40-digit lowercase blob id"
    return (← Pin.ofCells [r, p, u, c, l], b)
  | cs => .error s!"{cs.length} cells, not 6"

theorem Pin.ofFetched_valid {cs : List String} {p : Pin × String} (h : Pin.ofFetched cs = .ok p) :
    p.1.Valid ∧ validOid p.2 = true := by
  unfold Pin.ofFetched at h
  split at h
  · rename_i r u c path b l
    by_cases hb : validOid b = true
    · cases hp : Pin.ofCells [r, path, u, c, l] with
      | error e => simp [hb, hp, bind, Except.bind] at h
      | ok q =>
        simp only [hb, hp, bind, Except.bind, pure, Except.pure, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Except.ok.injEq] at h
        subst h
        exact ⟨(Pin.ofCells_eq_ok_iff.1 hp).2, hb⟩
    · simp [hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · cases h

/-- A fetched fixture's `pins.tsv`: the pins of the designated files, each with its blob. -/
def readFetchedPins (text : String) : Except String (List (Pin × String)) := do
  (← table fetchedPinsHeader 6 text).mapM Pin.ofFetched

/-- Every pin of a fetched fixture that reads is valid: its case is a name, its path is not empty and its
blob is an object id. -/
theorem readFetchedPins_valid {text : String} {ps : List (Pin × String)}
    (h : readFetchedPins text = .ok ps) : ∀ p ∈ ps, p.1.Valid ∧ validOid p.2 = true := by
  unfold readFetchedPins at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · intro p hp
    obtain ⟨r, -, hr⟩ := mem_of_mapM_ok h p hp
    exact Pin.ofFetched_valid hr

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

/-- A file of a corpus that sits in a repository of the scan: its case, its repository row and its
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
