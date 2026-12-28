module

public import MitosGate.Accept
public import MitosGate.Base.Lookup
public import MitosGate.Base.Text
public import MitosGate.Sandbox
public import MitosGate.Util
public import MitosGate.Worker
public import MitosTable
import all Init.Data.List.SplitOn.Basic
import Batteries.Data.List.Lemmas

@[expose] public section

/-!
# Gate 7: the corpus

A model's corpus is its folder `Models/<M>/Corpus/`: `pins.tsv` names each case and the path it
has in its repository, `expected.tsv` lists the observations the real tool reports in each case, by
type and the text of each field, and `triage.tsv` lists the ones that the model is known to miss or
to add, each with its issue. `paths.tsv` lists paths, some of files no case holds, with the
class each must have. `cases/<case>` holds a case's bytes, and `licences/<case>/`
its licence files.

Gate 7 runs after gate 6, in the same judging directory. It reads the corpus from gate 0's copy of
the model files, builds the worker of `MitosGate.Worker` there against the judged build, asks the
model's `classify` about every pinned path and every path of `paths.tsv`, runs the plugin's compiled code on every case under the
worker policy, and compares the observations it emits with `expected.tsv` after the triage
lines. A corpus says nothing of a key or a scope: those follow from the type, and the model's golden
files, which gate 6 judges, say what they are.
-/

namespace MitosGate.Corpus

open Base.Text (splitStr)
open MitosTable (table tableMin render)
open Worker (Observed Status FileResult)
open MitosProtocol (PathClass)
open System (FilePath)

/-! ## Observations -/

/-- One line of a corpus, less its case: what gate 7 compares. It is an observation without its
spans, which `Anchored` binds to the texts. -/
structure Seen where
  type : String
  /-- Each field's name and text, in the order of the shape. -/
  fields : List (String × String)
  deriving DecidableEq, Repr

def seen (o : Observed) : Seen := ⟨o.type, o.fields.map fun f => (f.name, f.text)⟩

/-- A field as a cell. The name ends at the first `=`, so the text may hold more of them. -/
def fieldCell (f : String × String) : String := f.1 ++ "=" ++ f.2

def validName (s : String) : Bool := !s.isEmpty && !s.toList.contains '='

def parseField? (s : String) : Option (String × String) :=
  let n := s.toList.takeWhile (· != '=')
  match s.toList.dropWhile (· != '=') with
  | _ :: t => if n.isEmpty then none else some (String.ofList n, String.ofList t)
  | [] => none

theorem parseField?_eq_some_iff {s : String} {f : String × String} :
    parseField? s = some f ↔ s = fieldCell f ∧ validName f.1 = true := by
  obtain ⟨n', t'⟩ := f
  have hv : validName n' = true ↔ n'.toList ≠ [] ∧ '=' ∉ n'.toList := by
    simp [validName, String.toList_eq_nil_iff]
  rw [hv]
  constructor
  · intro h
    unfold parseField? at h
    split at h
    · rename_i c t heq
      dsimp only at h
      split at h
      · cases h
      · rename_i hn
        cases h
        have hc : c = '=' := by
          have := List.head?_dropWhile_not (p := (· != '=')) (l := s.toList)
          rw [heq] at this
          simpa using this
        subst hc
        refine ⟨String.toList_inj.mp ?_, by simpa using hn, ?_⟩
        · have := List.takeWhile_append_dropWhile (p := (· != '=')) (l := s.toList)
          rw [heq] at this
          simp [fieldCell, this]
        · intro hm
          rw [String.toList_ofList] at hm
          have := List.all_eq_true.1 (List.all_takeWhile (p := (· != '=')) (l := s.toList)) _ hm
          simp at this
    · cases h
  · rintro ⟨rfl, hn, hm⟩
    have h1 : ∀ c ∈ n'.toList, (c != '=') = true := fun c hc => by
      simpa using fun h : c = '=' => hm (h ▸ hc)
    have ht : (fieldCell (n', t')).toList = n'.toList ++ '=' :: t'.toList := by simp [fieldCell]
    unfold parseField?
    rw [ht, List.takeWhile_append_of_pos h1, List.dropWhile_append_of_pos h1]
    simp [hn]

def Seen.cells (o : Seen) : List String := o.type :: o.fields.map fieldCell

def Seen.Valid (o : Seen) : Prop :=
  o.type ≠ "" ∧ o.fields ≠ [] ∧ ∀ f ∈ o.fields, validName f.1 = true

def Seen.ofCells : List String → Except String Seen
  | t :: f :: fs =>
    if t.isEmpty then .error "the type is empty"
    else match (f :: fs).mapM parseField? with
      | none => .error s!"a field of {t} is not <name>=<text>"
      | some fields => .ok ⟨t, fields⟩
  | _ => .error "a type and at least one field are needed"

theorem Seen.ofCells_eq_ok_iff {cs : List String} {o : Seen} :
    Seen.ofCells cs = .ok o ↔ cs = o.cells ∧ o.Valid := by
  have key : ∀ {ls : List String} {fs : List (String × String)},
      ls.mapM parseField? = some fs ↔ ls = fs.map fieldCell ∧ ∀ f ∈ fs, validName f.1 = true := by
    intro ls
    induction ls with
    | nil => intro fs; cases fs <;> simp
    | cons l ls ih =>
      intro fs
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq, parseField?_eq_some_iff, ih]
      cases fs with
      | nil => simp
      | cons f fs => simp only [List.cons.injEq, List.map_cons, List.mem_cons, forall_eq_or_imp]
                     grind
  obtain ⟨t', fs'⟩ := o
  match cs with
  | [] => simp [Seen.ofCells, Seen.cells]
  | [t] =>
    simp only [Seen.ofCells, Seen.cells, Seen.Valid, reduceCtorEq, false_iff, List.cons.injEq]
    rintro ⟨⟨-, h⟩, -, h', -⟩
    exact h' (List.map_eq_nil_iff.1 h.symm)
  | t :: f :: fs =>
    by_cases ht : t = ""
    · simp only [Seen.ofCells, ht, Seen.cells, Seen.Valid, List.cons.injEq]
      simp; grind
    · cases hm : (f :: fs).mapM parseField? with
      | none =>
        have : ∀ h : f :: fs = fs'.map fieldCell, ¬ ∀ f ∈ fs', validName f.1 = true := fun h h' => by
          simp [key.2 ⟨h, h'⟩] at hm
        simp only [Seen.ofCells, String.isEmpty_iff, ht, ite_false, hm, reduceCtorEq, false_iff,
          Seen.cells, Seen.Valid, List.cons.injEq]
        rintro ⟨⟨-, h⟩, -, -, h'⟩
        exact this h h'
      | some fields =>
        have hf := key.1 hm
        simp only [Seen.ofCells, String.isEmpty_iff, ht, ite_false, hm, Except.ok.injEq,
          Seen.mk.injEq, Seen.cells, Seen.Valid, List.cons.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨rfl, hf.1⟩, ht, by rintro rfl; simp at hf, hf.2⟩
        · rintro ⟨⟨rfl, h⟩, -, -, h'⟩
          exact ⟨rfl, Option.some.inj (hm.symm.trans (key.2 ⟨h, h'⟩))⟩

def Seen.describe (o : Seen) : String := " ".intercalate o.cells

example : (Seen.ofCells ["go.requirement", "module=a", "version=v1=2"]).toOption =
    some ⟨"go.requirement", [("module", "a"), ("version", "v1=2")]⟩ := by decide
example : [["t"], ["", "a=b"], ["t", "a"], ["t", "=b"], []].all
    (fun cs => (Seen.ofCells cs).toOption.isNone) = true := by decide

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

/-- A path that `classify` judges. `Worker.runClassify` separates paths with NUL. -/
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
  obs : Seen
  deriving DecidableEq, Repr

def ExpectedRow.cells (r : ExpectedRow) : List String := r.case :: r.obs.cells

def ExpectedRow.Valid (r : ExpectedRow) : Prop := validCase r.case = true ∧ r.obs.Valid

def ExpectedRow.ofCells : List String → Except String ExpectedRow
  | [] => .error "0 cells"
  | c :: cs =>
    if !validCase c then .error s!"`{c}` is not a case name"
    else match Seen.ofCells cs with
      | .error why => .error s!"case {c}: {why}"
      | .ok obs => .ok ⟨c, obs⟩

theorem ExpectedRow.ofCells_eq_ok_iff {cs : List String} {r : ExpectedRow} :
    ExpectedRow.ofCells cs = .ok r ↔ cs = r.cells ∧ r.Valid := by
  rcases r with ⟨c', o'⟩
  match cs with
  | [] => simp [ExpectedRow.ofCells, ExpectedRow.cells]
  | c :: cs =>
    have key := Seen.ofCells_eq_ok_iff (cs := cs) (o := o')
    simp only [ExpectedRow.ofCells, ExpectedRow.cells, ExpectedRow.Valid, List.cons.injEq]
    by_cases hc : validCase c
    · cases ho : Seen.ofCells cs with
      | error e => simp only [ho, reduceCtorEq, false_iff] at key; simp [hc]; grind
      | ok o => simp only [ho, Except.ok.injEq] at key; simp [hc]; grind
    · simp [hc]; grind

structure TriageRow where
  case : String
  dir : Direction
  issue : String
  obs : Seen
  deriving DecidableEq, Repr

def TriageRow.cells (r : TriageRow) : List String :=
  r.case :: r.dir.text :: r.issue :: r.obs.cells

def TriageRow.Valid (r : TriageRow) : Prop :=
  validCase r.case = true ∧ validIssue r.issue = true ∧ r.obs.Valid

def TriageRow.ofCells : List String → Except String TriageRow
  | c :: d :: n :: cs =>
    if !validCase c then .error s!"`{c}` is not a case name"
    else match Direction.ofText? d, Seen.ofCells cs with
      | none, _ => .error s!"case {c}: `{d}` is neither missing nor extra"
      | _, .error why => .error s!"case {c}: {why}"
      | some dir, .ok obs =>
        if !validIssue n then .error s!"case {c}: `{n}` is not an issue number"
        else .ok ⟨c, dir, n, obs⟩
  | cs => .error s!"{cs.length} cells, not a case, a direction, an issue and an observation"

theorem TriageRow.ofCells_eq_ok_iff {cs : List String} {r : TriageRow} :
    TriageRow.ofCells cs = .ok r ↔ cs = r.cells ∧ r.Valid := by
  rcases r with ⟨c', dir', n', o'⟩
  match cs with
  | c :: d :: n :: cs =>
    have key := Seen.ofCells_eq_ok_iff (cs := cs) (o := o')
    simp only [TriageRow.ofCells, TriageRow.cells, TriageRow.Valid, List.cons.injEq]
    by_cases hc : validCase c
    · cases hd : Direction.ofText? d with
      | none =>
        have : d ≠ dir'.text := fun h => by simp [Direction.ofText?_eq_some_iff.mpr h] at hd
        simp [hc, this]
      | some dir =>
        have := Direction.ofText?_eq_some_iff.mp hd
        subst this
        have inj : dir.text = dir'.text ↔ dir = dir' := by
          cases dir <;> cases dir' <;> simp [Direction.text]
        rw [inj]
        cases ho : Seen.ofCells cs with
        | error e => simp only [ho, reduceCtorEq, false_iff] at key; simp [hc]; grind
        | ok o =>
          simp only [ho, Except.ok.injEq] at key
          by_cases hn : validIssue n <;> simp [hc, hn] <;> grind
    · simp [hc]; grind
  | [] | [_] | [_, _] => simp [TriageRow.ofCells, TriageRow.cells]

structure PathRow where
  path : String
  cls : PathClass
  deriving DecidableEq, Repr

def PathRow.cells (r : PathRow) : List String := [r.path, r.cls.tag]

def PathRow.ofCells : List String → Except String PathRow
  | [p, c] =>
    if !validPath p then .error s!"`{p}` is not a path"
    else match PathClass.ofTag? c with
      | none => .error s!"{p}: `{c}` is not a file class"
      | some cls => .ok ⟨p, cls⟩
  | cs => .error s!"{cs.length} cells, not 2"

theorem PathRow.ofCells_eq_ok_iff {cs : List String} {r : PathRow} :
    PathRow.ofCells cs = .ok r ↔ cs = r.cells ∧ validPath r.path = true := by
  rcases r with ⟨p', cls'⟩
  match cs with
  | [p, c] =>
    simp only [PathRow.ofCells, PathRow.cells, List.cons.injEq, and_true]
    by_cases hp : validPath p
    · cases hc : PathClass.ofTag? c with
      | none =>
        have : c ≠ cls'.tag := fun h => by simp [PathClass.ofTag?_eq_some_iff.mpr h] at hc
        simp [hp, this]
      | some cls =>
        have := PathClass.ofTag?_eq_some_iff.mp hc
        subst this
        have inj : cls.tag = cls'.tag ↔ cls = cls' :=
          ⟨fun h => by simpa [PathClass.ofTag?_tag] using congrArg PathClass.ofTag? h, (· ▸ rfl)⟩
        simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, Except.ok.injEq,
          PathRow.mk.injEq, inj]
        grind
    · simp [hp]; grind
  | [] | [_] | _ :: _ :: _ :: _ => simp [PathRow.ofCells, PathRow.cells]

/-! ## Tables -/

def pinsHeader : String := "# case\tpath\trepository\trevision\tlicence (SPDX)"
def expectedHeader : String := "# case\ttype\tfield=text..."
def pathsHeader : String := "# path\tclass"
def triageHeader : String := "# case\tmissing|extra\tissue\ttype\tfield=text..."

/-! The rows of a table file are `MitosTable`'s, the reader the runner shares
(`core/MitosTable.lean`). Its theorems `table_eq_ok_iff` and `tableMin_eq_ok_iff` say a file is read
as `rows` exactly when it is `render header rows`, with no row twice and every row `n` cells, or at
least `n`, free of tabs and newlines. An observation has a cell for each field, so its rows vary. -/

example : (tableMin expectedHeader 3 (expectedHeader ++ "\ndeps\ttoy\tname=left-pad\n")).toOption =
    some [["deps", "toy", "name=left-pad"]] := by decide
example : (tableMin expectedHeader 3 (expectedHeader ++ "\ndeps\ttoy\n")).toOption = none := by decide
example : (tableMin triageHeader 5 (triageHeader ++ "\n")).toOption = some [] := by decide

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
  ["pins.tsv", "expected.tsv", "triage.tsv", "paths.tsv", ".gitattributes"].contains r ||
    cases.any fun c => r == "cases/" ++ c || r == "licences/" ++ c ++ "/LICENSE" ||
      r == "licences/" ++ c ++ "/NOTICE"

structure Case where
  pin : Pin
  /-- `cases/<case>` as gate 0 read it, so its bytes are `text.toUTF8`. -/
  text : String
  expected : List Seen
  missing : List Seen
  extra : List Seen
  deriving Repr

def Case.of (pin : Pin) (text : String) (e : List ExpectedRow) (t : List TriageRow) : Case :=
  { pin, text,
    expected := (e.filter (·.case == pin.case)).map (·.obs)
    missing := ((t.filter fun r => r.case == pin.case && r.dir == .missing)).map (·.obs)
    extra := ((t.filter fun r => r.case == pin.case && r.dir == .extra)).map (·.obs) }

theorem Case.mem_expected {p : Pin} {s : String} {e : List ExpectedRow} {t : List TriageRow}
    {k : Seen} : k ∈ (Case.of p s e t).expected ↔ ⟨p.case, k⟩ ∈ e := by
  simp only [Case.of, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨r, ⟨hr, hc⟩, rfl⟩; cases r; simp_all
  · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem Case.mem_missing {p : Pin} {s : String} {e : List ExpectedRow} {t : List TriageRow}
    {k : Seen} : k ∈ (Case.of p s e t).missing ↔ ∃ n, ⟨p.case, .missing, n, k⟩ ∈ t := by
  simp only [Case.of, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r, ⟨hr, hc, hd⟩, rfl⟩; cases r; simp_all; exact ⟨_, hr⟩
  · rintro ⟨n, h⟩; exact ⟨_, ⟨h, rfl, rfl⟩, rfl⟩

theorem Case.mem_extra {p : Pin} {s : String} {e : List ExpectedRow} {t : List TriageRow}
    {k : Seen} : k ∈ (Case.of p s e t).extra ↔ ∃ n, ⟨p.case, .extra, n, k⟩ ∈ t := by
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
    (hf : ∀ a b, f a = .ok b → g b = a) {l : List α} {ys : List β}
    (h : l.mapM f = .ok ys) : ys.map g = l := by
  replace h := List.mapM_eq_ok_iff_forall₂.1 h
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hf _ _ hab, ih]

theorem mapM_ok_mem {ε α β : Type} {f : α → Except ε β} {l : List α} {ys : List β}
    (h : l.mapM f = .ok ys) : ∀ b ∈ ys, ∃ a ∈ l, f a = .ok b := by
  replace h := List.mapM_eq_ok_iff_forall₂.1 h
  induction h <;> grind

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
  let expected ← (← tableMin expectedHeader 3 (← getFile dir files "expected.tsv")).mapM
    ExpectedRow.ofCells
  let triage ← (← tableMin triageHeader 5 (← getFile dir files "triage.tsv")).mapM TriageRow.ofCells
  let names := pins.map (·.case)
  need (!names.isEmpty) s!"{dir}pins.tsv names no case"
  need (decide names.Nodup) s!"{dir}pins.tsv names a case twice"
  needAll files (allowed names ·.1) fun f => s!"{dir}{f.1}: a corpus holds no such file"
  needAll expected (names.contains ·.case) fun r =>
    s!"{dir}expected.tsv: case {r.case} is not pinned"
  needAll triage (names.contains ·.case) fun r => s!"{dir}triage.tsv: case {r.case} is not pinned"
  pins.mapM (caseOf dir files expected triage)

/-- The ok direction only: a refusal costs a false rejection, which the fixtures of `Suite.Corpus`
on every acme corpus and the `accept` lanes catch. -/
theorem read_ok {dir : String} {data : List (String × String)} {cs : List Case}
    (h : read dir data = .ok cs) :
    cs ≠ [] ∧ (cs.map (·.pin.case)).Nodup ∧
      (∃ s rows, (dir ++ "pins.tsv", s) ∈ data ∧ table pinsHeader 5 s = .ok rows ∧
        rows.mapM Pin.ofCells = .ok (cs.map (·.pin))) ∧
      (∀ r t, (dir ++ r, t) ∈ data → allowed (cs.map (·.pin.case)) r = true) ∧
      ∃ (e : List ExpectedRow) (t : List TriageRow),
        (∃ s rows, (dir ++ "expected.tsv", s) ∈ data ∧ tableMin expectedHeader 3 s = .ok rows ∧
          rows.mapM ExpectedRow.ofCells = .ok e) ∧
        (∃ s rows, (dir ++ "triage.tsv", s) ∈ data ∧ tableMin triageHeader 5 s = .ok rows ∧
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

/-- The rows of the corpus's `paths.tsv`. A corpus without the file, or with no row, is refused. -/
def readPaths (dir : String) (data : List (String × String)) : Except String (List PathRow) := do
  let rows ← (← table pathsHeader 2 (← getFile dir (under dir data) "paths.tsv")).mapM
    PathRow.ofCells
  need (!rows.isEmpty) s!"{dir}paths.tsv names no path"
  return rows

theorem readPaths_ok {dir : String} {data : List (String × String)} {rs : List PathRow}
    (h : readPaths dir data = .ok rs) :
    rs ≠ [] ∧ (∀ r ∈ rs, validPath r.path = true) ∧
      ∃ s rows, (dir ++ "paths.tsv", s) ∈ data ∧ table pathsHeader 2 s = .ok rows ∧
        rows.mapM PathRow.ofCells = .ok rs := by
  unfold readPaths at h
  simp only [bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨s, hs, rows, hrows, rs', hrs, u, hu, rfl⟩ := h
  refine ⟨?_, ?_, s, rows, getFile_ok hs, hrows, hrs⟩
  · rintro rfl
    simpa using need_ok hu
  · intro r hr
    obtain ⟨cells, -, hc⟩ := mapM_ok_mem hrs r hr
    exact (PathRow.ofCells_eq_ok_iff.mp hc).2

/-! ## The compare -/

inductive Finding where
  /-- In `expected.tsv`, not emitted, with no `missing` line. -/
  | missing (case : String) (k : Seen)
  /-- Emitted, not in `expected.tsv`, with no `extra` line. -/
  | extra (case : String) (k : Seen)
  /-- A triage line that is not used. -/
  | stale (case : String) (d : Direction) (k : Seen)
  deriving DecidableEq, Repr

def Finding.describe : Finding → String
  | .missing c k => s!"case {c}: missing {k.describe}: in expected.tsv, not emitted, no triage line"
  | .extra c k => s!"case {c}: extra {k.describe}: emitted, not in expected.tsv, no triage line"
  | .stale c d k => s!"case {c}: the triage line {d.text} {k.describe} explains no difference"

/-- What is wrong with the observations `A` that a worker emitted on case `c`, in the corpus's order. -/
def findings (c : Case) (A : List Seen) : List Finding :=
  (c.expected.filter fun k => k ∉ A ∧ k ∉ c.missing).map (.missing c.pin.case) ++
  (A.eraseDups.filter fun k => k ∉ c.expected ∧ k ∉ c.extra).map (.extra c.pin.case) ++
  (c.missing.filter fun k => ¬(k ∈ c.expected ∧ k ∉ A)).map (.stale c.pin.case .missing) ++
  (c.extra.filter fun k => ¬(k ∈ A ∧ k ∉ c.expected)).map (.stale c.pin.case .extra)

/-- The plan's sentence: the emitted set equals `expected.tsv` after the triage lines, and every
triage line is used. -/
theorem findings_eq_nil_iff {c : Case} {A : List Seen} :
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

theorem findings_eq_nil_of_no_triage {c : Case} {A : List Seen} (hm : c.missing = [])
    (hx : c.extra = []) : findings c A = [] ↔ ∀ k, k ∈ A ↔ k ∈ c.expected := by
  rw [findings_eq_nil_iff, hm, hx]
  simp

def Finding.Holds (c : Case) (A : List Seen) : Finding → Prop
  | .missing n k => n = c.pin.case ∧ k ∈ c.expected ∧ k ∉ A ∧ k ∉ c.missing
  | .extra n k => n = c.pin.case ∧ k ∈ A ∧ k ∉ c.expected ∧ k ∉ c.extra
  | .stale n .missing k => n = c.pin.case ∧ k ∈ c.missing ∧ ¬(k ∈ c.expected ∧ k ∉ A)
  | .stale n .extra k => n = c.pin.case ∧ k ∈ c.extra ∧ ¬(k ∈ A ∧ k ∉ c.expected)

theorem mem_findings {c : Case} {A : List Seen} {f : Finding} :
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
  deriving Repr

/-- `true` when the stop is the plugin's or the model's, so gate 7 judges it. -/
def Stop.judged : Stop → Bool
  | .ended (.refused _) => false
  | _ => true

def Stop.describe : Stop → String
  | .ended s => s!"the worker ended: {s.tag}"
  | .unread why => why

def emitted (text : String) (r : FileResult) : Except Stop (List Seen) :=
  match r.status with
  | .ok =>
    match Worker.readObservations text.toUTF8 r.marks.toList with
    | .error why => .error (.unread why)
    | .ok os => .ok (os.map seen)
  | s => .error (.ended s)

theorem emitted_eq_ok_iff {text : String} {r : FileResult} {ks : List Seen} :
    emitted text r = .ok ks ↔
      r.status = .ok ∧ ∃ os, Worker.readObservations text.toUTF8 r.marks.toList = .ok os ∧
        os.map seen = ks := by
  unfold emitted
  rcases r with ⟨s, marks⟩
  cases s <;> simp only [reduceCtorEq, false_and]
  simp only [true_and]
  cases h : Worker.readObservations text.toUTF8 marks.toList <;> simp

/-- The cases whose path the model does not read: excluded by its policy, or `other`. -/
def notRead (cases : List Case) (answers : List PathClass) : List Case :=
  (cases.zip answers).filterMap fun (c, a) => if a.isRead then none else some c

theorem notRead_eq_nil_iff {cases : List Case} {answers : List PathClass} :
    notRead cases answers = [] ↔ ∀ p ∈ cases.zip answers, p.2.isRead = true := by
  simp [notRead, List.filterMap_eq_nil_iff]

/-- The rows of `paths.tsv` whose class the model does not give, with the class it gives. -/
def misclassified (rows : List PathRow) (answers : List PathClass) : List (PathRow × PathClass) :=
  (rows.zip answers).filter fun (r, a) => a != r.cls

theorem misclassified_eq_nil_iff {rows : List PathRow} {answers : List PathClass}
    (h : answers.length = rows.length) :
    misclassified rows answers = [] ↔ answers = rows.map (·.cls) := by
  induction rows generalizing answers with
  | nil => simp_all [misclassified]
  | cons r rows ih =>
    cases answers with
    | nil => simp at h
    | cons a answers =>
      have := ih (answers := answers) (by simpa using h)
      by_cases ha : a = r.cls <;> simp_all [misclassified]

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

/-- An overlay reads the original IR tree and directs all writes into private tmpfs.
On older hosts we bind a writable, fully copied tree instead. -/
def irMounts (dir : FilePath) (irs : List (String × FilePath)) (overlay : Bool) : Array String :=
  irs.foldl (fun a (n, src) =>
    let dst := (dir / "packages" / n / ".lake" / "build" / "ir").toString
    if overlay then a ++ #["--overlay-src", src.toString, "--tmp-overlay", dst]
    else a ++ #["--bind", src.toString, dst]) #[]

/-- Keep the mounts under the read-only packages mount, before the read-only core mounts. -/
def buildArgv (dir : FilePath) (b : Builds) (irs : List (String × FilePath))
    (overlay := false) (options : Array String := #[]) : Array String :=
  let v := Accept.lakeArgv dir b Accept.lakeState #["build", "worker"] options
  v.extract 0 6 ++ irMounts dir irs overlay ++ v.extract 6 v.size

/-- Probe only the mounts with a trusted command. Neither an unsupported Bubblewrap flag
nor a kernel without unprivileged overlayfs should stop a build. Never retry judged code. -/
def canOverlay (dir : FilePath) (b : Builds) (irs : List (String × FilePath)) : IO Bool := do
  if (← IO.getEnv "MITOS_CHEAT_LAKE_CONFIG") != some "1" || irs.isEmpty then return false
  let args := #["--ro-bind", "/", "/", "--ro-bind", b.packages.toString,
                (dir / "packages").toString] ++ irMounts dir irs true ++
              #["--unshare-net", "--", "/bin/true"]
  return (← runOutput "bwrap" args dir).exitCode == 0

/-- Gate 7 needs private writable IR even for a library outside core's native build.
Only the cheat runner opts into copy-on-write. Both paths build and link a fresh worker. -/
def build (dir : FilePath) (b : Builds) : IO (Except String FilePath) := do
  let launch (irs : List (String × FilePath)) (overlay : Bool) : IO (Except String FilePath) := do
    let argv := #["--kill-after=10", toString Worker.buildSeconds, "bwrap"] ++
      buildArgv dir b irs overlay (← CoreBuild.lakeOptions)
    let r ← runOutput "timeout" argv dir
    if r.exitCode != 0 then return .error (Worker.failureText (r.stdout ++ r.stderr))
    return .ok (← IO.FS.realPath (dir / ".lake" / "build" / "bin" / "worker"))
  let sources ← packageIrs b.packages
  if ← canOverlay dir b sources then return ← launch sources true
  IO.FS.withTempDir fun scratch => do
    let mut copies := #[]
    for (n, ir) in sources do
      let copy := scratch / n
      let (code, out) ← run "cp" #["-a", "--", ir.toString, copy.toString]
      unless code == 0 do throw <| IO.userError s!"could not copy {ir}: {oneLine out}"
      copies := copies.push (n, copy)
    launch copies.toList false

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
  let rows ← match readPaths (corpusDir (Accept.modelModule i.models.model)) i.models.data.toList with
    | .ok rs => pure rs
    | .error why => do
      report .corpus false why
      throw (.corpus, .judged)
  let program ← buildWorker c i dir b
  let prog := program.toString
  let policy ← atGate .corpus (Worker.policyFor program Worker.defaultSeconds)
  if let rs@(_ :: _) ← atGate .corpus (Sandbox.refusals prog (Sandbox.argv policy prog #["run"])) then
    report .corpus false s!"no judgment: the sandbox refuses the worker: {Sandbox.Refusal.describe rs}"
    throw (.corpus, .noJudgment)
  let asked := cases.map (·.pin.path) ++ rows.map (·.path)
  match ← atGate .corpus (Worker.runClassify policy prog asked.toArray) with
  | .error why =>
    report .corpus false s!"the model's classify: {why}"
    throw (.corpus, .judged)
  | .ok answers =>
    let refused := notRead cases answers
    unless refused.isEmpty do
      let shown := (refused.take 5).map fun cs => s!"{cs.pin.case} ({cs.pin.path})"
      report .corpus false
        s!"the model does not read the path of {refused.length} case(s): {", ".intercalate shown}"
      throw (.corpus, .judged)
    let wrong := misclassified rows (answers.drop cases.length)
    unless wrong.isEmpty do
      let shown := (wrong.take 5).map fun (r, a) => s!"{r.path} is {a.tag}, not {r.cls.tag}"
      report .corpus false
        s!"the model's classify differs from paths.tsv on {wrong.length} path(s): {", ".intercalate shown}"
      throw (.corpus, .judged)
  let mut found : Array Finding := #[]
  let mut lines : Array String := #[]
  for cs in cases do
    let r ← atGate .corpus (Worker.runFile policy prog cs.text.toUTF8)
    match emitted cs.text r with
    | .error s =>
      report .corpus false s!"case {cs.pin.case}: {s.describe}"
      throw (.corpus, if s.judged then .judged else .noJudgment)
    | .ok ks =>
      found := found ++ (findings cs ks).toArray
      lines := lines.push s!"  case {cs.pin.case}: {r.marks.size} observation(s), {ks.eraseDups.length} distinct"
  unless found.isEmpty do
    report .corpus false s!"{found.size} finding(s)"
    for f in found.toList.take 50 do IO.println (ciLine s!"  {f.describe}")
    throw (.corpus, .judged)
  let rows := cases.foldl (· + ·.expected.length) 0
  let triaged := cases.foldl (fun n cs => n + cs.missing.length + cs.extra.length) 0
  report .corpus true (s!"{cases.length} case(s), {rows} row(s) in expected.tsv, " ++
    s!"{triaged} triage line(s), at most {Worker.defaultSeconds} s per case")
  for l in lines do IO.println (ciLine l)

end MitosGate.Corpus
