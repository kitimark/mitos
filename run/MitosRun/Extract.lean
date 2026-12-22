module

public import Mitos.Core.Obligations
public import MitosProtocol.Identifier
public import MitosProtocol.PathClass
public import MitosProtocol.PathList
public import Lean.Data.Json
public import Mitos.Core.Spec.Run
public import MitosRun.Tables
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic

@[expose] public section

/-!
`run/MitosRun/Extract.lean`: the runner's side of `mitos-gate extract` (P3-005's
protocol). The runner calls `select` on path lists and `run` on one or more independent
groups per list. Calls share the compiled worker cache. Every line they
print is read back against what was asked. A worker's marks pass the runner only when they are
what an `Anchored` extractor prints: no `binds`, each once, in file order, at most `maxMarks`, and
each of an emission that the plugin's model declares (`Mitos.Model.emits`).
-/

namespace MitosRun

open Lean (Json)
open Mitos
open MitosTable
open MitosProtocol (PathClass)

/-! ## Paths in chunks -/

/-- The most bytes of paths one call takes in its `--paths-from` list: 32 MiB, half the worker's
64 MiB input cap (`MitosGate.Worker.Caps`), since `extract select` hands the worker the same
paths, each followed by a NUL. -/
def listBudget : Nat := 32 * 1024 * 1024

/-- What one path costs in a list: its bytes and its NUL. -/
def listCost (s : String) : Nat := s.utf8ByteSize + 1

/-- The text of a `--paths-from` list: each path followed by a NUL, which no git path holds. -/
abbrev listText := MitosProtocol.PathList.encode

/-- The scheduler charges exactly the number of bytes the encoder writes. -/
theorem listText_size (paths : List String) :
    (listText paths).utf8ByteSize = (paths.map listCost).sum := by
  induction paths with
  | nil => simp [listText, MitosProtocol.PathList.encode]
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons]
    unfold listText MitosProtocol.PathList.encode at *
    rw [List.map_cons, String.join_cons, String.utf8ByteSize_append, ih, String.utf8ByteSize_append]
    rfl

def chunksAux {α : Type} (budget : Nat) (cost : α → Nat) : List α → List α → Nat → List (List α)
  | [], acc, _ => if acc.isEmpty then [] else [acc.reverse]
  | x :: xs, acc, used =>
    if !acc.isEmpty && budget < used + cost x then acc.reverse :: chunksAux budget cost xs [x] (cost x)
    else chunksAux budget cost xs (x :: acc) (used + cost x)

/-- `xs` cut, in order, into calls that each cost at most `budget`, or hold one item. -/
def chunks {α : Type} (budget : Nat) (cost : α → Nat) (xs : List α) : List (List α) :=
  chunksAux budget cost xs [] 0

theorem chunksAux_flatten {α : Type} (budget : Nat) (cost : α → Nat) :
    ∀ (xs acc : List α) (used : Nat),
      (chunksAux budget cost xs acc used).flatten = acc.reverse ++ xs
  | [], acc, used => by
    unfold chunksAux
    cases acc <;> simp
  | x :: xs, acc, used => by
    unfold chunksAux
    split
    · simp [chunksAux_flatten budget cost xs [x] (cost x)]
    · simp [chunksAux_flatten budget cost xs (x :: acc) (used + cost x)]

theorem chunks_flatten {α : Type} (budget : Nat) (cost : α → Nat) (xs : List α) :
    (chunks budget cost xs).flatten = xs := by
  simp [chunks, chunksAux_flatten]

theorem chunksAux_bound {α : Type} (budget : Nat) (cost : α → Nat) :
    ∀ (xs acc : List α) (used : Nat), used = (acc.map cost).sum →
      ((acc.map cost).sum ≤ budget ∨ acc.length ≤ 1) →
      ∀ c ∈ chunksAux budget cost xs acc used, c ≠ [] ∧ ((c.map cost).sum ≤ budget ∨ c.length = 1)
  | [], acc, used, _, hinv => by
    unfold chunksAux
    cases acc with
    | nil => simp
    | cons a as =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
      rintro c rfl
      refine ⟨by simp, ?_⟩
      rcases hinv with h | h
      · exact .inl (by simp only [List.map_reverse, List.sum_reverse]; exact h)
      · exact .inr (by simp at h ⊢; omega)
  | x :: xs, acc, used, hu, hinv => by
    unfold chunksAux
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hc
      intro c hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · refine ⟨by simpa using hc.1, ?_⟩
        rcases hinv with h | h
        · exact .inl (by simp only [List.map_reverse, List.sum_reverse]; exact h)
        · exact .inr (by
            have : acc.length ≠ 0 := by simpa using hc.1
            simp; omega)
      · exact chunksAux_bound budget cost xs [x] (cost x) (by simp) (.inr (by simp)) c hc'
    · rename_i hc
      refine chunksAux_bound budget cost xs (x :: acc) (used + cost x) (by simp [hu]; omega) ?_
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq, not_and, Nat.not_lt] at hc
      by_cases ha : acc = []
      · exact .inr (by simp [ha])
      · exact .inl (by simp only [List.map_cons, List.sum_cons]; have := hc ha; omega)

theorem chunks_bound {α : Type} (budget : Nat) (cost : α → Nat) (xs : List α) :
    ∀ c ∈ chunks budget cost xs, c ≠ [] ∧ ((c.map cost).sum ≤ budget ∨ c.length = 1) :=
  chunksAux_bound budget cost xs [] 0 rfl (.inr (by simp))

/-! ## `extract select` -/

/-- A path `extract select` can be asked about: its answer line, `<path><TAB><plugin><TAB><class>`,
names it unambiguously. -/
def askable (p : String) : Bool := !p.toList.contains '\t' && !p.toList.contains '\n'

theorem askable_iff {p : String} : askable p = true ↔ '\t' ∉ p.toList ∧ '\n' ∉ p.toList := by
  simp [askable]

/-- What a class says about a path, in core's words. -/
def fileClass : PathClass → FileClass
  | .source => .read .source
  | .test => .read .test
  | .example => .read .example
  | .generated => .read .generated
  | .vendored => .excluded .vendored
  | .testdata => .excluded .testdata
  | .ignored => .excluded .ignored
  | .other => .other

theorem fileClass_injective {a b : PathClass} (h : fileClass a = fileClass b) : a = b := by
  cases a <;> cases b <;> simp [fileClass] at h ⊢

theorem fileClass_isRead (c : PathClass) : (fileClass c).isRead = c.isRead := by
  cases c <;> rfl

/-- A path and the class that the model's policy gives it. -/
abbrev Pick := String × PathClass

def selectCell (plugin : String) (x : Pick) : String := x.1 ++ "\t" ++ (plugin ++ "\t" ++ x.2.tag)

def selectLine (plugin : String) (x : Pick) : String := selectCell plugin x ++ "\n"

/-- One line of `extract select`'s answer, read to the path and its class. -/
def selectCells (plugin : String) (l : String) : Except String Pick :=
  match splitStr '\t' l with
  | [p, q, t] =>
    if q != plugin then .error "a line names another plugin"
    else match PathClass.ofTag? t with
      | none | some .other => .error "a line gives no file class"
      | some c => .ok (p, c)
  | _ => .error "a line is not <path><TAB><plugin><TAB><class>"

/-- The paths of `asked` that `extract select --plugin <plugin> -- <asked>` printed, each with its
class. Accepted only when the output is exactly their lines, in the order asked, each at most
once. A line whose class is `other` is refused, since `select` prints no such path. The classes are
the answers of the model's compiled `classify`, and are trusted as far as its worker is. -/
def parseSelect (plugin : String) (asked : List String) (out : String) :
    Except String (List Pick) := do
  let sel ← ((splitStr '\n' out).dropLast).mapM (selectCells plugin)
  if String.join (sel.map (selectLine plugin)) != out then throw "the output does not read back"
  if !(sel.map Prod.fst).isSublist asked then
    throw "the output names a path it was not asked about, or twice"
  return sel

theorem parseSelect_eq_ok {plugin out : String} {asked : List String} {sel : List Pick}
    (h : parseSelect plugin asked out = .ok sel) :
    out = String.join (sel.map (selectLine plugin)) ∧ (sel.map Prod.fst).Sublist asked := by
  unfold parseSelect at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i sel' _
    split at h
    · cases h
    · rename_i hj
      split at h
      · cases h
      · rename_i hs
        cases h
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hj
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hs
        exact ⟨hj.symm, List.isSublist_iff_sublist.1 hs⟩

theorem tag_askable (c : PathClass) : askable c.tag = true := by cases c <;> decide

theorem selectCells_line {plugin : String} {x : Pick} (hp : askable x.1 = true)
    (hq : askable plugin = true) (hc : x.2 ≠ .other) :
    selectCells plugin (selectCell plugin x) = .ok x := by
  obtain ⟨p, c⟩ := x
  have h1 := askable_iff.1 hp
  have h2 := askable_iff.1 hq
  have h3 := askable_iff.1 (tag_askable c)
  unfold selectCells selectCell
  rw [splitStr_append rfl h1.1, splitStr_append rfl h2.1]
  unfold splitStr
  rw [List.splitOn_eq_singleton h3.1]
  simp only [List.map_cons, List.map_nil, String.ofList_toList, bne_self_eq_false,
    Bool.false_eq_true, ite_false, PathClass.ofTag?_tag]

theorem selectCells_eq_ok {plugin l : String} {x : Pick} (h : selectCells plugin l = .ok x) :
    l = selectCell plugin x ∧ '\t' ∉ x.1.toList ∧ x.2 ≠ .other := by
  unfold selectCells at h
  split at h
  · rename_i p q t hs
    split at h
    · cases h
    · rename_i hq
      have hq : q = plugin := by simpa using hq
      subst hq
      split at h
      · cases h
      · cases h
      · rename_i c hother hc
        cases h
        have e := intercalate_splitStr l
        rw [hs, String.intercalate_cons_cons, String.intercalate_cons_cons,
          String.intercalate_singleton] at e
        refine ⟨?_, ?_, hother⟩
        · rw [selectCell, ← PathClass.ofTag?_eq_some_iff.1 hc]
          simpa [String.append_assoc] using e.symm
        · unfold splitStr at hs
          have hm : p ∈ (l.toList.splitOn '\t').map String.ofList := by rw [hs]; simp
          obtain ⟨y, hy, hye⟩ := List.mem_map.1 hm
          have := sep_not_mem_split '\t' l.toList y hy
          subst hye
          simpa using this
  · cases h

theorem parseSelect_eq_ok_iff {plugin out : String} {asked : List String} {sel : List Pick}
    (hp : askable plugin = true) :
    parseSelect plugin asked out = .ok sel ↔ out = String.join (sel.map (selectLine plugin)) ∧
      (sel.map Prod.fst).Sublist asked ∧ ∀ x ∈ sel, askable x.1 = true ∧ x.2 ≠ .other := by
  constructor
  · intro h
    obtain ⟨hj, hsub⟩ := parseSelect_eq_ok h
    refine ⟨hj, hsub, ?_⟩
    unfold parseSelect at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i sel' hsel
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          intro x hxm
          obtain ⟨l, hl, hx⟩ := mem_of_mapM_ok hsel x hxm
          have hx' : selectCells plugin l = .ok x := hx
          obtain ⟨hle, htab, hother⟩ := selectCells_eq_ok hx'
          refine ⟨askable_iff.2 ⟨htab, ?_⟩, hother⟩
          have hdrop : l ∈ splitStr '\n' out := List.dropLast_subset _ hl
          unfold splitStr at hdrop
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hdrop
          have hn : '\n' ∉ (String.ofList q).toList := by
            simpa using sep_not_mem_split '\n' out.toList q hq
          intro hm
          apply hn
          rw [hle, selectCell]
          simp only [String.toList_append, List.mem_append]
          exact Or.inl (Or.inl hm)
  · rintro ⟨hj, hsub, hall⟩
    have hline : ∀ l ∈ sel.map (fun x => (selectCell plugin x).toList), '\n' ∉ l := by
      intro l hl
      obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hl
      have h1 := askable_iff.1 (hall x hxm).1
      have h2 := askable_iff.1 hp
      have h3 := askable_iff.1 (tag_askable x.2)
      simp only [selectCell, String.toList_append, List.mem_append, not_or]
      exact ⟨⟨h1.2, by decide⟩, ⟨h2.2, by decide⟩, h3.2⟩
    have hsplit : splitStr '\n' out = sel.map (selectCell plugin) ++ [""] := by
      unfold splitStr
      have : out.toList = ((sel.map fun x => (selectCell plugin x).toList).flatMap (· ++ ['\n'])) := by
        rw [hj]
        simp [String.toList_join, List.flatMap_map, selectLine]
      rw [this, splitOn_terminated hline]
      simp [Function.comp_def, String.ofList_toList]
    have hdrop : (splitStr '\n' out).dropLast = sel.map (selectCell plugin) := by
      rw [hsplit]; simp
    have hm : (sel.map (selectCell plugin)).mapM (selectCells plugin) = .ok sel :=
      mapM_cells (cells := selectCell plugin) fun x hxm =>
        selectCells_line (hall x hxm).1 hp (hall x hxm).2
    have h1 : (String.join (sel.map (selectLine plugin)) != out) = false := by simpa using hj.symm
    have h2 : (!(sel.map Prod.fst).isSublist asked) = false := by
      simpa using List.isSublist_iff_sublist.2 hsub
    unfold parseSelect
    simp only [bind, Except.bind, pure, Except.pure, hdrop, hm]
    simp [h1, h2]

/-! ## Marks, as the worker prints them -/

/-- A scope's tag, as `WorkerMain.markJson` prints it. -/
def _root_.Mitos.Scope.tag : Scope → String
  | .runtime => "runtime" | .dev => "dev" | .test => "test" | .build => "build"

/-- The tag table of `Scope`: one entry per constructor, which `Scope.table_complete` checks. -/
def _root_.Mitos.Scope.table : List (String × Scope) :=
  [("runtime", .runtime), ("dev", .dev), ("test", .test), ("build", .build)]

theorem _root_.Mitos.Scope.table_complete (x : Scope) : (x.tag, x) ∈ Scope.table := by
  cases x <;> simp [Scope.tag, Scope.table]

theorem _root_.Mitos.Scope.table_nodup_keys : (Scope.table.map (·.1)).Nodup := by
  simp [Scope.table]

def _root_.Mitos.Scope.ofTag (s : String) : Option Scope := (Scope.table.find? (·.1 == s)).map (·.2)

theorem _root_.Mitos.Scope.ofTag_eq_some_iff {s : String} {x : Scope} :
    Scope.ofTag s = some x ↔ (s, x) ∈ Scope.table := by
  unfold Scope.ofTag Scope.table
  by_cases h1 : s = "runtime" <;> by_cases h2 : s = "dev" <;> by_cases h3 : s = "test" <;>
    by_cases h4 : s = "build" <;> cases x <;> simp_all <;> grind

theorem _root_.Mitos.Scope.ofTag_tag (x : Scope) : Scope.ofTag x.tag = some x :=
  Scope.ofTag_eq_some_iff.2 (Scope.table_complete x)

/-- A fact kind's tag: `binds` carries a target on top of its tag. -/
def _root_.Mitos.FactKind.tag : FactKind → String
  | .provides => "provides" | .requires => "requires" | .binds _ => "binds"

/-- The kinds that carry no target. -/
def _root_.Mitos.FactKind.table : List (String × FactKind) := [("provides", .provides), ("requires", .requires)]

theorem _root_.Mitos.FactKind.table_complete (x : FactKind) (h : ∀ t, x ≠ .binds t) : (x.tag, x) ∈ FactKind.table := by
  cases x with
  | provides => simp [FactKind.tag, FactKind.table]
  | requires => simp [FactKind.tag, FactKind.table]
  | binds t => exact absurd rfl (h t)

theorem _root_.Mitos.FactKind.table_nodup_keys : (FactKind.table.map (·.1)).Nodup := by
  simp [FactKind.table]

def _root_.Mitos.FactKind.ofTag (s : String) : Option FactKind := (FactKind.table.find? (·.1 == s)).map (·.2)

theorem _root_.Mitos.FactKind.ofTag_eq_some_iff {s : String} {x : FactKind} :
    FactKind.ofTag s = some x ↔ (s, x) ∈ FactKind.table := by
  unfold FactKind.ofTag FactKind.table
  by_cases h1 : s = "provides" <;> by_cases h2 : s = "requires" <;> cases x <;> simp_all <;> grind

/-- A mark as `WorkerMain.markJson` (`gate/MitosGate/Worker.lean`, `source`) prints it. -/
def markJson (m : Run.Mark) : Json :=
  let extra : List (String × Json) := match m.kind with
    | .binds t => [("target", Json.mkObj [("kind", Lean.toJson t.kind), ("key", Lean.toJson t.key)])]
    | _ => []
  Json.mkObj ([("kind", Lean.toJson m.kind.tag), ("identKind", Lean.toJson m.identKind),
    ("start", Lean.toJson m.span.start), ("len", Lean.toJson m.span.len),
    ("scope", Lean.toJson m.scope.tag)] ++ extra)

/-- What a mark's `target` field says of its kind: for a `binds` mark the target, for the other
kinds nothing (the field is absent or null). -/
def KindRead (fk : FactKind) (t : Except String Json) : Prop :=
  match fk with
  | .binds x => ∃ tj, t = .ok tj ∧ tj.getObjValAs? String "kind" = .ok x.kind ∧
      tj.getObjValAs? String "key" = .ok x.key
  | _ => t = .ok .null ∨ ∃ e, t = .error e

def _root_.Mitos.Run.Mark.TargetRead (j : Json) (m : Run.Mark) : Prop :=
  KindRead m.kind (j.getObjVal? "target")

/-- The `kind` and `key` of a `binds` mark's target. -/
def readTarget (t : Json) : Except String Identity := do
  let kd ← t.getObjValAs? String "kind"
  let v ← t.getObjValAs? String "key"
  pure ⟨kd, v⟩

theorem readTarget_eq_ok_iff {t : Json} {x : Identity} :
    readTarget t = .ok x ↔ t.getObjValAs? String "kind" = .ok x.kind ∧
      t.getObjValAs? String "key" = .ok x.key := by
  obtain ⟨kd, v⟩ := x
  unfold readTarget
  cases h1 : t.getObjValAs? String "kind" <;> cases h2 : t.getObjValAs? String "key" <;>
    simp [bind, Except.bind, pure, Except.pure]

/-- A kind that carries no target, from its tag. -/
def plainKind (k : String) : Except String FactKind :=
  match FactKind.ofTag k with
  | some fk => pure fk
  | none => throw "unknown kind"

theorem plainKind_eq_ok_iff {k : String} {fk : FactKind} :
    plainKind k = .ok fk ↔ (k, fk) ∈ FactKind.table := by
  unfold plainKind
  cases h : FactKind.ofTag k with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro hm
    have := FactKind.ofTag_eq_some_iff.2 hm
    simp_all
  | some y =>
    simp only [pure, Except.pure, Except.ok.injEq]
    rw [FactKind.ofTag_eq_some_iff] at h
    constructor
    · rintro rfl; exact h
    · intro hm
      simp only [FactKind.table, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm h
      grind

/-- A mark's kind from its tag and its `target` field. -/
def parseKind (k : String) (target : Except String Json) : Except String FactKind :=
  if k == "binds" then
    match target with
    | .ok t => match readTarget t with
      | .ok x => .ok (.binds x)
      | .error e => .error e
    | .error _ => throw "a binds mark has no target"
  else
    match target with
    | .ok .null | .error _ => plainKind k
    | .ok _ => throw "a mark that is not binds has a target"

theorem parseKind_eq_ok_iff {k : String} {t : Except String Json} {fk : FactKind} :
    parseKind k t = .ok fk ↔ k = fk.tag ∧ KindRead fk t := by
  unfold parseKind
  by_cases hk : (k == "binds") = true
  · have hk' : k = "binds" := by simpa using hk
    subst hk'
    simp only [hk, ↓reduceIte]
    cases t with
    | error e => cases fk <;> simp [_root_.Mitos.FactKind.tag, KindRead]
    | ok tj =>
      cases fk with
      | provides =>
        simp only [_root_.Mitos.FactKind.tag, KindRead]
        cases hr : readTarget tj <;> simp
      | requires =>
        simp only [_root_.Mitos.FactKind.tag, KindRead]
        cases hr : readTarget tj <;> simp
      | binds x =>
        simp only [_root_.Mitos.FactKind.tag, KindRead, true_and, Except.ok.injEq, exists_eq_left']
        cases hr : readTarget tj with
        | error e =>
          simp only [reduceCtorEq, false_iff]
          intro ⟨h1, h2⟩
          have := readTarget_eq_ok_iff.2 ⟨h1, h2⟩
          simp_all
        | ok y =>
          have := readTarget_eq_ok_iff.1 hr
          simp only [Except.ok.injEq, FactKind.binds.injEq]
          constructor
          · rintro rfl; exact this
          · intro ⟨h1, h2⟩
            obtain ⟨y1, y2⟩ := y
            obtain ⟨x1, x2⟩ := x
            simp_all
  · have hk' : ¬ k = "binds" := by simpa using hk
    simp only [hk, Bool.false_eq_true, ↓reduceIte]
    cases t with
    | error e =>
      cases fk with
      | provides => simp [plainKind_eq_ok_iff, _root_.Mitos.FactKind.tag, KindRead, FactKind.table]
      | requires => simp [plainKind_eq_ok_iff, _root_.Mitos.FactKind.tag, KindRead, FactKind.table]
      | binds x => simp [plainKind_eq_ok_iff, FactKind.table, _root_.Mitos.FactKind.tag, KindRead, hk']
    | ok tj =>
      cases tj <;> cases fk <;>
        simp [plainKind_eq_ok_iff, _root_.Mitos.FactKind.tag, KindRead, FactKind.table, hk']

/-- One mark: the closed grammar of `MitosGate.Worker.Mark.parse`, read into core's `Run.Mark`. Each
tag is read through its table. -/
def parseMark (j : Json) : Except String Run.Mark := do
  let kindTag ← j.getObjValAs? String "kind"
  let identKind ← j.getObjValAs? String "identKind"
  let start ← j.getObjValAs? Nat "start"
  let len ← j.getObjValAs? Nat "len"
  let tag ← j.getObjValAs? String "scope"
  let some scope := Scope.ofTag tag | throw "unknown scope"
  let kind ← parseKind kindTag (j.getObjVal? "target")
  return { kind, identKind, span := ⟨start, len⟩, scope }

/-- The runner reads what the worker writes. -/
theorem bind_ok {α β : Type} (a : α) (f : α → Except String β) : (Except.ok a >>= f) = f a := rfl

theorem parseMark_markJson (m : Run.Mark) : parseMark (markJson m) = .ok m := by
  obtain ⟨kind, ik, ⟨st, ln⟩, sc⟩ := m
  have hsc := Scope.ofTag_tag sc
  cases kind with
  | provides =>
    have g1 : (markJson ⟨.provides, ik, ⟨st, ln⟩, sc⟩).getObjValAs? String "kind" = .ok "provides" := rfl
    have g2 : (markJson ⟨.provides, ik, ⟨st, ln⟩, sc⟩).getObjValAs? String "identKind" = .ok ik := rfl
    have g3 : (markJson ⟨.provides, ik, ⟨st, ln⟩, sc⟩).getObjValAs? Nat "start" = .ok st := rfl
    have g4 : (markJson ⟨.provides, ik, ⟨st, ln⟩, sc⟩).getObjValAs? Nat "len" = .ok ln := rfl
    have g5 : (markJson ⟨.provides, ik, ⟨st, ln⟩, sc⟩).getObjValAs? String "scope" =
      .ok sc.tag := rfl
    obtain ⟨e, g6⟩ : ∃ e, (markJson ⟨.provides, ik, ⟨st, ln⟩, sc⟩).getObjVal? "target" = .error e :=
      ⟨_, rfl⟩
    simp only [parseMark, parseKind, g1, g2, g3, g4, g5, g6, hsc, bind_ok]
    rfl
  | requires =>
    have g1 : (markJson ⟨.requires, ik, ⟨st, ln⟩, sc⟩).getObjValAs? String "kind" = .ok "requires" := rfl
    have g2 : (markJson ⟨.requires, ik, ⟨st, ln⟩, sc⟩).getObjValAs? String "identKind" = .ok ik := rfl
    have g3 : (markJson ⟨.requires, ik, ⟨st, ln⟩, sc⟩).getObjValAs? Nat "start" = .ok st := rfl
    have g4 : (markJson ⟨.requires, ik, ⟨st, ln⟩, sc⟩).getObjValAs? Nat "len" = .ok ln := rfl
    have g5 : (markJson ⟨.requires, ik, ⟨st, ln⟩, sc⟩).getObjValAs? String "scope" =
      .ok sc.tag := rfl
    obtain ⟨e, g6⟩ : ∃ e, (markJson ⟨.requires, ik, ⟨st, ln⟩, sc⟩).getObjVal? "target" = .error e :=
      ⟨_, rfl⟩
    simp only [parseMark, parseKind, g1, g2, g3, g4, g5, g6, hsc, bind_ok]
    rfl
  | binds t =>
    obtain ⟨k, v⟩ := t
    have g1 : (markJson ⟨.binds ⟨k, v⟩, ik, ⟨st, ln⟩, sc⟩).getObjValAs? String "kind" = .ok "binds" := rfl
    have g2 : (markJson ⟨.binds ⟨k, v⟩, ik, ⟨st, ln⟩, sc⟩).getObjValAs? String "identKind" = .ok ik := rfl
    have g3 : (markJson ⟨.binds ⟨k, v⟩, ik, ⟨st, ln⟩, sc⟩).getObjValAs? Nat "start" = .ok st := rfl
    have g4 : (markJson ⟨.binds ⟨k, v⟩, ik, ⟨st, ln⟩, sc⟩).getObjValAs? Nat "len" = .ok ln := rfl
    have g5 : (markJson ⟨.binds ⟨k, v⟩, ik, ⟨st, ln⟩, sc⟩).getObjValAs? String "scope" =
      .ok sc.tag := rfl
    have g6 : (markJson ⟨.binds ⟨k, v⟩, ik, ⟨st, ln⟩, sc⟩).getObjVal? "target" =
        .ok (Json.mkObj [("kind", Lean.toJson k), ("key", Lean.toJson v)]) := rfl
    have g7 : readTarget (Json.mkObj [("kind", Lean.toJson k), ("key", Lean.toJson v)]) =
      .ok ⟨k, v⟩ := rfl
    simp only [parseMark, parseKind, g1, g2, g3, g4, g5, g6, g7, hsc, bind_ok]
    rfl

theorem parseMark_eq_ok_iff {j : Json} {m : Run.Mark} :
    parseMark j = .ok m ↔ j.getObjValAs? String "kind" = .ok m.kind.tag ∧
      j.getObjValAs? String "identKind" = .ok m.identKind ∧
      j.getObjValAs? Nat "start" = .ok m.span.start ∧ j.getObjValAs? Nat "len" = .ok m.span.len ∧
      j.getObjValAs? String "scope" = .ok m.scope.tag ∧ m.TargetRead j := by
  obtain ⟨kind, ik, ⟨st, ln⟩, sc⟩ := m
  unfold parseMark
  simp only [Run.Mark.TargetRead]
  cases h1 : j.getObjValAs? String "kind" with
  | error e => simp [bind, Except.bind]
  | ok kt =>
  cases h2 : j.getObjValAs? String "identKind" with
  | error e => simp [bind, Except.bind]
  | ok ik' =>
  cases h3 : j.getObjValAs? Nat "start" with
  | error e => simp [bind, Except.bind]
  | ok st' =>
  cases h4 : j.getObjValAs? Nat "len" with
  | error e => simp [bind, Except.bind]
  | ok ln' =>
  cases h5 : j.getObjValAs? String "scope" with
  | error e => simp [bind, Except.bind]
  | ok tag =>
  cases hs : Scope.ofTag tag with
  | none =>
    have : ¬ (tag = sc.tag) := fun h => by
      have := Scope.ofTag_tag sc
      rw [← h, hs] at this; cases this
    simp [bind, Except.bind, hs, this]
  | some sc' =>
    have hsc : (tag, sc') ∈ Scope.table := Scope.ofTag_eq_some_iff.1 hs
    cases hk : parseKind kt (j.getObjVal? "target") with
    | error e =>
      simp only [bind, Except.bind, hs, hk]
      simp only [reduceCtorEq, false_iff, not_and]
      intro h1' _ _ _ h5' hr
      have := parseKind_eq_ok_iff.2 ⟨Except.ok.inj h1', hr⟩
      rw [hk] at this; cases this
    | ok fk =>
      simp only [bind, Except.bind, hs, hk, pure, Except.pure, Except.ok.injEq, Run.Mark.mk.injEq,
        Span.mk.injEq]
      have hk' := parseKind_eq_ok_iff.1 hk
      constructor
      · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
        refine ⟨hk'.1, rfl, rfl, rfl, ?_, hk'.2⟩
        have := Scope.ofTag_eq_some_iff.1 hs
        revert this
        cases sc' <;> simp [Scope.table, Scope.tag]
      · rintro ⟨h1', h2', h3', h4', h5', hr⟩
        have e1 : kt = kind.tag := h1'
        have e2 : ik' = ik := h2'
        have e3 : st' = st := h3'
        have e4 : ln' = ln := h4'
        have e5 : tag = sc.tag := h5'
        have hk2 : fk = kind := by
          have := parseKind_eq_ok_iff.2 ⟨e1, hr⟩
          rw [hk] at this; exact Except.ok.inj this
        have hs2 : sc' = sc := by
          have := Scope.ofTag_tag sc
          rw [← e5, hs] at this; exact Option.some.inj this
        exact ⟨hk2, e2, ⟨e3, e4⟩, hs2⟩

/-! ## `extract emits` -/

/-- What a mark says besides its span: the emission of the fact it stands for. -/
def _root_.Mitos.Run.Mark.emission (m : Run.Mark) : Emission := ⟨m.kind, m.identKind, m.scope⟩

/-- An emission as `extract emits` prints it: a mark of the empty span at 0. -/
def emissionMark (e : Emission) : Run.Mark :=
  { kind := e.kind, identKind := e.identKind, span := ⟨0, 0⟩, scope := e.scope }

/-- One line of a protocol answer, read as a mark. -/
def parseMarkLine (l : String) : Except String Run.Mark := do parseMark (← Json.parse l)

/-- The emissions a model declares, from `extract emits`' lines. An adequate model holds a fact, so
an empty declaration is refused. -/
def parseEmits (out : String) : Except String (List Emission) := do
  let lines := splitStr '\n' out
  if lines.getLast? != some "" then throw "the output does not end in a newline"
  let ms ← lines.dropLast.mapM parseMarkLine
  if ms.isEmpty then throw "the model declares nothing"
  if ms != ms.map (emissionMark ·.emission) then throw "a line is not a declaration"
  return ms.map (·.emission)

theorem parseEmits_eq_ok_iff {out : String} {es : List Emission} :
    parseEmits out = .ok es ↔ (splitStr '\n' out).getLast? = some "" ∧ es ≠ [] ∧
      (splitStr '\n' out).dropLast.mapM parseMarkLine = .ok (es.map emissionMark) := by
  have back : ∀ es : List Emission, (es.map emissionMark).map (·.emission) = es := fun es => by
    simp [Function.comp_def, emissionMark, Run.Mark.emission]
  unfold parseEmits
  by_cases hl : (splitStr '\n' out).getLast? = some ""
  · cases hm : (splitStr '\n' out).dropLast.mapM parseMarkLine with
    | error e => simp [hl, hm, bind, Except.bind]
    | ok ms =>
      simp only [hl, hm, bind, Except.bind, pure, Except.pure, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, true_and, Except.ok.injEq]
      by_cases he : ms = []
      · subst he
        cases es <;> simp [throw, throwThe, MonadExceptOf.throw]
      · by_cases hs : ms = ms.map (emissionMark ·.emission)
        · have hb : (ms != ms.map (emissionMark ·.emission)) = false := by simpa using hs
          simp only [List.isEmpty_iff, he, hb, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
          constructor
          · rintro rfl
            exact ⟨by simpa using he, by rw [List.map_map]; exact hs⟩
          · rintro ⟨-, rfl⟩
            exact back es
        · have hb : (ms != ms.map (emissionMark ·.emission)) = true := by simpa using hs
          simp only [List.isEmpty_iff, he, hb, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
            reduceCtorEq, false_iff, not_and]
          rintro - rfl
          apply hs
          simp [Function.comp_def, emissionMark, Run.Mark.emission]
  · simp [hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-! ## `extract run` -/

/-- One line of `extract run`: the file it names, its status, its marks. -/
structure Ran where
  file : String
  status : String
  marks : List Run.Mark
  deriving Repr

def parseRan (j : Json) : Except String Ran := do
  let file ← j.getObjValAs? String "file"
  let status ← j.getObjValAs? String "status"
  let marks ← (← (← j.getObjVal? "marks").getArr?).toList.mapM parseMark
  if status != "ok" && !marks.isEmpty then throw s!"{file}: a status of {status} with marks"
  return { file, status, marks }

/-- The lines of `extract run ... -- <files>`: one per file, naming the files in the order given. -/
def parseRun (files : List String) (out : String) : Except String (List Ran) := do
  let lines := splitStr '\n' out
  if lines.getLast? != some "" then throw "the output does not end in a newline"
  let rans ← lines.dropLast.mapM fun l => do parseRan (← Json.parse l)
  if rans.map (·.file) != files then throw "the lines do not name the files given, in order"
  return rans

theorem parseRun_files {files : List String} {out : String} {rans : List Ran}
    (h : parseRun files out = .ok rans) : rans.map (·.file) = files := by
  unfold parseRun at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i rs _
      split at h
      · cases h
      · rename_i hf
        cases h
        simpa using hf

/-! ## What the runner takes from a worker -/

/-- Why the marks of one file are refused, the file with them. -/
inductive MarksProblem where
  /-- More marks than `maxMarks`: admitting costs O(marks × file size). -/
  | tooMany (n : Nat)
  /-- A `binds` mark, whose target crosses as text (plan, Deferred: anchoring of a binds target);
  gate 7 stops on one too. -/
  | binds
  /-- A mark of an emission, such as an identity kind, that the plugin's model does not declare. -/
  | undeclared (e : Emission)
  /-- A mark printed twice, which would give two facts, with two ids, for one place. -/
  | repeated
  /-- A mark that starts before the one printed before it. -/
  | outOfOrder
  deriving DecidableEq, Repr

/-- The most marks one file may give. -/
def maxMarks : Nat := 10000

def isBinds (m : Run.Mark) : Bool :=
  match m.kind with
  | .binds _ => true
  | _ => false

/-- The first emission among `ms` that is not one of `emits`. -/
def undeclared (emits : List Emission) (ms : List Run.Mark) : Option Emission :=
  (ms.map (·.emission)).find? (!emits.contains ·)

theorem undeclared_eq_none_iff {emits : List Emission} {ms : List Run.Mark} :
    undeclared emits ms = none ↔ ∀ m ∈ ms, m.emission ∈ emits := by
  simp [undeclared]

def marksProblem (emits : List Emission) (ms : List Run.Mark) : Option MarksProblem :=
  if maxMarks < ms.length then some (.tooMany ms.length)
  else if ms.any isBinds then some .binds
  else if let some e := undeclared emits ms then some (.undeclared e)
  else if !decide ms.Nodup then some .repeated
  else if !decide (ms.Pairwise fun a b => a.span.start ≤ b.span.start) then some .outOfOrder
  else none

theorem marksProblem_eq_none_iff {emits : List Emission} {ms : List Run.Mark} :
    marksProblem emits ms = none ↔ ms.length ≤ maxMarks ∧ (∀ m ∈ ms, ∀ t, m.kind ≠ .binds t) ∧
      (∀ m ∈ ms, m.emission ∈ emits) ∧ ms.Nodup ∧
      ms.Pairwise (fun a b => a.span.start ≤ b.span.start) := by
  have hb : ms.any isBinds = true ↔ ∃ m ∈ ms, ∃ t, m.kind = .binds t := by
    simp only [List.any_eq_true, isBinds]
    refine exists_congr fun m => and_congr_right fun _ => ?_
    cases m.kind <;> simp
  unfold marksProblem
  by_cases h1 : maxMarks < ms.length
  · simp only [h1, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro h; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ms.any isBinds = true
    · simp only [h2, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _ h
      obtain ⟨m, hm, t, ht⟩ := hb.1 h2
      exact absurd ht (h m hm t)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have h2' : ∀ m ∈ ms, ∀ t, m.kind ≠ .binds t := fun m hm t ht => h2 (hb.2 ⟨m, hm, t, ht⟩)
      rw [← undeclared_eq_none_iff]
      cases h5 : undeclared emits ms with
      | some e => simp
      | none =>
        by_cases h3 : ms.Nodup
        · simp only [h3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : ms.Pairwise (fun a b => a.span.start ≤ b.span.start)
          · simp only [h4, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [true_iff, and_true]
            exact ⟨by omega, h2'⟩
          · simp [h4]
        · simp [h3]

/-- The mark of a fact: all of it but the key. -/
def markOf (f : Fact) : Run.Mark :=
  { kind := f.kind, identKind := f.ident.kind, span := f.span, scope := f.scope }

theorem markOf_emission (f : Fact) : (markOf f).emission = f.emission := rfl

/-- What an accepted plugin's kernel term prints passes the runner, when it prints no `binds` and
at most `maxMarks` facts, each of a declared emission (`accepted_marks_pass`): `Anchored` makes its
facts each once and in file order, and a fact's key is its span's text, so two facts with one mark
are one fact. A worker refused here is one whose compiled code does not run that term. -/
theorem anchored_marks_pass {emits : List Emission} {x : Extractor} (hx : Anchored x) (s : String)
    (he : ∀ f ∈ x.run s, f.emission ∈ emits)
    (hb : ∀ f ∈ x.run s, ∀ t, f.kind ≠ .binds t) (hn : (x.run s).length ≤ maxMarks) :
    marksProblem emits ((x.run s).map markOf) = none := by
  obtain ⟨⟨hnd, hord⟩, hkey⟩ := hx s
  refine marksProblem_eq_none_iff.2 ⟨by simpa using hn, ?_, ?_, ?_, ?_⟩
  · intro m hm t ht
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hm
    exact hb f hf t ht
  · intro m hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hm
    exact he f hf
  · refine hnd.map_on fun f hf g hg he => ?_
    obtain ⟨kf, ⟨ikf, keyf⟩, spf, scf⟩ := f
    obtain ⟨kg, ⟨ikg, keyg⟩, spg, scg⟩ := g
    simp only [markOf, Run.Mark.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    have h1 := hkey _ hf
    have h2 := hkey _ hg
    simp only at h1 h2
    rw [h1] at h2
    obtain rfl := String.toList_inj.1 (Option.some.inj h2)
    rfl
  · exact List.pairwise_map.2 hord

/-- Gates 3 and 6 prove the premises for an accepted plugin and its model (`hm` is the declaration's
part of `Model.Adequate`), so the declaration never refuses a mark that the plugin's kernel term
prints. -/
theorem accepted_marks_pass {M : Model} {x : Extractor}
    (hm : ∀ s f, M.Holds s f → f.emission ∈ M.emits)
    (hx : Anchored x) (hs : SoundWrt M x) (s : String)
    (hb : ∀ f ∈ x.run s, ∀ t, f.kind ≠ .binds t) (hn : (x.run s).length ≤ maxMarks) :
    marksProblem M.emits ((x.run s).map markOf) = none :=
  anchored_marks_pass hx s (fun f hf => hm s f (hs s f hf)) hb hn

/-! ## The calls -/

inductive Cmd where
  | emits
  | select
  | run
  deriving DecidableEq, Repr

/-- What one call of `mitos-gate extract` ended as. `ok` is exit 0 (and, for `run`, exit 1: a file
did not end ok); `refused` is its exit 2: nothing ran, such as a plugin whose inputs no
longer have the digest the run began with, or a worker that does not build. Every other exit code, such as 137
(killed), 124 (`timeout`), 126, 127 or 139 (a signal), is `unexpected`. -/
inductive Called where
  | ok (out : String) (code : UInt32)
  | refused (why : String)
  | unexpected (code : UInt32)
  deriving DecidableEq, Repr

def calledOfExit (cmd : Cmd) (code : UInt32) (out err : String) : Called :=
  if code == 0 || (cmd == .run && code == 1) then .ok out code
  else if code == 2 then .refused err
  else .unexpected code

theorem calledOfExit_eq_ok_iff {cmd : Cmd} {code : UInt32} {out err o : String} {c : UInt32} :
    calledOfExit cmd code out err = .ok o c ↔
      o = out ∧ c = code ∧ (code = 0 ∨ cmd = .run ∧ code = 1) := by
  unfold calledOfExit
  by_cases h : (code == 0 || (cmd == .run && code == 1)) = true
  · simp only [h, ↓reduceIte, Called.ok.injEq]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    simp only [h, and_true]
    constructor <;> intro hh <;> grind
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, not_or, not_and] at h
    split <;> simp <;> grind

theorem calledOfExit_eq_refused_iff {cmd : Cmd} {code : UInt32} {out err w : String} :
    calledOfExit cmd code out err = .refused w ↔ code = 2 ∧ w = err := by
  unfold calledOfExit
  by_cases h : (code == 0 || (cmd == .run && code == 1)) = true
  · simp only [h, ↓reduceIte]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    simp; grind
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, not_or, not_and] at h
    split <;> simp_all
    grind

theorem calledOfExit_eq_unexpected_iff {cmd : Cmd} {code : UInt32} {out err : String} {c : UInt32} :
    calledOfExit cmd code out err = .unexpected c ↔
      c = code ∧ code ≠ 0 ∧ code ≠ 2 ∧ (cmd = .run → code ≠ 1) := by
  unfold calledOfExit
  by_cases h : (code == 0 || (cmd == .run && code == 1)) = true
  · simp only [h, ↓reduceIte]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    simp; grind
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, not_or, not_and] at h
    split <;> simp_all
    grind

/-- A run's exit code agrees with its lines: 0 when every line ended `ok`, 1 (the only other code
the protocol gives) when one did not. -/
def exitConsistent (code : UInt32) (rans : List Ran) : Bool :=
  (code == 0) == rans.all (·.status == "ok")

theorem runExit_consistent {code : UInt32} {rans : List Ran} :
    exitConsistent code rans = true ↔ (code = 0 ↔ ∀ r ∈ rans, r.status = "ok") := by
  have h : rans.all (·.status == "ok") = true ↔ ∀ r ∈ rans, r.status = "ok" := by simp
  unfold exitConsistent
  cases hb : rans.all (·.status == "ok") <;> rw [hb] at h <;> by_cases hc : code = 0 <;>
    simp [hc] <;> grind

export MitosProtocol (validIdent)

/-- The output of one process: its exit code, its standard output and its standard error. -/
def callProcess (cmd : String) (args : Array String) : IO (UInt32 × String × String) := do
  let child ← IO.Process.spawn
    { cmd, args, stdin := .null, stdout := .piped, stderr := .piped }
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let out ← child.stdout.readToEnd
  let code ← child.wait
  let err ← IO.ofExcept (← IO.wait err)
  return (code, out, err)

/-- One call of `mitos-gate extract <command> --plugin <plugin> --paths-from <list> --cache <cache>`,
with `args` written to `list` first, and `--expect <digest>`, so the gate refuses a plugin whose
inputs changed after `pluginDigests` listed them. One call builds the plugin's worker at most once, however many
paths it takes, and not at all when `cache` holds it. -/
def extractCall (cmd : Cmd) (gate : String) (ws root cache : System.FilePath) (plugin digest : String)
    (list : System.FilePath) (args : List String) : IO Called := do
  let name := match cmd with | .emits => "emits" | .select => "select" | .run => "run"
  if let some dir := list.parent then IO.FS.createDirAll dir
  IO.FS.writeFile list (listText args)
  let (code, out, err) ← callProcess gate
    #["extract", name, "--workspace", ws.toString, "--mitos-root", root.toString,
      "--plugin", plugin, "--expect", digest, "--paths-from", list.toString,
      "--cache", cache.toString]
  return calledOfExit cmd code out err

/-- `extract emits` for one plugin, which takes no paths: the list file `list` is empty. -/
def extractEmits (gate : String) (ws root cache : System.FilePath) (plugin digest : String)
    (list : System.FilePath) : IO Called :=
  extractCall .emits gate ws root cache plugin digest list []

/-- `extract select` for one plugin over one chunk of paths, through the list file `list`. -/
def select (gate : String) (ws root cache : System.FilePath) (plugin digest : String)
    (list : System.FilePath) (paths : List String) : IO Called :=
  extractCall .select gate ws root cache plugin digest list paths

/-- `extract run` for one plugin over one chunk of files, each the path of a blob's bytes, through
the list file `list`. -/
def extractRun (gate : String) (ws root cache : System.FilePath) (plugin digest : String)
    (list : System.FilePath) (files : List String) : IO Called :=
  extractCall .run gate ws root cache plugin digest list files

/-! ## The plugins of the workspace -/

/-- A plugin the runner calls: its name, the digest of its inputs that the gate computed for this run
(`mitos-gate extract digest`) and the emissions its model declares. -/
structure Plugin where
  name : String
  digest : String
  emits : List Emission
  deriving DecidableEq, Repr

/-- A digest as the gate prints one: 64 lowercase hex digits. -/
def validDigest (s : String) : Bool := s.length == 64 && s.all hexChar

/-- One line of `extract digest`: the digest of a plugin's inputs, a tab and the plugin. -/
def parseDigestLine (l : String) : Except String (String × String) :=
  match l.splitOn "\t" with
  | [digest, plugin] =>
    if validDigest digest && validIdent plugin then .ok (plugin, digest)
    else .error s!"not a digest and a plugin: {l}"
  | _ => .error s!"not a digest and a plugin: {l}"

/-- What `extract digest` printed: each plugin once, in byte order, with the digest of its inputs. -/
def parseDigests (out : String) : Except String (List (String × String)) := do
  unless out.endsWith "\n" do throw "the output does not end in a newline"
  let ps ← (out.splitOn "\n").dropLast.mapM parseDigestLine
  unless decide ((ps.map (·.1)).Pairwise (· < ·)) do throw "the plugins are not in order, each once"
  return ps

theorem parseDigestLine_eq_ok {l plugin digest : String}
    (h : parseDigestLine l = .ok (plugin, digest)) :
    l.splitOn "\t" = [digest, plugin] ∧ validDigest digest = true ∧ validIdent plugin = true := by
  unfold parseDigestLine at h
  split at h
  · rename_i hs
    split at h
    · rename_i hv
      cases h
      simp only [Bool.and_eq_true] at hv
      exact ⟨hs, hv⟩
    · cases h
  · cases h

private theorem mapM_ok_mem {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [← h]
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i y hy
      split at h
      · cases h
      · rename_i zs hz
        cases h
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨x, by simp, hy⟩
        · obtain ⟨v, hv, e⟩ := mapM_ok_mem hz w hw
          exact ⟨v, by simp [hv], e⟩

/-- Every plugin the runner calls is an identifier that comes with a digest, and none comes twice,
so a report never holds two digests for one plugin. -/
theorem parseDigests_ok {out : String} {ps : List (String × String)} (h : parseDigests out = .ok ps) :
    (∀ p ∈ ps, validIdent p.1 = true ∧ validDigest p.2 = true) ∧ (ps.map (·.1)).Nodup := by
  unfold parseDigests at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases hq : (out.splitOn "\n").dropLast.mapM parseDigestLine with
    | error e => simp [hq] at h
    | ok qs =>
      simp only [hq] at h
      split at h
      · rename_i hp
        cases h
        refine ⟨fun p hm => ?_, (of_decide_eq_true hp).imp fun {a b} h (e : a = b) => ?_⟩
        · obtain ⟨l, -, hl⟩ := mapM_ok_mem hq p hm
          exact (parseDigestLine_eq_ok hl).2.symm
        · subst e
          exact Std.lt_irrefl h
      · cases h
  · cases h

/-- The plugins of `<workspace>/Plugins/`, each with the digest of the inputs its worker is built
from, as `extract digest` lists them. The gate refuses a missing folder, a stray entry, a name that
is not an identifier, and a plugin that gate 0 rejects. Gate 1 comes with `select` and `run`. -/
def pluginDigests (gate : String) (ws root : System.FilePath) :
    IO (Except String (List (String × String))) := do
  let (code, out, err) ← callProcess gate
    #["extract", "digest", "--workspace", ws.toString, "--mitos-root", root.toString]
  if code != 0 then return .error s!"extract digest: exit {code}: {err}"
  return (parseDigests out).mapError (s!"extract digest: " ++ ·)

end MitosRun
