module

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
what an `Anchored` extractor prints: each of a type and a shape that the plugin's model declares
(`Mitos.Model.types`), in the order of their sites, no site twice for one type, and at most
`maxMarks`.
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
  | .vendoredSource => .read .vendored
  | .fixture => .read .fixture
  | .vendored => .excluded .vendored
  | .testdata => .excluded .testdata
  | .ignored => .excluded .ignored
  | .other => .other

theorem fileClass_copy_and_fixture :
    (PathClass.ofTag? "vendored-source").map fileClass = some (.read .vendored) ∧
    (PathClass.ofTag? "fixture").map fileClass = some (.read .fixture) := by
  decide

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

/-- A scope's tag, as `extract types` prints it. -/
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

theorem bind_ok {α β : Type} (a : α) (f : α → Except String β) : (Except.ok a >>= f) = f a := rfl

theorem bind_eq_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem return_eq_ok {α : Type} {a b : α} : (pure a : Except String α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-- The list under `key`, each element read by `parse`. -/
def listAt {α : Type} (parse : Json → Except String α) (j : Json) (key : String) :
    Except String (List α) := do
  (← (← j.getObjVal? key).getArr?).toList.mapM parse

def arrOf {α : Type} (print : α → Json) (xs : List α) : Json := .arr (xs.map print).toArray

theorem listAt_arrOf {α : Type} {parse : Json → Except String α} {print : α → Json}
    (h : ∀ x, parse (print x) = .ok x) {j : Json} {key : String} {xs : List α}
    (hj : j.getObjVal? key = .ok (arrOf print xs)) : listAt parse j key = .ok xs := by
  have : (xs.map print).mapM parse = .ok xs := by
    clear hj
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.mapM_cons, h, ih, bind_ok]; rfl
  simp only [listAt, hj, bind_ok, arrOf, Json.getArr?]
  exact this

def fieldJson (f : String × Span) : Json :=
  Json.mkObj [("name", Lean.toJson f.1), ("start", Lean.toJson f.2.start),
    ("len", Lean.toJson f.2.len)]

/-- A mark as the worker prints it (`MitosGate.Worker.Mark.toJson` in `gate/MitosGate/Wire.lean`):
its type, and a name and a span for each field. -/
def markJson (m : Run.Mark) : Json :=
  Json.mkObj [("type", Lean.toJson m.type), ("fields", arrOf fieldJson m.fields)]

def parseField (j : Json) : Except String (String × Span) := do
  let name ← j.getObjValAs? String "name"
  let start ← j.getObjValAs? Nat "start"
  let len ← j.getObjValAs? Nat "len"
  return (name, ⟨start, len⟩)

/-- One mark: the closed grammar of `MitosGate.Worker.Mark.parse`, read into core's `Run.Mark`. -/
def parseMark (j : Json) : Except String Run.Mark := do
  let type ← j.getObjValAs? String "type"
  let fields ← listAt parseField j "fields"
  return { type, fields }

theorem parseField_eq_ok_iff {j : Json} {f : String × Span} :
    parseField j = .ok f ↔ j.getObjValAs? String "name" = .ok f.1 ∧
      j.getObjValAs? Nat "start" = .ok f.2.start ∧ j.getObjValAs? Nat "len" = .ok f.2.len := by
  obtain ⟨n, st, ln⟩ := f
  simp only [parseField, bind_eq_ok, return_eq_ok, Prod.mk.injEq, Span.mk.injEq]
  constructor
  · rintro ⟨_, h1, _, h2, _, h3, rfl, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨_, h1, _, h2, _, h3, rfl, rfl, rfl⟩

theorem parseMark_eq_ok_iff {j : Json} {m : Run.Mark} :
    parseMark j = .ok m ↔ j.getObjValAs? String "type" = .ok m.type ∧
      listAt parseField j "fields" = .ok m.fields := by
  obtain ⟨type, fields⟩ := m
  simp only [parseMark, bind_eq_ok, return_eq_ok, Run.Mark.mk.injEq]
  constructor
  · rintro ⟨_, h1, _, h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, h1, _, h2, rfl, rfl⟩

/-- The runner reads what the worker writes. -/
theorem parseMark_markJson (m : Run.Mark) : parseMark (markJson m) = .ok m :=
  parseMark_eq_ok_iff.2 ⟨rfl, listAt_arrOf (print := fieldJson)
    (fun _ => parseField_eq_ok_iff.2 ⟨rfl, rfl, rfl⟩) rfl⟩

/-! ## `extract types` -/

def partJson : Part → Json
  | .lit s => Json.mkObj [("lit", Lean.toJson s)]
  | .field n => Json.mkObj [("field", Lean.toJson n)]

def keyJson (k : KeyRule) : Json :=
  Json.mkObj [("kind", Lean.toJson k.kind), ("parts", arrOf partJson k.parts)]

def shapeJson (s : Shape) : Json :=
  match s.key with
  | none => Json.mkObj [("fields", arrOf Json.str s.fields)]
  | some k => Json.mkObj [("fields", arrOf Json.str s.fields), ("key", keyJson k)]

/-- A declared type as the worker prints it (`MitosGate.Worker.TypeDecl.toJson`). -/
def typeJson (t : ObsType) : Json :=
  Json.mkObj [("name", Lean.toJson t.name), ("scope", Lean.toJson t.scope.tag),
    ("site", Lean.toJson t.site), ("gap", Lean.toJson t.gap), ("shapes", arrOf shapeJson t.shapes)]

def parsePart (j : Json) : Except String Part := do
  match j.getObjVal? "lit", j.getObjVal? "field" with
  | .ok s, .error _ => return .lit (← s.getStr?)
  | .error _, .ok n => return .field (← n.getStr?)
  | _, _ => throw "a part of a key is not one text or one field"

def parseKey (j : Json) : Except String KeyRule := do
  return { kind := ← j.getObjValAs? String "kind", parts := ← listAt parsePart j "parts" }

def parseShape (j : Json) : Except String Shape := do
  let fields ← listAt Json.getStr? j "fields"
  match j.getObjVal? "key" with
  | .error _ => return { fields, key := none }
  | .ok k => return { fields, key := some (← parseKey k) }

def parseType (j : Json) : Except String ObsType := do
  let some scope := Scope.ofTag (← j.getObjValAs? String "scope") | throw "unknown scope"
  return { name := ← j.getObjValAs? String "name", scope, site := ← j.getObjValAs? String "site",
           shapes := ← listAt parseShape j "shapes", gap := ← j.getObjValAs? Bool "gap" }

theorem parsePart_partJson (p : Part) : parsePart (partJson p) = .ok p := by
  cases p <;> rfl

theorem parseKey_keyJson (k : KeyRule) : parseKey (keyJson k) = .ok k := by
  have g1 : (keyJson k).getObjValAs? String "kind" = .ok k.kind := rfl
  have g2 : listAt parsePart (keyJson k) "parts" = .ok k.parts := listAt_arrOf parsePart_partJson rfl
  simp only [parseKey, g1, g2, bind_ok]
  rfl

theorem parseShape_shapeJson (s : Shape) : parseShape (shapeJson s) = .ok s := by
  obtain ⟨fields, key⟩ := s
  cases key with
  | none =>
    have g1 : listAt Json.getStr? (shapeJson ⟨fields, none⟩) "fields" = .ok fields :=
      listAt_arrOf (print := Json.str) (fun _ => rfl) rfl
    obtain ⟨e, g2⟩ : ∃ e, (shapeJson ⟨fields, none⟩).getObjVal? "key" = .error e := ⟨_, rfl⟩
    simp only [parseShape, g1, g2, bind_ok]
    rfl
  | some k =>
    have g1 : listAt Json.getStr? (shapeJson ⟨fields, some k⟩) "fields" = .ok fields :=
      listAt_arrOf (print := Json.str) (fun _ => rfl) rfl
    have g2 : (shapeJson ⟨fields, some k⟩).getObjVal? "key" = .ok (keyJson k) := rfl
    simp only [parseShape, g1, g2, bind_ok, parseKey_keyJson]
    rfl

theorem parseType_typeJson (t : ObsType) : parseType (typeJson t) = .ok t := by
  have g1 : (typeJson t).getObjValAs? String "scope" = .ok t.scope.tag := rfl
  have g2 : (typeJson t).getObjValAs? String "name" = .ok t.name := rfl
  have g3 : (typeJson t).getObjValAs? String "site" = .ok t.site := rfl
  have g4 : (typeJson t).getObjValAs? Bool "gap" = .ok t.gap := rfl
  have g5 : listAt parseShape (typeJson t) "shapes" = .ok t.shapes :=
    listAt_arrOf parseShape_shapeJson rfl
  simp only [parseType, g1, g2, g3, g4, g5, bind_ok, Scope.ofTag_tag]
  rfl

/-- One line of `extract types`. It must be the very declaration that it reads as, so that a
misspelled `key` is refused and not read as a shape without a key. -/
def parseTypeLine (l : String) : Except String ObsType := do
  let j ← Json.parse l
  let t ← parseType j
  if !(typeJson t == j) then throw "a line is not a declaration"
  return t

/-- A line is read only when printing what it reads as gives the line's own JSON. -/
theorem parseTypeLine_eq_ok_iff {l : String} {t : ObsType} :
    parseTypeLine l = .ok t ↔
      ∃ j, Json.parse l = .ok j ∧ parseType j = .ok t ∧ (typeJson t == j) = true := by
  simp only [parseTypeLine, bind_eq_ok]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u, hu, h⟩
    by_cases e : (typeJson u == j) = true
    · simp only [e, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases h
      exact ⟨hu, e⟩
    · simp [e, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · rintro ⟨hu, e⟩
    exact ⟨t, hu, by simp [e, pure, Except.pure]⟩

/-- The types a model declares, from the lines of `extract types`. An adequate model holds an
observation, so an empty declaration is refused, and so are types that contradict each other
(`TypesOk`): the marks are read by them. -/
def parseTypes (out : String) : Except String (List ObsType) := do
  let lines := splitStr '\n' out
  if lines.getLast? != some "" then throw "the output does not end in a newline"
  let ts ← lines.dropLast.mapM parseTypeLine
  if ts.isEmpty then throw "the model declares nothing"
  if !decide (TypesOk ts) then throw "the declared types contradict each other"
  return ts

theorem parseTypes_eq_ok_iff {out : String} {ts : List ObsType} :
    parseTypes out = .ok ts ↔ (splitStr '\n' out).getLast? = some "" ∧ ts ≠ [] ∧ TypesOk ts ∧
      (splitStr '\n' out).dropLast.mapM parseTypeLine = .ok ts := by
  unfold parseTypes
  by_cases hl : (splitStr '\n' out).getLast? = some ""
  · cases hm : (splitStr '\n' out).dropLast.mapM parseTypeLine with
    | error e => simp [hl, hm, bind, Except.bind]
    | ok us =>
      simp only [hl, hm, bind, Except.bind, pure, Except.pure, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, true_and, Except.ok.injEq]
      by_cases he : us = []
      · subst he
        simp only [List.isEmpty_nil, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, reduceCtorEq,
          false_iff, not_and]
        rintro h - rfl
        exact h rfl
      · by_cases hk : TypesOk us
        · simp only [List.isEmpty_iff, he, hk, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Except.ok.injEq]
          constructor
          · rintro rfl; exact ⟨he, hk, rfl⟩
          · exact fun h => h.2.2
        · simp only [List.isEmpty_iff, he, hk, decide_false, Bool.not_false, ↓reduceIte, throw,
            throwThe, MonadExceptOf.throw, reduceCtorEq, false_iff, not_and]
          rintro - h rfl
          exact hk h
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
  /-- A mark whose type, or whose list of fields, the plugin's model does not declare. -/
  | undeclared (type : String) (fields : List String)
  /-- Two marks of one type at one site, which would give two observations of one occurrence. -/
  | repeated
  /-- A mark whose site starts before that of the mark printed before it. -/
  | outOfOrder
  deriving DecidableEq, Repr

/-- The most marks one file may give. -/
def maxMarks : Nat := 10000

def names (m : Run.Mark) : List String := m.fields.map (·.1)

/-- Where the site of a declared mark starts: the span of the field that its type names. -/
def siteStart (ts : List ObsType) (m : Run.Mark) : Option Nat := do
  let (t, _) ← declared? ts m.type (names m)
  let (_, sp) ← m.fields.find? (·.1 == t.site)
  pure sp.start

/-- The runner reads a site from a mark alone, as core reads it from the observation. -/
theorem siteStart_mark (ts : List ObsType) (o : Observation) :
    siteStart ts o.mark = (site? ts o).map (·.start) := by
  have hf : ∀ n, o.mark.fields.find? (·.1 == n) =
      (o.field? n).map fun f => (f.name, f.span) := by
    intro n
    simp only [Observation.mark, Observation.field?, List.find?_map]
    rfl
  have hn : names o.mark = o.names := Run.mark_names o
  have ht : o.mark.type = o.type := rfl
  simp only [siteStart, site?, hn, ht]
  cases declared? ts o.type o.names with
  | none => rfl
  | some d =>
    simp only [Option.bind_eq_bind, Option.bind_some, hf]
    cases o.field? d.1.site <;> rfl

/-- The first mark of `ms` that `ts` does not declare. -/
def undeclared (ts : List ObsType) (ms : List Run.Mark) : Option Run.Mark :=
  ms.find? fun m => (declared? ts m.type (names m)).isNone

theorem undeclared_eq_none_iff {ts : List ObsType} {ms : List Run.Mark} :
    undeclared ts ms = none ↔ ∀ m ∈ ms, (declared? ts m.type (names m)).isSome := by
  simp [undeclared, Option.isSome_iff_ne_none]

/-- A site and its type. The start comes first, since a comparison mostly ends there. -/
def siteKey (ts : List ObsType) (m : Run.Mark) : Option Nat × String := (siteStart ts m, m.type)

def InOrder (a b : Option Nat × String) : Prop := ∀ x ∈ a.1, ∀ y ∈ b.1, x ≤ y

instance (a b : Option Nat × String) : Decidable (InOrder a b) := by unfold InOrder; infer_instance

def marksProblem (ts : List ObsType) (ms : List Run.Mark) : Option MarksProblem :=
  if maxMarks < ms.length then some (.tooMany ms.length)
  else if let some m := undeclared ts ms then some (.undeclared m.type (names m))
  else
    let sites := ms.map (siteKey ts)
    if !decide sites.Nodup then some .repeated
    else if !decide (sites.Pairwise InOrder) then some .outOfOrder
    else none

theorem marksProblem_eq_none_iff {ts : List ObsType} {ms : List Run.Mark} :
    marksProblem ts ms = none ↔ ms.length ≤ maxMarks ∧
      (∀ m ∈ ms, (declared? ts m.type (names m)).isSome) ∧ (ms.map (siteKey ts)).Nodup ∧
      (ms.map (siteKey ts)).Pairwise InOrder := by
  unfold marksProblem
  rw [← undeclared_eq_none_iff]
  by_cases h1 : maxMarks < ms.length
  · simp only [h1, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro h; omega
  · simp only [h1, ↓reduceIte, show ms.length ≤ maxMarks by omega, true_and]
    cases undeclared ts ms with
    | some m => simp
    | none =>
      by_cases h3 : (ms.map (siteKey ts)).Nodup <;>
        by_cases h4 : (ms.map (siteKey ts)).Pairwise InOrder <;> simp [h3, h4]

/-- No accepted list holds a mark twice. -/
theorem marksProblem_nodup {ts : List ObsType} {ms : List Run.Mark}
    (h : marksProblem ts ms = none) : ms.Nodup :=
  List.Nodup.of_map _ (marksProblem_eq_none_iff.1 h).2.2.1

/-- What an accepted plugin's kernel term finds passes the runner, when it finds at most `maxMarks`
observations: `Anchored` gives each a declared shape and puts the sites in order, each start once for
each type. Gates 3 and 6 prove the premises. A worker refused here is one whose compiled code does
not run that term. -/
theorem anchored_marks_pass {M : Model} (hok : TypesOk M.types) {x : Extractor}
    (hx : Anchored M x) (s : String) (hn : (x.run s).length ≤ maxMarks) :
    marksProblem M.types ((x.run s).map (·.mark)) = none := by
  obtain ⟨hread, hord⟩ := hx s
  have hk : ((x.run s).map (·.mark)).map (siteKey M.types) =
      (x.run s).map fun o => ((site? M.types o).map (·.start), o.type) := by
    simp only [List.map_map]
    exact List.map_congr_left fun o _ => Prod.ext (siteStart_mark M.types o) rfl
  refine marksProblem_eq_none_iff.2 ⟨by simpa using hn, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm
    rw [show names o.mark = o.names from Run.mark_names o]
    exact (hread o ho).1
  · rw [hk]
    refine List.pairwise_map.2 (hord.imp_of_mem fun {a b} ha hb hab he => ?_)
    obtain ⟨-, -, f, -, -, -, -, hf⟩ := site_of_conforms hok (hread a ha).1
    obtain ⟨-, -, g, -, -, -, -, hg⟩ := site_of_conforms hok (hread b hb).1
    simp only [hf, hg, Option.map_some, Prod.mk.injEq, Option.some.injEq] at he
    have := (hab _ hf _ hg).2 he.2
    omega
  · rw [hk]
    refine List.pairwise_map.2 (hord.imp fun {a b} hab p hp q hq => ?_)
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact (hab f hf g hg).1

/-! ## The calls -/

inductive Cmd where
  | types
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
  let name := match cmd with | .types => "types" | .select => "select" | .run => "run"
  if let some dir := list.parent then IO.FS.createDirAll dir
  IO.FS.writeFile list (listText args)
  let (code, out, err) ← callProcess gate
    #["extract", name, "--workspace", ws.toString, "--mitos-root", root.toString,
      "--plugin", plugin, "--expect", digest, "--paths-from", list.toString,
      "--cache", cache.toString]
  return calledOfExit cmd code out err

/-- `extract types` for one plugin, which takes no paths: the list file `list` is empty. -/
def extractTypes (gate : String) (ws root cache : System.FilePath) (plugin digest : String)
    (list : System.FilePath) : IO Called :=
  extractCall .types gate ws root cache plugin digest list []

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
(`mitos-gate extract digest`) and the types its model declares. -/
structure Plugin where
  name : String
  digest : String
  types : List ObsType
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
