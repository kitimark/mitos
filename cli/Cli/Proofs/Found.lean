module

public import Cli.Found
public import Cli.Proofs.Unique
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
public import Std.Data.TreeMap.Raw.Lemmas
public import Std.Data.TreeMap.Raw.WF
public import Mitos.Extension
import all Cli.Found.Basic
import all Cli.Found.Line
import all Cli.Found

public section

/-!
# No line of a reader is lost

What is trusted is `Tells`, a sentence about the lines that a reader prints, and not about what the program made of them.
-/

namespace Cli
open Mitos Std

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

theorem parts_of {fs : List Fact} {f : Found} (h : Found.ofFacts fs = .ok f) : ∃ ps, partsOf fs = .ok ps ∧ f.parts = ps ++ unreadUnits fs := by
  simp only [Found.ofFacts, bind, Except.bind] at h
  split at h
  · cases h
  · next ps hps =>
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨ps, hps, rfl⟩

/-- If the lines tell the truth, so does each part. This is what `Ledger.accounted` asks for. -/
theorem Found.part_true {fs : List Fact} {f : Found} (h : Found.ofFacts fs = .ok f) {g : Groups} {W : World} {p : Part}
    (hp : p ∈ f.parts) (ht : Tells fs g p.unit W) : p.True g W := by
  obtain ⟨ps, hps, he⟩ := parts_of h
  rw [he] at hp
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨-, -, -, hall⟩ := partsOf_ok hps
    obtain ⟨h1, h2, h3⟩ := hall p hp
    intro l hl hr
    refine (ht l hl (h1 _ hr)).imp (fun h => (h2 l).2 ⟨h, hr⟩) fun ⟨o, ho, hc⟩ => ⟨o, (h3 o).2 ⟨ho, ?_⟩, hc⟩
    have : o.rel = l.rel := by simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1
    exact this ▸ hr
  · obtain ⟨u, -, hu⟩ := List.mem_filterMap.1 hp
    split at hu
    · cases hu
    · cases hu; intro l _ hr; cases hr

/-- And each link and each hole that a line has is in the ledger. -/
theorem Found.keeps {fs : List Fact} {f : Found} (h : Found.ofFacts fs = .ok f) :
    (∀ u l, .link u l ∈ fs → ∃ p ∈ f.parts, p.unit = u ∧ l ∈ p.links) ∧ ∀ u o, .hole u o ∈ fs → ∃ p ∈ f.parts, p.unit = u ∧ o ∈ p.holes := by
  obtain ⟨ps, hps, he⟩ := parts_of h
  obtain ⟨hl, ho, hr, hall⟩ := partsOf_ok hps
  rw [he]
  constructor
  · intro u l h
    obtain ⟨w, hw⟩ := hl u l h
    obtain ⟨p, hp, rfl, -, hm⟩ := hr _ _ _ hw
    exact ⟨p, List.mem_append_left _ hp, rfl, ((hall p hp).2.1 l).2 ⟨h, hm⟩⟩
  · intro u o h
    obtain ⟨w, hw⟩ := ho u o h
    obtain ⟨p, hp, rfl, -, hm⟩ := hr _ _ _ hw
    exact ⟨p, List.mem_append_left _ hp, rfl, ((hall p hp).2.2 o).2 ⟨h, hm⟩⟩

/-- **A unit that a line names is there.** If no line says that it was read, no relation counts as read in it. -/
theorem Found.unit_kept {fs : List Fact} {f : Found} (h : Found.ofFacts fs = .ok f) {u rel n file note reg span}
    (hn : .name u rel n file note reg span ∈ fs) : ∃ p ∈ f.parts, p.unit = u := by
  obtain ⟨ps, hps, he⟩ := parts_of h
  rw [he]
  by_cases hr : ∃ r w, .read u r w ∈ fs
  · obtain ⟨r, w, hr⟩ := hr
    obtain ⟨p, hp, hu, -⟩ := (partsOf_ok hps).2.2.1 u r w hr
    exact ⟨p, List.mem_append_left _ hp, hu⟩
  · refine ⟨{ unit := u, read := [] }, List.mem_append_right _ (List.mem_filterMap.2 ⟨u, mem_unique.2 (List.mem_filterMap.2 ⟨_, hn, rfl⟩), ?_⟩), rfl⟩
    refine ite_eq_right fun hc => hr ?_
    simp only [HashSet.contains_ofList, List.contains_iff_mem, List.mem_filterMap] at hc
    obtain ⟨x, hx, he⟩ := hc
    cases x <;> simp at he
    subst he; exact ⟨_, _, hx⟩

/-- **No unit counts as read without a file**: for each relation that a reader says it read there is a file of this unit that it asked for, or a hole from
everything to everything. That it understood the file is not said. -/
theorem grounded_read {fs : List Fact} {u rel w} (h : .read u rel w ∈ fs) :
    (∃ p, .asked (some u) (.file p) ∈ fs) ∨ .hole u ⟨rel, .any, .any, groundless u⟩ ∈ grounded fs := by
  by_cases hg : (groundOf fs).contains u = true
  · refine .inl ?_
    simp only [groundOf, HashSet.contains_ofList, List.contains_iff_mem, List.mem_filterMap] at hg
    obtain ⟨x, hx, he⟩ := hg
    split at he
    · cases he; exact ⟨_, hx⟩
    · cases he
  · exact .inr (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, h, by simp [hg]⟩))

/-- And what the lines say stays true, since nothing goes and only holes come. -/
theorem Tells.grounded {fs : List Fact} {g : Groups} {u : String} {W : World} (h : Tells fs g u W) : Tells (Cli.grounded fs) g u W := by
  intro l hl ⟨w, hr⟩
  have hr : .read u l.rel w ∈ fs := by
    refine (List.mem_append.1 hr).resolve_right fun hr => ?_
    obtain ⟨x, -, he⟩ := List.mem_filterMap.1 hr
    split at he
    · split at he <;> cases he
    · cases he
  exact (h l hl ⟨w, hr⟩).imp (List.mem_append_left _) fun ⟨o, ho, hc⟩ => ⟨o, List.mem_append_left _ ho, hc⟩

/-- info: 'Cli.grounded_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grounded_read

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
theorem Found.parse_lines {name rels text f} (h : Found.parse name rels text = .ok f) :
    ∃ fs, Found.ofFacts fs = .ok f ∧ ∀ l ∈ lines text, ∃ x ∈ fs, (Lean.Json.parse l).bind (Fact.ofJson name rels) = .ok x := by
  simp only [Found.parse, Fact.parse, bind, Except.bind] at h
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

/-- The fields of a line are the ones that were written. -/
theorem Line.mem_keys {xs : List (String × Json)} {k : String} : k ∈ Line.keys (.mkObj xs) ↔ k ∈ xs.map (·.1) := by
  simp only [Line.keys, Json.mkObj]
  rw [show (fun (x : String × Json) => match x with | (k, _) => k) = Prod.fst from rfl]
  rw [show (TreeMap.Raw.ofList xs compare).toList.map Prod.fst = (TreeMap.Raw.ofList xs compare).keys from TreeMap.Raw.map_fst_toList_eq_keys]
  rw [TreeMap.Raw.mem_keys TreeMap.Raw.WF.ofList, TreeMap.Raw.mem_ofList]
  simp

theorem Line.only_ok {xs : List (String × Json)} {kind : String} (h : ∀ k ∈ xs.map (·.1), ((fields.lookup kind).getD []).contains k = true) :
    Line.only (.mkObj xs) kind = .ok () := by
  unfold Line.only
  rw [List.find?_eq_none.2 fun k hk => by rw [h k (Line.mem_keys.1 hk)]; decide]
  rfl

private theorem noText : (Lean.fromJson? Json.null : Except String String).toOption = none := rfl
private theorem isBool (b : Bool) : (Lean.fromJson? (Json.bool b) : Except String Bool) = .ok b := rfl
private theorem isText (s : String) : (Lean.fromJson? (Json.str s) : Except String String).toOption = some s := rfl

/-- **Each line that `Part.lines` writes for an extension is read back as the fact that it was**: a link, -/
theorem ofJson_link {name rels u l} (hr : rels.contains l.rel = true) :
    Fact.ofJson name rels (.mkObj [("unit", .str u), ("rel", .str l.rel), ("from", .str l.src), ("to", .str l.dst), ("at", .str l.at_)]) = .ok (.link u l) := by
  simp_all [Fact.ofJson, Line.get, Line.yes, Line.mem_keys, Line.only_ok, fields, Json.getObjValAs?, bind, Except.bind, getObjValD_mkObj, List.lookup, noText, isText, pure, Except.pure]

/-- that a relation was read, -/
theorem ofJson_read {name rels u r who} (hr : rels.contains r = true) :
    Fact.ofJson name rels (.mkObj [("unit", .str u), ("rel", .str r), ("reader", .str who), ("read", .bool true)]) = .ok (.read u r who) := by
  simp_all [Fact.ofJson, Line.get, Line.yes, Line.mem_keys, Line.only_ok, fields, Json.getObjValAs?, bind, Except.bind, getObjValD_mkObj, List.lookup, noText, isText, isBool, pure, Except.pure]

/-- The groups of a reader have its name in front. -/
def inside (name : String) : Region → Region | .group g => .group s!"{name}: {g}" | r => r

/-- and a hole, with both of its ends. -/
theorem ofJson_hole {name rels u} {h : Hole} (hr : rels.contains h.rel = true) :
    Fact.ofJson name rels (.mkObj ([("unit", .str u), ("rel", .str h.rel), ("hole", .str h.why)] ++ h.src.fields "from" "from-among" ++ h.dst.fields "to" "among"))
      = .ok (.hole u { h with src := inside name h.src, dst := inside name h.dst }) := by
  obtain ⟨rel, src, dst, why⟩ := h
  cases src <;> cases dst <;>
    simp_all [Fact.ofJson, Line.get, Line.yes, Line.mem_keys, Line.only_ok, fields, Json.getObjValAs?, bind, Except.bind, getObjValD_mkObj, List.lookup, noText, isText, pure, Except.pure, inside, Region.fields]

/-- What the lines of a part say. -/
def factsOf (name : String) (p : Part) : List Fact :=
  p.links.map (.link p.unit) ++ p.holes.map (fun h => .hole p.unit { h with src := inside name h.src, dst := inside name h.dst }) ++
    p.read.map fun r => .read p.unit r (", ".intercalate p.who)

/-- **What an extension writes is read back**, each line as the fact that it was, and nothing else. This is about JSON values. That a text is read
back as the value that it was written from is not proved in Lean's library. -/
theorem lines_read_back {name rels} {p : Part} (hl : ∀ l ∈ p.links, rels.contains l.rel = true) (hh : ∀ h ∈ p.holes, rels.contains h.rel = true)
    (hr : ∀ r ∈ p.read, rels.contains r = true) : p.lines.map (Fact.ofJson name rels) = (factsOf name p).map .ok := by
  simp only [Part.lines, factsOf, List.map_append, List.map_map]
  congr 1
  · congr 1
    · exact List.map_congr_left fun l h => ofJson_link (hl l h)
    · exact List.map_congr_left fun h hm => ofJson_hole (hh h hm)
  · exact List.map_congr_left fun r h => ofJson_read (hr r h)

/-- So what is proved about an extension (`Proved.part_true`) is true of the lines that `mitos` reads from it. -/
theorem tells_of_true {name : String} {p : Part} {g : Groups} {W : World} (h : p.True (fun x n => g s!"{name}: {x}" n) W) : Tells (factsOf name p) g p.unit W := by
  intro l hl ⟨w, hr⟩
  have hr : l.rel ∈ p.read := by simp [factsOf] at hr; obtain ⟨_, h, rfl, _⟩ := hr; exact h
  refine (h l hl hr).imp (fun h => by simp [factsOf, h]) fun ⟨o, ho, hc⟩ => ⟨{ o with src := inside name o.src, dst := inside name o.dst }, ?_, ?_⟩
  · simp only [factsOf, List.mem_append, List.mem_map]; exact .inl (.inr ⟨o, ho, rfl⟩)
  · obtain ⟨rel, src, dst, why⟩ := o
    cases src <;> cases dst <;> simpa [Hole.covers, inside, Region.has] using hc

/-- info: 'Cli.tells_of_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tells_of_true

/-- info: 'Cli.lines_read_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lines_read_back

/-- info: 'Cli.Found.part_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Found.part_true

/-- info: 'Cli.Found.parse_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Found.parse_lines

/-! ### A sentence changes no answer -/

def Fact.isSentence : Fact → Bool | .unless .. => true | _ => false

private theorem all_apart {g : Fact → Bool} (hg : ∀ s hs, g (.unless s hs) = true) (fs : List Fact) : (fs.filter (!·.isSentence)).all g = fs.all g := by
  rw [List.all_filter]
  refine congrArg (fs.all ·) (funext fun f => ?_)
  cases f <;> simp [Fact.isSentence, hg]

private theorem some_apart {β : Type} {g : Fact → Option β} (hg : ∀ s hs, g (.unless s hs) = none) (fs : List Fact) :
    (fs.filter (!·.isSentence)).filterMap g = fs.filterMap g := by
  rw [List.filterMap_filter]
  refine congrArg (List.filterMap · fs) (funext fun f => ?_)
  cases f <;> simp [Fact.isSentence, hg]

private theorem whole_apart (fs : List Fact) : wholeOf (fs.filter (!·.isSentence)) = wholeOf fs := by
  unfold wholeOf
  dsimp only
  rw [some_apart fun _ _ => rfl, all_apart]
  intro _ _; rfl

/-- **The sentences of a reader change nothing that an answer is made of.** Without these lines the parts with their links and holes, the groups, the names and
all else are the same. So they can change neither what is found nor whether something can be missing, but only how that is said. -/
theorem Found.sentences_apart (fs : List Fact) :
    Found.ofFacts (fs.filter (!·.isSentence)) = (Found.ofFacts fs).map fun f => { f with sentences := ∅ } := by
  have fm : ∀ {β : Type} {fs : List Fact} (g : Fact → Option β), (∀ s hs, g (.unless s hs) = none) → (fs.filter (!·.isSentence)).filterMap g = fs.filterMap g := by
    intro β fs g hg
    induction fs with
    | nil => rfl
    | cons f fs ih => cases f <;> simp_all [Fact.isSentence, List.filterMap_cons]
  have fl : ∀ {β : Type} {fs : List Fact} (g : β → Fact → β), (∀ b s hs, g b (.unless s hs) = b) → ∀ b, (fs.filter (!·.isSentence)).foldl g b = fs.foldl g b := by
    intro β fs g hg
    induction fs with
    | nil => intro b; rfl
    | cons f fs ih => intro b; cases f <;> simp_all [Fact.isSentence]
  have fe : ∀ {β : Type} {fs : List Fact} (g : β → Fact → Except String β), (∀ b s hs, g b (.unless s hs) = .ok b) → ∀ b, (fs.filter (!·.isSentence)).foldlM g b = fs.foldlM g b := by
    intro β fs g hg
    induction fs with
    | nil => intro b; rfl
    | cons f fs ih => intro b; cases f <;> simp_all [Fact.isSentence, List.foldlM_cons, bind, Except.bind]
  have ff : ∀ {β : Type} {fs : List Fact} (g : Fact → Option β), (∀ s hs, g (.unless s hs) = none) → (fs.filter (!·.isSentence)).findSome? g = fs.findSome? g := by
    intro β fs g hg
    induction fs with
    | nil => rfl
    | cons f fs ih => cases f <;> simp_all [Fact.isSentence, List.findSome?_cons]
  have fj : ∀ {β : Type} {fs : List Fact} (g : Fact → List β), (∀ s hs, g (.unless s hs) = []) → (fs.filter (!·.isSentence)).flatMap g = fs.flatMap g := by
    intro β fs g hg
    induction fs with
    | nil => rfl
    | cons f fs ih => cases f <;> simp_all [Fact.isSentence]
  have none_ : ∀ fs : List Fact, (fs.filter (!·.isSentence)).foldl (init := (∅ : HashMap String String))
      (fun m f => match f with | .unless s hs => hs.foldl (·.insertIfNew · s) m | _ => m) = ∅ := by
    intro fs; induction fs with
    | nil => rfl
    | cons f fs ih => cases f <;> simp_all [Fact.isSentence]
  have hp : partsOf (fs.filter (!·.isSentence)) = partsOf fs := by
    unfold partsOf
    dsimp only
    rw [fm Fact.link? fun _ _ => rfl, fm Fact.hole? fun _ _ => rfl, fm Fact.read? fun _ _ => rfl, ff _ fun _ _ => rfl]
  have hg : groupsOf (fs.filter (!·.isSentence)) = groupsOf fs := fe _ (fun _ _ _ => rfl) _
  have hu : unreadUnits (fs.filter (!·.isSentence)) = unreadUnits fs := by
    unfold unreadUnits
    rw [fm _ fun _ _ => rfl, fm _ fun _ _ => rfl]
  have hf : filesOf (fs.filter (!·.isSentence)) = filesOf fs := fl _ (fun _ _ _ => rfl) _
  unfold Found.ofFacts
  rw [hp, hg, hu, hf, whole_apart]
  cases partsOf fs with
  | error e => rfl
  | ok ps => cases groupsOf fs with
    | error e => rfl
    | ok gs =>
      dsimp only [bind, Except.bind]
      rw [fm Fact.call? fun _ _ => rfl]
      cases (fs.filterMap Fact.call?).mapM Lean.Json.parse with
      | error e => rfl
      | ok cs =>
      refine congrArg Except.ok ?_
      rw [Found.mk.injEq]
      exact ⟨rfl, rfl, fm _ fun _ _ => rfl, fm _ fun _ _ => rfl, fm _ fun _ _ => rfl, rfl, rfl, fl _ (fun _ _ _ => rfl) _, fl _ (fun _ _ _ => rfl) _,
        none_ fs, fl _ (fun _ _ _ => rfl) _, rfl, fj _ fun _ _ => rfl, fm _ fun _ _ => rfl, rfl, fm _ fun _ _ => rfl, rfl⟩

/-- info: 'Cli.Found.sentences_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Found.sentences_apart

end Cli
