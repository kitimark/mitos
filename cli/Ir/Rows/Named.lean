module

public import Ir.Rows.Http
public import Ir.Found
public import Ir.Rows.Protocol
import all Ir.Rows.Protocol
public import Ir.Rows.Texts
import all Ir.Rows.Texts

public section

/-!
# From the steps of a program to the name of an operation

`found` says that the values at a place have each text that the program can make there, and `client_named` that the name of a value takes each address that the value
can be. Together: **an address that the program can make is in one of the names, or the place is open, or one of its values has no name.** Who asks for the names treats
a value without a name as open too (`Web.sends` gives `none`).
-/

namespace Ir.Rows.Http
open Ir Cli.Route

/-- The texts of these pieces if each part that is not known is one part of a path, as `readers/README.md` assumes. -/
inductive Fits : List String → String → Prop
  | one {p} : Fits [p] p
  | part {p x t ps} : Part x.toList → Fits ps t → Fits (p :: ps) (p ++ (x ++ t))

/-- Nothing new comes from that: these are texts of the pieces. -/
theorem Fits.lang {ps s} (h : Fits ps s) : Lang ps s := by
  induction h with
  | one => exact .one
  | part _ _ ih => exact .more ih

theorem known_cons {p q : String} {ps} : known (p :: q :: ps) = p.toList.map some ++ none :: known (q :: ps) := rfl

theorem fills_some (l : List Char) : Fills (l.map some) l := by
  induction l with
  | nil => exact .nil
  | cons c l ih => exact .char ih

theorem Fits.fills {ps s} (h : Fits ps s) : Fills (known ps) s.toList := by
  induction h with
  | @one p => exact fills_some p.toList
  | @part p x t ps hx h ih =>
    obtain ⟨q, qs, rfl⟩ : ∃ q qs, ps = q :: qs := by cases h <;> exact ⟨_, _, rfl⟩
    rw [known_cons]; simp only [String.toList_append]
    exact (fills_some p.toList).append (.part hx ih)

/-- So such a text is one that `client_named` speaks of. In `["", "/users"]` the value in front is a base, and `Makes.base` is for that. -/
theorem Fits.makes {folder ps s} (h : Fits ps s) (n : ∀ t, known ps ≠ none :: some '/' :: t) : Makes folder (known ps) s.toList := .fills n h.fills

/-- **Each address that the program can make is in a name, or the place is open.** `folder`: where the page is that asks. -/
theorem sent_named {T : Protocol} {W : World} {R : Read} {B : Tables R} {S : Sol} {needs : List Name} (fit : Ir.Fits R W) (pr : Promise T W) (k : Checked T B S needs)
    (all : ∀ p, S.need p = true → p ∈ needs) {p : Name} {s : String} (h : Holds T W (.can p (.text s))) (n : S.need p = true) :
    Open S p ∨ ∃ v ∈ S.vals p, Lang v.pieces s ∧
      ∀ folder m o, Makes folder (known v.pieces) s.toList → client m (known v.pieces) = some o → o.takes ⟨m, asked folder s.toList⟩ = true := by
  refine (found fit pr k all h n).imp_right fun ⟨v, hv, c⟩ => ⟨v, hv, c.lang (by exact .one), fun _ _ _ a b => client_named a b⟩

/-- info: 'Ir.Rows.Http.sent_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sent_named

/-! ### The same by the exact rule, and for the whole of `Web.sends` -/

theorem texts_mem {vs : List Val} {u : Val} (h : tidy u ∈ vs) : some (known u.pieces) ∈ Web.texts vs := by
  refine List.mem_filterMap.2 ⟨_, h, ?_⟩
  obtain ⟨p, ps, e⟩ := List.exists_cons_of_ne_nil u.pieces_ne
  cases ps <;> simp [tidy, e]

/-- A whole text is the text, and one with a part that is not known is not whole. -/
theorem whole_text {u : Val} {w : String} (l : Lang u.pieces w) : Web.whole (known u.pieces) = some w ∨ Web.whole (known u.pieces) = none := by
  obtain ⟨p, ps, e⟩ := List.exists_cons_of_ne_nil u.pieces_ne
  rw [e] at l ⊢
  cases ps with
  | nil => left; rw [l.single]; simp [Web.whole, known, List.filterMap_map, Function.comp_def]
  | cons q qs => right; simp [Web.whole, known]

/-- **Each request that the program can make is taken by an operation that `Web.sends` gives, or it gives `none`, and then the call is open.** The words of the units `us` are
followed on the ways of the exact rule (`Text`). This is for a client without a base. `parts` is the one thing that is assumed of a value that is not known, as in `readers/README.md`. -/
theorem sends_named {L : Only.Rules} {K : Only.Code} {X : Only.Ans} {us qs : List Unit} (seeds : List Name) (cl : Only.closed L K X qs = true)
    {c : Call} {m u b o : Name} (args : c.args = [m, u, b, o]) {V : Web.Vals} (hV : V = (words X us seeds).vals)
    (alone : Web.texts (V b) = []) {folder : List String} {s w : String}
    (url : Text L K us qs u (.text s)) (method : Text L K us qs m (.text w) ∨ (w.toUpper = "GET" ∧ Web.texts (V m) = []))
    (parts : ∀ k, some k ∈ Web.texts (V u) → some Web.onBase ∉ k ∧ some Web.glue ∉ k ∧ ((client w.toUpper k).isSome → Makes folder k s.toList)) :
    none ∈ Web.sends V c ∨ ∃ op, some op ∈ Web.sends V c ∧ op.takes ⟨w.toUpper, asked folder s.toList⟩ = true := by
  obtain ⟨x, hx, lx⟩ := words_found seeds cl url
  have lx := lx s (by exact .one)
  rw [← hV] at hx
  have hx := texts_mem hx
  obtain ⟨clean, apart, makes⟩ := parts _ hx
  have hm : ∃ r, (r = none ∨ r = some w.toUpper) ∧ r ∈ Web.methods V m o := by
    have all : ∀ r ∈ (Web.texts (V m)).map (fun k => (k.bind Web.whole).map String.toUpper), r ∈ Web.methods V m o := by
      intro r h; unfold Web.methods; simp only; split
      · exact List.mem_cons_of_mem _ h
      · exact h
    rcases method with h | ⟨g, h⟩
    · obtain ⟨y, hy, ly⟩ := words_found seeds cl h
      rw [← hV] at hy
      refine ⟨(Web.whole (known y.pieces)).map String.toUpper, ?_, all _ (List.mem_map.2 ⟨_, texts_mem hy, rfl⟩)⟩
      rcases whole_text (ly w (by exact .one)) with h | h <;> simp [h]
    · exact ⟨some "GET", .inr (by rw [g]), by simp [Web.methods, h]⟩
  obtain ⟨r, hr, hm⟩ := hm
  have urls : (Web.texts (V u)).isEmpty = false := by cases h : Web.texts (V u) with | nil => rw [h] at hx; cases hx | cons => rfl
  have res : Web.resolved (known x.pieces) = some (known x.pieces) := by
    have : (known x.pieces).dropWhile (· != some Web.onBase) = [] := by
      generalize known x.pieces = k at clean
      induction k with
      | nil => rfl
      | cons a k ih => simp only [List.mem_cons, not_or] at clean; rw [List.dropWhile_cons_of_pos (by simpa using Ne.symm clean.1)]; exact ih clean.2
    unfold Web.resolved; simp only [this]
  rcases hr with rfl | rfl
  · left; simp only [Web.sends, args, urls, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨none, hm, _, hx, by simp⟩
  have put : client w.toUpper (known x.pieces) ∈ Web.sends V c := by
    simp only [Web.sends, args, urls, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨_, hm, _, hx, by simp [Web.based, alone, res, apart]⟩
  cases e : client w.toUpper (known x.pieces) with
  | none => left; rwa [e] at put
  | some op => right; rw [e] at put; exact ⟨op, put, client_named (makes (by simp [e])) e⟩

/-- info: 'Ir.Rows.Http.sends_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sends_named

end Ir.Rows.Http
