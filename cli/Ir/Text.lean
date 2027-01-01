module

public import Ir.Basic

public section

/-!
# What is a text, and which texts a value with unknown parts can be

Questions about calls leave texts out (`Unit.quiet`). Those about operations need them (`Ir/Rows/Texts.lean`).
-/

namespace Ir

@[expose] def Val.words : Val → Bool | .text _ | .mix _ => true | _ => false

/-- Leaves out what is only a text, for a question that is not about texts. -/
@[expose] def Step.isText : Step → Bool | .is _ v => v.words | .join .. => true | _ => false
/-- A reader marks a place that can hold only lists of texts by its type, with `'` before its name. They are in everything, and a text that comes out of one is not
known then. A place for one text has no mark, since the names of operations are followed on the same ways. -/
@[expose] def Name.isText (n : Name) : Bool := n.text.startsWith "'"
@[expose] def Name.quiet (n : Name) : Name := if n.isText then ⟨"", "", ""⟩ else n
/-- A value of a library with nothing in it that can run (`Only.own`): as a text it can be any. -/
@[expose] def strangeText : Name := ⟨"", " box", "its own box"⟩
@[expose] def Step.quiet : Step → Option Step
  | .is d v => if v.words || d.isText then none else some (.is d v)
  | .copy d s => if d.isText || s.isText then none else some (.copy d s)
  | .load d p f => if d.isText then none else some (if p.isText then .is d (.obj strangeText 0) else .load d p f)
  | .store p f s => if p.isText || s.isText then none else some (.store p f s)
  | .join .. => none
  | .dark d w => if d.isText then none else some (.dark d w)
  | .call c => some (.call { c with args := c.args.map (·.quiet), outs := c.outs.map (·.quiet) })
/-- For a question about calls. Who has no name is nobody. -/
@[expose] def Unit.quiet (u : Unit) : Unit :=
  { u with steps := u.steps.filterMap (·.quiet), fns := u.fns.map fun F => { F with params := F.params.map (·.quiet), outs := F.outs.map (·.quiet) } }

@[expose] def Name.sub (o : Name) (path : String) : Name := { o with text := o.text ++ path }
@[expose] def elem (i : Nat) (field : String) : String := s!"[{i}].{field}"

/-- The parts of an object of this size that a step reads. What is added to a list has no number and is at `[*]`. -/
@[expose] def parts (path : String) (n : Nat) : List String := if path = "[*]" then "[*]" :: (List.range n).map fun i => s!"[{i}]" else [path]

@[expose] def Callee.static : Callee → Option String
  | .known f => some f.text
  | .method _ m => some m.text
  | .value _ => none

/-! ### Texts with parts that are not known -/

/-- The texts that these pieces can be. -/
inductive Lang : List String → String → Prop
  | one {p} : Lang [p] p
  | more {p x t ps} : Lang ps t → Lang (p :: ps) (p ++ (x ++ t))

@[expose] def glue : List String → List String → List String
  | [p], q :: qs => (p ++ q) :: qs
  | p :: ps, qs => p :: glue ps qs
  | [], qs => qs

@[expose] def Val.pieces : Val → List String
  | .text s => [s]
  | .mix (p :: ps) => p :: ps
  | _ => ["", ""]

/-- One text after another. What is no text can be any. -/
@[expose] def Val.join (v w : Val) : Val :=
  match glue v.pieces w.pieces with
  | [s] => .text s
  | ps => .mix ps

theorem Val.pieces_ne (v : Val) : v.pieces ≠ [] := by unfold Val.pieces; split <;> simp

theorem Lang.inv {ps s} (h : Lang ps s) : ∃ p qs, ps = p :: qs ∧ ((qs = [] ∧ s = p) ∨ ∃ x t, Lang qs t ∧ s = p ++ (x ++ t)) := by
  cases h with
  | one => exact ⟨_, _, rfl, .inl ⟨rfl, rfl⟩⟩
  | more h => exact ⟨_, _, rfl, .inr ⟨_, _, h, rfl⟩⟩
theorem Lang.nil {s} (h : Lang [] s) : False := by obtain ⟨_, _, e, _⟩ := h.inv; cases e
theorem Lang.single {p s} (h : Lang [p] s) : s = p := by
  obtain ⟨_, _, e, h⟩ := h.inv; cases e
  rcases h with h | ⟨_, _, h, _⟩
  · exact h.2
  · exact h.nil.elim

theorem lang_glue {ps qs s} (hp : ps ≠ []) (hq : qs ≠ []) : Lang (glue ps qs) s ↔ ∃ a b, Lang ps a ∧ Lang qs b ∧ s = a ++ b := by
  induction ps generalizing s with
  | nil => exact absurd rfl hp
  | cons p ps ih =>
    obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hq
    cases ps with
    | nil =>
      simp only [glue]; constructor
      · intro h; obtain ⟨_, _, e, ⟨rfl, rfl⟩ | ⟨x, t, h, rfl⟩⟩ := h.inv <;> cases e
        · exact ⟨_, _, .one, .one, rfl⟩
        · exact ⟨p, q ++ (x ++ t), .one, .more h, by simp [String.append_assoc]⟩
      · rintro ⟨a, b, ha, hb, rfl⟩
        have := ha.single; subst this
        obtain ⟨_, _, e, ⟨rfl, rfl⟩ | ⟨x, t, h, rfl⟩⟩ := hb.inv <;> cases e
        · exact .one
        · rw [← String.append_assoc]; exact .more h
    | cons p' ps =>
      simp only [glue]; constructor
      · intro h; obtain ⟨_, _, e, ⟨e', -⟩ | ⟨x, t, h, rfl⟩⟩ := h.inv <;> cases e
        · cases ps <;> simp [glue] at e'
        · obtain ⟨a, b, ha, hb, rfl⟩ := (ih (by simp)).1 h
          exact ⟨p ++ (x ++ a), b, .more ha, hb, by simp [String.append_assoc]⟩
      · rintro ⟨a, b, ha, hb, rfl⟩
        obtain ⟨_, _, e, ⟨e', -⟩ | ⟨x, t, h, rfl⟩⟩ := ha.inv <;> cases e
        · cases e'
        · simp only [String.append_assoc]; exact .more ((ih (by simp)).2 ⟨_, _, h, hb, rfl⟩)

theorem Val.lang_join {v w : Val} {s} : Lang (v.join w).pieces s ↔ ∃ a b, Lang v.pieces a ∧ Lang w.pieces b ∧ s = a ++ b := by
  have : (v.join w).pieces = glue v.pieces w.pieces := by
    have h : glue v.pieces w.pieces ≠ [] := by
      obtain ⟨p, ps, e⟩ := List.exists_cons_of_ne_nil v.pieces_ne
      obtain ⟨q, qs, e'⟩ := List.exists_cons_of_ne_nil w.pieces_ne
      rw [e, e']; cases ps <;> simp [glue]
    unfold Val.join; split
    · rename_i e; rw [e]; rfl
    · obtain ⟨p, ps, e⟩ := List.exists_cons_of_ne_nil h
      rw [e]; rfl
  rw [this]; exact lang_glue v.pieces_ne w.pieces_ne
theorem Val.words_join (v w : Val) : (v.join w).words = true := by unfold Val.join; split <;> rfl
theorem Val.lang_any (s : String) : Lang Val.any.pieces s := by
  have : Lang ["", ""] ("" ++ (s ++ "")) := .more .one
  simpa [Val.pieces] using this

end Ir
