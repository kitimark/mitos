module

import Std.Data.String.ToNat

@[expose] public section

/-!
The text that a unit's key hashes (`MitosGate.Workflow.UnitCache`). Every number ends with a colon
and every string and list starts with its length, so an encoding shows where it ends. That is
`Decodes`, and it makes the text of an input injective (`Decodes.injective`): two inputs share a
key only when SHA-256 gives two texts one digest.
-/

namespace MitosGate.Workflow.UnitCache.Encode

variable {α β : Type}

/-- Whatever follows an encoding, the text gives back both the value and what follows. -/
def Decodes (f : α → String) : Prop :=
  ∀ a b (s t : List Char), (f a).toList ++ s = (f b).toList ++ t → a = b ∧ s = t

theorem Decodes.injective {f : α → String} (h : Decodes f) : Function.Injective f :=
  fun a b e => (h a b [] [] (by rw [e])).1

def nat (n : Nat) : String := toString n ++ ":"

def str (s : String) : String := nat s.length ++ s

def pair (f : α → String) (g : β → String) (p : α × β) : String := f p.1 ++ g p.2

def items (f : α → String) : List α → String
  | [] => ""
  | a :: l => f a ++ items f l

def list (f : α → String) (l : List α) : String := nat l.length ++ items f l

private theorem colon_split {a b s t : List Char} (ha : ':' ∉ a) (hb : ':' ∉ b)
    (h : a ++ ':' :: s = b ++ ':' :: t) : a = b ∧ s = t := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons y b => exact absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) hb
  | cons x a ih =>
    cases b with
    | nil => exact absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) ha
    | cons y b =>
      simp only [List.cons_append, List.cons.injEq, List.mem_cons, not_or] at h ha hb ⊢
      have := ih ha.2 hb.2 h.2
      exact ⟨⟨h.1, this.1⟩, this.2⟩

private theorem colon_not_mem (n : Nat) : ':' ∉ (toString n).toList := by
  intro h
  have := Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide)
    (by simpa only [Nat.toString_eq_ofList_toDigits, String.toList_ofList] using h)
  exact absurd this (by decide)

theorem nat_decodes : Decodes nat := by
  intro a b s t h
  simp only [nat, String.toList_append, List.append_assoc] at h
  obtain ⟨e, r⟩ := colon_split (colon_not_mem a) (colon_not_mem b) h
  exact ⟨Nat.repr_injective (String.toList_inj.mp e), r⟩

theorem str_decodes : Decodes str := by
  intro a b s t h
  simp only [str, String.toList_append, List.append_assoc] at h
  obtain ⟨len, r⟩ := nat_decodes _ _ _ _ h
  obtain ⟨e, r⟩ := List.append_inj r (by simpa only [String.length_toList] using len)
  exact ⟨String.toList_inj.mp e, r⟩

theorem pair_decodes {f : α → String} {g : β → String} (hf : Decodes f) (hg : Decodes g) :
    Decodes (pair f g) := by
  intro a b s t h
  simp only [pair, String.toList_append, List.append_assoc] at h
  obtain ⟨e₁, h⟩ := hf _ _ _ _ h
  obtain ⟨e₂, h⟩ := hg _ _ _ _ h
  exact ⟨Prod.ext e₁ e₂, h⟩

private theorem items_decodes {f : α → String} (hf : Decodes f) : ∀ (l l' : List α)
    (_ : l.length = l'.length) (s t : List Char),
    (items f l).toList ++ s = (items f l').toList ++ t → l = l' ∧ s = t
  | [], [], _, _, _, h => by simpa [items] using h
  | a :: l, b :: l', len, s, t, h => by
    simp only [items, String.toList_append, List.append_assoc] at h
    obtain ⟨rfl, r⟩ := hf _ _ _ _ h
    obtain ⟨rfl, r'⟩ := items_decodes hf l l' (by simpa using len) _ _ r
    exact ⟨rfl, r'⟩

theorem list_decodes {f : α → String} (hf : Decodes f) : Decodes (list f) := by
  intro a b s t h
  simp only [list, String.toList_append, List.append_assoc] at h
  obtain ⟨len, h⟩ := nat_decodes _ _ _ _ h
  exact items_decodes hf a b len _ _ h

#guard list str ["ab", "", "c:1"] == "3:2:ab0:3:c:1"
#guard list str ["a", "b"] != list str ["ab"]

end MitosGate.Workflow.UnitCache.Encode
