module

public import Plugins.GoGrpcServer.Tokens
public import Plugins.Shared.Go.Brackets

@[expose] public section

/-!
# The tokens and their brackets

`base` holds, for each position, where its block and its argument end and whether a bracket is open
there. `base_ok` says so in the model's words.
-/

namespace GoGrpcServer

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcServer
open Shared.Go (Brackets brackets brackets_right close_bounds opens opens_eq readTokens readTokens_eq
  shuts shuts_eq)

/-! ## Brackets -/

def outGo (a : Array Token) : Nat → Nat → Int → Array Bool → Array Bool
  | 0, _, d, out => out.push (d == 0)
  | k + 1, j, d, out =>
    outGo a k (j + 1)
      (match a[j]? with
        | some t => if opens t then d + 1 else if shuts t then d - 1 else d
        | none => d)
      (out.push (d == 0))

structure Base where
  a : Array Token
  /-- `close` and the first comma. -/
  E : Brackets
  /-- `outside`. -/
  O : Array Bool

def Base.close (x : Base) (i : Nat) : Option Nat := x.E.close i
def Base.comma (x : Base) (i : Nat) : Option Nat := x.E.comma i
def Base.out (x : Base) (i : Nat) : Bool := x.O.getD i false

def base (a : Array Token) : Base where
  a := a
  E := brackets a
  O := outGo a a.size 0 0 Array.empty

/-! ## Which tokens are identifiers -/

def nameLike (t : Token) : Prop := t.kind = .ident ↔ t.text.head?.any isLetter = true

theorem step_nameLike (cs : List Char) {r : Option Kind × List Char × List Char}
    (hr : step cs = r) {k : Kind} (h : r.1 = some k) :
    k = .ident ↔ r.2.1.head?.any isLetter = true := by
  have h1 : isLetter '/' = false := by decide
  have h2 : isLetter '"' = false := by decide
  have h3 : isLetter '\'' = false := by decide
  have h4 : isLetter '`' = false := by decide
  unfold step at hr
  split at hr
  · subst hr; simp at h
  · subst hr; simp at h; subst h; simp [h1]
  · subst hr; simp at h; subst h; simp [h1]
  · split at hr <;> subst hr <;> simp at h <;> subst h <;> simp [h2]
  · split at hr <;> subst hr <;> simp at h <;> subst h <;> simp [h3]
  · split at hr <;> subst hr <;> simp at h <;> subst h <;> simp [h4]
  · split at hr
    · subst hr; simp at h
    · split at hr
      · rename_i hl
        subst hr; simp at h; subst h; simp [hl]
      · rename_i hl
        split at hr <;> subst hr <;> simp at h <;> subst h <;> simp [hl]

theorem go_nameLike (n : Nat) (cs : List Char) (start : Nat) :
    ∀ t ∈ lex.go n cs start, nameLike t := by
  induction n generalizing cs start with
  | zero => simp [lex.go]
  | succ n ih =>
    cases cs with
    | nil => simp [lex.go]
    | cons c cs =>
      rw [lex.go]
      rcases hst : step (c :: cs) with ⟨k, text, r⟩
      have hk := fun k => step_nameLike (c :: cs) hst (k := k)
      cases k with
      | none => exact ih _ _
      | some k =>
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hk k rfl
        · exact ih _ _ t ht

/-- A token with the text of an identifier is one. -/
theorem ident_of_text {cs : List Char} {t u : Token} (ht : t ∈ tokens cs) (hu : u ∈ tokens cs)
    (hk : t.kind = .ident) (h : t.text = u.text) : u.kind = .ident := by
  have h1 := go_nameLike _ _ _ t (List.mem_filter.1 ht).1
  have h2 := go_nameLike _ _ _ u (List.mem_filter.1 hu).1
  exact h2.2 (h ▸ h1.1 hk)

/-! ## The tables hold what the model says -/

theorem outGo_eq {a : Array Token} (k j : Nat) (d : Int) (out : Array Bool) (hk : j + k = a.size)
    (hd : d = (a.toList.take j).foldl
      (fun (d : Int) t => if isOpen t then d + 1 else if isClose t then d - 1 else d) 0)
    (hs : out.size = j) (ho : ∀ i < j, out.getD i false = outside a.toList i) (i : Nat)
    (hi : i ≤ a.size) : (outGo a k j d out).getD i false = outside a.toList i := by
  have push : ∀ i < j + 1, (out.push (d == 0)).getD i false = outside a.toList i := by
    intro i hi
    rw [getD_push]
    split
    · rw [hd]; subst hs; subst i; rfl
    · exact ho i (by omega)
  induction k generalizing j d out with
  | zero => exact push i (by omega)
  | succ k ih =>
    have hl : j < a.size := by omega
    have hd' : (match a[j]? with
        | some t => if opens t then d + 1 else if shuts t then d - 1 else d
        | none => d) = (a.toList.take (j + 1)).foldl
      (fun (d : Int) t => if isOpen t then d + 1 else if isClose t then d - 1 else d) 0 := by
      rw [Array.getElem?_eq_getElem hl, List.take_succ_eq_append_getElem (by simpa using hl),
        List.foldl_append, ← hd]
      simp [opens_eq, shuts_eq]
    refine ih (j + 1) _ _ (by omega) hd' (by simp [hs]) push fun i hi => ?_
    rw [getD_push]
    split
    · rename_i e
      simp only [Array.size_push, hs] at e
      subst e
      exact congrArg (· == (0 : Int)) hd'
    · rename_i e
      simp only [Array.size_push, hs] at e
      exact push i (by omega)

/-- What the plugin holds is what the model finds in the tokens. -/
structure Base.Ok (x : Base) : Prop where
  close : ∀ i, x.close i = Models.GoScope.close x.a.toList i
  comma : ∀ i, x.comma i = commaFrom (x.a.toList.drop i) i 0
  out : ∀ i ≤ x.a.size, x.out i = outside x.a.toList i
  ident : ∀ {i j : Nat} {t u : Token}, x.a[i]? = some t → x.a[j]? = some u → t.kind = .ident →
    t.text = u.text → u.kind = .ident

theorem base_ok (cs : List Char) : (base (readTokens cs)).Ok where
  close := (brackets_right _).close
  comma := (brackets_right _).comma
  out i hi := outGo_eq (a := readTokens cs) _ 0 0 Array.empty (by simp) rfl rfl (by simp) i hi
  ident := by
    intro i j t u hi hj
    refine ident_of_text (cs := cs) ?_ ?_ <;> rw [← readTokens_eq, Array.mem_toList_iff]
    · exact Array.mem_of_getElem? hi
    · exact Array.mem_of_getElem? hj

end GoGrpcServer
