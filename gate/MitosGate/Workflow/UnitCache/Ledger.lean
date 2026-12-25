module

public import MitosGate.Workflow.UnitCache
meta import MitosGate.Workflow.UnitCache
import Std.Data.String.ToNat

@[expose] public section

/-!
The ledger: which keys passed, and when. `main` writes it, and a pull request looks its units up in it
(`plan/ci-cache.md`, Receipts). CI skips nothing on it yet.

`Workflow.LaneResults` says what one CI run adds. `read` gives back what `render` wrote (`read_render`), and takes no other text (`read_eq_some_iff`), so
a ledger that was cut (`read_cut`) counts as no ledger. `settle` is one update. It keeps a ledger honest
(`settle_honest`), and empties it when a unit fails under a key that a receipt says passed
(`settle_failed`).
-/

namespace MitosGate.Workflow.UnitCache.Ledger

variable {α β : Type}

/-- `unit` passed under `key` in the CI run `run`, which ended at `time`, in Unix seconds. -/
structure Receipt where
  unit : String
  key : String
  time : Nat
  run : Nat
  deriving DecidableEq, Repr

/-! ## The text -/

/-- `p` reads back what `f` writes, and leaves what follows it. -/
def Parses (f : α → String) (p : List Char → Option (α × List Char)) : Prop :=
  ∀ a s, p ((f a).toList ++ s) = some (a, s)

def pNat (cs : List Char) : Option (Nat × List Char) :=
  match cs.dropWhile (· != ':') with
  | [] => none
  | _ :: rest => (String.ofList (cs.takeWhile (· != ':'))).toNat?.map (·, rest)

def pStr (cs : List Char) : Option (String × List Char) := do
  let (n, cs) ← pNat cs
  if n ≤ cs.length then some (String.ofList (cs.take n), cs.drop n) else none

def pPair (p : List Char → Option (α × List Char)) (q : List Char → Option (β × List Char))
    (cs : List Char) : Option ((α × β) × List Char) := do
  let (a, cs) ← p cs
  let (b, cs) ← q cs
  return ((a, b), cs)

def pItems (p : List Char → Option (α × List Char)) : Nat → List Char → Option (List α × List Char)
  | 0, cs => some ([], cs)
  | n + 1, cs => do
    let (a, cs) ← p cs
    let (l, cs) ← pItems p n cs
    return (a :: l, cs)

def pList (p : List Char → Option (α × List Char)) (cs : List Char) : Option (List α × List Char) := do
  let (n, cs) ← pNat cs
  pItems p n cs

theorem nat_parses : Parses Encode.nat pNat := by
  intro n s
  have hd : ∀ c ∈ (toString n).toList, (c != ':') = true := by
    intro c hc
    have := Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide)
      (by simpa only [Nat.toString_eq_ofList_toDigits, String.toList_ofList] using hc)
    rw [bne_iff_ne]; rintro rfl; exact absurd this (by decide)
  have e : (Encode.nat n).toList ++ s = (toString n).toList ++ ':' :: s := by simp [Encode.nat]
  have hn : (String.ofList (Nat.toDigits 10 n)).toNat? = some n := by
    rw [← Nat.toString_eq_ofList_toDigits]; exact Nat.toNat?_repr n
  rw [e, pNat, List.dropWhile_append_of_pos hd, List.takeWhile_append_of_pos hd]
  simp [hn]

theorem str_parses : Parses Encode.str pStr := by
  intro a s
  simp [pStr, Encode.str, nat_parses _ _, ← String.length_toList]

theorem pair_parses {f : α → String} {g : β → String} (hf : Parses f p) (hg : Parses g q) :
    Parses (Encode.pair f g) (pPair p q) := by
  intro ⟨a, b⟩ s
  simp [pPair, Encode.pair, hf _ _, hg _ _]

theorem list_parses {f : α → String} (hf : Parses f p) : Parses (Encode.list f) (pList p) := by
  intro l s
  have : ∀ (l : List α) s, pItems p l.length ((Encode.items f l).toList ++ s) = some (l, s) := by
    intro l
    induction l with
    | nil => simp [pItems, Encode.items]
    | cons a l ih => intro s; simp [pItems, Encode.items, hf _ _, ih]
  simp [pList, Encode.list, nat_parses _ _, this]

/-- The first number in the file. A change of the format changes it. -/
def format : Nat := 1

def fields (r : Receipt) : String × String × Nat × Nat := (r.unit, r.key, r.time, r.run)

def file : Nat × List (String × String × Nat × Nat) → String :=
  open Encode in pair nat (list (pair str (pair str (pair nat nat))))

def render (l : List Receipt) : String := file (format, l.map fields)

/-- The receipts of a ledger's text, or nothing for a text that `render` did not write. -/
def read (text : String) : Option (List Receipt) := do
  let ((_, l), _) ← pPair pNat (pList (pPair pStr (pPair pStr (pPair pNat pNat)))) text.toList
  let l := l.map fun (unit, key, time, run) => ⟨unit, key, time, run⟩
  if render l = text then some l else none

theorem file_decodes : Encode.Decodes file := by
  open Encode in
  exact pair_decodes nat_decodes (list_decodes (pair_decodes str_decodes
    (pair_decodes str_decodes (pair_decodes nat_decodes nat_decodes))))

/-- **What was written is read back.** -/
theorem read_render (l : List Receipt) : read (render l) = some l := by
  have h : Parses file _ := pair_parses nat_parses (list_parses (pair_parses str_parses
    (pair_parses str_parses (pair_parses nat_parses nat_parses))))
  have := h (format, l.map fields) []
  rw [List.append_nil] at this
  simp [read, render, this, fields, Function.comp_def]

/-- **Nothing else is read.** -/
theorem read_eq_some_iff : read text = some l ↔ text = render l := by
  constructor
  · intro h
    simp only [read, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    split at h
    · next e => exact (Option.some.inj h ▸ e).symm
    · cases h
  · rintro rfl; exact read_render l

/-- **A ledger that was cut at any character is not read.** -/
theorem read_cut (h : text ++ rest = render l) (ne : rest ≠ "") : read text = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro l' h'
  rw [read_eq_some_iff.mp h'] at h
  have := (file_decodes _ _ rest.toList [] (by
    simpa [render] using congrArg String.toList h)).2
  exact ne (String.toList_inj.mp (by simpa using this))

/-! ## An update -/

/-- How long a receipt counts: 7 days. -/
def life : Nat := 7 * 24 * 60 * 60

/-- A receipt from the future does not count either, since it would outlive the 7 days. -/
def Receipt.fresh (now : Nat) (r : Receipt) : Bool := r.time ≤ now && now < r.time + life

/-- Whether `r` stands for the pass of `u`, which is a unit's name and its key. -/
def Receipt.covers (now : Nat) (u : String × String) (r : Receipt) : Bool :=
  r.fresh now && r.unit == u.1 && r.key == u.2

/-- The units among `us` with a receipt that counts. -/
def held (now : Nat) (ledger : List Receipt) (us : List (String × String)) : List (String × String) :=
  us.filter fun u => ledger.any (·.covers now u)

/-- One receipt for each of `us` that has one: from `passes`, the newest run's, or else the one kept. -/
def next (now : Nat) (us : List (String × String)) (old passes : List Receipt) : List Receipt :=
  us.filterMap fun u => (passes ++ old).find? (·.covers now u)

/-- The units with a key and no receipt. `main` starts a full run of `ci.yml` when there is one. -/
def missing (us : List (String × String)) (ledger : List Receipt) : List String :=
  (us.filter fun u => !ledger.any fun r => r.unit == u.1 && r.key == u.2).map (·.1)

/-- **A unit that is not reported missing has a receipt for its key.** -/
theorem receipt_of_not_missing (hu : u ∈ us) (h : u.1 ∉ missing us ledger) :
    ∃ r ∈ ledger, r.unit = u.1 ∧ r.key = u.2 := by
  by_contra hn
  refine h (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, ?_⟩, rfl⟩)
  simpa using fun r hr hk he => hn ⟨r, hr, hk, he⟩

/-- **Nothing is missing when each unit has a receipt for its key.** -/
theorem missing_eq_nil (h : ∀ u ∈ us, ∃ r ∈ ledger, r.unit = u.1 ∧ r.key = u.2) :
    missing us ledger = [] := by
  rw [missing, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro u hu
  simpa using h u hu

/-- The receipts that `failed` proves wrong: a unit failed under the key that the receipt says it passed
with. -/
def refuted (now : Nat) (failed : List (String × String)) (ledger : List Receipt) : List Receipt :=
  ledger.filter fun r => failed.any (r.covers now ·)

/-- **One update of `main`'s ledger.** `us` are the units of `main` with their keys, `passes` what
green runs add, and `failed` the units that failed with the key they had. -/
def settle (now : Nat) (us failed : List (String × String)) (old passes : List Receipt) : List Receipt :=
  if (refuted now failed (passes ++ old)).isEmpty then next now us old passes else []

theorem covers_iff {r : Receipt} : r.covers now u = true ↔
    (r.time ≤ now ∧ now < r.time + life) ∧ r.unit = u.1 ∧ r.key = u.2 := by
  simp [Receipt.covers, Receipt.fresh, and_assoc]

/-- **Every receipt is an old one or a pass, counts now, and is for the key that its unit has.** -/
theorem of_mem_next (h : r ∈ next now us old passes) :
    (r ∈ passes ∨ r ∈ old) ∧ ∃ u ∈ us, r.covers now u = true := by
  obtain ⟨u, hu, hf⟩ := List.mem_filterMap.mp h
  exact ⟨List.mem_append.mp (List.mem_of_find?_eq_some hf), u, hu, List.find?_some hf⟩

/-- **No receipt that counts is lost.** -/
theorem held_next : held now (next now us old passes) us = held now (passes ++ old) us := by
  refine List.filter_congr fun u hu => ?_
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hc⟩; exact ⟨r, List.mem_append.mpr (of_mem_next hr).1, hc⟩
  · rintro ⟨r, hr, hc⟩
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨r, hr, hc⟩)
    exact ⟨r', List.mem_filterMap.mpr ⟨u, hu, hr'⟩, List.find?_some hr'⟩

/-- **An update that no failure contradicts is `next`.** -/
theorem settle_eq_next (h : ∀ r, r ∈ passes ∨ r ∈ old → ∀ u ∈ failed, r.covers now u = false) :
    settle now us failed old passes = next now us old passes := by
  have : refuted now failed (passes ++ old) = [] := List.filter_eq_nil_iff.mpr fun r hr => by
    simpa using h r (List.mem_append.mp hr)
  simp [settle, this]

theorem mem_of_mem_settle (h : r ∈ settle now us failed old passes) : r ∈ passes ∨ r ∈ old := by
  unfold settle at h
  split at h
  · exact (of_mem_next h).1
  · cases h

/-- **An update keeps the ledger honest**, so `gate_eq_full` applies to what `main` writes. -/
theorem settle_honest (ho : Honest sha runs (old.map (·.key)) cs)
    (hp : Honest sha runs (passes.map (·.key)) cs) :
    Honest sha runs ((settle now us failed old passes).map (·.key)) cs := by
  intro k hk
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
  exact (mem_of_mem_settle hr).elim (fun h => hp _ (List.mem_map_of_mem h))
    fun h => ho _ (List.mem_map_of_mem h)

/-- **A unit that fails where a receipt says it passed empties the ledger.** -/
theorem settle_failed (hu : u ∈ failed) (hr : r ∈ passes ∨ r ∈ old) (hc : r.covers now u = true) :
    settle now us failed old passes = [] := by
  have : r ∈ refuted now failed (passes ++ old) :=
    List.mem_filter.mpr ⟨List.mem_append.mpr hr, List.any_eq_true.mpr ⟨u, hu, hc⟩⟩
  rw [settle, ite_eq_right]
  rw [List.isEmpty_iff]
  exact List.ne_nil_of_mem this

/-! ## Fixtures -/

namespace Fixture

def a : Receipt := ⟨"a", "k1", 100, 7⟩
def b : Receipt := ⟨"b", "k2", 200, 8⟩
def us : List (String × String) := [("a", "k1"), ("b", "k2"), ("c", "k3")]

#guard render [a] == "1:1:1:a2:k1100:7:"
#guard read (render [a, b]) == some [a, b]
#guard read "" == none && read "{}" == none && read (render [a] ++ "\n") == none
#guard read "2:0:" == none && read "01:0:" == none
#guard settle 300 us [] [a] [b] == [a, b]
#guard settle 300 [("a", "new"), ("b", "k2")] [] [a] [b] == [b]
#guard settle (100 + life) us [] [a] [b] == [b]
#guard settle 99 us [] [a] [] == []
#guard settle 300 us [("a", "k1")] [a, b] [b] == []
#guard settle 300 us [("b", "k2")] [a] [b] == []
#guard settle 300 us [("a", "new")] [a, b] [] == [a, b]
#guard held 300 [a, b] us == [("a", "k1"), ("b", "k2")]

end Fixture

end MitosGate.Workflow.UnitCache.Ledger
