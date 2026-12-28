module

public import Plugins.GoGrpcClient.Index

@[expose] public section

/-!
# The model's questions, asked of the index

Each answers one question of the model about a position. The theorem `Ok.…_eq` beside it says that the
two agree for the index of a file.
-/

namespace GoGrpcClient

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcClient
open Shared.Go (Brackets brackets brackets_right close_bounds close_end row row_eq after after_eq
  isCalled isCalled_eq size size_eq text text_eq)

namespace Index

def closeAt (x : Index) (i : Nat) : Option Nat := x.ends.close i

def argumentAt (x : Index) (i k : Nat) : Option Nat := x.ends.argument x.toks i k

def declaredAt (x : Index) (n : Nat) : Bool :=
  after x.toks n (.word "func") ||
    (after x.toks n (.punct ')') && (x.receivers[n - 1]?).any (· < n)) ||
    (x.bodies[n]?).any (n < ·)

def inConst (x : Index) (j : Nat) : Bool :=
  match x.closeAt j with
  | some z => (x.groups[z]?).any (· < j)
  | none => false

def readsAt (x : Index) (j : Nat) : Bool :=
  after x.toks j (.punct '.') || (!after x.toks j (.punct '&') && (selectedAt x.toks j ||
    (row x.toks (j + 1) [.punct ')'] && !x.inConst j &&
      (!after x.toks j (.punct '(') ||
        (after x.toks (j - 1) .ident && touchesAt x.toks (j - 2) &&
          !(row x.toks (j - 2) [.word "if"] || row x.toks (j - 2) [.word "for"] ||
            row x.toks (j - 2) [.word "switch"] || row x.toks (j - 2) [.word "case"]))))))

def constructsAt (x : Index) (c : Nat) : Bool :=
  namedAt x.toks c && isCalled x.toks c && (x.argumentAt (c + 2) 0).isSome &&
    (x.argumentAt (c + 2) 1).isNone && !x.declaredAt c

def importedAt (x : Index) (q : Nat) : Bool :=
  match x.toks[q]? with
  | some t => !(t.kind == .ident && x.taken.contains t.text)
  | none => true

def buildsAt (x : Index) (c : Nat) : Option Nat :=
  if 2 ≤ c && x.constructsAt c && row x.toks (c - 2) [.ident, .punct '.'] &&
      !after x.toks (c - 2) (.punct '.') && x.importedAt (c - 2) then x.closeAt (c + 2)
  else none

def inHeaderAt (x : Index) (v : Nat) : Bool :=
  after x.toks v (.word "if") || after x.toks v (.word "for") ||
    after x.toks v (.word "switch") || after x.toks v (.punct ',')

def bindsAt (x : Index) (c : Nat) : Option Nat :=
  if 5 ≤ c && row x.toks (c - 5) [.ident, .punct ':', .punct '='] && !x.inHeaderAt (c - 5) then
    match x.buildsAt c with
    | some e => if row x.toks (e + 1) [.punct '.'] then none else some e
    | none => none
  else none

/-- The methods that may be called on a variable set before `e`, up to `z`: two tokens after each
use, or none when a use does more than read the variable. The loop follows the uses from `j` on. -/
def usesLoop (x : Index) (e z : Nat) : Nat → Option Nat → List Nat → List Nat
  | 0, _, _ => []
  | _ + 1, none, out => out
  | n + 1, some j, out =>
    if z ≤ j then out
    else if e < j && !x.readsAt j then []
    else usesLoop x e z n x.nexts[j]?.join (if e < j + 2 && j + 2 < z then (j + 2) :: out else out)

/-- A use after `e` and before `z` calls no method. -/
def escapesLoop (x : Index) (e z : Nat) : Nat → Option Nat → Bool
  | 0, _ => false
  | _ + 1, none => false
  | n + 1, some j =>
    if z ≤ j then false
    else if e < j &&
        !(row x.toks (j + 1) [.punct '.', .ident] && isCalled x.toks (j + 2)) then true
    else escapesLoop x e z n x.nexts[j]?.join

def escapesAt (x : Index) (c : Nat) : Bool :=
  match x.bindsAt c with
  | none => false
  | some e => match x.closeAt (e + 1) with
    | none => false
    | some z => escapesLoop x e z (x.toks.size + 1) x.nexts[c - 5]?.join

/-- The positions `m` with `callsBound c m`. -/
def boundTo (x : Index) (c : Nat) : List Nat :=
  match x.bindsAt c with
  | none => []
  | some e => match x.closeAt (e + 1) with
    | none => []
    | some z => usesLoop x e z (x.toks.size + 1) x.nexts[c - 5]?.join []

/-- The positions `m` with `callsBuilt c m` or `callsBound c m`. -/
def methodsOf (x : Index) (c : Nat) : List Nat :=
  match x.buildsAt c with
  | some e => (e + 2) :: x.boundTo c
  | none => x.boundTo c

variable {x : Index} {ts : List Token}

theorem Ok.row_eq (h : x.Ok ts) (i : Nat) (ps : List Pat) : row x.toks i ps = At ts i ps := by
  rw [Shared.Go.row_eq, h.toks]

theorem Ok.after_eq (h : x.Ok ts) (i : Nat) (p : Pat) : after x.toks i p = After ts i p := by
  rw [Shared.Go.after_eq, h.toks]

theorem Ok.sel_eq (h : x.Ok ts) (i : Nat) : selectedAt x.toks i = selected ts i := by
  rw [selectedAt_eq, h.toks]

theorem Ok.touch_eq (h : x.Ok ts) (i : Nat) : touchesAt x.toks i = touches ts i := by
  rw [touchesAt_eq, h.toks]

theorem Ok.call_eq (h : x.Ok ts) (i : Nat) : isCalled x.toks i = called ts i := by
  rw [Shared.Go.isCalled_eq, h.toks]

theorem Ok.name_eq (h : x.Ok ts) (i : Nat) : namedAt x.toks i = named ts i "New" "Client" := by
  rw [namedAt_eq, h.toks]

theorem Ok.stretch_eq (h : x.Ok ts) (i : Nat) : text x.toks i = textAt ts i := by
  rw [Shared.Go.text_eq, h.toks]

theorem Ok.get_eq (h : x.Ok ts) (i : Nat) : x.toks[i]? = ts[i]? := by
  rw [← h.toks, Array.getElem?_toList]

theorem Ok.closeAt_eq (h : x.Ok ts) (i : Nat) : x.closeAt i = close ts i := h.ends.close i

theorem Ok.argument_eq (h : x.Ok ts) (i k : Nat) : x.argumentAt i k = argument ts i k := by
  obtain rfl := h.toks
  exact h.ends.argument i k

theorem someFrom_iff {p : Nat → Bool} {a b : Nat} :
    someFrom p a b = true ↔ ∃ j, a ≤ j ∧ j < b ∧ p j = true := by
  unfold someFrom
  rw [Bool.not_eq_true', ← Bool.not_eq_true, allFrom_iff]
  simp

theorem Ok.declared_eq (h : x.Ok ts) {n : Nat} (hn : n < ts.length) :
    x.declaredAt n = declared ts n := by
  unfold declaredAt Models.GoScope.declared
  rw [h.after_eq, h.after_eq]
  by_cases hp : After ts n (.punct ')') = true
  · have h0 : 0 < n := by
      unfold After at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1
    congr 1
    · congr 2
      rw [Bool.eq_iff_iff, h.receivers, someFrom_iff]
      constructor
      · rintro ⟨j, -, hj, h1, h2, h3⟩
        exact ⟨j, Nat.zero_le _, hj, by simp [h1, h2, h3]⟩
      · rintro ⟨j, -, hj, hk⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        exact ⟨j, by omega, hj, hk.1.1, hk.1.2, hk.2⟩
    · exact bodies_eq h hn
  · rw [Bool.not_eq_true] at hp
    rw [hp, Bool.false_and, Bool.false_and, bodies_eq h hn]
where
  bodies_eq (h : x.Ok ts) {n : Nat} (hn : n < ts.length) : (x.bodies[n]?).any (n < ·) =
      someFrom (fun j => At ts j [.word "interface", .punct '{'] &&
        (close ts (j + 2)).any (n < ·)) 0 n := by
    obtain ⟨w, hw, hb⟩ := h.bodies n hn
    rw [hw, Bool.eq_iff_iff, someFrom_iff]
    simp only [Option.any_some, decide_eq_true_eq, hb n, Bool.and_eq_true, Option.any_eq_true]
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      exact ⟨j, Nat.zero_le _, hj, h1, h2⟩
    · rintro ⟨j, -, hj, h1, h2⟩
      exact ⟨j, hj, h1, h2⟩

theorem Ok.const_eq (h : x.Ok ts) (j : Nat) : x.inConst j = inGroup ts "const" '(' j := by
  unfold inConst inGroup
  rw [h.closeAt_eq, Bool.eq_iff_iff, someFrom_iff]
  cases hz : close ts j with
  | none => simp
  | some z =>
    simp only [h.groups z j]
    constructor
    · rintro ⟨k, -, hk, h1, h2⟩
      exact ⟨k, Nat.zero_le _, hk, by simp [h1, h2]⟩
    · rintro ⟨k, -, hk, h1⟩
      simp only [Bool.and_eq_true, Option.any_eq_true, Option.any_some, beq_iff_eq] at h1
      obtain ⟨h1, w, h2, rfl⟩ := h1
      exact ⟨k, by have := close_bounds h2; omega, hk, h1, h2⟩

theorem Ok.reads_eq (h : x.Ok ts) (j : Nat) : x.readsAt j = reads ts j := by
  unfold readsAt Models.GoScope.reads isHeader
  simp only [h.after_eq, h.sel_eq, h.row_eq, h.touch_eq, h.const_eq]

theorem named_lt {ts : List Token} {c : Nat} (hn : named ts c "New" "Client" = true) :
    c < ts.length := by
  unfold named at hn
  obtain ⟨t, ht, -⟩ := (Option.any_eq_true _ _).1 hn
  exact (List.getElem?_eq_some_iff.1 ht).1

theorem Ok.constructs_eq (h : x.Ok ts) (c : Nat) : x.constructsAt c = constructs ts c := by
  unfold constructsAt Models.GoGrpcClient.constructs
  simp only [h.name_eq, h.call_eq, h.argument_eq]
  cases hn : named ts c "New" "Client" with
  | false => rfl
  | true => rw [h.declared_eq (named_lt hn)]

theorem Ok.imported_eq (h : x.Ok ts) (q : Nat) : x.importedAt q = imported ts q := by
  unfold importedAt Models.GoScope.imported
  rw [h.get_eq, Bool.eq_iff_iff, allFrom_iff]
  cases ht : ts[q]? with
  | none => simp [same, ht]
  | some t =>
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases hk : (t.kind == .ident) = true
    · have hm : (x.taken.contains t.text = false) ↔ ¬∃ j < ts.length, Taken ts j t.text := by
        rw [← h.taken t.text, ← Std.HashSet.contains_iff_mem, Bool.not_eq_true]
      rw [hk, hm]
      simp only [Bool.true_eq_false, false_or]
      constructor
      · intro hn j _ hj
        by_cases hs : same ts q j = true
        · refine Classical.byContradiction fun hc => hn ⟨j, hj, ?_, ?_⟩
          · simp only [same, ht, hk, Option.any_some, Bool.true_and, Option.any_eq_true,
              beq_iff_eq] at hs
            exact hs.imp fun _ h => ⟨h.1, h.2.symm⟩
          · simp only [hs, Bool.not_true, Bool.false_or, Bool.not_eq_true] at hc
            exact hc
        · simp [hs]
      · rintro hn ⟨j, hj, ⟨u, hu, hw⟩, hb⟩
        have := hn j (Nat.zero_le _) hj
        simp only [same, ht, hu, hk, hw, Option.any_some, beq_self_eq_true, Bool.and_self,
          Bool.not_true, Bool.false_or] at this
        rw [this] at hb
        cases hb
    · simp only [Bool.not_eq_true] at hk
      simp [same, ht, hk]

theorem Ok.builds_eq (h : x.Ok ts) (c : Nat) : x.buildsAt c = builds ts c := by
  unfold buildsAt Models.GoGrpcClient.builds
  simp only [h.constructs_eq, h.row_eq, h.after_eq, h.imported_eq, h.closeAt_eq]

theorem Ok.binds_eq (h : x.Ok ts) (c : Nat) : x.bindsAt c = binds ts c := by
  unfold bindsAt Models.GoGrpcClient.binds inHeaderAt inHeader
  simp only [h.builds_eq, h.row_eq, h.after_eq]
  split
  · cases builds ts c with
    | none => rfl
    | some e =>
      simp only [Option.filter_some]
      split <;> simp_all
  · rfl

theorem use_lt {ts : List Token} {w : List Char} {j : Nat} (h : Use ts w j) : j < ts.length := by
  obtain ⟨⟨t, ht, -⟩, -⟩ := h
  exact (List.getElem?_eq_some_iff.1 ht).1

theorem Ok.next_eq (h : x.Ok ts) {w : List Char} {j : Nat} (hj : Use ts w j) :
    NextUse ts w (j + 1) x.nexts[j]?.join := by
  obtain ⟨⟨t, ht, rfl⟩, -⟩ := hj
  obtain ⟨o, ho, hn⟩ := h.nexts j t ht
  rw [ho]
  exact hn

theorem usesLoop_spec (h : x.Ok ts) (w : List Char) (e z n lo : Nat) (o : Option Nat)
    (out : List Nat) (ho : NextUse ts w lo o) (hf : ts.length < n + lo) (m : Nat)
    (hn : 0 < n) :
    m ∈ x.usesLoop e z n o out ↔
      (∀ j, lo ≤ j → e < j → j < z → Use ts w j → reads ts j = true) ∧
        (m ∈ out ∨ ∃ j, lo ≤ j ∧ Use ts w j ∧ m = j + 2 ∧ e < j + 2 ∧ j + 2 < z) := by
  induction n generalizing lo o out with
  | zero => omega
  | succ n ih =>
    cases o with
    | none =>
      rw [usesLoop]
      constructor
      · exact fun hm => ⟨fun j hj _ _ hu => absurd hu (ho j hj), .inl hm⟩
      · rintro ⟨-, hm | ⟨j, hj, hu, -⟩⟩
        · exact hm
        · exact absurd hu (ho j hj)
    | some j =>
      obtain ⟨h1, h2, h3⟩ := ho
      have hjl := use_lt h2
      -- a use from `lo` on is `j` or comes after it
      have hc (k : Nat) (hk : lo ≤ k) (hu : Use ts w k) : k = j ∨ j + 1 ≤ k := by
        rcases Nat.lt_or_ge k j with hkj | hkj
        · exact absurd hu (h3 k hk hkj)
        · omega
      rw [usesLoop, h.reads_eq]
      split
      · rename_i hz
        constructor
        · refine fun hm => ⟨fun k hk _ hkz hu => ?_, .inl hm⟩
          have := hc k hk hu
          omega
        · rintro ⟨-, hm | ⟨k, hk, hu, -, -, hkz⟩⟩
          · exact hm
          · have := hc k hk hu
            omega
      · rename_i hz
        split
        · rename_i hb
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
          constructor
          · exact fun hm => absurd hm List.not_mem_nil
          · rintro ⟨hr, -⟩
            rw [hr j h1 hb.1 (by omega) h2] at hb
            cases hb.2
        · rename_i hb
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and,
            Bool.not_eq_false] at hb
          rw [ih (j + 1) _ _ (h.next_eq h2) (by omega) (by omega)]
          constructor
          · rintro ⟨hr, hm⟩
            refine ⟨fun k hk he hkz hu => ?_, ?_⟩
            · rcases hc k hk hu with rfl | hk
              · exact hb he
              · exact hr k hk he hkz hu
            · rcases hm with hm | ⟨k, hk, hm⟩
              · split at hm
                · rename_i hr
                  rcases List.mem_cons.1 hm with rfl | hm
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
                    exact .inr ⟨j, h1, h2, rfl, hr⟩
                  · exact .inl hm
                · exact .inl hm
              · exact .inr ⟨k, by omega, hm⟩
          · rintro ⟨hr, hm⟩
            refine ⟨fun k hk => hr k (by omega), ?_⟩
            rcases hm with hm | ⟨k, hk, hu, rfl, h4, h5⟩
            · left
              split
              · exact List.mem_cons_of_mem _ hm
              · exact hm
            · rcases hc k hk hu with rfl | hk
              · left
                rw [ite_eq_left (by simp [h4, h5])]
                exact List.mem_cons_self
              · exact .inr ⟨k, hk, hu, rfl, h4, h5⟩

theorem escapesLoop_spec (h : x.Ok ts) (w : List Char) (e z n lo : Nat) (o : Option Nat)
    (ho : NextUse ts w lo o) (hf : ts.length < n + lo) (hn : 0 < n) :
    x.escapesLoop e z n o = true ↔ ∃ j, lo ≤ j ∧ e < j ∧ j < z ∧ Use ts w j ∧
      (At ts (j + 1) [.punct '.', .ident] && called ts (j + 2)) = false := by
  induction n generalizing lo o with
  | zero => omega
  | succ n ih =>
    cases o with
    | none =>
      rw [escapesLoop]
      refine ⟨fun h => (by cases h), ?_⟩
      rintro ⟨j, hj, -, -, hu, -⟩
      exact absurd hu (ho j hj)
    | some j =>
      obtain ⟨h1, h2, h3⟩ := ho
      have hjl := use_lt h2
      have hc (k : Nat) (hk : lo ≤ k) (hu : Use ts w k) : k = j ∨ j + 1 ≤ k := by
        rcases Nat.lt_or_ge k j with hkj | hkj
        · exact absurd hu (h3 k hk hkj)
        · omega
      rw [escapesLoop, h.row_eq, h.call_eq]
      split
      · refine ⟨fun h => (by cases h), ?_⟩
        rintro ⟨k, hk, -, hkz, hu, -⟩
        have := hc k hk hu
        omega
      · rename_i hz
        split
        · rename_i hb
          rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
          exact ⟨fun _ => ⟨j, h1, hb.1, by omega, h2, hb.2⟩, fun _ => rfl⟩
        · rename_i hb
          rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
          rw [ih (j + 1) _ (h.next_eq h2) (by omega) (by omega)]
          constructor
          · rintro ⟨k, hk, hr⟩
            exact ⟨k, by omega, hr⟩
          · rintro ⟨k, hk, he, hkz, hu, hr⟩
            rcases hc k hk hu with rfl | hk
            · exact absurd ⟨he, hr⟩ hb
            · exact ⟨k, hk, he, hkz, hu, hr⟩

/-- Where a constructor binds, the variable is an identifier five tokens before. -/
theorem binds_parts {c e : Nat} (h : binds ts c = some e) :
    5 ≤ c ∧ c + 2 ≤ e ∧ ∃ t, ts[c - 5]? = some t ∧ (t.kind == .ident) = true := by
  unfold binds at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨hc.1.1, ?_, ?_⟩
    · have := (Option.filter_eq_some_iff.1 h).1
      unfold builds at this
      split at this
      · exact (close_bounds this).1
      · cases this
    · have ha := hc.1.2
      unfold At at ha
      rcases Nat.lt_or_ge (c - 5) ts.length with hl | hl
      · rw [List.drop_eq_getElem_cons hl, Row, Bool.and_eq_true] at ha
        exact ⟨_, List.getElem?_eq_getElem hl, ha.1⟩
      · rw [List.drop_eq_nil_of_le hl, Row] at ha
        cases ha
  · cases h

theorem same_use {i j : Nat} {t : Token} (ht : ts[i]? = some t) (hk : (t.kind == .ident) = true) :
    (same ts i j && !After ts j (.punct '.')) = true ↔ Use ts t.text j := by
  simp only [same, ht, hk, Use, Option.any_some, Bool.true_and, Bool.and_eq_true,
    Option.any_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨u, h1, h2⟩, h3⟩
    exact ⟨⟨u, h1, h2.symm⟩, h3⟩
  · rintro ⟨⟨u, h1, h2⟩, h3⟩
    exact ⟨⟨u, h1, h2.symm⟩, h3⟩

theorem Ok.first_eq (h : x.Ok ts) {i : Nat} {t : Token} (ht : ts[i]? = some t) :
    NextUse ts t.text (i + 1) x.nexts[i]?.join := by
  obtain ⟨o, ho, hn⟩ := h.nexts i t ht
  rw [ho]
  exact hn

theorem Ok.size_eq (h : x.Ok ts) : x.toks.size = ts.length := by
  rw [← h.toks, Array.length_toList]

theorem Ok.escapes_eq (h : x.Ok ts) (c : Nat) : x.escapesAt c = escapes ts c := by
  unfold escapesAt Models.GoGrpcClient.escapes
  rw [h.binds_eq]
  cases hb : binds ts c with
  | none => rfl
  | some e =>
    simp only [Option.any_some, h.closeAt_eq]
    cases close ts (e + 1) with
    | none => rfl
    | some z =>
      obtain ⟨h5, he, t, ht, hk⟩ := binds_parts hb
      simp only [Option.any_some]
      rw [Bool.eq_iff_iff, escapesLoop_spec h t.text e z _ (c - 5 + 1) _ (h.first_eq ht)
        (by rw [h.size_eq]; omega) (Nat.succ_pos _), someFrom_iff]
      constructor
      · rintro ⟨j, -, h1, h2, hu, hr⟩
        exact ⟨j, h1, h2, by rw [(same_use ht hk).2 hu, hr]; rfl⟩
      · rintro ⟨j, h1, h2, hr⟩
        rw [Bool.and_eq_true, same_use ht hk, Bool.not_eq_true'] at hr
        exact ⟨j, by omega, h1, h2, hr.1, hr.2⟩

theorem Ok.bound_eq (h : x.Ok ts) (c m : Nat) : m ∈ x.boundTo c ↔ callsBound ts c m = true := by
  unfold boundTo callsBound
  rw [h.binds_eq]
  cases hb : binds ts c with
  | none => simp
  | some e =>
    simp only [h.closeAt_eq, Option.any_some]
    cases close ts (e + 1) with
    | none => simp
    | some z =>
      obtain ⟨h5, he, t, ht, hk⟩ := binds_parts hb
      simp only [Option.any_some]
      rw [usesLoop_spec h t.text e z _ (c - 5 + 1) _ _ (h.first_eq ht) (by rw [h.size_eq]; omega) _
        (Nat.succ_pos _)]
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      have hkept : kept ts (c - 5) (e + 1) z = true ↔
          ∀ j, c - 5 + 1 ≤ j → e < j → j < z → Use ts t.text j → reads ts j = true := by
        unfold kept
        rw [allFrom_iff]
        constructor
        · intro hr j _ h1 h2 hu
          have := hr j h1 h2
          have hs := (same_use ht hk).2 hu
          rw [Bool.and_eq_true] at hs
          simpa [hs.1] using this
        · intro hr j h1 h2
          by_cases ha : After ts j (.punct '.') = true
          · simp [reads, ha]
          · by_cases hs : same ts (c - 5) j = true
            · rw [hr j (by omega) h1 h2 ((same_use ht hk).1 (by simp [hs, ha]))]
              simp
            · simp [hs]
      rw [hkept]
      constructor
      · rintro ⟨hr, hm | ⟨j, h1, hu, rfl, h3, h4⟩⟩
        · exact absurd hm List.not_mem_nil
        · have hs := (same_use ht hk).2 hu
          rw [Bool.and_eq_true] at hs
          exact ⟨by omega, hs.1, hs.2, h3, h4, hr⟩
      · rintro ⟨h1, h2, h3, h4, h6, hr⟩
        refine ⟨hr, .inr ⟨m - 2, by omega, (same_use ht hk).1 (by rw [h2, h3]; rfl), by omega,
          by omega, by omega⟩⟩

theorem Ok.methods_eq (h : x.Ok ts) (c m : Nat) :
    m ∈ x.methodsOf c ↔ (callsBuilt ts c m || callsBound ts c m) = true := by
  unfold methodsOf callsBuilt
  rw [h.builds_eq, Bool.or_eq_true, ← h.bound_eq]
  cases builds ts c with
  | none => simp
  | some e =>
    simp only [List.mem_cons, Option.any_some, beq_iff_eq]
    exact or_congr eq_comm Iff.rfl

end Index

end GoGrpcClient
