module

public import Models.GoGrpcConn
public import Plugins.Shared.Go.Brackets
public import Plugins.Shared.Go.Rows
public import Std.Data.HashSet

@[expose] public section

/-!
# Functions and uses

One pass from the start of the file. For each token it keeps the last place that ends a function or
starts one, the last `func`, whether a `New…Client(…)` takes the token as its argument, and whether
the token may set the name that it is.
-/

namespace GoGrpcConn

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcConn Shared.Go

/-- The tokens, and `close` and `comma` at each position. -/
structure File where
  tokens : Array Token
  ends : Brackets

def File.of (a : Array Token) : File := ⟨a, brackets a⟩

def File.close (f : File) (i : Nat) : Option Nat := f.ends.close i

/-- The table says what the model says. -/
abbrev File.Right (f : File) : Prop := f.ends.Right f.tokens.toList

theorem File.of_right (a : Array Token) : (File.of a).Right := brackets_right a

theorem File.Right.close {f : File} (h : f.Right) (i : Nat) :
    f.close i = Models.GoScope.close f.tokens.toList i := Brackets.Right.close h i

/-- `argument` of the model. -/
def File.argument (f : File) (i k : Nat) : Option Nat := f.ends.argument f.tokens i k

theorem File.Right.argument {f : File} (h : f.Right) (i k : Nat) :
    f.argument i k = Models.GoScope.argument f.tokens.toList i k := Brackets.Right.argument h i k

/-- The token at `j` has the text `x`. -/
def TextIs (ts : List Token) (j : Nat) (x : List Char) : Prop := ∃ t, ts[j]? = some t ∧ t.text = x

/-- The brackets that are open at `i`, less those that close there and never open. -/
def depth (ts : List Token) (i : Nat) : Int :=
  (ts.take i).foldl
    (fun (d : Int) t => if isOpen t then d + 1 else if isClose t then d - 1 else d) 0

def deeper (t : Token) (d : Int) : Int := if isOpen t then d + 1 else if isClose t then d - 1 else d

theorem outside_eq (ts : List Token) (i : Nat) : outside ts i = (depth ts i == 0) := by rfl

theorem depth_succ {ts : List Token} {i : Nat} {t : Token} (h : ts[i]? = some t) :
    depth ts (i + 1) = deeper t (depth ts i) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp only [depth, List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons,
    List.foldl_nil, deeper]

/-- A function starts or ends at `k`, outside every bracket. -/
def barrier (ts : List Token) (k : Nat) : Bool :=
  outside ts k && (At ts k [.word "func"] || After ts k (.punct '}'))

/-- One more than the last barrier before `n`, or 0. -/
def floorAt (ts : List Token) : Nat → Nat
  | 0 => 0
  | n + 1 => if barrier ts n then n + 1 else floorAt ts n

/-- One more than the last `func` before `n`, or 0. -/
def funcAt (ts : List Token) : Nat → Nat
  | 0 => 0
  | n + 1 => if At ts n [.word "func"] then n + 1 else funcAt ts n

theorem inBody_eq (ts : List Token) (v b : Nat) :
    inBody ts v b = decide (floorAt ts (b + 1) ≤ v) := by
  rw [Bool.eq_iff_iff, inBody, allFrom_iff, decide_eq_true_eq]
  generalize b + 1 = n
  induction n with
  | zero => simp [floorAt]
  | succ n ih =>
    unfold floorAt
    by_cases h : barrier ts n = true
    · rw [ite_eq_left h]
      refine ⟨fun hk => Nat.lt_of_not_le fun hv => ?_, fun hv k hk hn => (by omega)⟩
      have := hk n hv (Nat.lt_succ_self n)
      rw [show (_ && _) = true from h] at this
      cases this
    · rw [ite_eq_right h, ← ih]
      refine ⟨fun hk k hv hn => hk k hv (by omega), fun hk k hv hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact hk k hv hn
      · rw [Bool.not_eq_true'] at *
        exact Bool.not_eq_true _ ▸ h

theorem lt_funcAt {ts : List Token} {w n : Nat} :
    w < funcAt ts n ↔ ∃ v, w ≤ v ∧ v < n ∧ At ts v [.word "func"] = true := by
  induction n with
  | zero => simp [funcAt]
  | succ n ih =>
    unfold funcAt
    split
    · rename_i h
      refine ⟨fun hw => ⟨n, by omega, by omega, h⟩, fun ⟨v, _, _, _⟩ => by omega⟩
    · rename_i h
      rw [ih]
      refine ⟨fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, by omega, h3⟩, fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, ?_, h3⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
      · exact h2
      · exact absurd h3 h

theorem someFrom_iff {p : Nat → Bool} {a b : Nat} :
    someFrom p a b = true ↔ ∃ j, a ≤ j ∧ j < b ∧ p j = true := by
  rw [someFrom, Bool.not_eq_true', ← Bool.not_eq_true, allFrom_iff]
  simp

theorem literalBefore_eq (ts : List Token) (a u : Nat) :
    literalBefore ts a u = decide (floorAt ts (a + 1) < funcAt ts u) := by
  rw [Bool.eq_iff_iff, literalBefore, someFrom_iff, decide_eq_true_eq, lt_funcAt]
  simp only [inBody_eq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨j, _, h2, h3, h4⟩ => ⟨j, h4, h2, h3⟩,
    fun ⟨j, h1, h2, h3⟩ => ⟨j, by omega, h2, h3, h1⟩⟩

/-- `s` with the end of the block, if it has one. -/
def withEnd (s : Std.HashSet Nat) : Option Nat → Std.HashSet Nat
  | some z => s.insert z
  | none => s

/-- `s` holds the end of each block that starts two places after a `k < i` with `p k`. -/
def Closes (ts : List Token) (p : Nat → Bool) (i : Nat) (s : Std.HashSet Nat) : Prop :=
  ∀ z, s.contains z = true ↔ ∃ k < i, p k = true ∧ close ts (k + 2) = some z

theorem Closes.zero (ts : List Token) (p : Nat → Bool) : Closes ts p 0 ∅ := by
  intro z
  simp

theorem Closes.succ {ts : List Token} {p : Nat → Bool} {i : Nat} {s : Std.HashSet Nat}
    (h : Closes ts p i s) :
    Closes ts p (i + 1) (if p i then withEnd s (close ts (i + 2)) else s) := by
  intro z
  have old : (∃ k < i + 1, p k = true ∧ close ts (k + 2) = some z) ↔
      (p i = true ∧ close ts (i + 2) = some z) ∨ s.contains z = true := by
    rw [h z]
    constructor
    · rintro ⟨k, hk, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact .inr ⟨k, hk, hp⟩
      · exact .inl hp
    · rintro (hp | ⟨k, hk, hp⟩)
      · exact ⟨i, Nat.lt_succ_self i, hp⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, hp⟩
  rw [old]
  cases hp : p i
  · simp
  · cases hz : close ts (i + 2) <;> simp [withEnd]

/-- The head of a method: `func (` outside every bracket. -/
def receiver (ts : List Token) (k : Nat) : Bool :=
  At ts k [.word "func", .punct '('] && depth ts k == 0

/-- `n` is below `r` when an interface that starts before `i` ends after `n`. -/
def Reach (ts : List Token) (i r : Nat) : Prop :=
  ∀ n, n < r ↔ ∃ k < i, At ts k [.word "interface", .punct '{'] = true ∧
    ∃ z, close ts (k + 2) = some z ∧ n < z

def farther (r : Nat) : Option Nat → Nat
  | some z => max r z
  | none => r

theorem Reach.succ {ts : List Token} {i r : Nat} (h : Reach ts i r) :
    Reach ts (i + 1) (if At ts i [.word "interface", .punct '{'] then
      farther r (close ts (i + 2)) else r) := by
  intro n
  have old : (∃ k < i + 1, At ts k [.word "interface", .punct '{'] = true ∧
      ∃ z, close ts (k + 2) = some z ∧ n < z) ↔ (At ts i [.word "interface", .punct '{'] = true ∧
        ∃ z, close ts (i + 2) = some z ∧ n < z) ∨ n < r := by
    rw [h n]
    constructor
    · rintro ⟨k, hk, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact .inr ⟨k, hk, hp⟩
      · exact .inl hp
    · rintro (hp | ⟨k, hk, hp⟩)
      · exact ⟨i, Nat.lt_succ_self i, hp⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, hp⟩
  rw [old]
  cases At ts i [.word "interface", .punct '{']
  · simp
  · cases close ts (i + 2) with
    | none => simp [farther]
    | some z => simp only [farther, ite_true, true_and, Option.some.injEq, exists_eq_left']; omega

/-- `declared` of the model. `heads` holds the ends of the receivers before `n`. -/
def File.declared (f : File) (heads : Std.HashSet Nat) (reach n : Nat) : Bool :=
  decide (n < reach) || after f.tokens n (.word "func") ||
    (after f.tokens n (.punct ')') && heads.contains (n - 1))

theorem File.declared_eq {f : File} {n reach : Nat} {heads : Std.HashSet Nat}
    (hh : Closes f.tokens.toList (receiver f.tokens.toList) n heads)
    (hr : Reach f.tokens.toList n reach) :
    f.declared heads reach n = Models.GoScope.declared f.tokens.toList n := by
  rw [Bool.eq_iff_iff]
  simp only [File.declared, Models.GoScope.declared, after_eq, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, someFrom_iff, hh (n - 1), hr n, receiver, outside_eq, Nat.zero_le, true_and,
    beq_iff_eq, Option.any_eq_true]
  constructor
  · rintro ((⟨k, hk, hi, z, hz, hn⟩ | h) | ⟨h, k, hk, ⟨h1, h2⟩, h3⟩)
    · exact .inr ⟨k, hk, hi, z, hz, hn⟩
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨h, k, hk, ⟨h1, h2⟩, h3⟩)
  · rintro ((h | ⟨h, k, hk, ⟨h1, h2⟩, h3⟩) | ⟨k, hk, hi, z, hz, hn⟩)
    · exact .inl (.inr h)
    · exact .inr ⟨h, k, hk, ⟨h1, h2⟩, h3⟩
    · exact .inl (.inl ⟨k, hk, hi, z, hz, hn⟩)

/-- `constructs` of the model. -/
def File.constructs (f : File) (heads : Std.HashSet Nat) (reach c : Nat) : Bool :=
  isCalled f.tokens c &&
    (f.tokens[c]?.any fun t =>
      "New".toList.isPrefixOf t.text && "Client".toList.isSuffixOf t.text &&
        decide ("New".toList.length + "Client".toList.length < t.text.length)) &&
    (f.argument (c + 2) 0).isSome && (f.argument (c + 2) 1).isNone && !f.declared heads reach c

theorem File.Right.constructs {f : File} (h : f.Right) {c reach : Nat} {heads : Std.HashSet Nat}
    (hh : Closes f.tokens.toList (receiver f.tokens.toList) c heads)
    (hr : Reach f.tokens.toList c reach) :
    f.constructs heads reach c = Models.GoGrpcClient.constructs f.tokens.toList c := by
  simp only [File.constructs, Models.GoGrpcClient.constructs, named, isCalled_eq, h.argument,
    File.declared_eq hh hr, Array.getElem?_toList]
  rw [Bool.and_comm (called _ _)]

/-- `selected` of the model. -/
def isSelected (a : Array Token) (j : Nat) : Bool :=
  row a (j + 1) [.punct '.'] && !row a (j + 2) [.punct '.']

theorem isSelected_eq (a : Array Token) (j : Nat) : isSelected a j = selected a.toList j := by
  simp only [isSelected, selected, row_eq]

def isHead (a : Array Token) (i : Nat) : Bool :=
  row a i [.word "if"] || row a i [.word "for"] || row a i [.word "switch"] ||
    row a i [.word "case"]

/-- The use at `j` may change the variable: `reads` of the model is false there, or a `*` stands
before it. `groups` holds the ends of the `const (…)` before `j`. -/
def File.sets (f : File) (groups : Std.HashSet Nat) (j : Nat) : Bool :=
  let a := f.tokens
  !(after a j (.punct '.') || (!after a j (.punct '&') && (isSelected a j ||
    (row a (j + 1) [.punct ')'] &&
      !(match f.close j with | some z => groups.contains z | none => false) &&
      (!after a j (.punct '(') ||
        (after a (j - 1) .ident && (a[j - 2]?.any fun t => a[j - 2 + 1]?.any fun u =>
          u.start == size t.text t.start) && !isHead a (j - 2))))))) || after a j (.punct '*')

/-- The use at `j` may change the variable, as the model says it. -/
def sets (ts : List Token) (j : Nat) : Bool := !(reads ts j && !After ts j (.punct '*'))

theorem File.Right.sets {f : File} (h : f.Right) {j : Nat} {groups : Std.HashSet Nat}
    (hg : Closes f.tokens.toList (fun k => At f.tokens.toList k [.word "const", .punct '(']) j
      groups) :
    f.sets groups j = GoGrpcConn.sets f.tokens.toList j := by
  have key : (match f.close j with | some z => groups.contains z | none => false) =
      inGroup f.tokens.toList "const" '(' j := by
    rw [h.close, Bool.eq_iff_iff, inGroup, someFrom_iff]
    simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, Nat.zero_le, true_and]
    cases hz : Models.GoScope.close f.tokens.toList j with
    | none => simp
    | some z =>
      simp only [hg z, Option.some.injEq]
      exact ⟨fun ⟨k, hk, hp, hc⟩ => ⟨k, hk, hp, z, hc, z, rfl, rfl⟩,
        fun ⟨k, hk, hp, y, hc, x, hx, hxy⟩ => ⟨k, hk, hp, by rw [hc, ← hxy, ← hx]⟩⟩
  simp only [File.sets, GoGrpcConn.sets, reads, key, after_eq, isSelected_eq, row_eq, isHead,
    isHeader, touches, size_eq, Array.getElem?_toList, Bool.not_and, Bool.not_not]

/-- What one pass says of a token. `floor` counts the token itself, and `func` only those before. -/
structure Mark where
  floor : Nat
  func : Nat
  built : Bool
  sets : Bool

def markAt (ts : List Token) (i : Nat) : Mark :=
  ⟨floorAt ts (i + 1), funcAt ts i, constructed ts i, sets ts i⟩

/-- The marks from `i` on, last first. `c1` and `c2` say whether the last token and the one before
it construct a client. -/
def File.marks (f : File) : List Token → (i : Nat) → (depth : Int) → (floor func : Nat) →
    (groups heads : Std.HashSet Nat) → (reach : Nat) → (c1 c2 : Bool) → List Mark → List Mark
  | [], _, _, _, _, _, _, _, _, _, out => out
  | t :: rest, i, d, floor, func, groups, heads, reach, c1, c2, out =>
    let isFunc := row f.tokens i [.word "func"]
    let top := d == 0
    let floor := if top && (isFunc || after f.tokens i (.punct '}')) then i + 1 else floor
    let c0 := f.constructs heads reach i
    let m : Mark := ⟨floor, func, c2, f.sets groups i⟩
    f.marks rest (i + 1) (deeper t d) floor (if isFunc then i + 1 else func)
      (if row f.tokens i [.word "const", .punct '('] then withEnd groups (f.close (i + 2))
        else groups)
      (if row f.tokens i [.word "func", .punct '('] && top then withEnd heads (f.close (i + 2))
        else heads)
      (if row f.tokens i [.word "interface", .punct '{'] then farther reach (f.close (i + 2))
        else reach)
      c0 c1 (m :: out)

theorem File.Right.marks {f : File} (h : f.Right) (rest : List Token) (i : Nat)
    (groups heads : Std.HashSet Nat) (reach : Nat) (c1 c2 : Bool) (out : List Mark)
    (hd : f.tokens.toList.drop i = rest)
    (hg : Closes f.tokens.toList (fun k => At f.tokens.toList k [.word "const", .punct '(']) i
      groups)
    (hh : Closes f.tokens.toList (receiver f.tokens.toList) i heads)
    (hr : Reach f.tokens.toList i reach)
    (h1 : c1 = (decide (1 ≤ i) && Models.GoGrpcClient.constructs f.tokens.toList (i - 1)))
    (h2 : c2 = constructed f.tokens.toList i) :
    f.marks rest i (depth f.tokens.toList i) (floorAt f.tokens.toList i) (funcAt f.tokens.toList i)
        groups heads reach c1 c2 out =
      ((List.range' i rest.length).map (markAt f.tokens.toList)).reverse ++ out := by
  induction rest generalizing i groups heads reach c1 c2 out with
  | nil => simp [File.marks]
  | cons t rest ih =>
    obtain ⟨ht, hd⟩ := getElem?_of_drop hd
    unfold File.marks
    simp only [h.constructs hh hr, h.sets hg, h.close, row_eq, after_eq]
    have e1 : (if (depth f.tokens.toList i == 0) &&
        (At f.tokens.toList i [.word "func"] || After f.tokens.toList i (.punct '}')) then i + 1
        else floorAt f.tokens.toList i) = floorAt f.tokens.toList (i + 1) := rfl
    have e2 : (if At f.tokens.toList i [.word "func"] then i + 1 else funcAt f.tokens.toList i) =
      funcAt f.tokens.toList (i + 1) := rfl
    rw [e1, e2, ← depth_succ ht]
    refine (ih (i + 1) _ _ _ _ _ _ hd hg.succ hh.succ hr.succ (by simp)
      (by rw [h1]; simp [constructed])).trans ?_
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append, markAt, h2]

end GoGrpcConn
