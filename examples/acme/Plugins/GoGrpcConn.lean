module

public import Mitos.Core
public import Models.GoGrpcConn
public import Std.Data.HashMap
public import Std.Data.HashSet

public section

/-!
# The GoGrpcConn extractor

The model `Models.GoGrpcConn` looks around each token of a file, often through the whole file. The
extractor gives the same entries in the same order (`run_eq`), in time linear in the file for Go
code whose names and keys have an ordinary length: each entry copies the text of its fields. It goes
through the file a fixed number of times, with no recursion that needs stack for each token or
character:

1. `readTokens` reads the tokens of the model into an array.
2. `importList` finds the imports. A file that does not import grpc states nothing but its
   `package main`, so it stops here.
3. `File.of` gives the end of the block and the next comma for each token, and `packageNames` the
   names of the packages grpc and os.
4. `File.marks` says for each token in which function it stands, whether it is the argument of a
   `New…Client(…)`, and whether it may set the variable that it names.
5. `File.facts` adds whether its block only reads the variable after it.
6. `File.scan` meets the statements and the uses in order and gives the entries.

For each step a theorem says that it gives the model's own answer. Many functions here are one of
the model, over the array and the tables. The comment names it. A theorem named `…_eq` or
`File.Right.…` states that the two agree, for the function itself or for one that uses it.
-/

namespace GoGrpcConn

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcConn

/-! ## Reading the tokens

`step` of the model builds a literal, a comment or a number on the stack, and reads to the end of
the line for every quote that nothing closes. The loops here keep the text in reverse and the offset
at hand, and remember how far a quote of each kind is known to stay open. -/

/-- The bytes of `cs`, added to `n`. -/
def size : List Char → Nat → Nat
  | [], n => n
  | c :: cs, n => size cs (n + c.utf8Size)

theorem size_eq (cs : List Char) (n : Nat) : size cs n = n + String.utf8Len cs := by
  induction cs generalizing n with
  | nil => simp [size]
  | cons c cs ih => simp only [size, ih, String.utf8Len_cons]; omega

/-- What follows a block comment, and its offset. -/
def skipBlock : List Char → Nat → List Char × Nat
  | [], n => ([], n)
  | '*' :: '/' :: rest, n => (rest, n + 2)
  | c :: rest, n => skipBlock rest (n + c.utf8Size)

theorem skipBlock_eq (cs : List Char) (n : Nat) :
    skipBlock cs n = ((blockComment cs).2, n + String.utf8Len (blockComment cs).1) := by
  induction cs generalizing n with
  | nil => simp [skipBlock, blockComment]
  | cons c rest ih =>
    unfold skipBlock blockComment
    split
    · simp_all
    · rename_i h
      cases h
      have : String.utf8Len ['*', '/'] = 2 := by decide
      simp [this]
    · rename_i h h'
      cases h'
      split
      · simp_all
      · rename_i h2
        cases h2
        exact absurd rfl (h _ rfl)
      · rename_i h2
        cases h2
        simp only [ih, String.utf8Len_cons, Prod.mk.injEq, true_and]
        omega

/-- What follows a line comment, and its offset. -/
def skipLine : List Char → Nat → List Char × Nat
  | [], n => ([], n)
  | c :: rest, n => if c != '\n' then skipLine rest (n + c.utf8Size) else (c :: rest, n)

theorem skipLine_eq (cs : List Char) (n : Nat) :
    skipLine cs n = (cs.dropWhile (· != '\n'), n + String.utf8Len (cs.takeWhile (· != '\n'))) := by
  induction cs generalizing n with
  | nil => simp [skipLine]
  | cons c rest ih =>
    unfold skipLine
    cases h : c != '\n'
    · simp [h]
    · simp only [ih, h, ite_true, List.dropWhile_cons, List.takeWhile_cons, String.utf8Len_cons,
        Prod.mk.injEq, true_and]
      omega

/-- A name, what follows it, and its offset. -/
def readName : List Char → List Char → Nat → List Char × List Char × Nat
  | [], acc, n => (acc.reverse, [], n)
  | c :: rest, acc, n =>
    if isIdentChar c then readName rest (c :: acc) (n + c.utf8Size) else (acc.reverse, c :: rest, n)

theorem readName_eq (cs acc : List Char) (n : Nat) :
    readName cs acc n = (acc.reverse ++ cs.takeWhile isIdentChar, cs.dropWhile isIdentChar,
      n + String.utf8Len (cs.takeWhile isIdentChar)) := by
  induction cs generalizing acc n with
  | nil => simp [readName]
  | cons c rest ih =>
    unfold readName
    cases h : isIdentChar c
    · simp [h]
    · simp only [ih, h, ite_true, List.dropWhile_cons, List.takeWhile_cons, String.utf8Len_cons,
        Prod.mk.injEq, true_and, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      omega

/-- A number, what follows it, and its offset. -/
def readNumber (exps : List Char) :
    Char → List Char → List Char → Nat → List Char × List Char × Nat
  | _, [], acc, n => (acc.reverse, [], n)
  | prev, c :: rest, acc, n =>
    if isIdentChar c || c == '.' || ((c == '+' || c == '-') && exps.contains prev) then
      readNumber exps c rest (c :: acc) (n + c.utf8Size)
    else (acc.reverse, c :: rest, n)

theorem readNumber_eq (exps : List Char) (prev : Char) (cs acc : List Char) (n : Nat) :
    readNumber exps prev cs acc n = (acc.reverse ++ (digitsTail exps prev cs).1,
      (digitsTail exps prev cs).2, n + String.utf8Len (digitsTail exps prev cs).1) := by
  induction cs generalizing prev acc n with
  | nil => simp [readNumber, digitsTail]
  | cons c rest ih =>
    unfold readNumber digitsTail
    split
    · simp only [ih, String.utf8Len_cons, Prod.mk.injEq, true_and, List.reverse_cons,
        List.append_assoc, List.cons_append, List.nil_append]
      omega
    · simp

/-- A raw string, what follows it, and its offset. -/
def readRaw : List Char → List Char → Nat → Option (List Char × List Char × Nat)
  | [], _, _ => none
  | c :: rest, acc, n =>
    if c = '`' then some ((c :: acc).reverse, rest, n + c.utf8Size)
    else readRaw rest (c :: acc) (n + c.utf8Size)

theorem readRaw_eq (cs acc : List Char) (n : Nat) :
    readRaw cs acc n =
      (rawString cs).map fun r => (acc.reverse ++ r.1, r.2, n + String.utf8Len r.1) := by
  induction cs generalizing acc n with
  | nil => rfl
  | cons c rest ih =>
    unfold readRaw rawString
    split
    · simp
    · simp only [ih, Option.map_map]
      congr 1
      funext r
      simp [Nat.add_assoc, Nat.add_comm]

/-- An interpreted string or a rune with what follows it, and the offset where the reading stops. -/
def readQuoted (q : Char) :
    List Char → List Char → Nat → Option (List Char × List Char) × Nat
  | [], _, n => (none, n)
  | '\\' :: c :: rest, acc, n =>
    readQuoted q rest (c :: '\\' :: acc) (n + ('\\'.utf8Size + c.utf8Size))
  | c :: rest, acc, n =>
    if c = q then (some ((c :: acc).reverse, rest), n + c.utf8Size)
    else if c = '\n' then (none, n)
    else readQuoted q rest (c :: acc) (n + c.utf8Size)

/-- Every `q` in `cs` that starts before the offset `d` opens a literal that nothing closes. `cs`
starts at the offset `n`. -/
def Dead (q : Char) (cs : List Char) (n d : Nat) : Prop :=
  ∀ pre rest, cs = pre ++ q :: rest → n + String.utf8Len pre < d → quoted q rest = none

theorem Dead.drop {q : Char} {text rest : List Char} {n d : Nat} (h : Dead q (text ++ rest) n d) :
    Dead q rest (n + String.utf8Len text) d := by
  intro pre post he hn
  refine h (text ++ pre) post (by rw [he, List.append_assoc]) ?_
  rw [String.utf8Len_append]
  omega

theorem quoted_cons {q c : Char} {rest : List Char} (h : c = '\\' → rest = []) :
    quoted q (c :: rest) = if c = q then some ([c], rest) else if c = '\n' then none
      else (quoted q rest).map fun r => (c :: r.1, r.2) := by
  rw [quoted]
  rintro d ds rfl rfl
  exact absurd (h rfl) (by simp)

theorem readQuoted_cons {q c : Char} {rest acc : List Char} {n : Nat} (h : c = '\\' → rest = []) :
    readQuoted q (c :: rest) acc n = if c = q then (some ((c :: acc).reverse, rest), n + c.utf8Size)
      else if c = '\n' then (none, n) else readQuoted q rest (c :: acc) (n + c.utf8Size) := by
  rw [readQuoted]
  rintro d ds rfl rfl
  exact absurd (h rfl) (by simp)

theorem readQuoted_spec {q : Char} (hq : q ≠ '\\') (k : Nat) (cs acc : List Char) (n : Nat)
    (hk : cs.length < k) :
    (readQuoted q cs acc n).1 = (quoted q cs).map (fun r => (acc.reverse ++ r.1, r.2)) ∧
      (∀ r, quoted q cs = some r → (readQuoted q cs acc n).2 = n + String.utf8Len r.1) ∧
      (quoted q cs = none → Dead q cs n (readQuoted q cs acc n).2) := by
  induction k generalizing cs acc n with
  | zero => omega
  | succ k ih =>
    rcases cs with _ | ⟨c, rest⟩
    · refine ⟨rfl, fun r h => (by simp [quoted] at h), fun _ pre rest h => ?_⟩
      simp at h
    by_cases h : c = '\\' → rest = []
    · rw [quoted_cons h, readQuoted_cons h]
      by_cases hc : c = q
      · simp [hc]
      · by_cases hl : c = '\n'
        · simp only [hl, ite_true, show ¬ '\n' = q from fun e => hc (hl.trans e), ite_false]
          refine ⟨rfl, fun r hr => (by cases hr), fun _ pre post _ hlt => ?_⟩
          omega
        · simp only [hc, hl, ite_false]
          obtain ⟨h1, h2, h3⟩ := ih rest (c :: acc) (n + c.utf8Size) (by simp at hk; omega)
          refine ⟨?_, fun r hr => ?_, fun hn => ?_⟩
          · rw [h1, Option.map_map]
            congr 1
            funext r
            simp
          · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
            rw [h2 r' hr']
            simp only [String.utf8Len_cons]
            omega
          · have hn := Option.map_eq_none_iff.1 hn
            intro pre post he hlt
            match pre with
            | [] => cases he; exact absurd rfl hc
            | _ :: pre =>
              cases he
              refine h3 hn pre post rfl ?_
              simp only [String.utf8Len_cons] at hlt
              omega
    · obtain ⟨rfl, hr⟩ := Classical.not_imp.1 h
      obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hr
      obtain ⟨h1, h2, h3⟩ := ih rest (c :: '\\' :: acc) (n + ('\\'.utf8Size + c.utf8Size))
        (by simp at hk; omega)
      simp only [readQuoted, quoted]
      refine ⟨?_, fun r hr => ?_, fun hm => ?_⟩
      · rw [h1, Option.map_map]
        congr 1
        funext r
        simp
      · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
        rw [h2 r' hr']
        simp only [String.utf8Len_cons]
        omega
      · have hn := Option.map_eq_none_iff.1 hm
        intro pre post he hlt
        match pre with
        | [] => cases he; exact absurd rfl hq
        | [_] => cases he; exact hn
        | _ :: _ :: pre =>
          cases he
          refine h3 hn pre post rfl ?_
          simp only [String.utf8Len_cons] at hlt
          omega

/-- What the lexer reads next: a token, unless it was a space or a comment, what follows, its
offset, and how far no `"` and no `'` closes. -/
structure Read where
  token : Option Token
  rest : List Char
  start : Nat
  double : Nat
  single : Nat

/-- The literal in the quotes `q` that opens at `n`, before `rest`. Up to `d` none closes. -/
def literal (q : Char) (kind : Kind) (rest : List Char) (n d : Nat) :
    Option Token × List Char × Nat × Nat :=
  if n < d then (some ⟨.bad, n, [q]⟩, rest, n + q.utf8Size, d)
  else match readQuoted q rest [q] (n + q.utf8Size) with
    | (some (text, rest), m) => (some ⟨kind, n, text⟩, rest, m, d)
    | (none, m) => (some ⟨.bad, n, [q]⟩, rest, n + q.utf8Size, m)

def next (n double single : Nat) : List Char → Read
  | [] => ⟨none, [], n, double, single⟩
  | '/' :: '/' :: rest => let r := skipLine rest (n + 2); ⟨none, r.1, r.2, double, single⟩
  | '/' :: '*' :: rest => let r := skipBlock rest (n + 2); ⟨none, r.1, r.2, double, single⟩
  | '"' :: rest =>
    let r := literal '"' .interpreted rest n double
    ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, single⟩
  | '\'' :: rest =>
    let r := literal '\'' .rune rest n single
    ⟨r.1, r.2.1, r.2.2.1, double, r.2.2.2⟩
  | '`' :: rest =>
    match readRaw rest ['`'] (n + 1) with
    | some r => ⟨some ⟨.raw, n, r.1⟩, r.2.1, r.2.2, double, single⟩
    | none => ⟨some ⟨.bad, n, ['`']⟩, rest, n + 1, double, single⟩
  | c :: rest =>
    if isSpace c then ⟨none, rest, n + c.utf8Size, double, single⟩
    else if isLetter c then
      let r := readName rest [c] (n + c.utf8Size)
      ⟨some ⟨.ident, n, r.1⟩, r.2.1, r.2.2, double, single⟩
    else if c.isDigit || (c == '.' && rest.head?.any Char.isDigit) then
      let exps := if c == '0' && (rest.head? == some 'x' || rest.head? == some 'X')
        then ['p', 'P'] else ['e', 'E']
      let r := readNumber exps c rest [c] (n + c.utf8Size)
      ⟨some ⟨.number, n, r.1⟩, r.2.1, r.2.2, double, single⟩
    else ⟨some ⟨.punct, n, [c]⟩, rest, n + c.utf8Size, double, single⟩

/-- What the model's `step` says of a token that starts at `n`. -/
def stepToken (n : Nat) (cs : List Char) : Option Token :=
  ((step cs).1.map fun k => ⟨k, n, (step cs).2.1⟩).filter fun t => t.kind != .comment

theorem literal_spec {q : Char} (hq : q ≠ '\\') (kind : Kind) (rest : List Char) (n d : Nat)
    (hd : Dead q (q :: rest) n d) :
    let r := literal q kind rest n d
    match quoted q rest with
    | some p => r.1 = some ⟨kind, n, q :: p.1⟩ ∧ r.2.1 = p.2 ∧
        r.2.2.1 = n + String.utf8Len (q :: p.1) ∧ Dead q r.2.1 r.2.2.1 r.2.2.2
    | none => r.1 = some ⟨.bad, n, [q]⟩ ∧ r.2.1 = rest ∧ r.2.2.1 = n + String.utf8Len [q] ∧
        Dead q r.2.1 r.2.2.1 r.2.2.2 := by
  intro r
  have hd' : Dead q rest (n + String.utf8Len [q]) d := Dead.drop (text := [q]) hd
  obtain ⟨h1, h2, h3⟩ := readQuoted_spec hq _ rest [q] (n + q.utf8Size) (Nat.lt_succ_self _)
  simp only [String.utf8Len_cons, String.utf8Len_nil, Nat.zero_add] at hd' ⊢
  by_cases hn : n < d
  · have := hd [] rest rfl (by simpa using hn)
    simp only [this, r, literal, hn, ite_true]
    exact ⟨trivial, trivial, trivial, hd'⟩
  · cases hp : quoted q rest with
    | none =>
      rw [hp, Option.map_none] at h1
      have h3 := h3 hp
      simp only [r, literal, hn, ite_false]
      rw [show readQuoted q rest [q] (n + q.utf8Size) =
        (none, (readQuoted q rest [q] (n + q.utf8Size)).2) from Prod.ext h1 rfl]
      exact ⟨rfl, rfl, rfl, h3⟩
    | some p =>
      rw [hp, Option.map_some] at h1
      have h2 := h2 p hp
      simp only [r, literal, hn, ite_false]
      rw [show readQuoted q rest [q] (n + q.utf8Size) =
        (some ([q].reverse ++ p.1, p.2), n + q.utf8Size + String.utf8Len p.1) from Prod.ext h1 h2]
      refine ⟨rfl, rfl, by simp only []; omega, ?_⟩
      have := quoted_append q rest hp
      rw [← this] at hd'
      exact hd'.drop

theorem next_spec (n double single : Nat) (cs : List Char) (h1 : Dead '"' cs n double)
    (h2 : Dead '\'' cs n single) :
    let r := next n double single cs
    r.token = stepToken n cs ∧ r.rest = (step cs).2.2 ∧
      r.start = n + String.utf8Len (step cs).2.1 ∧ Dead '"' r.rest r.start r.double ∧
      Dead '\'' r.rest r.start r.single := by
  intro r
  suffices h : r.token = stepToken n cs ∧ r.rest = (step cs).2.2 ∧
      r.start = n + String.utf8Len (step cs).2.1 ∧
      (r.double = double ∨ Dead '"' r.rest r.start r.double) ∧
      (r.single = single ∨ Dead '\'' r.rest r.start r.single) by
    obtain ⟨ht, hr, hs, hd, hq⟩ := h
    by_cases hc : cs = []
    · subst hc
      refine ⟨ht, hr, hs, ?_, ?_⟩ <;> rw [hr] <;> intro pre rest he <;> simp [step] at he
    have hcat := (step_spec cs hc).1
    rw [← hcat] at h1 h2
    refine ⟨ht, hr, hs, ?_, ?_⟩
    · rcases hd with hd | hd
      · rw [hd, hr, hs]; exact h1.drop
      · exact hd
    · rcases hq with hq | hq
      · rw [hq, hr, hs]; exact h2.drop
      · exact hq
  have hsl : '/'.utf8Size = 1 ∧ '*'.utf8Size = 1 ∧ '`'.utf8Size = 1 := by decide
  simp only [r]
  unfold next stepToken step
  split
  · simp
  · simp only [skipLine_eq, String.utf8Len_cons, hsl]
    exact ⟨rfl, trivial, by omega, .inl trivial, .inl trivial⟩
  · simp only [skipBlock_eq, String.utf8Len_cons, hsl]
    exact ⟨rfl, trivial, by omega, .inl trivial, .inl trivial⟩
  · rename_i rest
    have h := literal_spec (q := '"') (by decide) .interpreted rest n double h1
    simp only at h ⊢
    split at h <;> rename_i hq <;> rw [hq] <;> obtain ⟨a, b, c, d⟩ := h
    · exact ⟨a, b, c, .inr d, .inl trivial⟩
    · exact ⟨a, b, c, .inr d, .inl trivial⟩
  · rename_i rest
    have h := literal_spec (q := '\'') (by decide) .rune rest n single h2
    simp only at h ⊢
    split at h <;> rename_i hq <;> rw [hq] <;> obtain ⟨a, b, c, d⟩ := h
    · exact ⟨a, b, c, .inl trivial, .inr d⟩
    · exact ⟨a, b, c, .inl trivial, .inr d⟩
  · simp only [readRaw_eq]
    rename_i rest
    cases rawString rest with
    | none => exact ⟨rfl, rfl, by simp [hsl], .inl rfl, .inl rfl⟩
    | some p =>
      refine ⟨rfl, rfl, ?_, .inl rfl, .inl rfl⟩
      simp only [Option.map_some, String.utf8Len_cons, hsl]
      omega
  · rename_i c rest _ _ _ _ _
    by_cases hc : isSpace c = true
    · simp [hc]
    simp only [hc, Bool.false_eq_true, ite_false]
    by_cases hc : isLetter c = true
    · simp only [hc, ite_true, readName_eq, String.utf8Len_cons]
      exact ⟨rfl, trivial, by omega, .inl trivial, .inl trivial⟩
    simp only [hc, Bool.false_eq_true, ite_false]
    split
    · simp only [readNumber_eq, String.utf8Len_cons]
      exact ⟨rfl, trivial, by omega, .inl trivial, .inl trivial⟩
    · exact ⟨rfl, rfl, by simp, .inl rfl, .inl rfl⟩

/-- The tokens of `cs` that are no comment, after those in `out`. -/
def lexFrom : Nat → List Char → (n double single : Nat) → Array Token → Array Token
  | 0, _, _, _, _, out => out
  | _ + 1, [], _, _, _, out => out
  | k + 1, c :: cs, n, double, single, out =>
    match next n double single (c :: cs) with
    | ⟨none, rest, n, double, single⟩ => lexFrom k rest n double single out
    | ⟨some t, rest, n, double, single⟩ => lexFrom k rest n double single (out.push t)

theorem lexFrom_eq (k : Nat) (cs : List Char) (n double single : Nat) (out : Array Token)
    (h1 : Dead '"' cs n double) (h2 : Dead '\'' cs n single) :
    (lexFrom k cs n double single out).toList =
      out.toList ++ (lex.go k cs n).filter fun t => t.kind != .comment := by
  induction k generalizing cs n double single out with
  | zero => simp [lexFrom, lex.go]
  | succ k ih =>
    rcases cs with _ | ⟨c, cs⟩
    · simp [lexFrom, lex.go]
    obtain ⟨ht, hr, hs, h1, h2⟩ := next_spec n double single (c :: cs) h1 h2
    unfold lexFrom lex.go
    generalize next n double single (c :: cs) = r at ht hr hs h1 h2
    obtain ⟨t, rest, m, d, e⟩ := r
    simp only at ht hr hs h1 h2
    unfold stepToken at ht
    generalize step (c :: cs) = p at ht hr hs
    obtain ⟨kind, text, rest'⟩ := p
    simp only at ht hr hs
    subst hr hs
    cases kind with
    | none =>
      cases ht
      exact ih _ _ _ _ _ h1 h2
    | some kind =>
      simp only [Option.map_some, Option.filter_some] at ht
      cases hk : kind != .comment <;> simp only [hk, ite_true] at ht <;> cases ht
      · simp only [List.filter_cons, hk, ih _ _ _ _ _ h1 h2, Bool.false_eq_true, ite_false]
      · simp only [List.filter_cons, hk, ih _ _ _ _ _ h1 h2, Array.toList_push, ite_true,
          List.append_assoc, List.cons_append, List.nil_append]

/-- The tokens of the model, in an array. -/
def readTokens (cs : List Char) : Array Token := lexFrom (cs.length + 1) cs 0 0 0 .empty

theorem readTokens_eq (cs : List Char) : (readTokens cs).toList = tokens cs := by
  unfold readTokens tokens lex
  rw [lexFrom_eq _ _ _ _ _ _ (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _))]
  rfl

/-! ## Tokens by position -/

theorem drop_of_getElem? {α : Type} {l : List α} {i : Nat} {t : α} (h : l[i]? = some t) :
    l.drop i = t :: l.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.drop_eq_getElem_cons hi

theorem getElem?_of_drop {α : Type} {l rest : List α} {i : Nat} {t : α}
    (h : l.drop i = t :: rest) : l[i]? = some t ∧ l.drop (i + 1) = rest := by
  have h0 : (l.drop i)[0]? = some t := by rw [h]; rfl
  rw [List.getElem?_drop, Nat.add_zero] at h0
  exact ⟨h0, by rw [← List.drop_drop, h]; rfl⟩

/-- `At` of the model. -/
def row (a : Array Token) : Nat → List Pat → Bool
  | _, [] => true
  | i, p :: ps =>
    match a[i]? with
    | none => false
    | some t => p.fits t && row a (i + 1) ps

theorem row_eq (a : Array Token) (i : Nat) (ps : List Pat) : row a i ps = At a.toList i ps := by
  induction ps generalizing i with
  | nil => simp [row, At, Row]
  | cons p ps ih =>
    unfold row At
    cases h : a[i]? with
    | none =>
      rw [← Array.getElem?_toList, List.getElem?_eq_none_iff] at h
      simp [Row, List.drop_eq_nil_of_le h]
    | some t =>
      rw [← Array.getElem?_toList] at h
      simp [Row, drop_of_getElem? h, ih, At]

/-- `After` of the model. -/
def after (a : Array Token) (i : Nat) (p : Pat) : Bool := decide (0 < i) && row a (i - 1) [p]

theorem after_eq (a : Array Token) (i : Nat) (p : Pat) : after a i p = After a.toList i p := by
  simp only [after, After, row_eq]

/-- `called` of the model. -/
def isCalled (a : Array Token) (i : Nat) : Bool :=
  row a (i + 1) [.punct '('] &&
    a[i]?.any fun t => a[i + 1]?.any fun u => u.start == size t.text t.start

theorem isCalled_eq (a : Array Token) (i : Nat) : isCalled a i = called a.toList i := by
  simp only [isCalled, called, touches, row_eq, size_eq, Array.getElem?_toList]

/-- `textAt` of the model. -/
def text (a : Array Token) (i : Nat) : Option Stretch :=
  match a[i]? with
  | some t => some (t.start, t.text)
  | none => none

theorem text_eq (a : Array Token) (i : Nat) : text a i = textAt a.toList i := by
  simp only [text, textAt, Array.getElem?_toList]
  cases a[i]? <;> rfl

/-! ## Brackets

`closeFrom` and `commaFrom` read on from each position. One pass from the end of the file keeps
their answers for every number of open brackets: opening one takes the first answer away, and
closing one puts a new answer in front. -/

/-- The first comma from `i` on that no bracket holds. -/
def comma (ts : List Token) (i : Nat) : Option Nat := commaFrom (ts.drop i) i 0

/-- The tokens, and `close` and `comma` at each position. -/
structure File where
  tokens : Array Token
  ends : Array (Option Nat × Option Nat)

/-- `closes` and `commas` hold the answers of `closeFrom` and `commaFrom` at `i`. -/
def endsOf (a : Array Token) : (i : Nat) → (closes : List Nat) → (commas : List (Option Nat)) →
    List (Option Nat × Option Nat) → List (Option Nat × Option Nat)
  | 0, _, _, out => out
  | i + 1, closes, commas, out =>
    match a[i]? with
    | none => endsOf a i closes commas out
    | some t =>
      if isOpen t then
        endsOf a i closes.tail commas.tail ((closes.tail.head?, commas.tail.head?.join) :: out)
      else if isClose t then endsOf a i (i :: closes) (none :: commas) ((some i, none) :: out)
      else if t.isWord "case" || t.isWord "default" then
        endsOf a i (i :: closes.tail) commas ((some i, commas.head?.join) :: out)
      else if t.isPunct ',' then
        endsOf a i closes (some i :: commas.tail) ((closes.head?, some i) :: out)
      else endsOf a i closes commas ((closes.head?, commas.head?.join) :: out)

theorem isPunct_of_word {t : Token} {w : String} (h : t.isWord w = true) (c : Char) :
    t.isPunct c = false := by
  simp only [Token.isWord, Bool.and_eq_true, beq_iff_eq] at h
  simp [Token.isPunct, h.1]

theorem endsOf_eq (a : Array Token) (i : Nat) (hi : i ≤ a.size) (closes : List Nat)
    (commas : List (Option Nat)) (out : List (Option Nat × Option Nat))
    (h1 : ∀ d, closes[d]? = closeFrom (a.toList.drop i) i d)
    (h2 : ∀ d, commas[d]?.join = commaFrom (a.toList.drop i) i d) :
    endsOf a i closes commas out =
      ((List.range i).map fun j => (close a.toList j, comma a.toList j)) ++ out := by
  induction i generalizing closes commas out with
  | zero => simp [endsOf]
  | succ i ih =>
    have ht : a.toList[i]? = some a[i] := by simp [Nat.lt_of_succ_le hi]
    have hd := drop_of_getElem? ht
    have go (closes' : List Nat) (commas' : List (Option Nat))
        (h1' : ∀ d, closes'[d]? = closeFrom (a.toList.drop i) i d)
        (h2' : ∀ d, commas'[d]?.join = commaFrom (a.toList.drop i) i d) :
        endsOf a i closes' commas' ((closes'.head?, commas'.head?.join) :: out) =
          ((List.range (i + 1)).map fun j => (close a.toList j, comma a.toList j)) ++ out := by
      rw [ih (by omega) _ _ _ h1' h2', List.range_succ, List.map_append, List.append_assoc]
      simp only [close, comma, ← h1', ← h2', List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.head?_eq_getElem?]
    unfold endsOf
    rw [show a[i]? = some a[i] from by simp [Nat.lt_of_succ_le hi]]
    simp only
    generalize a[i] = t at hd
    split
    · rename_i ho
      refine go closes.tail commas.tail ?_ ?_ <;> intro d <;> rw [hd]
      · rw [closeFrom, ho, List.getElem?_tail]; exact h1 _
      · rw [commaFrom, ho, List.getElem?_tail]; exact h2 _
    · rename_i ho
      split
      · rename_i hc
        refine go (i :: closes) (none :: commas) ?_ ?_ <;> intro d <;> rw [hd]
        · rw [closeFrom]
          cases d with
          | zero => simp [ho, hc]
          | succ d => simp [ho, hc, h1]
        · rw [commaFrom]
          cases d with
          | zero => simp [ho, hc]
          | succ d => simp [ho, hc, h2]
      · rename_i hc
        split
        · rename_i hw
          have hp : t.isPunct ',' = false := by
            rcases Bool.or_eq_true_iff.1 hw with hw | hw <;> exact isPunct_of_word hw _
          refine go (i :: closes.tail) commas ?_ ?_ <;> intro d <;> rw [hd]
          · rw [closeFrom]
            cases d with
            | zero => simp [ho, hc, hw]
            | succ d => simp [ho, hc, ← h1]
          · rw [commaFrom]
            simp [ho, hc, hp, h2]
        · rename_i hw
          split
          · rename_i hp
            refine go closes (some i :: commas.tail) ?_ ?_ <;> intro d <;> rw [hd]
            · rw [closeFrom]
              simp only [ho, hc, hw, Bool.and_false, Bool.false_eq_true, ite_false, h1]
            · rw [commaFrom]
              cases d with
              | zero => simp [ho, hc, hp]
              | succ d => simp [ho, hc, ← h2]
          · rename_i hp
            refine go closes commas ?_ ?_ <;> intro d <;> rw [hd]
            · rw [closeFrom]
              simp only [ho, hc, hw, Bool.and_false, Bool.false_eq_true, ite_false, h1]
            · rw [commaFrom]
              simp only [ho, hc, hp, Bool.and_false, Bool.false_eq_true, ite_false, h2]

def File.of (a : Array Token) : File := ⟨a, (endsOf a a.size [] [] []).toArray⟩

def File.close (f : File) (i : Nat) : Option Nat :=
  match f.ends[i]? with
  | some p => p.1
  | none => none

def File.comma (f : File) (i : Nat) : Option Nat :=
  match f.ends[i]? with
  | some p => p.2
  | none => none

/-- The table says what the model says. -/
structure File.Right (f : File) : Prop where
  close (i : Nat) : f.close i = Models.GoScope.close f.tokens.toList i
  comma (i : Nat) : f.comma i = GoGrpcConn.comma f.tokens.toList i

theorem File.of_right (a : Array Token) : (File.of a).Right := by
  have h : (File.of a).ends = ((List.range a.size).map fun j =>
      (Models.GoScope.close a.toList j, GoGrpcConn.comma a.toList j)).toArray := by
    have hd : a.toList.drop a.size = [] := List.drop_eq_nil_of_le (by simp)
    rw [File.of, endsOf_eq a _ (Nat.le_refl _) [] [] [] (fun d => by simp [hd, closeFrom])
      (fun d => by simp [hd, commaFrom]), List.append_nil]
  constructor <;> intro i <;> simp only [File.close, File.comma, h, List.getElem?_toArray] <;>
    rcases Nat.lt_or_ge i a.size with hi | hi
  · simp [hi, File.of]
  · have hd : a.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using hi)
    simp [hi, File.of, Models.GoScope.close, hd, closeFrom]
  · simp [hi, File.of]
  · have hd : a.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using hi)
    simp [hi, File.of, GoGrpcConn.comma, hd, commaFrom]

/-- `argument` of the model. -/
def File.argument (f : File) (i : Nat) : Nat → Option Nat
  | 0 => if f.tokens[i]?.any isClose then none else some i
  | k + 1 =>
    match f.comma i with
    | some c => f.argument (c + 1) k
    | none => none

theorem File.Right.argument {f : File} (h : f.Right) (i k : Nat) :
    f.argument i k = Models.GoScope.argument f.tokens.toList i k := by
  induction k generalizing i with
  | zero => simp only [File.argument, Models.GoScope.argument, Array.getElem?_toList]
  | succ k ih =>
    simp only [File.argument, Models.GoScope.argument, h.comma, GoGrpcConn.comma]
    cases commaFrom (f.tokens.toList.drop i) i 0 <;> simp [ih]

/-! ## Functions and uses

One pass from the start of the file. For each token it keeps the last place that ends a function or
starts one, the last `func`, whether a `New…Client(…)` takes the token as its argument, and whether
the token may set the name that it is. -/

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

/-! ## A variable that is only read

One pass from the end of the file. For each name it keeps the next place that may set it, so one
comparison tells whether a block only reads a variable. -/

/-- The token at `j` has the text `x`. -/
def TextIs (ts : List Token) (j : Nat) (x : List Char) : Prop := ∃ t, ts[j]? = some t ∧ t.text = x

/-- From `i` to the end of its block, no token with the text of the one at `i` may set it. -/
def steady (ts : List Token) (i : Nat) : Bool :=
  (close ts i).any fun b => ts[i]?.any fun t =>
    allFrom (fun j => !(ts[j]?.any fun u => t.text == u.text) || !sets ts j) (i + 1) b

/-- `next` gives for a name the first place from `i` on that may set it. -/
def Next (ts : List Token) (i : Nat) (next : Std.HashMap (List Char) Nat) : Prop :=
  ∀ x b, (∀ j, i ≤ j → j < b → TextIs ts j x → sets ts j = false) ↔
    ∀ p, next[x]? = some p → b ≤ p

theorem Next.succ {ts : List Token} {i : Nat} {t : Token} {next : Std.HashMap (List Char) Nat}
    (h : Next ts (i + 1) next) (ht : ts[i]? = some t) :
    Next ts i (if sets ts i then next.insert t.text i else next) := by
  intro x b
  have split : (∀ j, i ≤ j → j < b → TextIs ts j x → sets ts j = false) ↔
      (i < b → t.text = x → sets ts i = false) ∧ ∀ p, next[x]? = some p → b ≤ p := by
    rw [← h x b]
    constructor
    · exact fun hj => ⟨fun hb hx => hj i (Nat.le_refl i) hb ⟨t, ht, hx⟩,
        fun j h1 h2 h3 => hj j (by omega) h2 h3⟩
    · rintro ⟨h0, hj⟩ j h1 h2 ⟨u, hu, hx⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rw [ht] at hu
        cases hu
        exact h0 h2 hx
      · exact hj j h1 h2 ⟨u, hu, hx⟩
  rw [split]
  cases hs : sets ts i
  · simp
  · simp only [ite_true, Std.HashMap.getElem?_insert, beq_iff_eq]
    by_cases hx : t.text = x
    · simp only [hx, ite_true, Option.some.injEq, forall_eq', forall_const, reduceCtorEq]
      refine ⟨fun h => Nat.le_of_not_lt fun hb => (h.1 hb).elim, fun hb => ⟨fun h => ?_, ?_⟩⟩
      · omega
      · have := (h x b).1 fun j h1 h2 => by omega
        exact this
    · simp [hx]

/-- The marks of the first `i` tokens, in order, each with `steady`. -/
def File.facts (f : File) : (i : Nat) → List Mark → Std.HashMap (List Char) Nat →
    List (Mark × Bool) → List (Mark × Bool)
  | i + 1, m :: ms, next, out =>
    match f.tokens[i]? with
    | none => f.facts i ms next out
    | some t =>
      let ok := match f.close i with
        | none => false
        | some b =>
          match next[t.text]? with
          | none => true
          | some p => decide (b ≤ p)
      f.facts i ms (if m.sets then next.insert t.text i else next) ((m, ok) :: out)
  | _, _, _, out => out

def factAt (ts : List Token) (i : Nat) : Mark × Bool := (markAt ts i, steady ts i)

theorem File.Right.facts {f : File} (h : f.Right) (i : Nat) (hi : i ≤ f.tokens.size)
    (next : Std.HashMap (List Char) Nat) (out : List (Mark × Bool))
    (hn : Next f.tokens.toList i next) :
    f.facts i ((List.range i).map (markAt f.tokens.toList)).reverse next out =
      (List.range i).map (factAt f.tokens.toList) ++ out := by
  induction i generalizing next out with
  | zero => simp [File.facts]
  | succ i ih =>
    have ha : f.tokens[i]? = some f.tokens[i] := by simp [Nat.lt_of_succ_le hi]
    have ht : f.tokens.toList[i]? = some f.tokens[i] := by rw [Array.getElem?_toList, ha]
    have ok : (match f.close i with
        | none => false
        | some b =>
          match next[f.tokens[i].text]? with
          | none => true
          | some p => decide (b ≤ p)) = steady f.tokens.toList i := by
      unfold steady
      rw [h.close]
      cases Models.GoScope.close f.tokens.toList i with
      | none => rfl
      | some b =>
        have := hn f.tokens[i].text b
        rw [Option.any_some, ht, Option.any_some, Bool.eq_iff_iff, allFrom_iff]
        have e : (∀ j, i + 1 ≤ j → j < b → (!(f.tokens.toList[j]?.any fun u =>
            f.tokens[i].text == u.text) || !GoGrpcConn.sets f.tokens.toList j) = true) ↔
            ∀ j, i + 1 ≤ j → j < b → TextIs f.tokens.toList j f.tokens[i].text →
              GoGrpcConn.sets f.tokens.toList j = false := by
          refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => ?_
          cases hs : GoGrpcConn.sets f.tokens.toList j
          · simp
          · simp only [Bool.not_true, Bool.or_false, Bool.not_eq_true', reduceCtorEq, imp_false,
              TextIs]
            cases f.tokens.toList[j]? with
            | none => simp
            | some u => simp [eq_comm (a := u.text)]
        rw [e, this]
        generalize next[f.tokens[i].text]? = o
        cases o with
        | none => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
        | some p =>
          exact ⟨fun h q hq => (by cases hq; exact of_decide_eq_true h),
            fun h => decide_eq_true (h p rfl)⟩
    rw [List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, File.facts, ha, ok, List.map_append, List.append_assoc]
    exact (ih (by omega) _ _ (hn.succ ht)).trans rfl

/-! ## Imports

A package can only have the names that its imports give it. So the names are collected from the
imports, and then every one that the file also uses for something else is taken out. -/

/-- The imports from `j` on, each with its path, last first. `op` says that an import group is
open. -/
def importsFrom (a : Array Token) : List Token → (j : Nat) → (op : Bool) →
    List (Nat × List Char) → List (Nat × List Char)
  | [], _, _, out => out
  | t :: rest, j, op, out =>
    importsFrom a rest (j + 1) (Models.GoImportSection.opens a j || (op && !t.isPunct ')'))
      (if t.isString &&
          (Models.GoImportSection.direct a j || Models.GoImportSection.aliased a j || op) then
        match t.path? with
        | some p => (j, p.2) :: out
        | none => out
      else out)

def importList (a : Array Token) : List (Nat × List Char) := importsFrom a a.toList 0 false []

theorem mem_importsFrom {a : Array Token} (rest : List Token) (j : Nat) (op : Bool)
    (out : List (Nat × List Char)) (hd : a.toList.drop j = rest)
    (hop : op = true ↔ Models.GoImportSection.Open a.toList j) (k : Nat) (path : List Char) :
    (k, path) ∈ importsFrom a rest j op out ↔ (k, path) ∈ out ∨
      j ≤ k ∧ k < a.toList.length ∧ Models.GoImportSection.ImportPath a.toList k ∧
        (literalAt a.toList k).any (·.2 == path) = true := by
  induction rest generalizing j op out with
  | nil =>
    have := List.drop_eq_nil_iff.1 hd
    simp only [importsFrom]
    exact ⟨.inl, fun h => h.elim id fun ⟨h1, h2, _⟩ => by omega⟩
  | cons t rest ih =>
    obtain ⟨ht, hd⟩ := getElem?_of_drop hd
    obtain ⟨hj, hg⟩ := List.getElem?_eq_some_iff.1 ht
    have hopen := Models.GoImportSection.open_succ a.toList j hj op hop
    have hpath := Models.GoImportSection.path_iff a.toList j hj op hop
    have hg' : a[j] = t := by simpa using hg
    simp only [hg, Array.toArray_toList, hg'] at hopen hpath
    unfold importsFrom
    rw [ih (j + 1) _ _ hd hopen]
    have hl : literalAt a.toList j = t.path? := by simp [literalAt, ht, Token.path?]
    have old : (j ≤ k ∧ k < a.toList.length ∧ Models.GoImportSection.ImportPath a.toList k ∧
        (literalAt a.toList k).any (·.2 == path) = true) ↔
        (k = j ∧ Models.GoImportSection.ImportPath a.toList j ∧ t.path?.any (·.2 == path) = true) ∨
        (j + 1 ≤ k ∧ k < a.toList.length ∧ Models.GoImportSection.ImportPath a.toList k ∧
          (literalAt a.toList k).any (·.2 == path) = true) := by
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact .inl ⟨rfl, h2.2.1, hl ▸ h2.2.2⟩
        · exact .inr ⟨h1, h2⟩
      · rintro (⟨rfl, h2, h3⟩ | ⟨h1, h2⟩)
        · exact ⟨Nat.le_refl _, hj, h2, hl ▸ h3⟩
        · exact ⟨by omega, h2⟩
    rw [old, hpath, ← or_assoc]
    refine or_congr_left ?_
    split
    · rename_i hp
      cases t.path? with
      | none => simp
      | some p =>
        simp only [List.mem_cons, Prod.mk.injEq, hp, true_and, Option.any_some, beq_iff_eq,
          eq_comm (a := path)]
        exact or_comm
    · rename_i hp
      simp [hp]

theorem mem_importList {a : Array Token} {k : Nat} {path : String} :
    (k, path.toList) ∈ importList a ↔
      k < a.toList.length ∧ imports a.toList path k = true := by
  rw [importList, mem_importsFrom a.toList 0 _ _ List.drop_zero
    ⟨fun h => (by cases h), fun h => absurd h (Models.GoImportSection.open_zero _)⟩]
  simp only [List.not_mem_nil, false_or, Nat.zero_le, true_and, imports, Bool.and_eq_true,
    decide_eq_true_eq]
  exact and_congr_right fun _ => and_comm

theorem importsGrpc_eq (a : Array Token) :
    importsGrpc a.toList = (importList a).any (·.2 == grpcPath.toList) := by
  rw [Bool.eq_iff_iff, importsGrpc, someFrom_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, -, hj, hi⟩
    exact ⟨(j, grpcPath.toList), mem_importList.2 ⟨hj, hi⟩, by simp⟩
  · rintro ⟨⟨j, p⟩, hm, hp⟩
    have hp : p = grpcPath.toList := beq_iff_eq.1 hp
    obtain ⟨hj, hi⟩ := (mem_importList (path := grpcPath)).1 (hp ▸ hm)
    exact ⟨j, Nat.zero_le j, hj, hi⟩

/-- The name that the import at `j` gives its package, which calls itself `own`. -/
def nameAt (a : Array Token) (own : List Char) (j : Nat) : Option (List Char) :=
  match a[j - 1]? with
  | some t => if t.isAlias then if t.kind == .ident then some t.text else none else some own
  | none => some own

/-- `s` with the names that the imports of `path` give. -/
def give (a : Array Token) (path own : List Char) :
    List (Nat × List Char) → Std.HashSet (List Char) → Std.HashSet (List Char)
  | [], s => s
  | (j, p) :: rest, s =>
    give a path own rest <|
      if p == path then
        match nameAt a own j with
        | some x => s.insert x
        | none => s
      else s

theorem contains_give {a : Array Token} {path own : List Char} (l : List (Nat × List Char))
    (s : Std.HashSet (List Char)) (x : List Char) :
    (give a path own l s).contains x = true ↔
      s.contains x = true ∨ ∃ j, (j, path) ∈ l ∧ nameAt a own j = some x := by
  induction l generalizing s with
  | nil => simp [give]
  | cons y l ih =>
    obtain ⟨j, p⟩ := y
    rw [give, ih]
    have : (∃ k, (k, path) ∈ (j, p) :: l ∧ nameAt a own k = some x) ↔
        (p = path ∧ nameAt a own j = some x) ∨ ∃ k, (k, path) ∈ l ∧ nameAt a own k = some x := by
      constructor
      · rintro ⟨k, hk, hn⟩
        rcases List.mem_cons.1 hk with hk | hk
        · cases hk
          exact .inl ⟨rfl, hn⟩
        · exact .inr ⟨k, hk, hn⟩
      · rintro (⟨rfl, hn⟩ | ⟨k, hk, hn⟩)
        · exact ⟨j, .head _, hn⟩
        · exact ⟨k, .tail _ hk, hn⟩
    rw [this, ← or_assoc]
    refine or_congr_left ?_
    by_cases hp : p = path
    · cases nameAt a own j <;> simp [hp, or_comm]
    · simp [hp]

/-- `s` without the names that the file uses, from `i` on, for something that is no package. -/
def unspoiled (a : Array Token) :
    List Token → Nat → Std.HashSet (List Char) → Std.HashSet (List Char)
  | [], _, s => s
  | t :: rest, i, s =>
    unspoiled a rest (i + 1) <|
      if after a i (.punct '.') || isSelected a i || row a (i + 1) [.string] then s
      else s.erase t.text

theorem contains_unspoiled {a : Array Token} (rest : List Token) (i : Nat)
    (s : Std.HashSet (List Char)) (hd : a.toList.drop i = rest) (x : List Char) :
    (unspoiled a rest i s).contains x = true ↔ s.contains x = true ∧
      ∀ j, i ≤ j → TextIs a.toList j x → (After a.toList j (.punct '.') || selected a.toList j ||
        At a.toList (j + 1) [.string]) = true := by
  induction rest generalizing i s with
  | nil =>
    have := List.drop_eq_nil_iff.1 hd
    refine ⟨fun h => ⟨h, fun j hj ⟨t, ht, _⟩ => ?_⟩, fun h => h.1⟩
    have := (List.getElem?_eq_some_iff.1 ht).1
    omega
  | cons t rest ih =>
    obtain ⟨ht, hd⟩ := getElem?_of_drop hd
    rw [unspoiled, ih _ _ hd]
    simp only [after_eq, isSelected_eq, row_eq]
    have old {p : Nat → Prop} : (∀ j, i ≤ j → TextIs a.toList j x → p j) ↔
        (t.text = x → p i) ∧ ∀ j, i + 1 ≤ j → TextIs a.toList j x → p j := by
      constructor
      · exact fun h => ⟨fun hx => h i (Nat.le_refl i) ⟨t, ht, hx⟩, fun j hj => h j (by omega)⟩
      · rintro ⟨h0, h⟩ j hj hx
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · obtain ⟨u, hu, hx⟩ := hx
          rw [ht] at hu
          cases hu
          exact h0 hx
        · exact h j hj hx
    rw [old, ← and_assoc]
    refine and_congr_left fun _ => ?_
    split
    · rename_i h
      simp [h]
    · rename_i h
      simp only [h, Std.HashSet.contains_erase, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne, ne_eq, imp_false, Bool.false_eq_true]
      exact and_comm

/-- The names of the package `path` in this file. -/
def packageNames (a : Array Token) (l : List (Nat × List Char)) (path own : String) :
    Std.HashSet (List Char) :=
  unspoiled a a.toList 0 (give a path.toList own.toList l ∅)

/-- `package` of the model, with the names of the package. -/
def isPackage (a : Array Token) (names : Std.HashSet (List Char)) (q : Nat) : Bool :=
  row a q [.ident, .punct '.'] &&
    match a[q]? with
    | some t => names.contains t.text
    | none => false

theorem at_ident {ts : List Token} {i : Nat} {ps : List Pat} (h : At ts i (.ident :: ps) = true) :
    ∃ t, ts[i]? = some t ∧ t.kind = .ident := by
  cases ht : ts[i]? with
  | none =>
    rw [At, List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 ht)] at h
    cases h
  | some t =>
    rw [At, drop_of_getElem? ht, Row, Bool.and_eq_true] at h
    exact ⟨t, rfl, by simpa [Pat.fits] using h.1⟩

theorem same_iff {ts : List Token} {i j : Nat} {t : Token} (ht : ts[i]? = some t)
    (hk : t.kind = .ident) : same ts i j = true ↔ TextIs ts j t.text := by
  simp only [same, ht, Option.any_some, hk, beq_self_eq_true, Bool.true_and, TextIs]
  cases ts[j]? with
  | none => simp
  | some u => simp [eq_comm (a := u.text)]

theorem isPackage_eq (a : Array Token) (path own : String) (q : Nat) :
    isPackage a (packageNames a (importList a) path own) q = package a.toList path own q := by
  rw [Bool.eq_iff_iff, isPackage, package, row_eq, Bool.and_assoc, Bool.and_eq_true,
    Bool.and_eq_true]
  refine and_congr_right fun hq => ?_
  obtain ⟨t, ht, hk⟩ := at_ident hq
  rw [← Array.getElem?_toList, ht]
  simp only [packageNames, contains_unspoiled a.toList 0 _ List.drop_zero,
    contains_give, Bool.and_eq_true,
    Std.HashSet.contains_empty, Bool.false_eq_true, false_or, mem_importList]
  refine and_congr ?_ ?_
  · rw [names, someFrom_iff]
    refine exists_congr fun j => ?_
    simp only [Nat.zero_le, true_and, Bool.and_eq_true, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    have own' : (some own.toList = some t.text) ↔ At a.toList q [.word own] = true := by
      rw [At, drop_of_getElem? ht]
      simp [Row, Pat.fits, Token.isWord, hk, eq_comm (a := t.text)]
    unfold nameAt
    rw [← Array.getElem?_toList]
    cases hj : a.toList[j - 1]? with
    | none => simpa using own'
    | some u =>
      simp only [Option.any_some]
      by_cases ha : u.isAlias = true
      · rw [ite_eq_left ha, ite_eq_left ha]
        simp only [same, hj, ht, Option.any_some, Bool.and_eq_true, beq_iff_eq]
        by_cases hu : u.kind = .ident <;> simp [hu]
      · rw [ite_eq_right ha, ite_eq_right ha]
        exact own'
  · rw [imported, allFrom_iff]
    refine forall_congr' fun j => ?_
    simp only [Nat.zero_le, true_implies]
    constructor
    · intro h _
      cases hs : same a.toList q j
      · rfl
      · simpa using h ((same_iff ht hk).1 hs)
    · intro h hx
      have hj : j < a.toList.length := by
        obtain ⟨u, hu, -⟩ := hx
        exact (List.getElem?_eq_some_iff.1 hu).1
      simpa [(same_iff ht hk).2 hx] using h hj

/-! ## The statement that opens the connection -/

theorem le_closeFrom {ts : List Token} {i d m : Nat} (h : closeFrom ts i d = some m) : i ≤ m := by
  induction ts generalizing i d with
  | nil => cases h
  | cons t ts ih =>
    unfold closeFrom at h
    split at h
    · have := ih h; omega
    · split at h
      · split at h
        · cases h; exact Nat.le_refl _
        · have := ih h; omega
      · split at h
        · cases h; exact Nat.le_refl _
        · have := ih h; omega

/-- With fewer open brackets a block ends no later. -/
theorem closeFrom_mono {ts : List Token} {i d m : Nat} (h : closeFrom ts i d = some m) (e : Nat)
    (he : e ≤ d) : ∃ n ≤ m, closeFrom ts i e = some n := by
  induction ts generalizing i d e with
  | nil => cases h
  | cons t ts ih =>
    have hle := le_closeFrom h
    unfold closeFrom at h ⊢
    split at h
    · rename_i ho
      simp only [ho, ite_true]
      exact ih h (e + 1) (by omega)
    · rename_i ho
      simp only [ho, Bool.false_eq_true, ite_false]
      split at h
      · rename_i hc
        simp only [hc, ite_true]
        split
        · exact ⟨i, hle, rfl⟩
        · split at h
          · omega
          · exact ih h (e - 1) (by omega)
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ite_false]
        split
        · exact ⟨i, hle, rfl⟩
        · split at h
          · cases h
            rename_i h1 h2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
            exact absurd ⟨by omega, h2.2⟩ h1
          · exact ih h e he

/-- Inside a block, every block ends no later than it does. -/
theorem close_inside {ts : List Token} {i j m : Nat} (h : close ts i = some m) (hi : i ≤ j)
    (hj : j ≤ m) : ∃ n ≤ m, close ts j = some n := by
  have key (k : Nat) : ∀ (l : List Token) (i d : Nat), closeFrom l i d = some m → i + k ≤ m →
      ∃ n ≤ m, closeFrom (l.drop k) (i + k) 0 = some n := by
    induction k with
    | zero => exact fun l i d h _ => closeFrom_mono h 0 (Nat.zero_le d)
    | succ k ih =>
      intro l i d h hk
      cases l with
      | nil => cases h
      | cons t l =>
        have next : ∃ e, closeFrom l (i + 1) e = some m := by
          unfold closeFrom at h
          split at h
          · exact ⟨_, h⟩
          · split at h
            · split at h
              · cases h; omega
              · exact ⟨_, h⟩
            · split at h
              · cases h; omega
              · exact ⟨_, h⟩
        obtain ⟨e, he⟩ := next
        have := ih l (i + 1) e he (by omega)
        rwa [show i + 1 + k = i + (k + 1) from by omega] at this
  have := key (j - i) _ i 0 h (by omega)
  rwa [List.drop_drop, show i + (j - i) = j from by omega] at this

/-- `ended` of the model. -/
def isEnd (a : Array Token) (i : Nat) : Bool := row a i [.punct ','] || row a i [.punct ')']

/-- `same` of the model. -/
def isSame (a : Array Token) (i j : Nat) : Bool :=
  a[i]?.any fun t => t.kind == .ident && a[j]?.any fun u => t.text == u.text

/-- `credentials` of the model. -/
def File.credentials (f : File) (g i : Nat) : Bool :=
  row f.tokens i [.ident, .punct '.', .word "WithTransportCredentials", .punct '('] &&
    isSame f.tokens g i && isCalled f.tokens (i + 2) &&
    match f.close (i + 4) with
    | some e => isEnd f.tokens (e + 1)
    | none => false

/-- `onlyCredentials` of the model from `j` on. It does not look into brackets that end before `z`,
where no argument of the call can start. -/
def File.onlyCredentials (f : File) (g z : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, j =>
    if z ≤ j then true
    else match f.close j with
      | none => f.onlyCredentials g z n (j + 1)
      | some m =>
        if m < z then f.onlyCredentials g z n (m + 1)
        else if m == z && after f.tokens j (.punct ',') && !f.credentials g j then false
        else f.onlyCredentials g z n (j + 1)

theorem File.Right.credentials {f : File} (h : f.Right) (g i : Nat) :
    f.credentials g i = Models.GoGrpcConn.credentials f.tokens.toList g i := by
  simp only [File.credentials, Models.GoGrpcConn.credentials, row_eq, isSame, same, isCalled_eq,
    h.close,
    isEnd, ended, Array.getElem?_toList]
  cases Models.GoScope.close f.tokens.toList (i + 4) <;> rfl

theorem File.Right.onlyCredentials {f : File} (h : f.Right) (g z n j : Nat) (hn : z ≤ j + n) :
    f.onlyCredentials g z n j = allFrom (fun j => !(After f.tokens.toList j (.punct ',') &&
      Models.GoScope.close f.tokens.toList j == some z) ||
        Models.GoGrpcConn.credentials f.tokens.toList g j) j z := by
  induction n generalizing j with
  | zero =>
    rw [File.onlyCredentials, eq_comm, allFrom_iff]
    intro k h1 h2
    omega
  | succ n ih =>
    unfold File.onlyCredentials
    split
    · rw [eq_comm, allFrom_iff]
      intro k h1 h2
      omega
    · rename_i hz
      have step {p : Nat → Bool} (m : Nat) (hm : j ≤ m)
          (hp : ∀ k, j ≤ k → k ≤ m → k < z → p k = true) :
          allFrom p (m + 1) z = allFrom p j z := by
        rw [Bool.eq_iff_iff, allFrom_iff, allFrom_iff]
        refine ⟨fun h k h1 h2 => ?_, fun h k h1 h2 => h k (by omega) h2⟩
        rcases Nat.lt_or_ge m k with h3 | h3
        · exact h k h3 h2
        · exact hp k h1 h3 h2
      rw [h.close]
      cases hc : Models.GoScope.close f.tokens.toList j with
      | none =>
        simp only
        rw [ih _ (by omega)]
        refine step j (Nat.le_refl j) fun k h1 h2 _ => ?_
        obtain rfl : k = j := by omega
        simp [hc]
      | some m =>
        have hm := le_closeFrom hc
        simp only
        split
        · rename_i hmz
          rw [ih _ (by omega)]
          refine step m hm fun k h1 h2 _ => ?_
          obtain ⟨n, hn, hk⟩ := close_inside hc h1 h2
          have : n ≠ z := by omega
          simp [hk, this]
        · rw [after_eq, h.credentials]
          split
          · rename_i hb
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
            obtain ⟨⟨rfl, ha⟩, hb⟩ := hb
            rw [eq_comm, ← Bool.not_eq_true, allFrom_iff]
            intro hall
            have := hall j (Nat.le_refl j) (by omega)
            simp [ha, hc, hb] at this
          · rename_i hb
            rw [ih _ (by omega)]
            refine step j (Nat.le_refl j) fun k h1 h2 _ => ?_
            obtain rfl : k = j := by omega
            simp only [hc]
            cases ha : After f.tokens.toList k (.punct ',')
            · simp
            · cases hb' : Models.GoGrpcConn.credentials f.tokens.toList g k
              · by_cases hz : m = z
                · simp [hz, ha, hb'] at hb
                · simp [hz]
              · simp

/-- The names of the two packages in this file. -/
structure Names where
  grpc : Std.HashSet (List Char)
  os : Std.HashSet (List Char)

structure Names.Right (a : Array Token) (names : Names) : Prop where
  grpc (q : Nat) : isPackage a names.grpc q = package a.toList grpcPath "grpc" q
  os (q : Nat) : isPackage a names.os q = package a.toList "os" "os" q

/-- `fromEnv` of the model. -/
def isEnv (a : Array Token) (names : Names) (i : Nat) : Bool :=
  row a i [.ident, .punct '.', .word "Getenv", .punct '(', .string, .punct ')'] &&
    isCalled a (i + 2) && isEnd a (i + 6) && isPackage a names.os i

/-- `target` of the model. -/
def File.target (f : File) (i : Nat) : Option Nat :=
  if row f.tokens i [.word "NewClient"] || row f.tokens i [.word "Dial"] then f.argument (i + 2) 0
  else if row f.tokens i [.word "DialContext"] then f.argument (i + 2) 1
  else none

/-- `inHeader` of the model. -/
def isInHeader (a : Array Token) (i : Nat) : Bool :=
  after a i (.word "if") || after a i (.word "for") || after a i (.word "switch") ||
    after a i (.punct ',')

theorem isInHeader_eq (a : Array Token) (i : Nat) : isInHeader a i = inHeader a.toList i := by
  simp only [isInHeader, inHeader, after_eq]

/-- `dials` of the model. -/
def File.dials (f : File) (names : Names) (i : Nat) : Option (Nat × Nat) :=
  let a := f.tokens
  if row a i [.ident, .punct ',', .ident, .punct ':', .punct '=', .ident, .punct '.', .ident,
      .punct '('] && isCalled a (i + 7) && !isInHeader a i then
    match f.target (i + 7) with
    | none => none
    | some t =>
      match f.close (i + 9) with
      | none => none
      | some z =>
        if isEnv a names t && isPackage a names.grpc (i + 5) &&
            f.onlyCredentials (i + 5) z (z - (t + 1)) (t + 1) then some (t, z)
        else none
  else none

theorem File.Right.dials {f : File} (h : f.Right) {names : Names} (hn : names.Right f.tokens)
    (i : Nat) : f.dials names i = Models.GoGrpcConn.dials f.tokens.toList i := by
  have hf (t : Nat) : isEnv f.tokens names t = fromEnv f.tokens.toList t := by
    simp only [isEnv, fromEnv, row_eq, isCalled_eq, isEnd, ended, hn.os]
  have ht : f.target (i + 7) = Models.GoGrpcConn.target f.tokens.toList (i + 7) := by
    simp only [File.target, Models.GoGrpcConn.target, row_eq, h.argument]
  simp only [File.dials, Models.GoGrpcConn.dials, row_eq, isCalled_eq, isInHeader_eq, ht,
    h.close]
  split
  · cases Models.GoGrpcConn.target f.tokens.toList (i + 7) with
    | none => rfl
    | some t =>
      cases Models.GoScope.close f.tokens.toList (i + 9) with
      | none => rfl
      | some z =>
        simp only [Option.bind_eq_bind, Option.bind_some, hf, hn.grpc,
          h.onlyCredentials (i + 5) z (z - (t + 1)) (t + 1) (by omega),
          Models.GoGrpcConn.onlyCredentials]
        rw [Bool.and_right_comm]
        rfl
  · rfl

/-! ## The connections and their uses

The last pass goes from the start of the file and keeps for each name the statements that open a
connection under it. A place that may set the name clears them: where such a place stands between a
statement and a use, the statement does not hold. In a file that Go accepts, one is left at most.
The rest is for `x.conn, err := …`, which Go rejects and the model reads: no such statement sets
`conn`, so many can be left. The latest that no later use can take are dropped, and a use
stops at the second it can take. -/

/-- The name at `i` is `conn` in a statement that opens a connection, and nothing up to `fin`, the
end of its block, sets it again. The call closes at `stop`. When `early` holds, the function has the
name before the statement, and then no `func` may stand between `floor` and the use. -/
structure Dial where
  start : Nat
  stop : Nat
  fin : Nat
  floor : Nat
  early : Bool
  dial : Option Stretch
  conn : Option Stretch
  key : Option Stretch

/-- The function has the name at `a` before `a`. -/
def usedBefore (ts : List Token) (a : Nat) : Bool :=
  someFrom (fun j => same ts a j && !After ts j (.punct '.')) (floorAt ts (a + 1)) a

/-- The function takes the address of the name at `a` before `a`. -/
def takenBefore (ts : List Token) (a : Nat) : Bool :=
  someFrom (fun j => same ts a j && !After ts j (.punct '.') && addressed ts j)
    (floorAt ts (a + 1)) a

theorem notShared_eq (ts : List Token) (a u : Nat) :
    notShared ts a u = (!takenBefore ts a &&
      (!usedBefore ts a || decide (funcAt ts u ≤ floorAt ts (a + 1)))) := by
  rw [Bool.eq_iff_iff, notShared, allFrom_iff, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true, takenBefore, usedBefore,
    someFrom_iff, someFrom_iff, decide_eq_true_eq]
  simp only [inBody_eq, literalBefore_eq]
  constructor
  · intro h
    refine ⟨fun ⟨j, h1, h2, h3⟩ => ?_, ?_⟩
    · have := h j (Nat.zero_le j) h2
      simp_all
    · refine Classical.or_iff_not_imp_left.2 fun hn => ?_
      obtain ⟨j, h1, h2, h3⟩ := Classical.not_not.1 hn
      have := h j (Nat.zero_le j) h2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
      simp only [h3, h1, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at this
      omega
  · rintro ⟨h1, h2⟩ j - hj
    cases hs : same ts a j <;> cases hd : After ts j (.punct '.') <;>
      by_cases hf : floorAt ts (a + 1) ≤ j <;>
        simp only [hf, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or,
          Bool.or_true, Bool.false_or]
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · cases ha : addressed ts j
      · rfl
      · exact absurd ⟨j, hf, hj, by simp [hs, hd, ha]⟩ h1
    · rcases h2 with h2 | h2
      · exact absurd ⟨j, hf, hj, by simp [hs, hd]⟩ h2
      · omega

/-- The statement at `a`, when it can hold at some use. -/
def dialAt (ts : List Token) (a : Nat) : Option Dial :=
  match Models.GoGrpcConn.dials ts a, close ts a with
  | some (t, z), some b =>
    if onlyRead ts a b && !takenBefore ts a then
      some ⟨a, z, b, floorAt ts (a + 1), usedBefore ts a, textAt ts (a + 7), textAt ts a,
        literalAt ts (t + 4)⟩
    else none
  | _, _ => none

/-- The use at `u` can take the connection. `func` is one more than the last `func` before it. -/
def Dial.takes (d : Dial) (u func : Nat) : Bool :=
  decide (d.stop < u) && decide (u < d.fin) && (!d.early || decide (func ≤ d.floor))

/-- No use from `u` on can take the connection. -/
def Dial.dead (d : Dial) (u func : Nat) : Bool :=
  decide (d.fin ≤ u) || (d.early && decide (d.floor < func))

theorem Dial.dead_of_takes {d : Dial} {u func : Nat} (h : d.takes u func = true) :
    d.dead u func = false := by
  simp only [Dial.takes, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [Dial.dead, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨by omega, h.2.imp id fun h => by omega⟩

theorem Dial.dead_succ {ts : List Token} {d : Dial} {i : Nat}
    (h : d.dead (i + 1) (funcAt ts (i + 1)) = false) : d.dead i (funcAt ts i) = false := by
  have : funcAt ts i ≤ funcAt ts (i + 1) := Nat.le_of_not_lt fun hlt => by
    obtain ⟨v, h1, h2, h3⟩ := lt_funcAt.1 hlt
    exact Nat.lt_irrefl _ (lt_funcAt.2 ⟨v, h1, Nat.lt_succ_of_lt h2, h3⟩)
  simp only [Dial.dead, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h ⊢
  exact ⟨by omega, h.2.imp id fun h => by omega⟩

theorem holds_iff {ts : List Token} {u a : Nat} :
    holds ts u a = true ↔ same ts a u = true ∧ After ts u (.punct '.') = false ∧
      ∃ d, dialAt ts a = some d ∧ d.takes u (funcAt ts u) = true := by
  rw [holds, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  unfold dialAt
  cases Models.GoGrpcConn.dials ts a with
  | none => simp
  | some p =>
    cases close ts a with
    | none => simp
    | some b =>
      simp only [Option.any_some, notShared_eq]
      cases onlyRead ts a b <;> cases takenBefore ts a <;>
        simp [Dial.takes, and_assoc]

theorem dialAt_parts {ts : List Token} {a : Nat} {d : Dial} (h : dialAt ts a = some d) :
    ∃ t z b, Models.GoGrpcConn.dials ts a = some (t, z) ∧ close ts a = some b ∧
      onlyRead ts a b = true ∧ d.start = a ∧ d.stop = z ∧ d.fin = b ∧ d.dial = textAt ts (a + 7) ∧
      d.conn = textAt ts a ∧ d.key = literalAt ts (t + 4) := by
  unfold dialAt at h
  split at h
  · rename_i t z b h1 h2
    split at h
    · rename_i hc
      cases h
      exact ⟨t, z, b, h1, h2, (Bool.and_eq_true_iff.1 hc).1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h

theorem dials_row {ts : List Token} {a : Nat} {p : Nat × Nat}
    (h : Models.GoGrpcConn.dials ts a = some p) :
    (∃ t, ts[a]? = some t ∧ t.kind = .ident) ∧ a < p.2 := by
  have hz := (dials_target (t := p.1) (z := p.2) h).2.1
  refine ⟨?_, Nat.lt_of_lt_of_le (by omega) (le_closeFrom hz)⟩
  unfold Models.GoGrpcConn.dials at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact at_ident hc.1.1
  · cases h

/-- What the file says of a name up to some place: one more than the last place that has it, and
than the last one that takes its address, where no dot stands before it, and the statements that a
later use may take, last first. -/
structure Var where
  seen : Nat := 0
  taken : Nat := 0
  dials : List Dial := []

/-- `v` is right for the name `x` before `i`. -/
structure VarAt (ts : List Token) (i : Nat) (x : List Char) (v : Var) : Prop where
  seen (w : Nat) : (∃ j, w ≤ j ∧ j < i ∧ TextIs ts j x ∧ After ts j (.punct '.') = false) ↔
    w < v.seen
  taken (w : Nat) : (∃ j, w ≤ j ∧ j < i ∧ TextIs ts j x ∧ After ts j (.punct '.') = false ∧
    addressed ts j = true) ↔ w < v.taken
  dials (d : Dial) : d ∈ v.dials → ∃ a < i, TextIs ts a x ∧ dialAt ts a = some d
  kept (d : Dial) (a : Nat) : a < i → TextIs ts a x → dialAt ts a = some d →
    (∀ j, a < j → j < i → TextIs ts j x → sets ts j = false) → d.dead i (funcAt ts i) = false →
    d ∈ v.dials
  nodup : v.dials.Pairwise fun d e => d.start ≠ e.start

theorem VarAt.zero (ts : List Token) (x : List Char) : VarAt ts 0 x {} := by
  constructor <;> simp

theorem last_succ {P : Nat → Prop} {i m : Nat} (h : ∀ w, (∃ j, w ≤ j ∧ j < i ∧ P j) ↔ w < m)
    {n : Nat} (hn : P i ∧ n = i + 1 ∨ ¬ P i ∧ n = m) (w : Nat) :
    (∃ j, w ≤ j ∧ j < i + 1 ∧ P j) ↔ w < n := by
  rcases hn with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · exact ⟨fun ⟨j, h1, h2, _⟩ => by omega, fun hw => ⟨i, by omega, by omega, hp⟩⟩
  · rw [← h w]
    refine ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, ?_, h3⟩, fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, by omega, h3⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · exact h2
    · exact absurd h3 hp

/-- `addressed` of the model. -/
def isAddressed (a : Array Token) (j : Nat) : Bool :=
  after a j (.punct '&') ||
    (after a j (.punct '(') && row a (j + 1) [.punct ')'] && !after a (j - 1) .ident)

theorem isAddressed_eq (a : Array Token) (j : Nat) :
    isAddressed a j = addressed a.toList j := by
  simp only [isAddressed, addressed, after_eq, row_eq]

/-- `dialAt`, with what the passes say of the name at `i`. -/
def File.dialAt (f : File) (names : Names) (i : Nat) (m : Mark) (ok : Bool) (v : Var) :
    Option Dial :=
  if ok && decide (v.taken ≤ m.floor) then
    match f.dials names i with
    | none => none
    | some (t, z) =>
      match f.close i with
      | none => none
      | some b => some ⟨i, z, b, m.floor, decide (m.floor < v.seen), text f.tokens (i + 7),
          text f.tokens i, f.tokens[t + 4]?.bind Token.path?⟩
  else none

theorem File.Right.dialAt {f : File} (h : f.Right) {names : Names} (hn : names.Right f.tokens)
    {i : Nat} {t : Token} (ht : f.tokens.toList[i]? = some t) {v : Var}
    (hv : VarAt f.tokens.toList i t.text v) :
    f.dialAt names i (markAt f.tokens.toList i) (steady f.tokens.toList i) v =
      GoGrpcConn.dialAt f.tokens.toList i := by
  unfold File.dialAt GoGrpcConn.dialAt
  rw [h.dials hn, h.close]
  cases hd : Models.GoGrpcConn.dials f.tokens.toList i with
  | none => simp
  | some p =>
    obtain ⟨⟨t', ht', hk⟩, -⟩ := dials_row hd
    cases ht.symm.trans ht'
    cases hb : Models.GoScope.close f.tokens.toList i with
    | none => simp
    | some b =>
      have e1 : steady f.tokens.toList i = onlyRead f.tokens.toList i b := by
        rw [steady, hb, Option.any_some, ht, Option.any_some, onlyRead]
        congr 1
        funext j
        have : same f.tokens.toList i j = f.tokens.toList[j]?.any fun u => t.text == u.text := by
          simp [same, ht, hk]
        rw [this, GoGrpcConn.sets, Bool.not_not]
      have e2 : usedBefore f.tokens.toList i =
          decide (floorAt f.tokens.toList (i + 1) < v.seen) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hv.seen, usedBefore, someFrom_iff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', same_iff ht hk]
      have e3 : takenBefore f.tokens.toList i =
          decide (floorAt f.tokens.toList (i + 1) < v.taken) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hv.taken, takenBefore, someFrom_iff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', same_iff ht hk, and_assoc]
      simp only [e1, e2, e3, markAt, text_eq, literalAt, Array.getElem?_toList]
      congr 4
      · rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
        exact decide_eq_true_iff
      · cases f.tokens[p.1 + 4]? <;> rfl

/-- What the token at `i` adds to what is known of its name. -/
def File.step (f : File) (names : Names) (i : Nat) (m : Mark) (ok : Bool) (v : Var) : Var :=
  let bare := !after f.tokens i (.punct '.')
  let dials := if m.sets then [] else v.dials.dropWhile (·.dead i m.func)
  { seen := if bare then i + 1 else v.seen
    taken := if bare && isAddressed f.tokens i then i + 1 else v.taken
    dials := match f.dialAt names i m ok v with
      | some d => d :: dials
      | none => dials }

theorem VarAt.other {ts : List Token} {i : Nat} {x : List Char} {v : Var} (hv : VarAt ts i x v)
    (hx : ¬ TextIs ts i x) : VarAt ts (i + 1) x v where
  seen := last_succ hv.seen (.inr ⟨fun h => hx h.1, rfl⟩)
  taken := last_succ hv.taken (.inr ⟨fun h => hx h.1, rfl⟩)
  dials d hd := (hv.dials d hd).imp fun _ h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩
  kept d a ha hax hd hj hl := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
    · exact hv.kept d a ha hax hd (fun j h1 h2 => hj j h1 (by omega)) (Dial.dead_succ hl)
    · exact absurd hax hx
  nodup := hv.nodup

theorem File.Right.step {f : File} (h : f.Right) {names : Names} (hn : names.Right f.tokens)
    {i : Nat} {t : Token} (ht : f.tokens.toList[i]? = some t) {v : Var}
    (hv : VarAt f.tokens.toList i t.text v) :
    VarAt f.tokens.toList (i + 1) t.text
      (f.step names i (markAt f.tokens.toList i) (steady f.tokens.toList i) v) := by
  have hx : TextIs f.tokens.toList i t.text := ⟨t, ht, rfl⟩
  have hsub : (if GoGrpcConn.sets f.tokens.toList i then [] else
      v.dials.dropWhile (·.dead i (funcAt f.tokens.toList i))).Sublist v.dials := by
    split
    · exact List.nil_sublist _
    · exact List.dropWhile_sublist _
  have hs : (markAt f.tokens.toList i).sets = GoGrpcConn.sets f.tokens.toList i := rfl
  have hf : (markAt f.tokens.toList i).func = funcAt f.tokens.toList i := rfl
  constructor
  · refine last_succ hv.seen ?_
    simp only [File.step, after_eq]
    cases After f.tokens.toList i (.punct '.')
    · exact .inl ⟨⟨hx, rfl⟩, rfl⟩
    · exact .inr ⟨fun h => (by cases h.2), rfl⟩
  · refine last_succ hv.taken ?_
    simp only [File.step, after_eq, isAddressed_eq]
    cases After f.tokens.toList i (.punct '.')
    · cases addressed f.tokens.toList i
      · exact .inr ⟨fun h => (by cases h.2.2), rfl⟩
      · exact .inl ⟨⟨hx, rfl, rfl⟩, rfl⟩
    · exact .inr ⟨fun h => (by cases h.2.1), rfl⟩
  · intro d
    simp only [File.step, h.dialAt hn ht hv, hs, hf]
    have old (hd : d ∈ v.dials) : ∃ a < i + 1, TextIs f.tokens.toList a t.text ∧
        GoGrpcConn.dialAt f.tokens.toList a = some d :=
      (hv.dials d hd).imp fun _ h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩
    cases hd : GoGrpcConn.dialAt f.tokens.toList i with
    | none => exact fun hm => old (hsub.subset hm)
    | some e =>
      intro hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨i, Nat.lt_succ_self i, hx, hd⟩
      · exact old (hsub.subset hm)
  · intro d a ha hax hd hj hl
    simp only [File.step, h.dialAt hn ht hv, hs, hf]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
    · have hl := Dial.dead_succ hl
      have hm := hv.kept d a ha hax hd (fun j h1 h2 => hj j h1 (Nat.lt_succ_of_lt h2)) hl
      rw [hj i ha (Nat.lt_succ_self i) hx]
      have hm : d ∈ v.dials.dropWhile (·.dead i (funcAt f.tokens.toList i)) := by
        rw [← List.takeWhile_append_dropWhile (p := (·.dead i (funcAt f.tokens.toList i)))
          (l := v.dials)] at hm
        refine (List.mem_append.1 hm).resolve_left fun hm => ?_
        rw [List.all_eq_true.1 (List.all_takeWhile) d hm] at hl
        cases hl
      cases GoGrpcConn.dialAt f.tokens.toList i with
      | none => exact hm
      | some e => exact .tail _ hm
    · rw [hd]
      exact .head _
  · simp only [File.step, h.dialAt hn ht hv, hs, hf]
    have hp := hv.nodup.sublist hsub
    cases hd : GoGrpcConn.dialAt f.tokens.toList i with
    | none => exact hp
    | some e =>
      refine List.Pairwise.cons (fun d hm => ?_) hp
      obtain ⟨a, ha, -, hd'⟩ := hv.dials d (hsub.subset hm)
      obtain ⟨_, _, _, -, -, -, h1, -⟩ := dialAt_parts hd
      obtain ⟨_, _, _, -, -, -, h2, -⟩ := dialAt_parts hd'
      omega

/-- The one statement that the use at `u` can take, among `one` and the list, or none if there are
two. `one` is a statement found before, which the use can take. -/
def onlyTaken (u func : Nat) : List Dial → (one : Option Dial) → Option Dial
  | [], one => one
  | d :: ds, one =>
    if d.takes u func then
      match one with
      | none => onlyTaken u func ds (some d)
      | some _ => none
    else onlyTaken u func ds one

theorem onlyTaken_eq (u func : Nat) (l : List Dial) (one : Option Dial) :
    onlyTaken u func l one = match one.toList ++ l.filter (·.takes u func) with
      | [d] => some d
      | _ => none := by
  induction l generalizing one with
  | nil => cases one <;> rfl
  | cons d l ih =>
    unfold onlyTaken
    split
    · rename_i hd
      rw [List.filter_cons, ite_eq_left hd]
      cases one with
      | none => exact ih (some d)
      | some e => rfl
    · rename_i hd
      rw [List.filter_cons, ite_eq_right hd]
      exact ih one

/-- The only statement that the use at `u` can take. -/
def Var.dial (v : Var) (u func : Nat) : Option Dial :=
  onlyTaken u func v.dials none

/-- `connection` of the model. -/
def File.connection (f : File) (constructor : Option Stretch) (u func : Nat) (v : Var) :
    Option Entry :=
  if after f.tokens u (.punct '.') then none
  else match v.dial u func with
    | some ⟨_, _, _, _, _, some dial, some conn, some key⟩ =>
      match text f.tokens u with
      | some use => some (.connection dial conn key constructor use)
      | none => none
    | _ => none

theorem one_dial {ts : List Token} {u : Nat} {t : Token} (ht : ts[u]? = some t) {v : Var}
    (hv : VarAt ts u t.text v) (hu : After ts u (.punct '.') = false) :
    match v.dial u (funcAt ts u) with
    | some d => ∃ a, one ts (holds ts u) = some a ∧ dialAt ts a = some d
    | none => one ts (holds ts u) = none := by
  have mem (d : Dial) : d ∈ v.dials.filter (·.takes u (funcAt ts u)) ↔
      ∃ a, holds ts u a = true ∧ dialAt ts a = some d := by
    rw [List.mem_filter]
    constructor
    · rintro ⟨hm, hk⟩
      obtain ⟨a, ha, hax, hd⟩ := hv.dials d hm
      refine ⟨a, holds_iff.2 ⟨?_, hu, d, hd, hk⟩, hd⟩
      obtain ⟨_, _, _, hd, -⟩ := dialAt_parts hd
      obtain ⟨⟨x, hx, hi⟩, -⟩ := dials_row hd
      obtain ⟨y, hy, he⟩ := hax
      cases hx.symm.trans hy
      exact (same_iff hx hi).2 ⟨t, ht, he.symm⟩
    · rintro ⟨a, ha, hd⟩
      obtain ⟨hs, -, e, he, hk⟩ := holds_iff.1 ha
      cases hd.symm.trans he
      obtain ⟨t', z, b, hd', hb, hr, -, hz, hf, -⟩ := dialAt_parts hd
      obtain ⟨⟨x, hx, hi⟩, haz⟩ := dials_row hd'
      obtain ⟨y, hy, hxy⟩ := (same_iff hx hi).1 hs
      cases ht.symm.trans hy
      have hk' := hk
      simp only [Dial.takes, Bool.and_eq_true, decide_eq_true_eq, hz, hf] at hk
      simp only at haz
      refine ⟨hv.kept d a (by omega) ⟨x, hx, hxy.symm⟩ hd (fun j h1 h2 h3 => ?_)
        (Dial.dead_of_takes hk'), hk'⟩
      · have := allFrom_iff.1 hr j (by omega) (by omega)
        rw [(same_iff hx hi).2 (hxy ▸ h3)] at this
        simpa [sets] using this
  have start {a : Nat} {d : Dial} (h : dialAt ts a = some d) : d.start = a := by
    obtain ⟨_, _, _, -, -, -, h, -⟩ := dialAt_parts h
    exact h
  have ex {a : Nat} (h : holds ts u a = true) : ∃ d, dialAt ts a = some d :=
    (holds_iff.1 h).2.2.imp fun _ h => h.1
  have nodup := hv.nodup.filter (·.takes u (funcAt ts u))
  unfold Var.dial
  rw [onlyTaken_eq, Option.toList_none, List.nil_append]
  generalize v.dials.filter (·.takes u (funcAt ts u)) = l at mem nodup
  match l, mem, nodup with
  | [], mem, _ =>
    refine Option.eq_none_iff_forall_ne_some.2 fun a ha => ?_
    have ha := (one_eq_some_iff.1 ha).2.1
    obtain ⟨d, hd⟩ := ex ha
    exact absurd ((mem d).2 ⟨a, ha, hd⟩) List.not_mem_nil
  | [d], mem, _ =>
    obtain ⟨a, ha, hd⟩ := (mem d).1 (.head _)
    refine ⟨a, one_eq_some_iff.2 ⟨?_, ha, fun b _ hb => ?_⟩, hd⟩
    · obtain ⟨_, _, _, hd, -⟩ := dialAt_parts hd
      obtain ⟨⟨x, hx, -⟩, -⟩ := dials_row hd
      exact (List.getElem?_eq_some_iff.1 hx).1
    · obtain ⟨e, he⟩ := ex hb
      cases List.mem_singleton.1 ((mem e).2 ⟨b, hb, he⟩)
      exact (start he).symm.trans (start hd)
  | d :: e :: l, mem, nodup =>
    refine Option.eq_none_iff_forall_ne_some.2 fun a ha => ?_
    obtain ⟨-, -, hu⟩ := one_eq_some_iff.1 ha
    have all (x : Dial) (hx : x ∈ d :: e :: l) : x.start = a := by
      obtain ⟨b, hb, hd⟩ := (mem x).1 hx
      rw [start hd]
      refine hu b ?_ hb
      obtain ⟨_, _, _, hd, -⟩ := dialAt_parts hd
      obtain ⟨⟨x, hx, -⟩, -⟩ := dials_row hd
      exact (List.getElem?_eq_some_iff.1 hx).1
    exact absurd ((all d (.head _)).trans (all e (.tail _ (.head _))).symm)
      ((List.pairwise_cons.1 nodup).1 e (.head _))

theorem File.connection_eq {f : File} {u : Nat} {t : Token} (ht : f.tokens.toList[u]? = some t)
    {v : Var} (hv : VarAt f.tokens.toList u t.text v) (c : Option Stretch) :
    f.connection c u (funcAt f.tokens.toList u) v =
      Models.GoGrpcConn.connection f.tokens.toList c u := by
  unfold File.connection Models.GoGrpcConn.connection
  rw [after_eq, text_eq]
  cases hu : After f.tokens.toList u (.punct '.')
  · have := one_dial ht hv hu
    simp only [Bool.false_eq_true, ite_false]
    generalize v.dial u (funcAt f.tokens.toList u) = o at this
    cases o with
    | none => simp only at this; rw [this]; rfl
    | some d =>
      obtain ⟨a, ha, hd⟩ := this
      obtain ⟨t, z, b, h1, -, -, -, -, -, h2, h3, h4⟩ := dialAt_parts hd
      obtain ⟨_, _, _, _, _, x, y, k⟩ := d
      simp only at h2 h3 h4
      rw [ha]
      simp only [Option.bind_eq_bind, Option.bind_some, h1, ← h2, ← h3, ← h4]
      cases x <;> cases y <;> cases k <;> cases textAt f.tokens.toList u <;> rfl
  · have : one f.tokens.toList (holds f.tokens.toList u) = none := by
      refine Option.eq_none_iff_forall_ne_some.2 fun a ha => ?_
      have := (holds_iff.1 (one_eq_some_iff.1 ha).2.1).2.1
      rw [hu] at this
      cases this
    rw [this]
    rfl

/-- `rawReceiver` of the model. -/
def File.rawReceiver (f : File) (u : Nat) : Bool :=
  let a := f.tokens
  row a u [.ident, .punct '.'] &&
    ((row a (u + 2) [.word "Invoke"] && isCalled a (u + 2) && (f.argument (u + 4) 3).isSome) ||
      (row a (u + 2) [.word "NewStream"] && isCalled a (u + 2) && (f.argument (u + 4) 2).isSome))

theorem at_some {ts : List Token} {i : Nat} {p : Pat} {ps : List Pat}
    (h : At ts i (p :: ps) = true) : ∃ x, textAt ts i = some x := by
  cases ht : ts[i]? with
  | none =>
    rw [At, List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 ht)] at h
    cases h
  | some t => exact ⟨_, by rw [textAt, ht]; rfl⟩

theorem File.Right.rawReceiver {f : File} (h : f.Right) (u : Nat) :
    f.rawReceiver u = Models.GoGrpcConn.rawReceiver f.tokens.toList u := by
  have two : At f.tokens.toList u [.ident, .punct '.'] =
      (At f.tokens.toList u [.ident] && At f.tokens.toList (u + 1) [.punct '.']) := by
    unfold At
    cases ht : f.tokens.toList[u]? with
    | none => rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 ht)]; rfl
    | some t => rw [drop_of_getElem? ht]; simp [Row]
  have key (p q : Bool) (o : Option Stretch) (g : Stretch → Models.GoGrpcClient.Entry)
      (ho : q = true → ∃ x, o = some x) :
      (if p && q then o.map g else none).isSome = (p && q) := by
    cases p <;> cases q <;> simp
    obtain ⟨x, rfl⟩ := ho rfl
    rfl
  unfold File.rawReceiver Models.GoGrpcConn.rawReceiver Models.GoGrpcClient.rawAt
  rw [key]
  · simp only [row_eq, two, isCalled_eq, h.argument, After,
      show u + 2 - 1 = u + 1 from rfl, Nat.zero_lt_succ, decide_true, Bool.true_and, Bool.and_assoc]
  · intro hq
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hq
    rcases hq with hq | hq <;> exact at_some hq.1.1

/-- `said` of the model in a file that imports grpc. -/
def File.said (f : File) (constructor : Option Stretch) (u func : Nat) (v : Var) (named : Bool) :
    Option Entry :=
  match if named then f.connection constructor u func v else none with
  | some e => some e
  | none =>
    match text f.tokens u with
    | some use => some (.gap constructor use)
    | none => none

/-- `useAt` of the model in a file that imports grpc. -/
def File.useAt (f : File) (u : Nat) (m : Mark) (v : Var) : Option Entry :=
  if m.built then f.said (text f.tokens (u - 2)) u m.func v (row f.tokens u [.ident, .punct ')'])
  else if f.rawReceiver u then f.said none u m.func v true
  else none

theorem File.Right.useAt {f : File} (h : f.Right) (hi : importsGrpc f.tokens.toList = true)
    {u : Nat} {t : Token} (ht : f.tokens.toList[u]? = some t) {v : Var}
    (hv : VarAt f.tokens.toList u t.text v) :
    f.useAt u (markAt f.tokens.toList u) v = Models.GoGrpcConn.useAt f.tokens.toList u := by
  have hs (c : Option Stretch) (b : Bool) : f.said c u (funcAt f.tokens.toList u) v b =
      Models.GoGrpcConn.said f.tokens.toList c u b := by
    unfold File.said Models.GoGrpcConn.said
    rw [File.connection_eq ht hv, hi, text_eq]
    generalize (if b then Models.GoGrpcConn.connection f.tokens.toList c u else none) = o
    cases o
    · cases textAt f.tokens.toList u <;> rfl
    · rfl
  simp only [File.useAt, Models.GoGrpcConn.useAt, markAt, hs, text_eq, row_eq, h.rawReceiver]

/-- `mainAt` of the model. -/
def mainEntry (a : Array Token) (i : Nat) : Option Entry :=
  if i == 1 && row a 0 [.word "package", .word "main"] then
    match text a 1 with
    | some p => some (.main p)
    | none => none
  else none

theorem mainEntry_eq (a : Array Token) (i : Nat) : mainEntry a i = mainAt a.toList i := by
  unfold mainEntry mainAt
  rw [row_eq, text_eq]
  cases textAt a.toList 1 <;> rfl

/-- `e` before `out`, if it is there. -/
def cons (e : Option Entry) (out : List Entry) : List Entry :=
  match e with
  | some e => e :: out
  | none => out

theorem cons_eq (e : Option Entry) (out : List Entry) : cons e out = e.toList ++ out := by
  cases e <;> rfl

/-- What the file states from `i` on, last first, before `out`. -/
def File.scan (f : File) (names : Names) : List (Mark × Bool) → (i : Nat) →
    Std.HashMap (List Char) Var → List Entry → List Entry
  | [], _, _, out => out
  | (m, ok) :: rest, i, vars, out =>
    match f.tokens[i]? with
    | none => out
    | some t =>
      let v := vars.getD t.text {}
      let out := cons (mainEntry f.tokens i) (cons (f.useAt i m v) out)
      f.scan names rest (i + 1) (vars.insert t.text (f.step names i m ok v)) out

theorem File.Right.scan {f : File} (h : f.Right) {names : Names} (hn : names.Right f.tokens)
    (hi : importsGrpc f.tokens.toList = true) (n i : Nat) (hl : i + n = f.tokens.size)
    (vars : Std.HashMap (List Char) Var) (out : List Entry)
    (hv : ∀ x, VarAt f.tokens.toList i x (vars.getD x {})) :
    f.scan names ((List.range' i n).map (factAt f.tokens.toList)) i vars out =
      ((List.range' i n).flatMap (entriesAt f.tokens.toList)).reverse ++ out := by
  induction n generalizing i vars out with
  | zero => simp [File.scan]
  | succ n ih =>
    have ha : f.tokens[i]? = some (f.tokens[i]'(by omega)) := by simp
    have ht : f.tokens.toList[i]? = some (f.tokens[i]'(by omega)) := by
      rw [Array.getElem?_toList, ha]
    have hvt := hv (f.tokens[i]'(by omega)).text
    simp only [List.range'_succ, List.map_cons, factAt, File.scan, ha, h.useAt hi ht hvt,
      mainEntry_eq, cons_eq]
    refine (ih (i + 1) (by omega) _ _ fun x => ?_).trans ?_
    · rw [Std.HashMap.getD_insert]
      split
      · rename_i hx
        cases beq_iff_eq.1 hx
        exact h.step hn ht hvt
      · rename_i hx
        refine (hv x).other fun ⟨t, ht', hx'⟩ => hx ?_
        cases ht.symm.trans ht'
        exact beq_iff_eq.2 hx'
    · rw [List.flatMap_cons, List.reverse_append, entriesAt, List.reverse_append]
      cases Models.GoGrpcConn.useAt f.tokens.toList i <;> cases mainAt f.tokens.toList i <;> simp

/-! ## The extractor -/

/-- Everything the file states, in the order of its tokens, as the model says it. -/
def entries (cs : List Char) : List Entry :=
  (List.range (tokens cs).length).flatMap (entriesAt (tokens cs))

/-- What a file with these tokens states, last first. Only one that imports grpc can state more than
its `package main`. -/
def readEntries (a : Array Token) : List Entry :=
  let imports := importList a
  if imports.any (·.2 == grpcPath.toList) then
    let f := File.of a
    let marks := f.marks a.toList 0 0 0 0 ∅ ∅ 0 false false []
    let names := ⟨packageNames a imports grpcPath "grpc", packageNames a imports "os" "os"⟩
    f.scan names (f.facts a.size marks ∅ []) 0 ∅ []
  else cons (mainEntry a 1) []

theorem Next.start (ts : List Token) : Next ts ts.length ∅ := by
  intro x b
  simp only [Std.HashMap.getElem?_empty, reduceCtorEq, false_implies, implies_true, iff_true]
  rintro j h1 - ⟨t, ht, -⟩
  have := (List.getElem?_eq_some_iff.1 ht).1
  omega

theorem useAt_none {ts : List Token} (h : importsGrpc ts = false) (u : Nat) :
    useAt ts u = none := by
  have hc (c : Option Stretch) : connection ts c u = none := by
    refine Option.eq_none_iff_forall_ne_some.2 fun e he => ?_
    obtain ⟨a, t, z, -, -, -, -, -, hd, -⟩ := connection_parts he
    have hp := (dials_target hd).2.2.2.2
    simp only [package, names, Bool.and_eq_true, someFrom_iff] at hp
    obtain ⟨⟨-, j, hj⟩, -⟩ := hp
    rw [← Bool.not_eq_true, importsGrpc, someFrom_iff] at h
    exact h ⟨j, hj.1, hj.2.1, hj.2.2.1⟩
  have hs (c : Option Stretch) (b : Bool) : said ts c u b = none := by
    unfold said
    rw [hc, h]
    cases b <;> rfl
  unfold useAt
  rw [hs, hs]
  split
  · rfl
  · split <;> rfl

theorem readEntries_eq (a : Array Token) :
    readEntries a = ((List.range a.toList.length).flatMap (entriesAt a.toList)).reverse := by
  unfold readEntries
  simp only [← importsGrpc_eq]
  cases hi : importsGrpc a.toList
  · have hm : ∀ i, i ≠ 1 → entriesAt a.toList i = [] := by
      intro i h
      simp [entriesAt, useAt_none hi, mainAt, h]
    simp only [Bool.false_eq_true, ite_false, cons_eq, List.append_nil]
    rw [mainEntry_eq]
    rcases hl : a.toList with _ | ⟨t, _ | ⟨u, ts⟩⟩
    · rfl
    · have := hm 0 (by decide)
      rw [hl] at this
      simp [this, mainAt, textAt]
    · rw [hl] at hm hi
      have h1 : entriesAt (t :: u :: ts) 1 = (mainAt (t :: u :: ts) 1).toList := by
        simp [entriesAt, useAt_none hi]
      have hr : ((List.range' 2 ts.length).flatMap (entriesAt (t :: u :: ts))) = [] :=
        List.flatMap_eq_nil_iff.2 fun i hi => hm i (by have := List.mem_range'_1.1 hi; omega)
      rw [List.range_eq_range', List.length_cons, List.length_cons, List.range'_succ,
        List.range'_succ, List.flatMap_cons, List.flatMap_cons, hr, hm 0 (by decide), h1]
      cases mainAt (t :: u :: ts) 1 <;> rfl
  · have hf := File.of_right a
    have hn : (Names.mk (packageNames a (importList a) grpcPath "grpc")
        (packageNames a (importList a) "os" "os")).Right a :=
      ⟨isPackage_eq a grpcPath "grpc", isPackage_eq a "os" "os"⟩
    have h1 := hf.marks a.toList 0 ∅ ∅ 0 false false [] rfl (Closes.zero _ _) (Closes.zero _ _)
      (fun n => by simp) rfl rfl
    have h2 := hf.facts a.size (Nat.le_refl _) ∅ [] (Next.start a.toList)
    have h3 := hf.scan hn hi a.size 0 (Nat.zero_add _) ∅ [] fun x => by
      rw [Std.HashMap.getD_empty]
      exact VarAt.zero _ x
    rw [List.append_nil] at h1 h2 h3
    rw [List.range_eq_range'] at h2 ⊢
    simp only [ite_true]
    exact (congrArg (fun m => (File.of a).scan _ ((File.of a).facts a.size m ∅ []) 0 ∅ []) h1).trans
      ((congrArg (fun l => (File.of a).scan _ l 0 ∅ []) h2).trans h3)

theorem mem_entries {cs : List Char} {e : Entry} : e ∈ entries cs ↔ States cs e := by
  simp only [entries, States, List.mem_flatMap, List.mem_range]

/-- `field` of the model. -/
def fieldOf (name : String) (at' : Stretch) : Mitos.Field :=
  { name := name, span := { start := at'.1, len := size at'.2 0 }, text := String.ofList at'.2 }

theorem fieldOf_eq (name : String) (at' : Stretch) : fieldOf name at' = field name at' := by
  simp only [fieldOf, field, size_eq, Nat.zero_add]

/-- `Entry.observation` of the model. -/
def observation : Entry → Mitos.Observation
  | .connection d x k (some c) u =>
    { type := "grpc.connection"
      fields := [fieldOf "dial" d, fieldOf "conn" x, fieldOf "key" k, fieldOf "constructor" c,
        fieldOf "use" u] }
  | .connection d x k none u =>
    { type := "grpc.connection"
      fields := [fieldOf "dial" d, fieldOf "conn" x, fieldOf "key" k, fieldOf "use" u] }
  | .gap (some c) u =>
    { type := "grpc.connection-gap", fields := [fieldOf "constructor" c, fieldOf "use" u] }
  | .gap none u => { type := "grpc.connection-gap", fields := [fieldOf "use" u] }
  | .main p => { type := "go.main", fields := [fieldOf "package" p] }

theorem observation_eq (e : Entry) : observation e = e.observation := by
  rcases e with ⟨_, _, _, _ | _, _⟩ | ⟨_ | _, _⟩ | _ <;>
    simp only [observation, Entry.observation, fieldOf_eq]

/-- `out` after the observations of `es`, which come last first. -/
def observations : List Entry → List Mitos.Observation → List Mitos.Observation
  | [], out => out
  | e :: es, out => observations es (observation e :: out)

theorem observations_eq (es : List Entry) (out : List Mitos.Observation) :
    observations es out = es.reverse.map Entry.observation ++ out := by
  induction es generalizing out with
  | nil => rfl
  | cons e es ih => simp [observations, ih, observation_eq]

def extractor : Mitos.Extractor where
  run s := observations (readEntries (readTokens s.toList)) []

theorem run_eq (s : String) : extractor.run s = (entries s.toList).map Entry.observation := by
  simp only [extractor, observations_eq, readEntries_eq, readTokens_eq, List.reverse_reverse,
    List.append_nil, entries]

theorem mem_run {s : String} {o : Mitos.Observation} :
    o ∈ extractor.run s ↔ ∃ e, States s.toList e ∧ o = e.observation := by
  simp only [run_eq, List.mem_map, mem_entries, eq_comm]

theorem sound : Mitos.SoundWrt model extractor := fun _ _ h => mem_run.1 h

theorem complete : Mitos.CompleteWrt model extractor := fun _ _ h => mem_run.2 h

theorem entriesAt_before {ts : List Token} {i : Nat} :
    (entriesAt ts i).Pairwise fun a b => Mitos.Before types a.observation b.observation := by
  have key (a b : Entry) (ha : useAt ts i = some a) (hb : mainAt ts i = some b) :
      Mitos.Before types a.observation b.observation := by
    intro x hx y hy
    have sa := entriesAt_site (mem_entriesAt.2 (.inl ha))
    have sb := entriesAt_site (mem_entriesAt.2 (.inr hb))
    rw [site_observation] at hx hy
    cases hx
    cases hy
    rw [sa] at sb
    refine ⟨Nat.le_of_eq (congrArg Prod.fst (Option.some.inj sb)), fun h => ?_⟩
    have := isMain_eq _ _ h
    obtain ⟨_, -, rfl⟩ := mainAt_parts hb
    rw [useAt_isMain ha] at this
    cases this
  unfold entriesAt
  cases ha : useAt ts i <;> cases hb : mainAt ts i <;> simp
  exact key _ _ ha hb

theorem anchored : Mitos.Anchored model extractor := by
  intro s
  refine ⟨fun o ho => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_run.1 ho
    exact ⟨conforms e, states_read he⟩
  · simp only [run_eq, entries, List.pairwise_map, List.pairwise_flatMap]
    refine ⟨fun i _ => entriesAt_before, List.pairwise_lt_range.imp fun {i j} hij a ha b hb => ?_⟩
    refine Mitos.Before.of_lt fun x hx y hy => ?_
    have hx' := (site_observation a).symm.trans hx
    have hy' := (site_observation b).symm.trans hy
    cases hx'
    cases hy'
    obtain ⟨t, ht, ha⟩ := Option.map_eq_some_iff.1 (entriesAt_site ha)
    obtain ⟨u, hu, hb⟩ := Option.map_eq_some_iff.1 (entriesAt_site hb)
    rw [← ha, ← hb]
    obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 ht
    obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    exact List.pairwise_iff_getElem.1 (tokens_sorted s.toList) i j li lj hij

end GoGrpcConn
