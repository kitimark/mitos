module

public import Models.GoLex

@[expose] public section

namespace Shared.Go

open Models.GoLex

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

end Shared.Go
