module

public import Mitos.Core
public import Models.ProtoRpc

@[expose] public section

/-!
# The ProtoRpc extractor

The model reads the depth, the service and the package again from the start of the file at every
`rpc`. This extractor carries them along instead: one pass lexes the file, one finds the package and
one gives a mark at each method, so its time grows with the size of the file.

Each pass is a tail call that collects its result in an accumulator, because a comment, a string or
a name may be as long as the file. Each field's text is built once, however many methods share it.
A quote that nothing closes is read to the end of its line once, however many quotes the line holds.
`marks_eq` says that the result is the model's own answer, position by position.
-/

namespace ProtoRpc

open Models.GoLex Models.GoPattern Models.ProtoRpc

/-! ## The lexer -/

/-- The byte offset after `cs`, when `cs` stands at `start`. -/
def after (start : Nat) (cs : List Char) : Nat := cs.foldl (fun n c => n + c.utf8Size) start

def blockGo (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | '*' :: '/' :: rest => (('/' :: '*' :: acc).reverse, rest)
  | c :: rest => blockGo (c :: acc) rest

/-- `Models.GoLex.quoted` from byte offset `start`. A literal that is not closed gives the offset
where the reading stopped. -/
def quotedGo (q : Char) (start : Nat) (acc : List Char) :
    List Char → Except Nat (List Char × List Char)
  | [] => .error start
  | '\\' :: c :: rest => quotedGo q (start + 1 + c.utf8Size) (c :: '\\' :: acc) rest
  | c :: rest =>
    if c = q then .ok ((c :: acc).reverse, rest)
    else if c = '\n' then .error start
    else quotedGo q (start + c.utf8Size) (c :: acc) rest

def rawGo (acc : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest => if c = '`' then some ((c :: acc).reverse, rest) else rawGo (c :: acc) rest

def digitsGo (exps acc : List Char) (prev : Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | c :: rest =>
    if isIdentChar c || c == '.' || ((c == '+' || c == '-') && exps.contains prev) then
      digitsGo exps (c :: acc) c rest
    else (acc.reverse, c :: rest)

/-- The literal that a quote `q` at `start` opens, of kind `k` when it is closed. No literal that a
`q` before offset `wall` opens is closed, and the new wall comes first. -/
def literal (q : Char) (k : Kind) (start wall : Nat) (rest : List Char) :
    Nat × Option Kind × List Char × List Char :=
  if start < wall then (wall, some .bad, [q], rest)
  else match quotedGo q (start + 1) [] rest with
    | .ok r => (wall, some k, q :: r.1, r.2)
    | .error wall => (wall, some .bad, [q], rest)

/-- `Models.GoLex.step` at `start`, with a tail call for each form that may be long. It takes and
gives the walls (`literal`) of the double and of the single quote. -/
def next (start : Nat) (walls : Nat × Nat) :
    List Char → (Nat × Nat) × Option Kind × List Char × List Char
  | [] => (walls, none, [], [])
  | '/' :: '/' :: rest =>
    (walls, some .comment, '/' :: '/' :: rest.takeWhile (· != '\n'), rest.dropWhile (· != '\n'))
  | '/' :: '*' :: rest =>
    let r := blockGo [] rest
    (walls, some .comment, '/' :: '*' :: r.1, r.2)
  | '"' :: rest =>
    let r := literal '"' .interpreted start walls.1 rest
    ((r.1, walls.2), r.2)
  | '\'' :: rest =>
    let r := literal '\'' .rune start walls.2 rest
    ((walls.1, r.1), r.2)
  | '`' :: rest =>
    match rawGo [] rest with
    | some r => (walls, some .raw, '`' :: r.1, r.2)
    | none => (walls, some .bad, ['`'], rest)
  | c :: rest =>
    if isSpace c then (walls, none, [c], rest)
    else if isLetter c then
      (walls, some .ident, c :: rest.takeWhile isIdentChar, rest.dropWhile isIdentChar)
    else if c.isDigit || (c == '.' && rest.head?.any Char.isDigit) then
      let exps := if c == '0' && (rest.head? == some 'x' || rest.head? == some 'X')
        then ['p', 'P'] else ['e', 'E']
      let r := digitsGo exps [] c rest
      (walls, some .number, c :: r.1, r.2)
    else (walls, some .punct, [c], rest)

/-- The tokens, comments left out, after those of `acc`. -/
def lexGo : Nat → List Char → Nat → Nat × Nat → List Token → List Token
  | 0, _, _, _, acc => acc.reverse
  | _ + 1, [], _, _, acc => acc.reverse
  | n + 1, c :: cs, start, walls, acc =>
    match next start walls (c :: cs) with
    | (walls, none, text, rest) => lexGo n rest (after start text) walls acc
    | (walls, some kind, text, rest) =>
      lexGo n rest (after start text) walls
        (if kind != .comment then ⟨kind, start, text⟩ :: acc else acc)

def scan (cs : List Char) : List Token := lexGo (cs.length + 1) cs 0 (0, 0) []

theorem after_eq (start : Nat) (cs : List Char) : after start cs = start + String.utf8Len cs := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
    rw [after, List.foldl_cons, ← after, ih, String.utf8Len_cons]
    omega

theorem blockGo_eq (acc cs : List Char) :
    blockGo acc cs = (acc.reverse ++ (blockComment cs).1, (blockComment cs).2) := by
  induction cs generalizing acc with
  | nil => simp [blockGo, blockComment]
  | cons c rest ih =>
    unfold blockGo
    split
    · contradiction
    · rename_i h
      cases h
      simp [blockComment]
    · rename_i h h'
      cases h'
      rw [ih, blockComment.eq_3 _ _ h]
      simp

/-- No literal that a `q` before offset `wall` opens is closed, when `cs` stands at `start`. -/
def Walled (q : Char) (wall start : Nat) (cs : List Char) : Prop :=
  ∀ a b, cs = a ++ q :: b → start + String.utf8Len a < wall → quoted q b = none

theorem Walled.rest {q : Char} {wall start : Nat} {text rest : List Char}
    (h : Walled q wall start (text ++ rest)) :
    Walled q wall (start + String.utf8Len text) rest := by
  rintro a b rfl hlt
  exact h (text ++ a) b (by simp) (by rw [String.utf8Len_append]; omega)

/-- What `quotedGo` gives says of `cs`. -/
def Told (q : Char) (start : Nat) (acc cs : List Char) :
    Except Nat (List Char × List Char) → Prop
  | .ok r => ∃ t, quoted q cs = some (t, r.2) ∧ r.1 = acc.reverse ++ t
  | .error wall => quoted q cs = none ∧ Walled q wall start cs

/-- Where a literal is not closed, no literal that a `q` inside it opens is closed: that `q` stands
after a backslash, so both read on from the same character. -/
theorem quotedGo_spec {q : Char} (hq : q ≠ '\\') (n : Nat) (cs : List Char) (hl : cs.length < n)
    (start : Nat) (acc : List Char) : Told q start acc cs (quotedGo q start acc cs) := by
  induction n generalizing cs start acc with
  | zero => omega
  | succ n ih =>
    unfold quotedGo
    split
    · exact ⟨by simp [quoted], fun a b h => by simp at h⟩
    · rename_i c rest
      simp only [List.length_cons] at hl
      have := ih rest (by omega) (start + 1 + c.utf8Size) (c :: '\\' :: acc)
      generalize quotedGo q _ _ rest = r at this ⊢
      cases r with
      | ok r =>
        obtain ⟨t, ht, hr⟩ := this
        exact ⟨'\\' :: c :: t, by rw [quoted, ht]; rfl, by simp [hr]⟩
      | error wall =>
        obtain ⟨hn, hw⟩ := this
        refine ⟨by rw [quoted, hn]; rfl, fun a b h hlt => ?_⟩
        match a, h with
        | [], h => exact absurd (List.cons.inj h).1.symm hq
        | [_], h =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          rw [← h.2.2]
          exact hn
        | _ :: _ :: a, h =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, h⟩ := h
          have one : '\\'.utf8Size = 1 := by decide
          exact hw a b h (by simp only [String.utf8Len_cons, one] at hlt; omega)
    · rename_i c rest h
      simp only [List.length_cons] at hl
      have hq' := quoted.eq_3 q c rest h
      split
      · rename_i hc
        exact ⟨[c], by rw [hq', ite_eq_left hc], by simp⟩
      rename_i hc
      rw [ite_eq_right hc] at hq'
      split
      · rename_i hn
        exact ⟨by rw [hq', ite_eq_left hn], fun a b _ hlt => by omega⟩
      rename_i hn
      rw [ite_eq_right hn] at hq'
      have := ih rest (by omega) (start + c.utf8Size) (c :: acc)
      generalize quotedGo q _ _ rest = r at this ⊢
      cases r with
      | ok r =>
        obtain ⟨t, ht, hr⟩ := this
        exact ⟨c :: t, by rw [hq', ht]; rfl, by simp [hr]⟩
      | error wall =>
        obtain ⟨hn, hw⟩ := this
        refine ⟨by rw [hq', hn]; rfl, fun a b h hlt => ?_⟩
        match a, h with
        | [], h => exact absurd (List.cons.inj h).1 hc
        | _ :: a, h =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact hw a b h (by simp only [String.utf8Len_cons] at hlt; omega)

theorem literal_spec {q : Char} (hq : q ≠ '\\') (h1 : q.utf8Size = 1) (k : Kind)
    {start wall : Nat} {rest : List Char} (h : Walled q wall start (q :: rest)) :
    (literal q k start wall rest).2 =
        (match quoted q rest with
        | some r => (some k, q :: r.1, r.2)
        | none => (some .bad, [q], rest)) ∧
      Walled q (literal q k start wall rest).1 start (q :: rest) := by
  unfold literal
  split
  · rename_i hlt
    rw [h [] rest rfl hlt]
    exact ⟨rfl, h⟩
  · have := quotedGo_spec hq _ rest (Nat.lt_succ_self _) (start + 1) []
    generalize quotedGo q _ _ rest = r at this ⊢
    cases r with
    | ok r =>
      obtain ⟨t, ht, hr⟩ := this
      rw [ht]
      exact ⟨by simp [hr], h⟩
    | error wall =>
      obtain ⟨hn, hw⟩ := this
      rw [hn]
      refine ⟨rfl, fun a b h hlt => ?_⟩
      match a, h with
      | [], h => rw [← (List.cons.inj h).2]; exact hn
      | _ :: a, h =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact hw a b h (by simp only [String.utf8Len_cons, h1] at hlt; omega)

theorem rawGo_eq (acc cs : List Char) :
    rawGo acc cs = (rawString cs).map fun r => (acc.reverse ++ r.1, r.2) := by
  induction cs generalizing acc with
  | nil => simp [rawGo, rawString]
  | cons c rest ih =>
    rw [rawGo, rawString, ih]
    split <;> simp [Function.comp_def]

theorem digitsGo_eq (exps acc : List Char) (prev : Char) (cs : List Char) :
    digitsGo exps acc prev cs =
      (acc.reverse ++ (digitsTail exps prev cs).1, (digitsTail exps prev cs).2) := by
  induction cs generalizing acc prev with
  | nil => simp [digitsGo, digitsTail]
  | cons c rest ih =>
    unfold digitsGo digitsTail
    split
    · rw [ih]; simp
    · simp

theorem next_spec {start : Nat} {walls : Nat × Nat} {cs : List Char}
    (hd : Walled '"' walls.1 start cs) (hs : Walled '\'' walls.2 start cs) :
    (next start walls cs).2 = step cs ∧ Walled '"' (next start walls cs).1.1 start cs ∧
      Walled '\'' (next start walls cs).1.2 start cs := by
  unfold next
  split
  · exact ⟨rfl, hd, hs⟩
  · exact ⟨rfl, hd, hs⟩
  · exact ⟨by simp [step, blockGo_eq], hd, hs⟩
  · have := literal_spec (by decide) (by decide) .interpreted hd
    exact ⟨this.1, this.2, hs⟩
  · have := literal_spec (by decide) (by decide) .rune hs
    exact ⟨this.1, hd, this.2⟩
  · rename_i rest
    refine ⟨?_, ?_⟩
    · rw [rawGo_eq]
      simp only [step]
      cases rawString rest <;> rfl
    · split <;> exact ⟨hd, hs⟩
  · rename_i c rest h1 h2 h3 h4 h5
    rw [step.eq_7 _ _ h1 h2 h3 h4 h5]
    simp only [digitsGo_eq, List.reverse_nil, List.nil_append]
    split
    · exact ⟨rfl, hd, hs⟩
    split
    · exact ⟨rfl, hd, hs⟩
    split <;> exact ⟨rfl, hd, hs⟩

theorem lexGo_eq (n : Nat) (cs : List Char) (start : Nat) (walls : Nat × Nat) (acc : List Token)
    (hd : Walled '"' walls.1 start cs) (hs : Walled '\'' walls.2 start cs) :
    lexGo n cs start walls acc =
      acc.reverse ++ (lex.go n cs start).filter fun t => t.kind != .comment := by
  induction n generalizing cs start walls acc with
  | zero => simp [lexGo, lex.go]
  | succ n ih =>
    cases cs with
    | nil => simp [lexGo, lex.go]
    | cons c cs =>
      obtain ⟨he, hd, hs⟩ := next_spec hd hs
      have hcat := (step_spec (c :: cs) (by simp)).1
      rw [lexGo, lex.go]
      rw [← he] at hcat ⊢
      generalize next start walls (c :: cs) = r at hcat hd hs ⊢
      rcases r with ⟨w, _ | k, text, rest⟩ <;>
        simp only at hcat hd hs ⊢ <;> rw [← hcat] at hd hs <;>
        rw [after_eq, ih _ _ _ _ hd.rest hs.rest]
      rw [List.filter_cons]
      split <;> simp

theorem scan_eq (cs : List Char) : scan cs = tokens cs := by
  rw [scan, lexGo_eq _ _ _ _ _ (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
    fun _ _ _ h => absurd h (Nat.not_lt_zero _)]
  rfl

/-! ## The package -/

/-- How many brackets are open after `t`, when `d` are before it. -/
def bump (d : Nat) (t : Token) : Nat :=
  if t.isPunct '(' || t.isPunct '[' || t.isPunct '{' then d + 1
  else if t.isPunct ')' || t.isPunct ']' || t.isPunct '}' then d - 1
  else d

/-- What follows the word of each `package` clause, the last clause first. -/
def clauses (d : Nat) (acc : List (List Token)) : List Token → List (List Token)
  | [] => acc
  | t :: l =>
    clauses (bump d t)
      (if Row [.word "package", .ident] (t :: l) && d == 0 then l :: acc else acc) l

/-- `Models.ProtoRpc.dotted`, for a name that starts at `start` and whose text so far is `acc`, the
last character first. -/
def dottedGo (start : Nat) (acc : List Char) : List Token → Option Stretch
  | t :: d :: rest =>
    if t.kind == .ident then
      if d.isPunct ';' then some (start, (t.text.reverseAux acc).reverse)
      else if d.isPunct '.' && d.start == after t.start t.text &&
          rest.head?.any (·.start == d.start + 1) then
        dottedGo start ('.' :: t.text.reverseAux acc) rest
      else none
    else none
  | _ => none

def packageOf (ts : List Token) : Option (Option Stretch) :=
  match clauses 0 [] ts with
  | [] => some none
  | [l] => (dottedGo ((l.head?.map (·.start)).getD 0) [] l).map some
  | _ => none

theorem depth_succ {ts : List Token} {i : Nat} {t : Token} (h : ts[i]? = some t) :
    depth ts (i + 1) = bump (depth ts i) t := by
  rw [depth, List.take_add_one, h, Option.toList_some, List.foldl_append]
  rfl

theorem drop_cons {ts l : List Token} {i : Nat} {t : Token} (h : ts.drop i = t :: l) :
    ts[i]? = some t ∧ ts.drop (i + 1) = l := by
  constructor
  · rw [← List.head?_drop, h]; rfl
  · rw [← List.tail_drop, h]; rfl

theorem clauses_eq {ts : List Token} (l : List Token) (i : Nat) (h : ts.drop i = l)
    (hi : i ≤ ts.length) :
    clauses (depth ts i) ((below (clause ts) i).map fun j => ts.drop (j + 1)) l =
      (below (clause ts) ts.length).map fun j => ts.drop (j + 1) := by
  induction l generalizing i with
  | nil =>
    have : i = ts.length := Nat.le_antisymm hi (List.drop_eq_nil_iff.1 h)
    rw [this]; rfl
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := drop_cons h
    have lt := (List.getElem?_eq_some_iff.1 ht).1
    rw [← ih (i + 1) hl lt, clauses, depth_succ ht, below, clause, At, h]
    split
    · rw [List.map_cons, hl]
    · rfl

theorem dotted_head {l : List Token} {p : Stretch} (h : dotted l = some p) :
    l.head?.map (·.start) = some p.1 := by
  unfold dotted at h
  split at h
  · split at h
    · split at h
      · cases h; rfl
      · split at h
        · obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
          split at h <;> cases h
          rfl
        · cases h
    · cases h
  · cases h

theorem dottedGo_eq (start : Nat) (acc : List Char) (l : List Token) :
    dottedGo start acc l = (dotted l).map fun p => (start, acc.reverse ++ p.2) := by
  suffices ∀ n (l : List Token), l.length < n → ∀ acc, dottedGo start acc l =
      (dotted l).map fun p => (start, acc.reverse ++ p.2) from this _ l (Nat.lt_succ_self _) acc
  intro n
  induction n with
  | zero => intro l hl; omega
  | succ n ih =>
    intro l hl acc
    unfold dottedGo
    split
    · rename_i t d rest
      simp only [List.length_cons] at hl
      rw [ih _ (by omega), dotted]
      split
      · split
        · simp [List.reverseAux_eq]
        · cases hp : dotted rest with
          | none => simp
          | some p =>
            obtain ⟨u, hu, hs⟩ := Option.map_eq_some_iff.1 (dotted_head hp)
            simp only [hu, Option.any_some, hs, after_eq, Option.bind_some]
            by_cases h1 : (d.isPunct '.' && d.start == t.start + String.utf8Len t.text) = true <;>
              by_cases h2 : (p.1 == d.start + 1) = true <;>
              simp [h1, h2, List.reverseAux_eq]
      · rfl
    · rename_i h
      rw [dotted.eq_2 _ h]
      rfl

theorem packageOf_eq (ts : List Token) : packageOf ts = package? ts := by
  have key := clauses_eq ts 0 rfl (Nat.zero_le _)
  have any : (List.range ts.length).any (clause ts) = !(below (clause ts) ts.length).isEmpty := by
    rw [Bool.eq_iff_iff, List.any_eq_true]
    simp only [List.mem_range, ← mem_below, Bool.not_eq_true',
      List.isEmpty_eq_false_iff_exists_mem]
  rw [packageOf, package?, any, one]
  change (match clauses (depth ts 0) ((below (clause ts) 0).map fun j => ts.drop (j + 1)) ts with
    | [] => some none
    | [l] => (dottedGo ((l.head?.map Token.start).getD 0) [] l).map some
    | _ => none) = _
  rw [key]
  rcases below (clause ts) ts.length with _ | ⟨i, _ | ⟨j, l⟩⟩
  · rfl
  · simp only [List.map_cons, List.map_nil, dottedGo_eq, List.isEmpty_cons, Bool.not_false,
      ite_true, Option.bind_some, List.reverse_nil, List.nil_append]
    cases h : dotted (ts.drop (i + 1)) with
    | none => rfl
    | some p => simp only [Option.map_some, dotted_head h, Option.getD_some]
  · rfl

/-! ## The methods -/

/-- `Models.GoLex.field`, which takes the length from the text it builds. -/
def mark (name : String) (at' : Stretch) : Mitos.Field :=
  let text := String.ofList at'.2
  { name := name, span := { start := at'.1, len := text.utf8ByteSize }, text := text }

/-- The method `m` of the service `v`, in a file with the package `p`. -/
def observe (p : Option (Option Mitos.Field)) (v : Mitos.Field) (m : Stretch) : Mitos.Observation :=
  match p with
  | some none => { type := "proto.rpc", fields := [v, mark "method" m] }
  | some (some p) => { type := "proto.rpc", fields := [p, v, mark "method" m] }
  | none => { type := "proto.rpc-gap", fields := [mark "method" m] }

/-- The service whose body may hold what follows `t`, which stands at `i` with `l` behind it. A
service is dropped at the first token after its `{` that is at the top level again. -/
def service (i d : Nat) (cur : Option (Nat × Mitos.Field)) (t : Token) (l : List Token) :
    Option (Nat × Mitos.Field) :=
  if d == 0 then
    if Row [.word "service", .ident, .punct '{'] (t :: l) then
      l.head?.map fun v => (i, mark "service" (v.start, v.text))
    else cur.filter fun s => decide (i < s.1 + 3)
  else cur

/-- The mark of the `rpc` that `t` is, if it is one. -/
def method (p : Option (Option Mitos.Field)) (d : Nat) (cur : Option (Nat × Mitos.Field))
    (t : Token) (l : List Token) : Option Mitos.Observation :=
  if d == 1 && Row [.word "rpc", .ident, .punct '('] (t :: l) then
    cur.bind fun v => l.head?.map fun m => observe p v.2 (m.start, m.text)
  else none

def walk (p : Option (Option Mitos.Field)) (i d : Nat) (cur : Option (Nat × Mitos.Field))
    (acc : List Mitos.Observation) : List Token → List Mitos.Observation
  | [] => acc.reverse
  | t :: l =>
    walk p (i + 1) (bump d t) (service i d cur t l)
      (match method p d cur t l with
      | some o => o :: acc
      | none => acc) l

def marks (ts : List Token) : List Mitos.Observation :=
  walk ((packageOf ts).map (Option.map (mark "package"))) 0 0 none [] ts

theorem mark_eq (name : String) (p : Stretch) : mark name p = field name p := by
  simp only [mark, field, String.utf8ByteSize_ofList]

theorem observe_eq (p : Option (Option Stretch)) (v m : Stretch) :
    observe (p.map (Option.map (mark "package"))) (mark "service" v) m =
      (match p with
      | some p => Entry.rpc p v m
      | none => .gap m).observation := by
  rcases p with _ | _ | p <;>
    simp only [observe, mark_eq, Entry.observation, Option.map_none, Option.map_some]

/-- The position of the service whose body may hold the token at `q`. -/
def current (ts : List Token) : Nat → Option Nat
  | 0 => none
  | q + 1 =>
    if depth ts q == 0 then
      if At ts q [.word "service", .ident, .punct '{'] then some q
      else (current ts q).filter fun s => decide (q < s + 3)
    else current ts q

theorem service_row {ts : List Token} {s : Nat}
    (h : At ts s [.word "service", .ident, .punct '{'] = true) :
    ∃ t v b l, ts.drop s = t :: v :: b :: l ∧ t.isWord "service" = true ∧
      v.kind = .ident ∧ b.isPunct '{' = true := by
  unfold At at h
  match hd : ts.drop s, h with
  | t :: v :: b :: l, h =>
    simp only [Row, Pat.fits, Bool.and_eq_true, beq_iff_eq, and_true] at h
    exact ⟨t, v, b, l, rfl, h.1, h.2.1, h.2.2⟩
  | [], h => simp [Row] at h
  | [_], h => simp [Row] at h
  | [_, _], h => simp [Row] at h

/-- No service starts inside the row of another. -/
theorem service_apart {ts : List Token} {s q : Nat}
    (hs : At ts s [.word "service", .ident, .punct '{'] = true)
    (hq : At ts q [.word "service", .ident, .punct '{'] = true) (h : s < q) : s + 3 ≤ q := by
  obtain ⟨t, v, b, l, hd, -, hv, hb⟩ := service_row hs
  obtain ⟨t', v', b', l', hd', ht', hv', -⟩ := service_row hq
  simp only [Token.isPunct, Token.isWord, Bool.and_eq_true, beq_iff_eq] at hb ht'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show s + n + 1 = s + (n + 1) by omega, ← List.drop_drop, hd] at hd'
  match n, hd' with
  | 0, hd' =>
    simp only [Nat.zero_add, List.drop_succ_cons, List.drop_zero, List.cons.injEq] at hd'
    rw [← hd'.2.1, hb.1] at hv'
    cases hv'
  | 1, hd' =>
    simp only [Nat.reduceAdd, List.drop_succ_cons, List.drop_zero, List.cons.injEq] at hd'
    rw [← hd'.1, hb.1] at ht'
    cases ht'.1
  | n + 2, _ => omega

theorem current_iff {ts : List Token} {q s : Nat} :
    current ts q = some s ↔
      At ts s [.word "service", .ident, .punct '{'] = true ∧ s < q ∧ depth ts s = 0 ∧
        ∀ k < q, k < s + 3 ∨ 1 ≤ depth ts k := by
  induction q generalizing s with
  | zero => simp [current]
  | succ q ih =>
    have forall_succ : (∀ k < q + 1, k < s + 3 ∨ 1 ≤ depth ts k) ↔
        (∀ k < q, k < s + 3 ∨ 1 ≤ depth ts k) ∧ (q < s + 3 ∨ 1 ≤ depth ts q) :=
      ⟨fun h => ⟨fun k hk => h k (by omega), h q (by omega)⟩, fun h k hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h.1 k hk
        · exact h.2⟩
    rw [forall_succ, current]
    split
    · rename_i hd
      rw [beq_iff_eq] at hd
      split
      · rename_i hq
        rw [Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨hq, Nat.lt_succ_self _, hd, fun k hk => .inl (by omega), .inl (by omega)⟩
        · rintro ⟨hs, hlt, -, -, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
          · have := service_apart hs hq hlt
            omega
          · rfl
      · rename_i hq
        rw [Option.filter_eq_some_iff, ih, decide_eq_true_iff]
        constructor
        · rintro ⟨⟨hs, hlt, h0, h⟩, h'⟩
          exact ⟨hs, by omega, h0, h, .inl h'⟩
        · rintro ⟨hs, hlt, h0, h, h'⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
          · exact ⟨⟨hs, hlt, h0, h⟩, by omega⟩
          · exact absurd hs hq
    · rename_i hd
      rw [beq_iff_eq] at hd
      rw [ih]
      constructor
      · rintro ⟨hs, hlt, h0, h⟩
        exact ⟨hs, by omega, h0, h, .inr (by omega)⟩
      · rintro ⟨hs, hlt, h0, h, -⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
        · exact ⟨hs, hlt, h0, h⟩
        · exact absurd h0 hd

/-- The model's search over every service finds the one that the walk carries. -/
theorem one_holds {ts : List Token} {q : Nat} (hq : q ≤ ts.length) :
    one ts (holds ts q) = if depth ts q == 1 then current ts q else none := by
  have iff (s : Nat) : holds ts q s = true ↔ depth ts q = 1 ∧ current ts q = some s := by
    rw [current_iff]
    simp only [holds, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true]
    exact ⟨fun ⟨⟨⟨⟨hs, hlt⟩, h0⟩, hd⟩, h⟩ => ⟨hd, hs, hlt, h0, h⟩,
      fun ⟨hd, hs, hlt, h0, h⟩ => ⟨⟨⟨⟨hs, hlt⟩, h0⟩, hd⟩, h⟩⟩
  ext s
  rw [one_eq_some_iff]
  simp only [iff]
  split
  · rename_i hd
    rw [beq_iff_eq] at hd
    constructor
    · exact fun h => h.2.1.2
    · intro h
      exact ⟨Nat.lt_of_lt_of_le (current_iff.1 h).2.1 hq, ⟨hd, h⟩,
        fun j _ hj => Option.some.inj (hj.2.symm.trans h)⟩
  · rename_i hd
    rw [beq_iff_eq] at hd
    exact ⟨fun h => absurd h.2.1.1 hd, fun h => by cases h⟩

/-- What the walk carries before position `i`. -/
def carried (ts : List Token) (i : Nat) : Option (Nat × Mitos.Field) :=
  (current ts i).bind fun s => (textAt ts (s + 1)).map fun v => (s, mark "service" v)

theorem textAt_succ {ts l : List Token} {i : Nat} (h : ts.drop (i + 1) = l) :
    textAt ts (i + 1) = l.head?.map fun v => (v.start, v.text) := by
  rw [textAt, ← h, List.head?_drop]

theorem service_eq {ts l : List Token} {i : Nat} {t : Token} (h : ts.drop i = t :: l) :
    service i (depth ts i) (carried ts i) t l = carried ts (i + 1) := by
  rw [service, carried, carried, current, At, h]
  split
  · split
    · rw [Option.bind_some, textAt_succ (drop_cons h).2, Option.map_map]
      rfl
    · cases current ts i with
      | none => rfl
      | some s =>
        cases hv : textAt ts (s + 1) <;> by_cases hs : i < s + 3 <;>
          simp [hv, hs, Option.filter_some]
  · rfl

theorem method_eq {ts l : List Token} {i : Nat} {t : Token} (h : ts.drop i = t :: l) :
    method ((package? ts).map (Option.map (mark "package"))) (depth ts i) (carried ts i) t l =
      (entryAt ts i).map Entry.observation := by
  obtain ⟨ht, hl⟩ := drop_cons h
  have hi := (List.getElem?_eq_some_iff.1 ht).1
  rw [method, entryAt, At, h, one_holds (Nat.le_of_lt hi), textAt_succ hl, carried]
  by_cases hd : depth ts i == 1 <;>
    by_cases hr : Row [.word "rpc", .ident, .punct '('] (t :: l) = true <;>
    simp only [hd, hr, Bool.and_true, Bool.and_false, ite_true, ite_false, Bool.false_eq_true,
      Option.map_none, Option.bind_eq_bind, Option.bind_none]
  cases current ts i with
  | none => rfl
  | some s =>
    simp only [Option.bind_some]
    cases textAt ts (s + 1) with
    | none => rfl
    | some v =>
      cases l.head? with
      | none => rfl
      | some m =>
        simp only [Option.map_some, Option.bind_some, observe_eq]
        cases package? ts <;> rfl

theorem walk_eq {ts : List Token} (l : List Token) (i : Nat) (acc : List Mitos.Observation)
    (h : ts.drop i = l) :
    walk ((package? ts).map (Option.map (mark "package"))) i (depth ts i) (carried ts i) acc l =
      acc.reverse ++
        ((List.range' i l.length).filterMap (entryAt ts)).map Entry.observation := by
  induction l generalizing i acc with
  | nil => simp [walk]
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := drop_cons h
    rw [walk, service_eq h, method_eq h, ← depth_succ ht, ih _ _ hl, List.length_cons,
      List.range'_succ, List.filterMap_cons]
    cases entryAt ts i <;> simp

/-- The marks are what the model states at each position, in order. -/
theorem marks_eq (ts : List Token) :
    marks ts = ((List.range ts.length).filterMap (entryAt ts)).map Entry.observation := by
  rw [marks, packageOf_eq, List.range_eq_range']
  exact walk_eq ts 0 [] rfl

/-! ## The extractor -/

def extractor : Mitos.Extractor := ⟨fun s => marks (scan s.toList)⟩

theorem mem_run {s : String} {o : Mitos.Observation} :
    o ∈ extractor.run s ↔ model.Holds s o := by
  simp only [extractor, scan_eq, marks_eq, model, States, List.mem_map, List.mem_filterMap,
    List.mem_range, eq_comm]

theorem sound : Mitos.SoundWrt model extractor := fun _ _ => mem_run.1

theorem complete : Mitos.CompleteWrt model extractor := fun _ _ => mem_run.2

theorem anchored : Mitos.Anchored model extractor := by
  intro s
  constructor
  · intro o ho
    obtain ⟨e, he, rfl⟩ := mem_run.1 ho
    exact ⟨conforms e, states_read he⟩
  · simp only [extractor, scan_eq, marks_eq]
    rw [List.pairwise_map]
    refine List.Pairwise.filterMap (entryAt (tokens s.toList)) ?_ List.pairwise_lt_range
    intro i j hij a ha b hb
    refine Mitos.Before.of_lt fun x hx y hy => ?_
    simp only [model, site_observation, Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    obtain ⟨t, ht, hta⟩ := Option.map_eq_some_iff.1 (entryAt_site ha)
    obtain ⟨u, hu, hub⟩ := Option.map_eq_some_iff.1 (entryAt_site hb)
    obtain ⟨li, hi⟩ := List.getElem?_eq_some_iff.1 ht
    obtain ⟨lj, hj⟩ := List.getElem?_eq_some_iff.1 hu
    have := List.pairwise_iff_getElem.1 (tokens_sorted s.toList) _ _ li lj (Nat.succ_lt_succ hij)
    rw [hi, hj] at this
    rw [← hta, ← hub]
    exact this

end ProtoRpc
