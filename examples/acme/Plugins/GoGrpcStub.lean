module

public import Mitos.Core
public import Models.GoGrpcStub
public import Std.Data.HashMap.Lemmas

public section

/-!
# The GoGrpcStub plugin

The model looks each position up from the start of a list, and it scans the whole file for each
function.
`run` reads the same tokens into an array and goes over them a fixed number of times:

1. `lexFast` reads the tokens. Its recursion is a loop, so a long literal needs no stack.
2. `seens` notes for each position the function before it, whether that is a `New…Client`, and
   whether the last declaration keyword is `const`.
3. `index` keeps, for each name or function, the only position of a kind, which is what the model's
   `one` asks for: the `return &r{`, the calls, the `N =` and the `RegisterService(&d,`.
4. `entryFast` reads each function's entry with one lookup in place of each scan.

`tokensFast_eq` and `entryFast_eq` state that both steps give what the model's functions give.
-/

open Models.GoLex Models.GoPattern Models.GoGrpcStub

namespace GoGrpcStub

/-! ## The lexer -/

def blockFast : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '*' :: '/' :: rest, acc => (('/' :: '*' :: acc).reverse, rest)
  | c :: rest, acc => blockFast rest (c :: acc)

theorem blockFast_eq (cs acc : List Char) :
    blockFast cs acc = (acc.reverse ++ (blockComment cs).1, (blockComment cs).2) := by
  induction cs generalizing acc with
  | nil => simp [blockFast, blockComment]
  | cons c rest ih =>
    unfold blockFast blockComment
    split <;> simp_all

def quotedFast (q : Char) : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | '\\' :: c :: rest, acc => quotedFast q rest (c :: '\\' :: acc)
  | c :: rest, acc =>
    if c = q then some ((c :: acc).reverse, rest)
    else if c = '\n' then none
    else quotedFast q rest (c :: acc)

theorem quotedFast_eq (q : Char) (cs acc : List Char) :
    quotedFast q cs acc = (quoted q cs).map fun r => (acc.reverse ++ r.1, r.2) := by
  suffices ∀ n (cs : List Char), cs.length < n → ∀ acc,
      quotedFast q cs acc = (quoted q cs).map fun r => (acc.reverse ++ r.1, r.2) from
    this _ cs (Nat.lt_succ_self _) acc
  intro n
  induction n with
  | zero => intro cs h; omega
  | succ n ih =>
    intro cs hl acc
    unfold quotedFast
    split
    · simp [quoted]
    · rename_i c rest
      simp only [List.length_cons] at hl
      simp [quoted, ih rest (by omega), Function.comp_def]
    · simp only [List.length_cons] at hl
      split
      · simp_all [quoted]
      · split
        · simp_all [quoted]
        · simp_all [quoted, ih _ (Nat.lt_of_succ_lt_succ hl), Function.comp_def]

/-- How many characters `quoted q` reads before it gives up, plus `n`. -/
def reach (q : Char) : List Char → Nat → Nat
  | [], n => n
  | '\\' :: _ :: rest, n => reach q rest (n + 2)
  | c :: rest, n => if c = '\n' then n else reach q rest (n + 1)

/-- Within the next `d` characters no quote `q` opens a literal. -/
def Dead (q : Char) (cs : List Char) (d : Nat) : Prop :=
  ∀ pre rest, cs = pre ++ q :: rest → pre.length < d → quoted q rest = none

theorem Dead.zero (q : Char) (cs : List Char) : Dead q cs 0 := fun _ _ _ h => absurd h (by omega)

theorem Dead.rest {q : Char} {text rest : List Char} {d : Nat} (h : Dead q (text ++ rest) d) :
    Dead q rest (d - text.length) := by
  rintro pre rest' rfl hp
  exact h (text ++ pre) rest' (by simp) (by simp; omega)

/-- After a quote that opens no literal, the quotes that the search for its end went past open none
either: each of them follows a backslash, so a search from there reads what this one read. So a line
of `\'` is not searched to its end again for each of its quotes. -/
theorem dead_reach {q : Char} (hq : q ≠ '\\') (cs : List Char) (h : quoted q cs = none) :
    Dead q cs (reach q cs 0) := by
  suffices ∀ m (cs : List Char), cs.length < m → quoted q cs = none → ∀ n pre rest,
      cs = pre ++ q :: rest → pre.length + n < reach q cs n → quoted q rest = none from
    fun pre rest e hp => this _ cs (Nat.lt_succ_self _) h 0 pre rest e hp
  intro m
  induction m with
  | zero => intro cs h; omega
  | succ m ih =>
    intro cs hl h n pre rest' e hp
    unfold reach at hp
    split at hp
    · simp at e
    · rename_i c rest
      simp only [List.length_cons] at hl
      simp only [quoted, Option.map_eq_none_iff] at h
      match pre, e, hp with
      | [], e, _ => simp at e; exact absurd e.1.symm hq
      | [_], e, _ =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact h
      | _ :: _ :: pre, e, hp =>
        simp only [List.cons_append, List.cons.injEq] at e
        simp only [List.length_cons] at hp
        exact ih rest (by omega) h (n + 2) pre rest' e.2.2 (by omega)
    · rename_i c rest hs
      simp only [List.length_cons] at hl
      split at hp
      · omega
      · rename_i hn
        have h : c ≠ q ∧ quoted q rest = none := by
          rw [quoted.eq_3 q c rest hs] at h
          by_cases hc : c = q <;> simp_all
        match pre, e, hp with
        | [], e, _ => simp at e; exact absurd e.1 h.1
        | _ :: pre, e, hp =>
          simp only [List.cons_append, List.cons.injEq] at e
          simp only [List.length_cons] at hp
          exact ih rest (by omega) h.2 (n + 1) pre rest' e.2 (by omega)

def rawFast : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | c :: rest, acc => if c = '`' then some ((c :: acc).reverse, rest) else rawFast rest (c :: acc)

theorem rawFast_eq (cs acc : List Char) :
    rawFast cs acc = (rawString cs).map fun r => (acc.reverse ++ r.1, r.2) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    by_cases h : c = '`' <;> simp [rawFast, rawString, h, ih, Function.comp_def]

def digitsFast (exps : List Char) : Char → List Char → List Char → List Char × List Char
  | _, [], acc => (acc.reverse, [])
  | prev, c :: rest, acc =>
    if isIdentChar c || c == '.' || ((c == '+' || c == '-') && exps.contains prev) then
      digitsFast exps c rest (c :: acc)
    else (acc.reverse, c :: rest)

theorem digitsFast_eq (exps : List Char) (prev : Char) (cs acc : List Char) :
    digitsFast exps prev cs acc =
      (acc.reverse ++ (digitsTail exps prev cs).1, (digitsTail exps prev cs).2) := by
  induction cs generalizing prev acc with
  | nil => simp [digitsFast, digitsTail]
  | cons c rest ih =>
    rw [digitsFast, digitsTail]
    split <;> simp [ih]

/-- `step`, for an input where the next `dq` characters open no interpreted string and the next `dr`
no rune. -/
def stepFast (dq dr : Nat) : List Char → Option Kind × List Char × List Char
  | [] => (none, [], [])
  | '/' :: '/' :: rest =>
    (some .comment, '/' :: '/' :: rest.takeWhile (· != '\n'), rest.dropWhile (· != '\n'))
  | '/' :: '*' :: rest => (some .comment, blockFast rest ['*', '/'])
  | '"' :: rest =>
    if 0 < dq then (some .bad, ['"'], rest) else
    match quotedFast '"' rest ['"'] with
    | some r => (some .interpreted, r)
    | none => (some .bad, ['"'], rest)
  | '\'' :: rest =>
    if 0 < dr then (some .bad, ['\''], rest) else
    match quotedFast '\'' rest ['\''] with
    | some r => (some .rune, r)
    | none => (some .bad, ['\''], rest)
  | '`' :: rest =>
    match rawFast rest ['`'] with
    | some r => (some .raw, r)
    | none => (some .bad, ['`'], rest)
  | c :: rest =>
    if isSpace c then (none, [c], rest)
    else if isLetter c then
      (some .ident, c :: rest.takeWhile isIdentChar, rest.dropWhile isIdentChar)
    else if c.isDigit || (c == '.' && rest.head?.any Char.isDigit) then
      let exps := if c == '0' && (rest.head? == some 'x' || rest.head? == some 'X')
        then ['p', 'P'] else ['e', 'E']
      (some .number, digitsFast exps c rest [c])
    else (some .punct, [c], rest)

theorem stepFast_eq {dq dr : Nat} (cs : List Char) (hq : Dead '"' cs dq) (hr : Dead '\'' cs dr) :
    stepFast dq dr cs = step cs := by
  unfold step
  split
  · rfl
  · rfl
  · simp [stepFast, blockFast_eq]
  · rename_i rest
    split
    · rename_i r h
      have : ¬ 0 < dq := fun hd => by simpa [h] using hq [] rest rfl hd
      simp [stepFast, this, quotedFast_eq, h]
    · simp_all [stepFast, quotedFast_eq]
  · rename_i rest
    split
    · rename_i r h
      have : ¬ 0 < dr := fun hd => by simpa [h] using hr [] rest rfl hd
      simp [stepFast, this, quotedFast_eq, h]
    · simp_all [stepFast, quotedFast_eq]
  · split <;> simp_all [stepFast, rawFast_eq]
  · simp_all only [stepFast, digitsFast_eq]
    rfl

/-- The byte offset after `text`, which starts at `start`. -/
def past (start : Nat) (text : List Char) : Nat := text.foldl (fun n c => n + c.utf8Size) start

theorem past_eq (start : Nat) (text : List Char) :
    past start text = start + String.utf8Len text := by
  induction text generalizing start with
  | nil => rfl
  | cons c cs ih => simp only [past, List.foldl_cons, String.utf8Len_cons] at ih ⊢; rw [ih]; omega

/-- How far no `q` opens a literal after the token `text` of kind `k`, when it was `d` before. -/
def deadAfter (q : Char) (d : Nat) (k : Option Kind) (text rest : List Char) : Nat :=
  if 0 < d then d - text.length
  else if k == some .bad && text == [q] then reach q rest 0
  else 0

theorem step_bad {q : Char} (hq : q = '"' ∨ q = '\'') {cs rest : List Char}
    (h : step cs = (some .bad, [q], rest)) : quoted q rest = none := by
  unfold step at h
  split at h
  case h_4 | h_5 => split at h <;> rcases hq with rfl | rfl <;> simp_all
  case h_7 => (repeat' split at h) <;> rcases hq with rfl | rfl <;> simp_all
  all_goals (try split at h) <;> rcases hq with rfl | rfl <;> simp_all

theorem dead_after {q : Char} (hq : q = '"' ∨ q = '\'') {cs text rest : List Char} {d : Nat}
    {k : Option Kind} (hne : cs ≠ []) (hs : step cs = (k, text, rest)) (h : Dead q cs d) :
    Dead q rest (deadAfter q d k text rest) := by
  unfold deadAfter
  split
  · have := (step_spec cs hne).1
    rw [hs] at this
    exact Dead.rest (by rwa [this])
  · split
    · rename_i hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact dead_reach (by rcases hq with rfl | rfl <;> decide) _ (step_bad hq hs)
    · exact Dead.zero q rest

def lexFast : Nat → List Char → Nat → Nat → Nat → Array Token → Array Token
  | 0, _, _, _, _, acc => acc
  | _ + 1, [], _, _, _, acc => acc
  | n + 1, c :: cs, start, dq, dr, acc =>
    match stepFast dq dr (c :: cs) with
    | (k, text, rest) =>
      let dq' := deadAfter '"' dq k text rest
      let dr' := deadAfter '\'' dr k text rest
      match k with
      | none | some .comment => lexFast n rest (past start text) dq' dr' acc
      | some kind => lexFast n rest (past start text) dq' dr' (acc.push ⟨kind, start, text⟩)

theorem lexFast_eq (n : Nat) (cs : List Char) (start dq dr : Nat) (acc : Array Token)
    (hq : Dead '"' cs dq) (hr : Dead '\'' cs dr) :
    (lexFast n cs start dq dr acc).toList =
      acc.toList ++ (lex.go n cs start).filter fun t => t.kind != .comment := by
  induction n generalizing cs start dq dr acc with
  | zero => simp [lexFast, lex.go]
  | succ n ih =>
    cases cs with
    | nil => simp [lexFast, lex.go]
    | cons c cs =>
      rw [lexFast, lex.go, stepFast_eq _ hq hr]
      rcases hs : step (c :: cs) with ⟨k, text, rest⟩
      have hq' := dead_after (.inl rfl) (by simp) hs hq
      have hr' := dead_after (.inr rfl) (by simp) hs hr
      rcases k with _ | k
      · simp [ih _ _ _ _ _ hq' hr', past_eq]
      · cases k <;> simp [ih _ _ _ _ _ hq' hr', past_eq]

def tokensFast (cs : List Char) : Array Token := lexFast (cs.length + 1) cs 0 0 0 Array.empty

theorem tokensFast_eq (cs : List Char) : (tokensFast cs).toList = tokens cs := by
  rw [tokensFast, lexFast_eq _ _ _ _ _ _ (Dead.zero _ _) (Dead.zero _ _)]
  rfl

/-! ## Token patterns on an array -/

theorem at_nil (ts : List Token) (i : Nat) : At ts i [] = true := rfl

theorem at_cons (ts : List Token) (i : Nat) (p : Pat) (ps : List Pat) :
    At ts i (p :: ps) = (ts[i]?.any p.fits && At ts (i + 1) ps) := by
  unfold At
  rcases Nat.lt_or_ge i ts.length with h | h
  · rw [List.drop_eq_getElem_cons h, List.getElem?_eq_getElem h]
    rfl
  · rw [List.drop_eq_nil_of_le h, List.getElem?_eq_none h]
    rfl

def rowFast (a : Array Token) : Nat → List Pat → Bool
  | _, [] => true
  | i, p :: ps =>
    match a[i]? with
    | some t => p.fits t && rowFast a (i + 1) ps
    | none => false

theorem rowFast_eq (a : Array Token) (i : Nat) (ps : List Pat) :
    rowFast a i ps = At a.toList i ps := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    rw [rowFast, at_cons, Array.getElem?_toList, ih]
    cases a[i]? <;> rfl

def textFast (a : Array Token) (i : Nat) : Option Stretch := a[i]?.map fun t => (t.start, t.text)

theorem textFast_eq (a : Array Token) (i : Nat) : textFast a i = textAt a.toList i := by
  simp [textFast, textAt]

def sameFast (a : Array Token) (i j : Nat) : Bool :=
  a[i]?.any fun t => t.kind == .ident && a[j]?.any fun u => t.text == u.text

theorem sameFast_eq (a : Array Token) (i j : Nat) : sameFast a i j = same a.toList i j := by
  simp [sameFast, same]

def namedFast (a : Array Token) (i : Nat) (pre post : String) : Bool :=
  a[i]?.any fun t => pre.toList.isPrefixOf t.text && post.toList.isSuffixOf t.text &&
    decide (pre.toList.length + post.toList.length < t.text.length)

theorem namedFast_eq (a : Array Token) (i : Nat) (pre post : String) :
    namedFast a i pre post = named a.toList i pre post := by
  simp [namedFast, named]

def literalFast (a : Array Token) (i : Nat) : Option Stretch :=
  (a[i]?.bind Token.plain?).filter fun p => !p.2.isEmpty

theorem literalFast_eq (a : Array Token) (i : Nat) : literalFast a i = literalAt a.toList i := by
  simp [literalFast, literalAt]

def endsFast (a : Array Token) (i : Nat) : Bool :=
  a[i]?.all fun t => t.kind == .ident || t.isPunct ')' || t.isPunct ';'

theorem endsFast_eq (a : Array Token) (i : Nat) : endsFast a i = ends a.toList i := by
  simp [endsFast, ends]

def wireFast (a : Array Token) (k : Nat) : Option Nat :=
  if rowFast a k [.ident, .punct '.', .word "cc", .punct '.', .word "Invoke", .punct '(', .ident,
      .punct ',', .arg, .punct ','] then some (k + 8)
  else if rowFast a k [.ident, .punct '.', .word "cc", .punct '.', .word "NewStream", .punct '(',
      .ident, .punct ',', .punct '&', .ident, .punct '.', .word "Streams", .punct '[', .number,
      .punct ']', .punct ',', .arg, .punct ','] then some (k + 16)
  else none

theorem wireFast_eq (a : Array Token) (k : Nat) : wireFast a k = wireAt a.toList k := by
  simp only [wireFast, wireAt, rowFast_eq]

def packageFast (a : Array Token) : Option Stretch :=
  if rowFast a 0 [.word "package", .ident] then textFast a 1 else none

theorem packageFast_eq (a : Array Token) : packageFast a = packageName a.toList := by
  simp only [packageFast, packageName, rowFast_eq, textFast_eq]

/-! ## What stands before a position -/

/-- What the tokens before a position say: the last `func`, whether that is a `New…Client(`, and
whether the last declaration keyword is `const`. -/
structure Seen where
  header : Option Nat
  constructor : Bool
  const : Bool

def isConstructor (ts : List Token) (f : Nat) : Bool :=
  At ts f [.word "func", .ident, .punct '('] && named ts (f + 1) "New" "Client"

def seenAt (ts : List Token) (i : Nat) : Seen where
  header := header ts i
  constructor := (header ts i).any (isConstructor ts)
  const := inConst ts i

/-- What the tokens before `i + 1` say, from what those before `i` say. -/
def next (a : Array Token) (s : Seen) (i : Nat) : Seen :=
  if rowFast a i [.word "func"] then
    { header := some i
      constructor := rowFast a i [.word "func", .ident, .punct '('] &&
        namedFast a (i + 1) "New" "Client"
      const := false }
  else if rowFast a i [.word "const"] then { s with const := true }
  else if rowFast a i [.word "var"] || rowFast a i [.word "type"] then { s with const := false }
  else s

theorem next_eq (a : Array Token) (i : Nat) :
    next a (seenAt a.toList i) i = seenAt a.toList (i + 1) := by
  have apart : At a.toList i [.word "func"] = true → At a.toList i [.word "const"] = false := by
    simp only [at_cons, at_nil, Bool.and_true]
    cases a.toList[i]? with
    | none => simp
    | some t =>
      simp only [Option.any_some, Pat.fits, Token.isWord, Bool.and_eq_true, beq_iff_eq,
        Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      rintro ⟨-, h⟩
      exact .inr (by rw [h]; decide)
  simp only [next, seenAt, header, inConst, rowFast_eq, namedFast_eq]
  by_cases hf : At a.toList i [.word "func"] = true
  · simp [hf, apart hf, isConstructor]
  · by_cases hc : At a.toList i [.word "const"] = true
    · simp [hf, hc]
    · by_cases hv : At a.toList i [.word "var"] = true <;>
        by_cases ht : At a.toList i [.word "type"] = true <;> simp [hf, hc, hv, ht]

def seenStep (a : Array Token) (r : Array Seen × Seen) (i : Nat) : Array Seen × Seen :=
  match r with
  | (r, s) => (r.push s, next a s i)

/-- `seenAt` of each position. -/
def seens (a : Array Token) : Array Seen :=
  ((List.range a.size).foldl (seenStep a) (Array.mkEmpty a.size, ⟨none, false, false⟩)).1

theorem seens_foldl (a : Array Token) (n : Nat) :
    (List.range n).foldl (seenStep a) (Array.empty, ⟨none, false, false⟩) =
      (((List.range n).map (seenAt a.toList)).toArray, seenAt a.toList n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih, seenStep, next_eq]

theorem seens_get {a : Array Token} {i : Nat} (h : i < a.size) :
    (seens a)[i]? = some (seenAt a.toList i) := by
  have := seens_foldl a a.size
  simp only [seens]
  rw [show (Array.mkEmpty a.size : Array Seen) = Array.empty from rfl, this]
  simp [h]

/-! ## The only position with a key -/

/-- What a table finds a position by: a name, or the position of a `func`. -/
inductive Key where
  | name (text : List Char)
  | func (f : Nat)
  deriving DecidableEq, Hashable

theorem name_beq (s t : List Char) : (Key.name s == Key.name t) = (s == t) := by
  rw [Bool.eq_iff_iff]
  simp

theorem func_beq (f g : Nat) : (Key.func f == Key.func g) = (f == g) := by
  rw [Bool.eq_iff_iff]
  simp

abbrev Index : Type := Std.HashMap Key (Option Nat)

/-- Adds position `i`. A key that the table holds already belongs to no one position. -/
def indexStep (key : Nat → Option Key) (m : Index) (i : Nat) : Index :=
  match key i with
  | none => m
  | some k => if m.contains k then m.insert k none else m.insert k (some i)

/-- The steps of `n` positions from `i`. It is a loop of its own because the compiler's copy of
`List.foldl` for `indexStep key` leaves an entry in an extension that gate 2 does not list. -/
def indexFrom (key : Nat → Option Key) : Nat → Nat → Index → Index
  | 0, _, m => m
  | n + 1, i, m => indexFrom key n (i + 1) (indexStep key m i)

/-- Maps each key of a position below `n` to that position, and to `none` when it is the key of more
than one. -/
def index (key : Nat → Option Key) (n : Nat) : Index := indexFrom key n 0 ∅

theorem indexFrom_succ (key : Nat → Option Key) (n i : Nat) (m : Index) :
    indexFrom key (n + 1) i m = indexStep key (indexFrom key n i m) (i + n) := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih => rw [indexFrom, ih, indexFrom, Nat.add_assoc, Nat.add_comm 1 n]

/-- What `index` holds under a key that these positions have. -/
def summary : List Nat → Option (Option Nat)
  | [] => none
  | [i] => some (some i)
  | _ => some none

theorem index_get (key : Nat → Option Key) (n : Nat) (k : Key) :
    (index key n)[k]? = summary (below (fun i => key i == some k) n) := by
  induction n with
  | zero => simp [index, indexFrom, below, summary]
  | succ n ih =>
    have step : index key (n + 1) = indexStep key (index key n) n := by
      rw [index, indexFrom_succ, Nat.zero_add, index]
    rw [step, below, indexStep]
    cases hk : key n with
    | none => simpa using ih
    | some k' =>
      by_cases e : k' = k
      · subst e
        have hc : (index key n).contains k' =
            (summary (below (fun i => key i == some k') n)).isSome := by
          rw [← ih, Std.HashMap.isSome_getElem?_eq_contains]
        rcases hl : below (fun i => key i == some k') n with _ | ⟨i, _ | ⟨j, l⟩⟩ <;>
          rw [hl] at hc <;> simp [summary, hc]
      · cases hc : (index key n).contains k' <;> simp [hc, Std.HashMap.getElem?_insert, e, ih]

theorem below_congr {p q : Nat → Bool} {n : Nat} (h : ∀ i < n, p i = q i) :
    below p n = below q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [below, below, h n (Nat.lt_succ_self n), ih fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem index_one {ts : List Token} {p : Nat → Bool} {key : Nat → Option Key} {k : Key}
    (h : ∀ i < ts.length, p i = (key i == some k)) :
    (index key ts.length)[k]?.join = one ts p := by
  rw [index_get, one, below_congr h]
  rcases below (fun i => key i == some k) ts.length with _ | ⟨i, _ | ⟨j, l⟩⟩ <;> rfl

/-! ## The tables of a file -/

def constructorKey (a : Array Token) (seen : Array Seen) (q : Nat) : Option Key :=
  if rowFast a q [.word "return", .punct '&', .ident, .punct '{'] &&
      seen[q]?.any (·.constructor) then
    a[q + 2]?.map (.name ·.text)
  else none

def callKey (a : Array Token) (seen : Array Seen) (k : Nat) : Option Key :=
  if (wireFast a k).isSome then
    ((seen[k]?.bind (·.header)).filter fun f => sameFast a k (f + 2)).map .func
  else none

def valueKey (a : Array Token) (v : Nat) : Option Key :=
  if rowFast a v [.ident, .punct '='] then a[v]?.map (.name ·.text) else none

def registerKey (a : Array Token) (seen : Array Seen) (q : Nat) : Option Key :=
  if rowFast a q [.word "RegisterService", .punct '(', .punct '&', .ident, .punct ','] then
    (seen[q]?.bind (·.header)).map .func
  else none

structure Tables where
  seen : Array Seen
  constructors : Index
  calls : Index
  values : Index
  registers : Index

def tables (a : Array Token) : Tables :=
  let seen := seens a
  { seen
    constructors := index (constructorKey a seen) a.size
    calls := index (callKey a seen) a.size
    values := index (valueKey a) a.size
    registers := index (registerKey a seen) a.size }

/-- The position in a table under the text of the token at `r`. -/
def byText (a : Array Token) (m : Index) (r : Nat) : Option Nat :=
  a[r]?.bind fun t => m[Key.name t.text]?.join

theorem one_none {ts : List Token} {p : Nat → Bool} (h : ∀ i < ts.length, p i = false) :
    one ts p = none := by
  cases e : one ts p with
  | none => rfl
  | some i =>
    obtain ⟨hi, hp, -⟩ := one_eq_some_iff.1 e
    rw [h i hi] at hp
    cases hp

theorem constructs_eq (ts : List Token) (r q : Nat) : constructs ts r q =
    (At ts q [.word "return", .punct '&', .ident, .punct '{'] && same ts (q + 2) r &&
      (header ts q).any (isConstructor ts)) := by
  rfl

theorem constructors_eq (a : Array Token) (r : Nat) :
    byText a (tables a).constructors r = one a.toList (constructs a.toList r) := by
  unfold byText
  cases hr : a[r]? with
  | none =>
    refine (one_none fun q _ => ?_).symm
    simp [constructs_eq, same, hr]
  | some t =>
    refine index_one (ts := a.toList) fun q hq => ?_
    rw [Array.length_toList] at hq
    simp only [constructorKey, seens_get hq, rowFast_eq, constructs_eq, same, Array.getElem?_toList,
      hr, seenAt, Option.any_some]
    by_cases h : At a.toList q [.word "return", .punct '&', .ident, .punct '{'] = true
    · have h2 := h
      simp only [at_cons, at_nil, Bool.and_true, Bool.and_eq_true, Nat.add_assoc, Nat.reduceAdd,
        Array.getElem?_toList] at h2
      cases hu : a[q + 2]? with
      | none => simp [hu] at h2
      | some u =>
        have hi : (u.kind == .ident) = true := by simpa [hu, Pat.fits] using h2.2.2.1
        rw [h, Option.any_some, hi]
        cases (header a.toList q).any (isConstructor a.toList) <;> simp [name_beq]
    · simp [h]

theorem calls_eq (a : Array Token) (f : Nat) :
    (tables a).calls[Key.func f]?.join = one a.toList (calls a.toList f) := by
  refine index_one (ts := a.toList) fun k hk => ?_
  rw [Array.length_toList] at hk
  simp only [callKey, seens_get hk, wireFast_eq, sameFast_eq, calls, seenAt, Option.bind_some]
  cases (wireAt a.toList k).isSome with
  | false => simp
  | true =>
    cases header a.toList k with
    | none => simp
    | some g =>
      by_cases e : g = f
      · subst e; cases h : same a.toList k (g + 2) <;> simp [h]
      · cases h : same a.toList k (g + 2) <;> simp [Option.filter_some, func_beq, h, e]

theorem values_eq (a : Array Token) (n : Nat) :
    byText a (tables a).values n = one a.toList (assigns a.toList n) := by
  unfold byText
  cases hr : a[n]? with
  | none =>
    refine (one_none fun q _ => ?_).symm
    simp [assigns, same, hr]
  | some t =>
    refine index_one (ts := a.toList) fun v hv => ?_
    simp only [valueKey, rowFast_eq, assigns, same, Array.getElem?_toList, hr, Option.any_some]
    by_cases h : At a.toList v [.ident, .punct '='] = true
    · have h2 := h
      simp only [at_cons, Bool.and_eq_true, Array.getElem?_toList] at h2
      cases hu : a[v]? with
      | none => simp [hu] at h2
      | some u =>
        have hi : (u.kind == .ident) = true := by simpa [hu, Pat.fits] using h2.1
        rw [h, Option.any_some, hi]
        simp [name_beq]
    · simp [h]

theorem registers_eq (a : Array Token) (f : Nat) :
    (tables a).registers[Key.func f]?.join = one a.toList (registers a.toList f) := by
  refine index_one (ts := a.toList) fun q hq => ?_
  rw [Array.length_toList] at hq
  simp only [registerKey, seens_get hq, rowFast_eq, registers, seenAt, Option.bind_some]
  cases At a.toList q [.word "RegisterService", .punct '(', .punct '&', .ident, .punct ','] <;>
    cases header a.toList q <;> simp [func_beq]

/-! ## The entry of a function -/

def operationFast (a : Array Token) (t : Tables) (f : Nat) : Option (Option Stretch × Stretch) := do
  let k ← t.calls[Key.func f]?.join
  let w ← wireFast a k
  if rowFast a w [.string] then (literalFast a w).map (none, ·)
  else
    let v ← byText a t.values w
    let c ← textFast a w
    if t.seen[v]?.any (·.const) && endsFast a (v + 3) then
      (literalFast a (v + 2)).map (some c, ·)
    else none

theorem operationFast_eq (a : Array Token) (f : Nat) :
    operationFast a (tables a) f = operation a.toList f := by
  simp only [operationFast, operation, calls_eq, values_eq, wireFast_eq, rowFast_eq, literalFast_eq,
    textFast_eq, endsFast_eq]
  congr 1; funext k
  congr 1; funext w
  split
  · rfl
  · cases hv : one a.toList (assigns a.toList w) with
    | none => rfl
    | some v =>
      have := (one_eq_some_iff.1 hv).1
      rw [Array.length_toList] at this
      simp only [Option.bind_eq_bind, Option.bind_some, tables, seens_get this, Option.any_some,
        seenAt]

def methodFast (a : Array Token) (t : Tables) (f : Nat) : Option Entry := do
  let p ← packageFast a
  let q ← byText a t.constructors (f + 4)
  let n ← t.seen[q]?.bind (·.header)
  let c ← textFast a (n + 1)
  let r ← textFast a (f + 4)
  let m ← textFast a (f + 6)
  match operationFast a t f with
  | some (k, o) => some (.method p c r m k o)
  | none => some (.gap p c r m)

theorem methodFast_eq (a : Array Token) (f : Nat) :
    methodFast a (tables a) f = methodAt a.toList f := by
  simp only [methodFast, methodAt, packageFast_eq, constructors_eq, textFast_eq, operationFast_eq]
  congr 1; funext p
  cases hq : one a.toList (constructs a.toList (f + 4)) with
  | none => rfl
  | some q =>
    have := (one_eq_some_iff.1 hq).1
    rw [Array.length_toList] at this
    simp only [Option.bind_eq_bind, Option.bind_some, tables, seens_get this, seenAt]
    rfl

def serviceFast (a : Array Token) (t : Tables) (f : Nat) : Option Entry := do
  let p ← packageFast a
  let r ← textFast a (f + 1)
  let q ← t.registers[Key.func f]?.join
  let d ← textFast a (q + 3)
  let v ← byText a t.values (q + 3)
  if rowFast a v descriptor then (literalFast a (v + 8)).map (.service p r d) else none

theorem serviceFast_eq (a : Array Token) (f : Nat) :
    serviceFast a (tables a) f = serviceAt a.toList f := by
  simp only [serviceFast, serviceAt, packageFast_eq, textFast_eq, registers_eq, values_eq,
    rowFast_eq, literalFast_eq]

def entryFast (a : Array Token) (t : Tables) (f : Nat) : Option Entry :=
  if rowFast a f method then methodFast a t f
  else if rowFast a f [.word "func", .ident, .punct '('] &&
      namedFast a (f + 1) "Register" "Server" then
    serviceFast a t f
  else none

theorem entryFast_eq (a : Array Token) (f : Nat) :
    entryFast a (tables a) f = entryAt a.toList f := by
  simp only [entryFast, entryAt, rowFast_eq, namedFast_eq, methodFast_eq, serviceFast_eq]

/-! ## The extractor -/

/-- `field`, with the length read from the text it makes and not by a walk that needs a stack. -/
def fieldFast (name : String) (p : Stretch) : Mitos.Field :=
  let text := String.ofList p.2
  { name, span := { start := p.1, len := text.utf8ByteSize }, text }

theorem fieldFast_eq : fieldFast = field := by
  funext name p
  simp only [fieldFast, field, String.utf8ByteSize_ofList]

def observe : Entry → Mitos.Observation
  | .method p c r m none o =>
    { type := "grpc.stub-method"
      fields := [fieldFast "package" p, fieldFast "constructor" c, fieldFast "client" r,
        fieldFast "method" m, fieldFast "operation" o] }
  | .method p c r m (some k) o =>
    { type := "grpc.stub-method"
      fields := [fieldFast "package" p, fieldFast "constructor" c, fieldFast "client" r,
        fieldFast "method" m, fieldFast "constant" k, fieldFast "operation" o] }
  | .gap p c r m =>
    { type := "grpc.stub-gap"
      fields := [fieldFast "package" p, fieldFast "constructor" c, fieldFast "client" r,
        fieldFast "method" m] }
  | .service p r d s =>
    { type := "grpc.stub-service"
      fields := [fieldFast "package" p, fieldFast "register" r, fieldFast "descriptor" d,
        fieldFast "service" s] }

theorem observe_eq : observe = Entry.observation := by
  funext e
  rcases e with ⟨_, _, _, _, _ | _, _⟩ | _ | _ <;> simp only [observe, fieldFast_eq] <;> rfl

def extractor : Mitos.Extractor where
  run s :=
    let a := tokensFast s.toList
    let t := tables a
    (List.range a.size).filterMap fun f => (entryFast a t f).map observe

/-- What the model states at the functions of the file, in their order. -/
theorem run_eq (s : String) : extractor.run s =
    ((List.range (tokens s.toList).length).filterMap (entryAt (tokens s.toList))).map
      Entry.observation := by
  rw [← tokensFast_eq]
  simp only [extractor, entryFast_eq, List.map_filterMap, Array.length_toList, observe_eq]

theorem mem_run {s : String} {o : Mitos.Observation} :
    o ∈ extractor.run s ↔ model.Holds s o := by
  simp only [run_eq, model, States, List.mem_map, List.mem_filterMap, List.mem_range, eq_comm]

theorem sound : Mitos.SoundWrt model extractor := fun _ _ => mem_run.1

theorem complete : Mitos.CompleteWrt model extractor := fun _ _ => mem_run.2

theorem textAt_lt {s : List Char} {i j : Nat} {p q : Stretch} (hij : i < j)
    (hi : textAt (tokens s) i = some p) (hj : textAt (tokens s) j = some q) : p.1 < q.1 := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hi
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hj
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 ht
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  exact List.pairwise_iff_getElem.1 (tokens_sorted s) i j li lj hij

theorem entryAt_row {ts : List Token} {f : Nat} {e : Entry} (h : entryAt ts f = some e) :
    e.siteOffset = 6 ∧ At ts f method = true ∨
      e.siteOffset = 1 ∧ At ts f [.word "func", .ident, .punct '('] = true := by
  unfold entryAt at h
  split at h
  · obtain ⟨p, n, c, r, m, -, -, -, -, ⟨k, o, -, rfl⟩ | rfl⟩ := methodAt_parts h
    · exact .inl ⟨rfl, by assumption⟩
    · exact .inl ⟨rfl, by assumption⟩
  · split at h
    · obtain ⟨p, r, q, d, v, n, -, -, -, -, rfl⟩ := serviceAt_parts h
      rename_i hr
      exact .inr ⟨rfl, (Bool.and_eq_true_iff.1 hr).1⟩
    · cases h

/-- A token is not an identifier and a punctuation mark at once. -/
theorem ident_punct {t : Option Token} {c : Char} (h : t.any (Pat.fits .ident) = true)
    (h' : t.any (Pat.fits (.punct c)) = true) : False := by
  cases t with
  | none => cases h
  | some t =>
    simp only [Option.any_some, Pat.fits, Token.isPunct, beq_iff_eq, Bool.and_eq_true] at h h'
    rw [h] at h'
    cases h'.1

/-- A word is an identifier. -/
theorem word_ident {t : Option Token} {w : String} (h : t.any (Pat.fits (.word w)) = true) :
    t.any (Pat.fits .ident) = true := by
  cases t with
  | none => cases h
  | some t =>
    simp only [Option.any_some, Pat.fits, Token.isWord, Bool.and_eq_true] at h ⊢
    exact h.1

/-- The sites come in the order of their functions. A `func` between a method's own and its name would
have to be the receiver's name or its type's, and no `Register` function starts there. -/
theorem site_lt {s : List Char} {f g : Nat} {a b : Entry} (hfg : f < g)
    (ha : entryAt (tokens s) f = some a) (hb : entryAt (tokens s) g = some b) :
    a.site.1 < b.site.1 := by
  refine textAt_lt ?_ (entryAt_site ha) (entryAt_site hb)
  rcases entryAt_row ha with ⟨oa, ra⟩ | ⟨oa, ra⟩ <;>
    rcases entryAt_row hb with ⟨ob, rb⟩ | ⟨ob, rb⟩ <;> rw [oa, ob]
  · omega
  · simp only [method, at_cons, at_nil, Bool.and_true, Bool.and_eq_true] at ra rb
    obtain ⟨-, r1, r2, r3, r4, r5, -⟩ := ra
    obtain ⟨f0, f1, -⟩ := rb
    have f0 := word_ident f0
    rcases Nat.lt_or_ge (f + 6) (g + 1) with h | h
    · exact h
    · exfalso
      obtain rfl | rfl | rfl | rfl | rfl :
        g = f + 1 ∨ g = f + 2 ∨ g = f + 3 ∨ g = f + 4 ∨ g = f + 5 := by omega
      · exact ident_punct f0 r1
      · exact ident_punct f1 r3
      · exact ident_punct f0 r3
      · exact ident_punct f1 r5
      · exact ident_punct f0 r5
  · omega
  · omega

theorem anchored : Mitos.Anchored model extractor := by
  intro s
  refine ⟨fun o ho => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_run.1 ho
    exact ⟨conforms e, states_read he⟩
  · rw [run_eq, List.pairwise_map, List.pairwise_filterMap]
    refine List.pairwise_lt_range.imp fun hfg a ha b hb => ?_
    refine Mitos.Before.of_lt fun x hx y hy => ?_
    have hx : some _ = some x := (site_observation a).symm.trans hx
    have hy : some _ = some y := (site_observation b).symm.trans hy
    cases hx
    cases hy
    exact site_lt hfg ha hb

end GoGrpcStub
