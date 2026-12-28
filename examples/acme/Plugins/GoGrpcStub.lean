module

public import Mitos.Core
public import Models.GoGrpcStub
public import Plugins.Shared.Go.Rows
public import Std.Data.HashMap.Lemmas

public section

/-!
# The GoGrpcStub plugin

The model looks each position up from the start of a list, and it scans the whole file for each
function.
`run` reads the same tokens into an array and goes over them a fixed number of times:

1. `Shared.Go.readTokens` reads the tokens. Its recursion is a loop, so a long literal needs no
   stack.
2. `seens` notes for each position the function before it, whether that is a `New…Client`, and
   whether the last declaration keyword is `const`.
3. `index` keeps, for each name or function, the only position of a kind, which is what the model's
   `one` asks for: the `return &r{`, the calls, the `N =` and the `RegisterService(&d,`.
4. `entryFast` reads each function's entry with one lookup in place of each scan.

`Shared.Go.readTokens_eq` and `entryFast_eq` state that both steps give what the model's functions
give.
-/

open Models.GoLex Models.GoPattern Models.GoGrpcStub
open Shared.Go (readTokens readTokens_eq row row_eq text text_eq)

namespace GoGrpcStub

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
  if row a k [.ident, .punct '.', .word "cc", .punct '.', .word "Invoke", .punct '(', .ident,
      .punct ',', .arg, .punct ','] then some (k + 8)
  else if row a k [.ident, .punct '.', .word "cc", .punct '.', .word "NewStream", .punct '(',
      .ident, .punct ',', .punct '&', .ident, .punct '.', .word "Streams", .punct '[', .number,
      .punct ']', .punct ',', .arg, .punct ','] then some (k + 16)
  else none

theorem wireFast_eq (a : Array Token) (k : Nat) : wireFast a k = wireAt a.toList k := by
  simp only [wireFast, wireAt, row_eq]

def packageFast (a : Array Token) : Option Stretch :=
  if row a 0 [.word "package", .ident] then text a 1 else none

theorem packageFast_eq (a : Array Token) : packageFast a = packageName a.toList := by
  simp only [packageFast, packageName, row_eq, text_eq]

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
  if row a i [.word "func"] then
    { header := some i
      constructor := row a i [.word "func", .ident, .punct '('] &&
        namedFast a (i + 1) "New" "Client"
      const := false }
  else if row a i [.word "const"] then { s with const := true }
  else if row a i [.word "var"] || row a i [.word "type"] then { s with const := false }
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
  simp only [next, seenAt, header, inConst, row_eq, namedFast_eq]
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
  if row a q [.word "return", .punct '&', .ident, .punct '{'] &&
      seen[q]?.any (·.constructor) then
    a[q + 2]?.map (.name ·.text)
  else none

def callKey (a : Array Token) (seen : Array Seen) (k : Nat) : Option Key :=
  if (wireFast a k).isSome then
    ((seen[k]?.bind (·.header)).filter fun f => sameFast a k (f + 2)).map .func
  else none

def valueKey (a : Array Token) (v : Nat) : Option Key :=
  if row a v [.ident, .punct '='] then a[v]?.map (.name ·.text) else none

def registerKey (a : Array Token) (seen : Array Seen) (q : Nat) : Option Key :=
  if row a q [.word "RegisterService", .punct '(', .punct '&', .ident, .punct ','] then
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
    simp only [constructorKey, seens_get hq, row_eq, constructs_eq, same, Array.getElem?_toList,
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
    simp only [valueKey, row_eq, assigns, same, Array.getElem?_toList, hr, Option.any_some]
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
  simp only [registerKey, seens_get hq, row_eq, registers, seenAt, Option.bind_some]
  cases At a.toList q [.word "RegisterService", .punct '(', .punct '&', .ident, .punct ','] <;>
    cases header a.toList q <;> simp [func_beq]

/-! ## The entry of a function -/

def operationFast (a : Array Token) (t : Tables) (f : Nat) : Option (Option Stretch × Stretch) := do
  let k ← t.calls[Key.func f]?.join
  let w ← wireFast a k
  if row a w [.string] then (literalFast a w).map (none, ·)
  else
    let v ← byText a t.values w
    let c ← text a w
    if t.seen[v]?.any (·.const) && endsFast a (v + 3) then
      (literalFast a (v + 2)).map (some c, ·)
    else none

theorem operationFast_eq (a : Array Token) (f : Nat) :
    operationFast a (tables a) f = operation a.toList f := by
  simp only [operationFast, operation, calls_eq, values_eq, wireFast_eq, row_eq, literalFast_eq,
    text_eq, endsFast_eq]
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
  let c ← text a (n + 1)
  let r ← text a (f + 4)
  let m ← text a (f + 6)
  match operationFast a t f with
  | some (k, o) => some (.method p c r m k o)
  | none => some (.gap p c r m)

theorem methodFast_eq (a : Array Token) (f : Nat) :
    methodFast a (tables a) f = methodAt a.toList f := by
  simp only [methodFast, methodAt, packageFast_eq, constructors_eq, text_eq, operationFast_eq]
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
  let r ← text a (f + 1)
  let q ← t.registers[Key.func f]?.join
  let d ← text a (q + 3)
  let v ← byText a t.values (q + 3)
  if row a v descriptor then (literalFast a (v + 8)).map (.service p r d) else none

theorem serviceFast_eq (a : Array Token) (f : Nat) :
    serviceFast a (tables a) f = serviceAt a.toList f := by
  simp only [serviceFast, serviceAt, packageFast_eq, text_eq, registers_eq, values_eq,
    row_eq, literalFast_eq]

def entryFast (a : Array Token) (t : Tables) (f : Nat) : Option Entry :=
  if row a f method then methodFast a t f
  else if row a f [.word "func", .ident, .punct '('] &&
      namedFast a (f + 1) "Register" "Server" then
    serviceFast a t f
  else none

theorem entryFast_eq (a : Array Token) (f : Nat) :
    entryFast a (tables a) f = entryAt a.toList f := by
  simp only [entryFast, entryAt, row_eq, namedFast_eq, methodFast_eq, serviceFast_eq]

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
    let a := readTokens s.toList
    let t := tables a
    (List.range a.size).filterMap fun f => (entryFast a t f).map observe

/-- What the model states at the functions of the file, in their order. -/
theorem run_eq (s : String) : extractor.run s =
    ((List.range (tokens s.toList).length).filterMap (entryAt (tokens s.toList))).map
      Entry.observation := by
  rw [← readTokens_eq]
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
