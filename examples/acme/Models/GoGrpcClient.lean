module

public import Mitos.Core
public import Models.GoFiles
public import Models.GoScope

@[expose] public section

/-!
# The GoGrpcClient model

A Go file calls a gRPC method through a client that generated code builds: `c := q.NewSClient(conn)`
and then `c.M(`. The model reads such a call when the client is built and used in one block of one
function. It does not know whether `q.NewSClient` is generated code. That takes the file that declares
it, and a trace rule finds that file.

- `grpc.client-call`: a call `M(` on the variable `client` that `q.NewSClient(…)`, with one argument,
  sets in a statement of its own, and that is only read after it. Or the call of `M` directly on
  `q.NewSClient(…)`. `package` is `q`. The file declares `q` as nothing but an import. When no import
  of the file has that name, another file of the package declares `q`, and whoever uses the fact must
  look.
- `grpc.client-gap`: a call of a `New…Client` with one argument, when no such call of a method is
  read, or when the variable is also used in another way: passed on, returned, stored, or a method of
  it taken as a value. A `q.NewSClient` that is not called is a gap too, and so is a `NewSClient` with
  space before its `(`.
- `grpc.raw-call`: a call `.Invoke(` with at least four arguments or `.NewStream(` with at least three,
  the two calls of a gRPC connection that name their method by hand. `receiver` is the name before
  the dot, when there is one. The model does not know that the receiver is a connection.

A `.pb.go` file is not read. It declares constructors and sends the wire names, and `GoGrpcStub` reads
it.

Not reported: a client that no `New…Client` with one argument builds, such as `&sClient{conn}` or one
that a function with another name returns; a `NewSClient` of the file's own package that is used as a
value or takes type arguments; and a raw call that is used as a value or has space before its `(`.

The model says what the file states. It does not say that the call runs, or that the code compiles.
-/

namespace Models.GoGrpcClient

open Models.GoLex Models.GoPattern Models.GoScope

/-- A `.go` file that is not `.pb.go`, in the class the Go file policy gives its path. -/
def classify (path : String) : Mitos.FileClass :=
  if ".go".toList.isSuffixOf path.toList && !".pb.go".toList.isSuffixOf path.toList then
    GoFiles.policy path
  else .other

theorem classify_cases :
    ["main.go", "pkg/probe/grpc/grpc.go", "x_test.go", "examples/x.go", "test/x.go", "x.pb.gw.go",
      "vendor/a/x.go", "testdata/x.go", "_x/x.go", "health.pb.go", "vendor/a/health.pb.go", "go.mod",
      "x.go.orig"].map classify =
    [.read .source, .read .source, .read .test, .read .example, .read .test, .read .generated,
      .excluded .vendored, .excluded .testdata, .excluded .ignored, .other, .other, .other,
      .other] := by
  decide

/-- Every other `.go` path is read or its exclusion is named. -/
theorem classify_eq_other_iff {path : String} :
    classify path = .other ↔ (".go".toList.isSuffixOf path.toList &&
      !".pb.go".toList.isSuffixOf path.toList) = false := by
  unfold classify
  cases ".go".toList.isSuffixOf path.toList && !".pb.go".toList.isSuffixOf path.toList
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true, GoFiles.policy_ne_other, Bool.true_eq_false]

/-- What a file states at one name. `bound` is the variable where it is set and where it is used. -/
inductive Entry where
  | call (bound : Option (Stretch × Stretch)) (package constructor method : Stretch)
  | gap (constructor : Stretch)
  | raw (receiver : Option Stretch) (call : Stretch)
  deriving DecidableEq

/-- `New…Client(` at `c`, with one argument, not declared there. -/
def constructs (ts : List Token) (c : Nat) : Bool :=
  named ts c "New" "Client" && called ts c && (argument ts (c + 2) 0).isSome &&
    (argument ts (c + 2) 1).isNone && !declared ts c

/-- `q.New…Client(…)` with its name at `c`, for an imported package `q`. The value is the position of
the closing bracket. -/
def builds (ts : List Token) (c : Nat) : Option Nat :=
  if 2 ≤ c && constructs ts c && At ts (c - 2) [.ident, .punct '.'] &&
      !After ts (c - 2) (.punct '.') && imported ts (c - 2) then close ts (c + 2)
  else none

/-- `x := q.New…Client(…)` as a statement of its own, with `x` at `c - 5`. The value is the position
of the closing bracket. -/
def binds (ts : List Token) (c : Nat) : Option Nat :=
  if 5 ≤ c && At ts (c - 5) [.ident, .punct ':', .punct '='] && !inHeader ts (c - 5) then
    (builds ts c).filter fun e => !At ts (e + 1) [.punct '.']
  else none

/-- `x.M(` with `M` at `m`, in the block of the variable that the constructor at `c` sets, where every
use of the variable only reads it. -/
def callsBound (ts : List Token) (c m : Nat) : Bool :=
  2 ≤ m && same ts (c - 5) (m - 2) && !After ts (m - 2) (.punct '.') &&
    (binds ts c).any fun e => decide (e < m) && (close ts (e + 1)).any fun z =>
      decide (m < z) && kept ts (c - 5) (e + 1) z

/-- `q.New…Client(…).M(` with `M` at `m`. -/
def callsBuilt (ts : List Token) (c m : Nat) : Bool := (builds ts c).any (· + 2 == m)

/-- The constructor of the client on which the method at `m` is called. -/
def caller (ts : List Token) (m : Nat) : Option Nat :=
  if 1 ≤ m && At ts (m - 1) [.punct '.', .ident] && called ts m then
    one ts fun c => named ts c "New" "Client" && (callsBuilt ts c m || callsBound ts c m)
  else none

def callAt (ts : List Token) (m : Nat) : Option Entry := do
  let c ← caller ts m
  let q ← textAt ts (c - 2)
  let n ← textAt ts c
  let t ← textAt ts m
  if callsBuilt ts c m then some (.call none q n t)
  else
    let x ← textAt ts (c - 5)
    let r ← textAt ts (m - 2)
    some (.call (some (x, r)) q n t)

/-- The variable that the constructor at `c` sets is used in some way other than a call of a method
on it. -/
def escapes (ts : List Token) (c : Nat) : Bool :=
  (binds ts c).any fun e => (close ts (e + 1)).any fun z => someFrom (fun j =>
    same ts (c - 5) j && !After ts j (.punct '.') &&
      !(At ts (j + 1) [.punct '.', .ident] && called ts (j + 2))) (e + 1) z

/-- `x.New…Client` that is not called, or a `New…Client (` with space between. -/
def loose (ts : List Token) (c : Nat) : Bool :=
  named ts c "New" "Client" && !called ts c && !declared ts c &&
    (After ts c (.punct '.') || At ts (c + 1) [.punct '('])

def gapAt (ts : List Token) (c : Nat) : Option Entry :=
  if (constructs ts c && (allFrom (fun m => caller ts m != some c) 0 ts.length || escapes ts c)) ||
      loose ts c then
    (textAt ts c).map .gap
  else none

def rawAt (ts : List Token) (i : Nat) : Option Entry :=
  if After ts i (.punct '.') &&
      ((At ts i [.word "Invoke"] && called ts i && (argument ts (i + 2) 3).isSome) ||
        (At ts i [.word "NewStream"] && called ts i && (argument ts (i + 2) 2).isSome)) then
    (textAt ts i).map (.raw (if At ts (i - 2) [.ident] then textAt ts (i - 2) else none))
  else none

/-- What the file states at the name at `i`. -/
def entriesAt (ts : List Token) (i : Nat) : List Entry :=
  (callAt ts i).toList ++ (gapAt ts i).toList ++ (rawAt ts i).toList

def Entry.observation : Entry → Mitos.Observation
  | .call none q n m =>
    { type := "grpc.client-call"
      fields := [field "package" q, field "constructor" n, field "method" m] }
  | .call (some (x, r)) q n m =>
    { type := "grpc.client-call"
      fields := [field "client" x, field "package" q, field "constructor" n, field "receiver" r,
        field "method" m] }
  | .gap n => { type := "grpc.client-gap", fields := [field "constructor" n] }
  | .raw none c => { type := "grpc.raw-call", fields := [field "call" c] }
  | .raw (some r) c =>
    { type := "grpc.raw-call", fields := [field "receiver" r, field "call" c] }

/-- No type has a key: the file does not say which operation a call names. -/
def types : List Mitos.ObsType :=
  [{ name := "grpc.client-call", scope := .runtime, site := "method"
     shapes := [
       { fields := ["client", "package", "constructor", "receiver", "method"], key := none },
       { fields := ["package", "constructor", "method"], key := none }] },
   { name := "grpc.client-gap", scope := .runtime, site := "constructor", gap := true
     shapes := [{ fields := ["constructor"], key := none }] },
   { name := "grpc.raw-call", scope := .runtime, site := "call"
     shapes := [{ fields := ["receiver", "call"], key := none },
       { fields := ["call"], key := none }] }]

/-- `e` is what the file `s` states at one of its names. -/
def States (s : List Char) (e : Entry) : Prop :=
  ∃ i < (tokens s).length, e ∈ entriesAt (tokens s) i

def model : Mitos.Model where
  types := types
  Holds s o := ∃ e, States s.toList e ∧ o = e.observation

theorem conforms (e : Entry) : Mitos.Conforms types e.observation := by
  rcases e with ⟨_ | _, _, _, _⟩ | _ | ⟨_ | _, _⟩ <;> rfl

def Entry.site : Entry → Stretch
  | .call _ _ _ m => m
  | .gap n => n
  | .raw _ c => c

theorem site_observation (e : Entry) :
    Mitos.site? types e.observation = some ⟨e.site.1, String.utf8Len e.site.2⟩ := by
  rcases e with ⟨_ | _, _, _, _⟩ | _ | ⟨_ | _, _⟩ <;> rfl

theorem mem_entriesAt {ts : List Token} {i : Nat} {e : Entry} :
    e ∈ entriesAt ts i ↔ callAt ts i = some e ∨ gapAt ts i = some e ∨ rawAt ts i = some e := by
  simp [entriesAt]

/-- The parts of a call, and where each stands. -/
theorem callAt_parts {ts : List Token} {m : Nat} {e : Entry} (h : callAt ts m = some e) :
    ∃ c b q n t, caller ts m = some c ∧ textAt ts (c - 2) = some q ∧ textAt ts c = some n ∧
      textAt ts m = some t ∧ e = .call b q n t ∧
      ∀ x r, b = some (x, r) → textAt ts (c - 5) = some x ∧ textAt ts (m - 2) = some r := by
  simp only [callAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, q, hq, n, hn, t, ht, h⟩ := h
  split at h
  · cases h
    exact ⟨c, none, q, n, t, hc, hq, hn, ht, rfl, fun _ _ h => (by cases h)⟩
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, r, hr, h⟩ := h
    cases h
    exact ⟨c, _, q, n, t, hc, hq, hn, ht, rfl, fun _ _ h => (by cases h; exact ⟨hx, hr⟩)⟩

theorem gapAt_parts {ts : List Token} {c : Nat} {e : Entry} (h : gapAt ts c = some e) :
    ∃ n, textAt ts c = some n ∧ e = .gap n := by
  unfold gapAt at h
  split at h
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨n, hn, rfl⟩
  · cases h

theorem rawAt_parts {ts : List Token} {i : Nat} {e : Entry} (h : rawAt ts i = some e) :
    ∃ r c, textAt ts i = some c ∧ e = .raw r c ∧ ∀ x ∈ r, textAt ts (i - 2) = some x := by
  unfold rawAt at h
  split at h
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨_, c, hc, rfl, fun x hx => ?_⟩
    split at hx
    · exact hx
    · cases hx
  · cases h

/-- The site of each entry is the name at its position. -/
theorem entriesAt_site {ts : List Token} {i : Nat} {e : Entry} (h : e ∈ entriesAt ts i) :
    textAt ts i = some e.site := by
  rcases mem_entriesAt.1 h with h | h | h
  · obtain ⟨c, b, q, n, t, -, -, -, ht, rfl, -⟩ := callAt_parts h
    exact ht
  · obtain ⟨n, hn, rfl⟩ := gapAt_parts h
    exact hn
  · obtain ⟨r, c, hc, rfl, -⟩ := rawAt_parts h
    exact hc

/-- Every field reads in the file. -/
theorem states_read {s : String} {e : Entry} (h : States s.toList e) :
    Mitos.FieldsRead s e.observation := by
  obtain ⟨i, -, h⟩ := h
  intro x hx
  rcases mem_entriesAt.1 h with h | h | h
  · obtain ⟨c, b, q, n, t, -, hq, hn, ht, rfl, hb⟩ := callAt_parts h
    match b with
    | none =>
      simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact field_read _ (textAt_reads hq)
      · exact field_read _ (textAt_reads hn)
      · exact field_read _ (textAt_reads ht)
    | some (y, r) =>
      obtain ⟨hy, hr⟩ := hb y r rfl
      simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact field_read _ (textAt_reads hy)
      · exact field_read _ (textAt_reads hq)
      · exact field_read _ (textAt_reads hn)
      · exact field_read _ (textAt_reads hr)
      · exact field_read _ (textAt_reads ht)
  · obtain ⟨n, hn, rfl⟩ := gapAt_parts h
    simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact field_read _ (textAt_reads hn)
  · obtain ⟨r, c, hc, rfl, hr⟩ := rawAt_parts h
    match r with
    | none =>
      simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact field_read _ (textAt_reads hc)
    | some r =>
      simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact field_read _ (textAt_reads (hr r rfl))
      · exact field_read _ (textAt_reads hc)

def Entry.typeName : Entry → String
  | .call .. => "grpc.client-call"
  | .gap _ => "grpc.client-gap"
  | .raw .. => "grpc.raw-call"

theorem observation_type (e : Entry) : e.observation.type = e.typeName := by
  rcases e with ⟨_ | _, _, _, _⟩ | _ | ⟨_ | _, _⟩ <;> rfl

/-- A name is the site of at most one observation of each type. -/
theorem states_unique {s : List Char} {a b : Entry} (ha : States s a) (hb : States s b)
    (ht : a.observation.type = b.observation.type) (h : a.site.1 = b.site.1) : a = b := by
  obtain ⟨i, -, ha⟩ := ha
  obtain ⟨j, -, hb⟩ := hb
  cases textAt_index (entriesAt_site ha) (entriesAt_site hb) h
  rcases mem_entriesAt.1 ha with ha | ha | ha <;> rcases mem_entriesAt.1 hb with hb | hb | hb
  case inl.inl | inr.inl.inr.inl | inr.inr.inr.inr => exact Option.some.inj (ha.symm.trans hb)
  all_goals
    first
      | obtain ⟨_, _, _, _, _, -, -, -, -, rfl, -⟩ := callAt_parts ha
      | obtain ⟨_, -, rfl⟩ := gapAt_parts ha
      | obtain ⟨_, _, -, rfl, -⟩ := rawAt_parts ha
    first
      | obtain ⟨_, _, _, _, _, -, -, -, -, rfl, -⟩ := callAt_parts hb
      | obtain ⟨_, -, rfl⟩ := gapAt_parts hb
      | obtain ⟨_, _, -, rfl, -⟩ := rawAt_parts hb
    simp [observation_type, Entry.typeName] at ht

/-- A `New…Client(` with one argument that is not declared there is never silent: it is the constructor
of a call, or it is a gap. -/
theorem constructs_seen {ts : List Token} {c : Nat} {n : Stretch} (h : constructs ts c = true)
    (hn : textAt ts c = some n) :
    gapAt ts c = some (.gap n) ∨ ∃ m < ts.length, caller ts m = some c := by
  cases ha : allFrom (fun m => caller ts m != some c) 0 ts.length
  · refine .inr (Classical.byContradiction fun hne => ?_)
    rw [← Bool.not_eq_true, allFrom_iff] at ha
    exact ha fun m _ hm => bne_iff_ne.2 fun hc => hne ⟨m, hm, hc⟩
  · exact .inl (by simp [gapAt, h, ha, hn])

/-- A golden file is exact when its observations are those of `es`, the entries at its positions. -/
theorem exact_of_entries {g : Mitos.GoldenFile} (es : List Entry)
    (hf : g.observations = es.map Entry.observation)
    (h : (List.range (tokens g.file.toList).length).flatMap (entriesAt (tokens g.file.toList)) = es) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  rw [hf, ← h]
  simp only [model, States, List.mem_map, List.mem_flatMap, List.mem_range, eq_comm]

end Models.GoGrpcClient
