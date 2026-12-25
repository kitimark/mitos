module

public import Mitos.Core
public import Models.GoGrpcClient
public import Models.GoImportSection

@[expose] public section

/-!
# The GoGrpcConn model

A Go program opens a gRPC connection with `grpc.NewClient(target, options…)`. The model reads which
environment variable holds the target, when one function shows it all:

    conn, err := grpc.NewClient(os.Getenv("STATUS_ADDR"), grpc.WithTransportCredentials(creds))
    client := statusv1.NewStatusClient(conn)      // or conn.Invoke(…), or conn.NewStream(…)

- `grpc.connection`: a variable `conn` that such a statement sets, at one place `use` that takes it:
  the argument of a `New…Client(conn)`, whose name is `constructor`, or the receiver of a raw call.
  `dial` is `NewClient`, `Dial` or `DialContext`, and `key` is the text of the literal. The variable
  is only read in the block from there on, and nothing before the statement can set it later.
- `grpc.connection-gap`: a `New…Client(…)` with one argument, or a raw call on a name, for which no
  connection is read, in a file that imports grpc. `use` is the first token of the argument, or the
  receiver.
- `go.main`: the name in `package main`. The file is part of a program.

`constructor` and the `use` of a raw call have the spans of `constructor` and `receiver` in
`GoGrpcClient`, which says what is called on them. Both models read the same files.

The statement can use another name for `grpc` or `os` when the import gives it. The options after
the target are none, or `grpc.WithTransportCredentials(…)`. Any other option is a gap, because a
dialer, a resolver or a proxy can send the connection to another address.

Not reported: a use in a file that does not import grpc, or whose import spells the path with an
escape; a raw call on something that is no name, such as `dial().Invoke(…)`; and a use that no plain
call shows. That is a `New…Client` that is not called or takes type arguments, a function in
brackets such as `(q.NewSClient)(conn)`, a call with a space or a comment before its `(`, and a raw
call that gets its arguments from one other call. `GoGrpcClient` reads no `grpc.client-call` and no
`grpc.raw-call` there either.

The model says what the file states. It does not say that the code compiles or runs, what the
variable of the environment holds, that nothing sets it with `os.Setenv`, or what the credentials
do. A resolver that is registered for the whole program, and a proxy that the environment names, can
lead elsewhere too. And `*p = …` changes the connection when `p` is another name for it, such as the
parameter of a function that is given `conn`. The model sees only `*conn = …`.
-/

namespace Models.GoGrpcConn

open Models.GoLex Models.GoPattern Models.GoScope
open Models.GoGrpcClient (constructs rawAt)

/-- The files of `GoGrpcClient`: a `.go` file that is not `.pb.go`, in the class of the Go file
policy. -/
def classify (path : String) : Mitos.FileClass := GoGrpcClient.classify path

theorem classify_cases :
    ["main.go", "cmd/checkout/main.go", "x_test.go", "examples/x.go", "test/x.go", "x.pb.gw.go",
      "vendor/a/x.go", "testdata/x.go", "_x/x.go", "health.pb.go", "go.mod",
      "x.go.orig"].map classify =
    [.read .source, .read .source, .read .test, .read .example, .read .test, .read .generated,
      .excluded .vendored, .excluded .testdata, .excluded .ignored, .other, .other, .other] := by
  decide

/-- What a file states at one name. -/
inductive Entry where
  /-- `constructor` is there when `use` is its argument, and not for a raw call. -/
  | connection (dial conn key : Stretch) (constructor : Option Stretch) (use : Stretch)
  | gap (constructor : Option Stretch) (use : Stretch)
  | main (package : Stretch)
  deriving DecidableEq

/-! ## Imports -/

def grpcPath : String := "google.golang.org/grpc"

/-- The string at `j` imports the package `path`. -/
def imports (ts : List Token) (path : String) (j : Nat) : Bool :=
  (literalAt ts j).any (·.2 == path.toList) && decide (GoImportSection.ImportPath ts j)

def importsGrpc (ts : List Token) : Bool := someFrom (imports ts grpcPath) 0 ts.length

/-- An import gives the package `path` the name at `q`. Without a name of its own in the import, it
is `own`, the name in the package clause of `path`. `import . "path"` gives none. -/
def names (ts : List Token) (path own : String) (q : Nat) : Bool :=
  someFrom (fun j => imports ts path j &&
    if ts[j - 1]?.any Token.isAlias then same ts (j - 1) q else At ts q [.word own]) 0 ts.length

/-- `q.` with the package `path` as `q`, which the file declares as nothing else. -/
def package (ts : List Token) (path own : String) (q : Nat) : Bool :=
  At ts q [.ident, .punct '.'] && names ts path own q && imported ts q

/-! ## The statement that opens the connection -/

/-- An argument ends before `i`. -/
def ended (ts : List Token) (i : Nat) : Bool := At ts i [.punct ','] || At ts i [.punct ')']

/-- The whole argument at `i` is `os.Getenv("KEY")`, with the literal at `i + 4`. -/
def fromEnv (ts : List Token) (i : Nat) : Bool :=
  At ts i [.ident, .punct '.', .word "Getenv", .punct '(', .string, .punct ')'] &&
    called ts (i + 2) && ended ts (i + 6) && package ts "os" "os" i

/-- The whole argument at `i` is `g.WithTransportCredentials(…)`, with the name at `g` as `g`. -/
def credentials (ts : List Token) (g i : Nat) : Bool :=
  At ts i [.ident, .punct '.', .word "WithTransportCredentials", .punct '('] && same ts g i &&
    called ts (i + 2) && (close ts (i + 4)).any fun e => ended ts (e + 1)

/-- Every argument after the one at `t`, up to the bracket at `z` that closes the list, sets
credentials. A comma may follow the last. -/
def onlyCredentials (ts : List Token) (g t z : Nat) : Bool :=
  allFrom (fun j => !(After ts j (.punct ',') && close ts j == some z) || credentials ts g j)
    (t + 1) z

/-- Where the target stands in a call of the function at `f`. -/
def target (ts : List Token) (f : Nat) : Option Nat :=
  if At ts f [.word "NewClient"] || At ts f [.word "Dial"] then argument ts (f + 2) 0
  else if At ts f [.word "DialContext"] then argument ts (f + 2) 1
  else none

/-- `conn, err := g.NewClient(os.Getenv("KEY"), …)` as a statement of its own, with `conn` at `a`.
The value is where the target starts and where the call closes. -/
def dials (ts : List Token) (a : Nat) : Option (Nat × Nat) :=
  if At ts a [.ident, .punct ',', .ident, .punct ':', .punct '=', .ident, .punct '.', .ident,
      .punct '('] && called ts (a + 7) && !inHeader ts a then do
    let t ← target ts (a + 7)
    let z ← close ts (a + 9)
    if fromEnv ts t && onlyCredentials ts (a + 5) t z && package ts grpcPath "grpc" (a + 5) then
      some (t, z)
    else none
  else none

/-! ## The variable

`conn, err :=` need not declare `conn`. When the same block has a `conn` already, or the function
has a parameter of that name, the statement sets that one, and code before it may know the
variable. -/

/-- From the statement at `a` up to the end `b` of its block, every use of the variable only reads
it. `*conn = …` changes the connection behind it. -/
def onlyRead (ts : List Token) (a b : Nat) : Bool :=
  allFrom (fun j => !same ts a j || (reads ts j && !After ts j (.punct '*'))) (a + 1) b

/-- A function literal, or the type of one, starts before `u` in the function that holds `a`. The
`func` at the head of the function is none. -/
def literalBefore (ts : List Token) (a u : Nat) : Bool :=
  someFrom (fun v => At ts v [.word "func"] && inBody ts v a) 0 u

/-- The address of the name at `j` may be taken: `&conn` or `&(conn)`. Brackets with nothing but the
name count, unless a name before them makes them the argument of a call. -/
def addressed (ts : List Token) (j : Nat) : Bool :=
  After ts j (.punct '&') ||
    (After ts j (.punct '(') && At ts (j + 1) [.punct ')'] && !After ts (j - 1) .ident)

/-- No code that knows the variable from before `a` can come between the statement and the use at
`u`. When the function has the name before the statement, it does not take its address, and it has
no function literal up to `u`. A literal from before may set the variable late, and one from after
may read it when a `return` or a `goto` has led to another value. This looks at names, so a `conn`
of another block counts too. It does not see a parameter when the result of the function is a
function type or a type that ends in `}`. That is safe: only code before the statement could know
the parameter, and it would use the name. -/
def notShared (ts : List Token) (a u : Nat) : Bool :=
  allFrom (fun j => !same ts a j || After ts j (.punct '.') || !inBody ts j a ||
    (!addressed ts j && !literalBefore ts a u)) 0 a

/-- The name at `u` is the variable that the statement at `a` sets, still with that connection. -/
def holds (ts : List Token) (u a : Nat) : Bool :=
  same ts a u && !After ts u (.punct '.') && (dials ts a).any fun d => decide (d.2 < u) &&
    (close ts a).any fun b => decide (u < b) && onlyRead ts a b && notShared ts a u

/-! ## What the file states -/

/-- The argument of a `New…Client(…)` with one argument starts at `u`. -/
def constructed (ts : List Token) (u : Nat) : Bool := decide (2 ≤ u) && constructs ts (u - 2)

/-- The name at `u` is the receiver of a raw call. -/
def rawReceiver (ts : List Token) (u : Nat) : Bool :=
  At ts u [.ident] && (rawAt ts (u + 2)).isSome

/-- The connection that the name at `u` holds, as `constructor` or a raw call takes it. -/
def connection (ts : List Token) (constructor : Option Stretch) (u : Nat) : Option Entry := do
  let a ← one ts (holds ts u)
  let d ← dials ts a
  let dial ← textAt ts (a + 7)
  let conn ← textAt ts a
  let key ← literalAt ts (d.1 + 4)
  let use ← textAt ts u
  some (.connection dial conn key constructor use)

/-- What is said of the connection at `u`, when it can be the name of one. -/
def said (ts : List Token) (constructor : Option Stretch) (u : Nat) (named : Bool) : Option Entry :=
  match if named then connection ts constructor u else none with
  | some e => some e
  | none => if importsGrpc ts then (textAt ts u).map (.gap constructor) else none

def useAt (ts : List Token) (u : Nat) : Option Entry :=
  if constructed ts u then said ts (textAt ts (u - 2)) u (At ts u [.ident, .punct ')'])
  else if rawReceiver ts u then said ts none u true
  else none

def mainAt (ts : List Token) (i : Nat) : Option Entry :=
  if i == 1 && At ts 0 [.word "package", .word "main"] then (textAt ts 1).map .main else none

/-- What the file states at the token at `i`. -/
def entriesAt (ts : List Token) (i : Nat) : List Entry :=
  (useAt ts i).toList ++ (mainAt ts i).toList

def Entry.observation : Entry → Mitos.Observation
  | .connection d x k (some c) u =>
    { type := "grpc.connection"
      fields := [field "dial" d, field "conn" x, field "key" k, field "constructor" c,
        field "use" u] }
  | .connection d x k none u =>
    { type := "grpc.connection"
      fields := [field "dial" d, field "conn" x, field "key" k, field "use" u] }
  | .gap (some c) u =>
    { type := "grpc.connection-gap", fields := [field "constructor" c, field "use" u] }
  | .gap none u => { type := "grpc.connection-gap", fields := [field "use" u] }
  | .main p => { type := "go.main", fields := [field "package" p] }

/-- No type has a key. A shared name of a variable then links nothing by itself: a rule has to ask
for the program that runs the file, too. -/
def types : List Mitos.ObsType :=
  [{ name := "grpc.connection", scope := .runtime, site := "use"
     shapes := [
       { fields := ["dial", "conn", "key", "constructor", "use"], key := none },
       { fields := ["dial", "conn", "key", "use"], key := none }] },
   { name := "grpc.connection-gap", scope := .runtime, site := "use", gap := true
     shapes := [{ fields := ["constructor", "use"], key := none },
       { fields := ["use"], key := none }] },
   { name := "go.main", scope := .runtime, site := "package"
     shapes := [{ fields := ["package"], key := none }] }]

/-- `e` is what the file `s` states at one of its tokens. -/
def States (s : List Char) (e : Entry) : Prop :=
  ∃ i < (tokens s).length, e ∈ entriesAt (tokens s) i

def model : Mitos.Model where
  types := types
  Holds s o := ∃ e, States s.toList e ∧ o = e.observation

theorem conforms (e : Entry) : Mitos.Conforms types e.observation := by
  rcases e with ⟨_, _, _, _ | _, _⟩ | ⟨_ | _, _⟩ | _ <;> rfl

def Entry.site : Entry → Stretch
  | .connection _ _ _ _ u => u
  | .gap _ u => u
  | .main p => p

theorem site_observation (e : Entry) :
    Mitos.site? types e.observation = some ⟨e.site.1, String.utf8Len e.site.2⟩ := by
  rcases e with ⟨_, _, _, _ | _, _⟩ | ⟨_ | _, _⟩ | _ <;> rfl

theorem mem_entriesAt {ts : List Token} {i : Nat} {e : Entry} :
    e ∈ entriesAt ts i ↔ useAt ts i = some e ∨ mainAt ts i = some e := by
  simp [entriesAt]

/-- The parts of a connection, and where each stands. -/
theorem connection_parts {ts : List Token} {c : Option Stretch} {u : Nat} {e : Entry}
    (h : connection ts c u = some e) :
    ∃ a t z d x k w, holds ts u a = true ∧ dials ts a = some (t, z) ∧ textAt ts (a + 7) = some d ∧
      textAt ts a = some x ∧ literalAt ts (t + 4) = some k ∧ textAt ts u = some w ∧
      e = .connection d x k c w := by
  simp only [connection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨a, ha, ⟨t, z⟩, hd, d, h7, x, hx, k, hk, w, hw, rfl⟩ := h
  exact ⟨a, t, z, d, x, k, w, (one_eq_some_iff.1 ha).2.1, hd, h7, hx, hk, hw, rfl⟩

theorem said_parts {ts : List Token} {c : Option Stretch} {u : Nat} {b : Bool} {e : Entry}
    (h : said ts c u b = some e) :
    connection ts c u = some e ∨ ∃ w, textAt ts u = some w ∧ e = .gap c w := by
  unfold said at h
  split at h
  · rename_i he
    split at he
    · exact .inl (he.trans h)
    · cases he
  · split at h
    · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .inr ⟨w, hw, rfl⟩
    · cases h

/-- An entry at a use is a connection or a gap, with the constructor that takes the use, if one
does. -/
theorem useAt_parts {ts : List Token} {u : Nat} {e : Entry} (h : useAt ts u = some e) :
    ∃ c, (∀ x ∈ c, textAt ts (u - 2) = some x) ∧
      (connection ts c u = some e ∨ ∃ w, textAt ts u = some w ∧ e = .gap c w) := by
  unfold useAt at h
  split at h
  · exact ⟨_, fun _ hx => hx, said_parts h⟩
  · split at h
    · exact ⟨none, fun _ hx => (by cases hx), said_parts h⟩
    · cases h

theorem mainAt_parts {ts : List Token} {i : Nat} {e : Entry} (h : mainAt ts i = some e) :
    ∃ p, textAt ts i = some p ∧ e = .main p := by
  unfold mainAt at h
  split at h
  · rename_i hi
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨p, hi.1 ▸ hp, rfl⟩
  · cases h

/-- The site of each entry is the token at its position. -/
theorem entriesAt_site {ts : List Token} {i : Nat} {e : Entry} (h : e ∈ entriesAt ts i) :
    textAt ts i = some e.site := by
  rcases mem_entriesAt.1 h with h | h
  · obtain ⟨c, -, h | ⟨w, hw, rfl⟩⟩ := useAt_parts h
    · obtain ⟨a, t, z, d, x, k, w, -, -, -, -, -, hw, rfl⟩ := connection_parts h
      exact hw
    · exact hw
  · obtain ⟨p, hp, rfl⟩ := mainAt_parts h
    exact hp

/-- Every field reads in the file. -/
theorem states_read {s : String} {e : Entry} (h : States s.toList e) :
    Mitos.FieldsRead s e.observation := by
  obtain ⟨i, -, h⟩ := h
  intro f hf
  rcases mem_entriesAt.1 h with h | h
  · obtain ⟨c, hc, h | ⟨w, hw, rfl⟩⟩ := useAt_parts h
    · obtain ⟨a, t, z, d, x, k, w, -, -, hd, hx, hk, hw, rfl⟩ := connection_parts h
      match c with
      | none =>
        simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact field_read _ (textAt_reads hd)
        · exact field_read _ (textAt_reads hx)
        · exact field_read _ (literalAt_reads hk)
        · exact field_read _ (textAt_reads hw)
      | some c =>
        simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact field_read _ (textAt_reads hd)
        · exact field_read _ (textAt_reads hx)
        · exact field_read _ (literalAt_reads hk)
        · exact field_read _ (textAt_reads (hc c rfl))
        · exact field_read _ (textAt_reads hw)
    · match c with
      | none =>
        simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        exact field_read _ (textAt_reads hw)
      | some c =>
        simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact field_read _ (textAt_reads (hc c rfl))
        · exact field_read _ (textAt_reads hw)
  · obtain ⟨p, hp, rfl⟩ := mainAt_parts h
    simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    exact field_read _ (textAt_reads hp)

def Entry.isMain : Entry → Bool
  | .main _ => true
  | _ => false

theorem useAt_isMain {ts : List Token} {u : Nat} {e : Entry} (h : useAt ts u = some e) :
    e.isMain = false := by
  obtain ⟨c, -, h | ⟨w, -, rfl⟩⟩ := useAt_parts h
  · obtain ⟨a, t, z, d, x, k, w, -, -, -, -, -, -, rfl⟩ := connection_parts h
    rfl
  · rfl

theorem isMain_eq (a b : Entry) (h : a.observation.type = b.observation.type) :
    a.isMain = b.isMain := by
  rcases a with ⟨_, _, _, _ | _, _⟩ | ⟨_ | _, _⟩ | _ <;>
    rcases b with ⟨_, _, _, _ | _, _⟩ | ⟨_ | _, _⟩ | _ <;>
    first | rfl | simp [Entry.observation] at h

/-- A token is the site of at most one observation of each type. No use has both a connection and a
gap. -/
theorem states_unique {s : List Char} {a b : Entry} (ha : States s a) (hb : States s b)
    (ht : a.isMain = b.isMain) (h : a.site.1 = b.site.1) : a = b := by
  obtain ⟨i, -, ha⟩ := ha
  obtain ⟨j, -, hb⟩ := hb
  cases textAt_index (entriesAt_site ha) (entriesAt_site hb) h
  rcases mem_entriesAt.1 ha with ha | ha <;> rcases mem_entriesAt.1 hb with hb | hb
  · exact Option.some.inj (ha.symm.trans hb)
  · obtain ⟨_, -, rfl⟩ := mainAt_parts hb
    rw [useAt_isMain ha] at ht
    cases ht
  · obtain ⟨_, -, rfl⟩ := mainAt_parts ha
    rw [useAt_isMain hb] at ht
    cases ht
  · exact Option.some.inj (ha.symm.trans hb)

/-! ## What a connection and a missing one say -/

/-- A connection is taken after the statement that opens it, in its block. In between and up to the
end of the block, the variable is only read, and nothing before the statement can set it later. -/
theorem connection_held {ts : List Token} {c : Option Stretch} {u : Nat} {e : Entry}
    (h : connection ts c u = some e) :
    ∃ a t z b, dials ts a = some (t, z) ∧ z < u ∧ u < b ∧ close ts a = some b ∧
      same ts a u = true ∧ onlyRead ts a b = true ∧ notShared ts a u = true := by
  obtain ⟨a, t, z, d, x, k, w, ha, hd, -⟩ := connection_parts h
  simp only [holds, hd, Option.any_some, Bool.and_eq_true, decide_eq_true_eq,
    Option.any_eq_true] at ha
  obtain ⟨⟨hs, -⟩, hz, b, hb, ⟨hu, hr⟩, hn⟩ := ha
  exact ⟨a, t, z, b, hd, hz, hu, hb, hs, hr, hn⟩

/-- The call that opens a connection has the variable of the environment as its whole target, and no
option but credentials. -/
theorem dials_target {ts : List Token} {a t z : Nat} (h : dials ts a = some (t, z)) :
    target ts (a + 7) = some t ∧ close ts (a + 9) = some z ∧ fromEnv ts t = true ∧
      onlyCredentials ts (a + 5) t z = true ∧ package ts grpcPath "grpc" (a + 5) = true := by
  unfold dials at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t', ht, z', hz, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      exact ⟨ht, hz, hc.1.1, hc.1.2, hc.2⟩
    · cases h
  · cases h

/-- In a file that imports grpc, no use is silent. -/
theorem said_seen {ts : List Token} (hi : importsGrpc ts = true) (c : Option Stretch) {u : Nat}
    {w : Stretch} (hw : textAt ts u = some w) (b : Bool) :
    said ts c u b = some (.gap c w) ∨ ∃ d x k, said ts c u b = some (.connection d x k c w) := by
  unfold said
  split
  · rename_i e he
    split at he
    · obtain ⟨a, t, z, d, x, k, w', -, -, -, -, -, hw', rfl⟩ := connection_parts he
      cases hw.symm.trans hw'
      exact .inr ⟨d, x, k, rfl⟩
    · cases he
  · simp [hi, hw]

theorem useAt_constructed {ts : List Token} (hi : importsGrpc ts = true) {c : Nat} {n w : Stretch}
    (h : constructs ts c = true) (hn : textAt ts c = some n) (hw : textAt ts (c + 2) = some w) :
    useAt ts (c + 2) = some (.gap (some n) w) ∨
      ∃ d x k, useAt ts (c + 2) = some (.connection d x k (some n) w) := by
  have hc : constructed ts (c + 2) = true := by simp [constructed, h]
  simp only [useAt, hc, ite_true, Nat.add_sub_cancel, hn]
  exact said_seen hi _ hw _

/-- In a file that imports grpc, the constructor of each `grpc.client-call` has a connection or a
gap at its argument. -/
theorem call_seen {ts : List Token} (hi : importsGrpc ts = true) {m : Nat}
    {b : Option (Stretch × Stretch)} {q n t : Stretch}
    (h : GoGrpcClient.callAt ts m = some (.call b q n t)) :
    ∃ c w, textAt ts c = some n ∧ (useAt ts (c + 2) = some (.gap (some n) w) ∨
      ∃ d x k, useAt ts (c + 2) = some (.connection d x k (some n) w)) := by
  obtain ⟨c, b', q', n', t', hc, -, hn, -, he, -⟩ := GoGrpcClient.callAt_parts h
  cases he
  obtain ⟨e, he⟩ : ∃ e, GoGrpcClient.builds ts c = some e := by
    unfold GoGrpcClient.caller at hc
    split at hc
    · have := (one_eq_some_iff.1 hc).2.1
      simp only [Bool.and_eq_true, Bool.or_eq_true, GoGrpcClient.callsBuilt,
        GoGrpcClient.callsBound, Option.any_eq_true] at this
      rcases this.2 with ⟨e, he, -⟩ | ⟨-, e, he, -⟩
      · exact ⟨e, he⟩
      · unfold GoGrpcClient.binds at he
        split at he
        · exact ⟨e, (Option.filter_eq_some_iff.1 he).1⟩
        · cases he
    · cases hc
  unfold GoGrpcClient.builds at he
  split at he
  · rename_i hk
    simp only [Bool.and_eq_true] at hk
    obtain ⟨w, hw⟩ : ∃ w, textAt ts (c + 2) = some w := by
      cases ht : ts[c + 2]? with
      | some t => exact ⟨(t.start, t.text), by simp [textAt, ht]⟩
      | none =>
        rw [close, List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 ht)] at he
        cases he
    exact ⟨c, w, hn, useAt_constructed hi hk.1.1.1.2 hn hw⟩
  · cases he

/-- So has the receiver of each `grpc.raw-call` that has one. -/
theorem raw_seen {ts : List Token} (hi : importsGrpc ts = true) {i : Nat} {r t : Stretch}
    (h : rawAt ts i = some (.raw (some r) t)) :
    ∃ c, useAt ts (i - 2) = some (.gap c r) ∨
      ∃ d x k, useAt ts (i - 2) = some (.connection d x k c r) := by
  obtain ⟨_, _, -, he, hr⟩ := GoGrpcClient.rawAt_parts h
  cases he
  have hr := hr r rfl
  have h2 : i - 2 + 2 = i ∧ At ts (i - 2) [.ident] = true := by
    unfold rawAt at h
    split at h
    · rename_i hb
      obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
      split at h
      · rename_i hid
        refine ⟨?_, hid⟩
        simp only [Bool.and_eq_true, After, decide_eq_true_eq] at hb
        obtain ⟨⟨h0, hdot⟩, -⟩ := hb
        rcases Nat.lt_or_ge i 2 with h1 | h1
        · obtain rfl : i = 1 := by omega
          exfalso
          simp only [At, List.drop_zero, Nat.sub_eq_zero_of_le (Nat.le_succ 1)]
            at hdot hid
          cases ts with
          | nil => simp [Row] at hid
          | cons x ts =>
            simp only [Row, Pat.fits, Token.isPunct, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
              at hdot hid
            rw [hid] at hdot
            exact absurd hdot.1 (by decide)
        · omega
      · cases h
    · cases h
  unfold useAt
  split
  · exact ⟨_, said_seen hi _ hr _⟩
  · have : rawReceiver ts (i - 2) = true := by simp [rawReceiver, h2.2, h2.1, h]
    rw [ite_eq_left this]
    exact ⟨_, said_seen hi _ hr _⟩

/-- A golden file is exact when its observations are those of `es`, the entries at its positions. -/
theorem exact_of_entries {g : Mitos.GoldenFile} (es : List Entry)
    (hf : g.observations = es.map Entry.observation)
    (h : (List.range (tokens g.file.toList).length).flatMap
      (entriesAt (tokens g.file.toList)) = es) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  rw [hf, ← h]
  simp only [model, States, List.mem_map, List.mem_flatMap, List.mem_range, eq_comm]

end Models.GoGrpcConn
