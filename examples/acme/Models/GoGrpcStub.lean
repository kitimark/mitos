module

public import Mitos.Core
public import Models.GoFiles
public import Models.GoPattern

@[expose] public section

/-!
# The GoGrpcStub model

A `.pb.go` file holds the Go code that `protoc` generates for a gRPC service. The model reads two
things from it: which wire name a client method sends, and which service a `Register` function serves.
It reads only the rows of tokens that `protoc-gen-go-grpc`, and `protoc-gen-go` before it, write.

- `grpc.stub-method`: a method `func (c *r) M(` of the client type `r` that one `New…Client` returns
  as `&r{`. `operation` is the name that the method's only `c.cc.Invoke` or `c.cc.NewStream` passes,
  either as a literal or through a `constant` that the file declares once, as a literal.
- `grpc.stub-gap`: such a method, with no wire name that the model reads. The stubs of 2017, which
  call `grpc.Invoke`, are gaps.
- `grpc.stub-service`: a function `Register…Server`, the `descriptor` whose address it passes to
  `RegisterService`, and that descriptor's `ServiceName`.

A client method whose type no `New…Client`, or more than one, returns has no observation, and neither
has a `Register…Server` whose descriptor or service name is not found. Whoever follows a call or a
registration to this file then finds no match, and must not take that for an answer.

Two other generators write files of the same form, with other calls behind them. Unary methods of
`protoc-gen-go-drpc` are read as methods here, under the path that they share with gRPC, and the
clients of `protoc-gen-go-ttrpc` are gaps.

The model does not resolve scopes, and no generator writes the two forms where that gives a wrong
name: a constant local to another function, and a variable that a function sets after a constant of
its own.

The model says what the file states. It does not say that a generator wrote the file, that the client
sends the name, since the method could return before it does, or that the Go code compiles.
-/

namespace Models.GoGrpcStub

open Models.GoLex Models.GoPattern

/-- A `.pb.go` file, in the class the Go file policy gives its path. -/
def classify (path : String) : Mitos.FileClass :=
  if ".pb.go".toList.isSuffixOf path.toList then GoFiles.policy path else .other

theorem classify_cases :
    ["health.pb.go", "api/health_grpc.pb.go", "examples/x.pb.go", "test/x.pb.go",
      "vendor/a/x.pb.go", "testdata/x.pb.go", "_x/x.pb.go", "api/x.pb.gw.go", "main.go",
      "x_test.go", "x.pb.go.orig", "x.proto"].map classify =
    [.read .generated, .read .generated, .read .example, .read .test, .excluded .vendored,
      .excluded .testdata, .excluded .ignored, .other, .other, .other, .other, .other] := by
  decide

/-- Every `.pb.go` path is read or its exclusion is named. -/
theorem classify_eq_other_iff {path : String} :
    classify path = .other ↔ ".pb.go".toList.isSuffixOf path.toList = false := by
  unfold classify
  cases ".pb.go".toList.isSuffixOf path.toList
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true, GoFiles.policy_ne_other, Bool.true_eq_false]

/-- What a file states at one `func`. -/
inductive Entry where
  | method (package constructor client method : Stretch) (constant : Option Stretch)
      (operation : Stretch)
  | gap (package constructor client method : Stretch)
  | service (package register descriptor service : Stretch)
  deriving DecidableEq

/-- The last `func` before position `i`: the one whose signature or body holds `i`, in code that has
no function inside another. -/
def header (ts : List Token) : Nat → Option Nat
  | 0 => none
  | i + 1 => if At ts i [.word "func"] then some i else header ts i

/-- The token at `i` starts with `pre`, ends with `post` and has something between. -/
def named (ts : List Token) (i : Nat) (pre post : String) : Bool :=
  ts[i]?.any fun t => pre.toList.isPrefixOf t.text && post.toList.isSuffixOf t.text &&
    decide (pre.toList.length + post.toList.length < t.text.length)

/-- The name in the package clause, which is the first thing in a Go file. -/
def packageName (ts : List Token) : Option Stretch :=
  if At ts 0 [.word "package", .ident] then textAt ts 1 else none

/-- `func (c *r) M(` -/
def method : List Pat :=
  [.word "func", .punct '(', .ident, .punct '*', .ident, .punct ')', .ident, .punct '(']

/-- `return &r{` at `q`, in a function `New…Client(`, for the type named at `r`. -/
def constructs (ts : List Token) (r q : Nat) : Bool :=
  At ts q [.word "return", .punct '&', .ident, .punct '{'] && same ts (q + 2) r &&
    (header ts q).any fun f => At ts f [.word "func", .ident, .punct '('] &&
      named ts (f + 1) "New" "Client"

/-- The position of the wire name in the call at `k`: `c.cc.Invoke(ctx, W,` or
`c.cc.NewStream(ctx, &D.Streams[0], W,`. -/
def wireAt (ts : List Token) (k : Nat) : Option Nat :=
  if At ts k [.ident, .punct '.', .word "cc", .punct '.', .word "Invoke", .punct '(', .ident,
      .punct ',', .arg, .punct ','] then some (k + 8)
  else if At ts k [.ident, .punct '.', .word "cc", .punct '.', .word "NewStream", .punct '(', .ident,
      .punct ',', .punct '&', .ident, .punct '.', .word "Streams", .punct '[', .number, .punct ']',
      .punct ',', .arg, .punct ','] then some (k + 16)
  else none

/-- The method at `f` calls its own connection at `k`. -/
def calls (ts : List Token) (f k : Nat) : Bool :=
  (wireAt ts k).isSome && header ts k == some f && same ts k (f + 2)

/-- `N =` at `v`, for the name at `n`. A name that a file sets twice has no one value. -/
def assigns (ts : List Token) (n v : Nat) : Bool := At ts v [.ident, .punct '='] && same ts v n

/-- The last keyword before position `i` that opens a declaration is `const`. -/
def inConst (ts : List Token) : Nat → Bool
  | 0 => false
  | i + 1 =>
    if At ts i [.word "const"] then true
    else if At ts i [.word "var"] || At ts i [.word "func"] || At ts i [.word "type"] then false
    else inConst ts i

/-- Nothing at `i` goes on with the expression before it, as a `+` does. -/
def ends (ts : List Token) (i : Nat) : Bool :=
  ts[i]?.all fun t => t.kind == .ident || t.isPunct ')' || t.isPunct ';'

/-- The constant, when there is one, and the wire name of the method at `f`. -/
def operation (ts : List Token) (f : Nat) : Option (Option Stretch × Stretch) := do
  let k ← one ts (calls ts f)
  let w ← wireAt ts k
  if At ts w [.string] then (literalAt ts w).map (none, ·)
  else
    let v ← one ts (assigns ts w)
    let c ← textAt ts w
    if inConst ts v && ends ts (v + 3) then (literalAt ts (v + 2)).map (some c, ·) else none

def methodAt (ts : List Token) (f : Nat) : Option Entry := do
  let p ← packageName ts
  let q ← one ts (constructs ts (f + 4))
  let n ← header ts q
  let c ← textAt ts (n + 1)
  let r ← textAt ts (f + 4)
  let m ← textAt ts (f + 6)
  match operation ts f with
  | some (k, o) => some (.method p c r m k o)
  | none => some (.gap p c r m)

/-- `RegisterService(&d,` at `q`, in the function at `f`. -/
def registers (ts : List Token) (f q : Nat) : Bool :=
  At ts q [.word "RegisterService", .punct '(', .punct '&', .ident, .punct ','] &&
    header ts q == some f

/-- `d = grpc.ServiceDesc{ServiceName: "…",` -/
def descriptor : List Pat :=
  [.ident, .punct '=', .ident, .punct '.', .word "ServiceDesc", .punct '{', .word "ServiceName",
    .punct ':', .string, .punct ',']

def serviceAt (ts : List Token) (f : Nat) : Option Entry := do
  let p ← packageName ts
  let r ← textAt ts (f + 1)
  let q ← one ts (registers ts f)
  let d ← textAt ts (q + 3)
  let v ← one ts (assigns ts (q + 3))
  if At ts v descriptor then (literalAt ts (v + 8)).map (.service p r d) else none

/-- What the file states at the `func` at `f`. -/
def entryAt (ts : List Token) (f : Nat) : Option Entry :=
  if At ts f method then methodAt ts f
  else if At ts f [.word "func", .ident, .punct '('] && named ts (f + 1) "Register" "Server" then
    serviceAt ts f
  else none

def Entry.observation : Entry → Mitos.Observation
  | .method p c r m none o =>
    { type := "grpc.stub-method"
      fields := [field "package" p, field "constructor" c, field "client" r, field "method" m,
        field "operation" o] }
  | .method p c r m (some k) o =>
    { type := "grpc.stub-method"
      fields := [field "package" p, field "constructor" c, field "client" r, field "method" m,
        field "constant" k, field "operation" o] }
  | .gap p c r m =>
    { type := "grpc.stub-gap"
      fields := [field "package" p, field "constructor" c, field "client" r, field "method" m] }
  | .service p r d s =>
    { type := "grpc.stub-service"
      fields := [field "package" p, field "register" r, field "descriptor" d, field "service" s] }

/-- The key is the wire name as the stub sends it, such as `/grpc.health.v1.Health/Check`. -/
def types : List Mitos.ObsType :=
  let key : Mitos.KeyRule := { kind := "grpc-method", parts := [.field "operation"] }
  [{ name := "grpc.stub-method", scope := .runtime, site := "method"
     shapes := [
       { fields := ["package", "constructor", "client", "method", "operation"], key := some key },
       { fields := ["package", "constructor", "client", "method", "constant", "operation"],
         key := some key }] },
   { name := "grpc.stub-gap", scope := .runtime, site := "method", gap := true
     shapes := [{ fields := ["package", "constructor", "client", "method"], key := none }] },
   { name := "grpc.stub-service", scope := .runtime, site := "register"
     shapes := [{ fields := ["package", "register", "descriptor", "service"], key := none }] }]

/-- `e` is what the file `s` states at one of its functions. -/
def States (s : List Char) (e : Entry) : Prop :=
  ∃ f < (tokens s).length, entryAt (tokens s) f = some e

def model : Mitos.Model where
  types := types
  Holds s o := ∃ e, States s.toList e ∧ o = e.observation

theorem conforms (e : Entry) : Mitos.Conforms types e.observation := by
  rcases e with ⟨_, _, _, _, _ | _, _⟩ | _ | _ <;> rfl

/-- The method's name, or the `Register` function's. -/
def Entry.site : Entry → Stretch
  | .method _ _ _ m _ _ | .gap _ _ _ m => m
  | .service _ r _ _ => r

theorem site_observation (e : Entry) :
    Mitos.site? types e.observation = some ⟨e.site.1, String.utf8Len e.site.2⟩ := by
  rcases e with ⟨_, _, _, _, _ | _, _⟩ | _ | _ <;> rfl

theorem packageName_text {ts : List Token} {p : Stretch} (h : packageName ts = some p) :
    textAt ts 1 = some p := by
  unfold packageName at h
  split at h
  · exact h
  · cases h

/-- The parts of a method's entry, and where each stands. -/
theorem methodAt_parts {ts : List Token} {f : Nat} {e : Entry} (h : methodAt ts f = some e) :
    ∃ p n c r m, packageName ts = some p ∧ textAt ts (n + 1) = some c ∧
      textAt ts (f + 4) = some r ∧ textAt ts (f + 6) = some m ∧
      ((∃ k o, operation ts f = some (k, o) ∧ e = .method p c r m k o) ∨ e = .gap p c r m) := by
  simp only [methodAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, q, -, n, -, c, hc, r, hr, m, hm, h⟩ := h
  refine ⟨p, n, c, r, m, hp, hc, hr, hm, ?_⟩
  split at h <;> cases h
  · exact .inl ⟨_, _, by assumption, rfl⟩
  · exact .inr rfl

theorem operation_reads {s : List Char} {f : Nat} {k : Option Stretch} {o : Stretch}
    (h : operation (tokens s) f = some (k, o)) : (∀ c ∈ k, Reads s c) ∧ Reads s o := by
  simp only [operation, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, w, -, h⟩ := h
  split at h
  · obtain ⟨o', ho, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact ⟨fun _ h => (by cases h), literalAt_reads ho⟩
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨v, -, c, hc, h⟩ := h
    split at h
    case isFalse => cases h
    obtain ⟨o', ho, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact ⟨fun _ h => (by cases h; exact textAt_reads hc), literalAt_reads ho⟩

theorem serviceAt_parts {ts : List Token} {f : Nat} {e : Entry} (h : serviceAt ts f = some e) :
    ∃ p r q d v s, packageName ts = some p ∧ textAt ts (f + 1) = some r ∧
      textAt ts (q + 3) = some d ∧ literalAt ts (v + 8) = some s ∧ e = .service p r d s := by
  simp only [serviceAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, r, hr, q, -, d, hd, v, -, h⟩ := h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨p, r, q, d, v, s, hp, hr, hd, hs, rfl⟩
  · cases h

theorem entryAt_cases {ts : List Token} {f : Nat} {e : Entry} (h : entryAt ts f = some e) :
    methodAt ts f = some e ∨ serviceAt ts f = some e := by
  unfold entryAt at h
  split at h
  · exact .inl h
  · split at h
    · exact .inr h
    · cases h

/-- Every field reads in the file. -/
theorem states_read {s : String} {e : Entry} (h : States s.toList e) :
    Mitos.FieldsRead s e.observation := by
  obtain ⟨f, -, h⟩ := h
  intro x hx
  rcases entryAt_cases h with h | h
  · obtain ⟨p, n, c, r, m, hp, hc, hr, hm, ⟨k, o, ho, rfl⟩ | rfl⟩ := methodAt_parts h
    · obtain ⟨hk, hw⟩ := operation_reads ho
      cases k with
      | none =>
        simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact field_read _ (textAt_reads (packageName_text hp))
        · exact field_read _ (textAt_reads hc)
        · exact field_read _ (textAt_reads hr)
        · exact field_read _ (textAt_reads hm)
        · exact field_read _ hw
      | some k =>
        simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact field_read _ (textAt_reads (packageName_text hp))
        · exact field_read _ (textAt_reads hc)
        · exact field_read _ (textAt_reads hr)
        · exact field_read _ (textAt_reads hm)
        · exact field_read _ (hk k rfl)
        · exact field_read _ hw
    · simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact field_read _ (textAt_reads (packageName_text hp))
      · exact field_read _ (textAt_reads hc)
      · exact field_read _ (textAt_reads hr)
      · exact field_read _ (textAt_reads hm)
  · obtain ⟨p, r, q, d, v, n, hp, hr, hd, hn, rfl⟩ := serviceAt_parts h
    simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact field_read _ (textAt_reads (packageName_text hp))
    · exact field_read _ (textAt_reads hr)
    · exact field_read _ (textAt_reads hd)
    · exact field_read _ (literalAt_reads hn)

/-- Where the site of an entry stands: six tokens after a method's `func`, one after a `Register`
function's. -/
def Entry.siteOffset : Entry → Nat
  | .service .. => 1
  | _ => 6

theorem entryAt_site {ts : List Token} {f : Nat} {e : Entry} (h : entryAt ts f = some e) :
    textAt ts (f + e.siteOffset) = some e.site := by
  rcases entryAt_cases h with h | h
  · obtain ⟨p, n, c, r, m, -, -, -, hm, ⟨k, o, -, rfl⟩ | rfl⟩ := methodAt_parts h <;> exact hm
  · obtain ⟨p, r, q, d, v, n, -, hr, -, -, rfl⟩ := serviceAt_parts h
    exact hr

theorem siteOffset_type {a b : Entry} (h : a.observation.type = b.observation.type) :
    a.siteOffset = b.siteOffset := by
  rcases a with ⟨_, _, _, _, _ | _, _⟩ | _ | _ <;> rcases b with ⟨_, _, _, _, _ | _, _⟩ | _ | _ <;>
    first | rfl | exact absurd h (by simp [Entry.observation])

/-- The start of a site belongs to one entry of a type. -/
theorem states_unique {s : List Char} {a b : Entry} (ha : States s a) (hb : States s b)
    (ht : a.observation.type = b.observation.type) (h : a.site.1 = b.site.1) : a = b := by
  obtain ⟨f, -, ha⟩ := ha
  obtain ⟨g, -, hb⟩ := hb
  have hfg := textAt_index (entryAt_site ha) (entryAt_site hb) h
  rw [siteOffset_type ht] at hfg
  cases Nat.add_right_cancel hfg
  exact Option.some.inj (ha.symm.trans hb)

/-- All observations of a file share its package. -/
theorem states_package {s : List Char} {e : Entry} (h : States s e) :
    e.observation.field? "package" = (packageName (tokens s)).map (field "package") := by
  obtain ⟨f, -, h⟩ := h
  rcases entryAt_cases h with h | h
  · obtain ⟨p, n, c, r, m, hp, -, -, -, ⟨k, o, -, rfl⟩ | rfl⟩ := methodAt_parts h
    · rw [hp]; cases k <;> rfl
    · rw [hp]; rfl
  · obtain ⟨p, r, q, d, v, n, hp, -, -, -, rfl⟩ := serviceAt_parts h
    rw [hp]; rfl

/-- A golden file is exact when its observations are those of `es`, the entries at its positions. -/
theorem exact_of_entries {g : Mitos.GoldenFile} (es : List Entry)
    (hf : g.observations = es.map Entry.observation)
    (h : (List.range (tokens g.file.toList).length).filterMap (entryAt (tokens g.file.toList)) = es) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  rw [hf, ← h]
  simp only [model, States, List.mem_map, List.mem_filterMap, List.mem_range, eq_comm]

end Models.GoGrpcStub
