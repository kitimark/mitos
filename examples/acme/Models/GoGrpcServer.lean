module

public import Mitos.Core
public import Models.GoFiles
public import Models.GoScope

@[expose] public section

/-!
# The GoGrpcServer model

A Go file serves a gRPC service when it calls the service's generated function,
`q.RegisterSServer(s, h)`. The model reads that call, the type of the handler `h` when the file
shows it, and the methods that a handler may have. It does not know whether the function is generated
code, which service it serves, or whether the call runs.

- `grpc.registration`: a call of `Register…Server`. `package` is `q`, which the file declares as nothing
  but an import. When no import of the file has that name, another file of the package declares `q`, and
  whoever uses the fact must look. A call with no qualifier has no `package`. Its function is one of the
  file's package, or of a package that the file imports with a dot.
- `grpc.registration-gap`: such a call through anything else, or through a name that the file may give
  to a variable, a `Register…Server` that is not called or has space before its `(`, for which nothing
  is said of a handler, and `x.RegisterService`, which registers a service without its generated
  function. The last is no gap when it has no argument, or in a method `RegisterService` that passes on its own first parameter,
  because the calls of that method are read where they stand.
- `grpc.handler`: the type `T` or `p.T` of the second and last argument of the call at `register`. `p`
  is like `q`, and `T` is like a function with no qualifier. The argument
  is `T{…}`, `&T{…}`, a variable set to one of these in the same block, or the receiver of the method
  that holds the call.
- `grpc.handler-gap`: a call of `Register…Server` with other arguments, or with a variable that may have
  another value or meaning at the call.
- `go.method`: a method whose name starts with an ASCII capital and whose last result is `error`, as
  every method of a gRPC service is. The receiver is `T` or `*T`, with or without a name. A method of a
  generic type is not read, nor one with more in the brackets of its receiver, such as `(T,)`, or a comma
  and a line end after it.

A method that a handler gets from an embedded type is not reported for the handler. Whoever finds no
`go.method` of a type must not take that for an answer.

A `.pb.go` file is not read. It declares the `Register` functions, and `GoGrpcStub` reads it. A
`Register…Server` in a method set, `type R interface { RegisterSServer(…) }`, is no call.
-/

namespace Models.GoGrpcServer

open Models.GoLex Models.GoPattern Models.GoScope

/-- A `.go` file that is not `.pb.go`, in the class the Go file policy gives its path. -/
def classify (path : String) : Mitos.FileClass :=
  if ".go".toList.isSuffixOf path.toList && !".pb.go".toList.isSuffixOf path.toList then
    GoFiles.policy path
  else .other

theorem classify_cases :
    ["main.go", "server/embed/serve.go", "x_test.go", "examples/x.go", "test/x.go", "x.pb.gw.go",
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

/-- What a file states at one name. -/
inductive Entry where
  | registration (package : Option Stretch) (register : Stretch)
  | registrationGap (register : Stretch)
  | handler (register : Stretch) (package : Option Stretch) (type : Stretch)
  | handlerGap (register : Stretch)
  | method (package type method : Stretch)
  deriving DecidableEq

/-- `Register…Server(` at `r`, not declared there. -/
def registers (ts : List Token) (r : Nat) : Bool :=
  named ts r "Register" "Server" && called ts r && !declared ts r

/-- `q.` stands before `r`, for an imported package `q`. -/
def qualified (ts : List Token) (r : Nat) : Bool :=
  2 ≤ r && At ts (r - 2) [.ident, .punct '.'] && !After ts (r - 2) (.punct '.') && imported ts (r - 2)

/-- `X(` at `j` may declare `X` with its type in brackets, as in `var X(T)` or `func f(a A, X(T))`. -/
def mayDeclare (ts : List Token) (j : Nat) : Bool :=
  After ts j (.word "var") || After ts j (.word "type") || After ts j (.word "const") ||
    After ts j (.punct '(') || After ts j (.punct ',') || inGroup ts "var" '(' j ||
    inGroup ts "type" '(' j || inGroup ts "const" '(' j || inGroup ts "struct" '{' j

/-- The file gives the name at `r`, which has no qualifier, to no variable. Everywhere it is called or
declared as a function, or it is the last argument of a call. -/
def ofFunction (ts : List Token) (r : Nat) : Bool :=
  allFrom (fun j => !same ts r j || After ts j (.punct '.') || (called ts j && !mayDeclare ts j) ||
    At ts (j + 1) [.punct ')']) 0 ts.length

/-- `r` stands in the body of a method `RegisterService(d D, …)` and passes on that same `d`, which the
method only reads. -/
def forwards (ts : List Token) (r : Nat) : Bool :=
  someFrom (fun j => At ts j [.word "RegisterService", .punct '(', .ident] &&
    After ts j (.punct ')') && outside ts j && At ts (r + 1) [.punct '(', .ident, .punct ','] &&
    same ts (j + 2) (r + 2) && inBody ts j r &&
    allFrom (fun k => !same ts (j + 2) k || reads ts k || !inBody ts j k ||
      (After ts k (.punct '(') && After ts (k - 1) (.word "RegisterService"))) (j + 3) ts.length) 0 r

/-- A use of a register function that is not a call of it, or a registration without one. A call with
no argument registers nothing. -/
def loose (ts : List Token) (r : Nat) : Bool :=
  (named ts r "Register" "Server" && !called ts r && !declared ts r) ||
    (At ts r [.word "RegisterService"] && After ts r (.punct '.') &&
      !At ts (r + 1) [.punct '(', .punct ')'] && !forwards ts r)

def registrationAt (ts : List Token) (r : Nat) : Option Entry :=
  if registers ts r then
    if After ts r (.punct '.') then
      if qualified ts r then
        (textAt ts (r - 2)).bind fun q => (textAt ts r).map (.registration (some q))
      else (textAt ts r).map .registrationGap
    else if ofFunction ts r then (textAt ts r).map (.registration none)
    else (textAt ts r).map .registrationGap
  else if loose ts r then (textAt ts r).map .registrationGap
  else none

/-- `type (` or `type T` inside a function at `j` declares the name at `t`. -/
def declaresLocally (ts : List Token) (t j : Nat) : Bool :=
  At ts j [.word "type"] && !outside ts j &&
    (same ts t (j + 1) || (At ts (j + 1) [.punct '('] &&
      (close ts (j + 2)).any fun z => someFrom (same ts t) (j + 2) z))

/-- `func (g *G[T])` or `func (g *G[K, T])`: the name at `j` is the last type parameter of a receiver. -/
def ofReceiver (ts : List Token) (j : Nat) : Bool :=
  At ts (j + 1) [.punct ']'] && someFrom (fun k =>
    At ts k [.word "func", .punct '('] && outside ts k && (close ts (k + 2)).any (j < ·)) 0 j

/-- The name at `j` may be a type parameter: `[T any`, `[K, T any` or `[K any, T any`. -/
def mayBeParameter (ts : List Token) (j : Nat) : Bool :=
  (After ts j (.punct '[') && !At ts (j + 1) [.punct ']'] && !At ts (j + 1) [.punct '.']) ||
    (After ts j (.punct ',') && (At ts (j + 1) [.ident] || At ts (j + 1) [.punct ','] ||
      At ts (j + 1) [.punct '~'] || At ts (j + 1) [.punct '*'] || At ts (j + 1) [.punct '['] ||
      At ts (j + 1) [.punct '('] || At ts (j + 1) [.punct '<'])) || ofReceiver ts j

/-- The name at `t` is no type of a function and no type parameter, so it is a type of the package, or of
one that the file imports with a dot. -/
def ofPackage (ts : List Token) (t : Nat) : Bool :=
  allFrom (fun j => !declaresLocally ts t j && !(same ts t j && mayBeParameter ts j)) 0 ts.length

/-- `T{…}`, `&T{…}`, `q.T{…}` or `&q.T{…}` at `p`, with `T` at `t`. The value is the position of the
closing brace. -/
def literal (ts : List Token) (p t : Nat) : Option Nat :=
  let a := if At ts p [.punct '&'] then p + 1 else p
  if ((t == a && ofPackage ts t) ||
        (t == a + 2 && At ts a [.ident, .punct '.'] && imported ts a)) &&
      At ts t [.ident, .punct '{'] && touches ts t
    then close ts (t + 2)
  else none

/-- The argument that ends at `z` is the last of its call. -/
def isLast (ts : List Token) (z : Nat) : Bool :=
  At ts (z + 1) [.punct ')'] || At ts (z + 1) [.punct ',', .punct ')']

/-- `x := T{…}`, in any form of `literal`, is a statement at `v` whose block still holds `b`. In Go a
word cannot follow a value on its line, so the literal is the whole value when a word follows it. -/
def setTo (ts : List Token) (x b v t : Nat) : Bool :=
  same ts x v && At ts (v + 1) [.punct ':', .punct '='] && !inHeader ts v &&
    ((literal ts (v + 3) t).any fun z => decide (z < b) &&
      At ts (z + 1) [.ident] &&
      (close ts (z + 1)).any (b < ·) && kept ts x (z + 1) b)

/-- `func (x *T) F(` or `func (x T) F(`, with `x` at `v` and `T` at `t`, is the function that holds
`b`. -/
def receives (ts : List Token) (x b v t : Nat) : Bool :=
  2 ≤ v && same ts x v && At ts (v - 2) [.word "func", .punct '('] && outside ts (v - 2) &&
    (t == v + 1 || (t == v + 2 && At ts (v + 1) [.punct '*'])) &&
    At ts t [.ident, .punct ')', .ident, .punct '('] && kept ts x (v + 1) b &&
    inBody ts v b

/-- The type at `t` is that of the second argument of the call at `r`. -/
def handles (ts : List Token) (r t : Nat) : Bool :=
  (argument ts (r + 2) 1).any fun a => (literal ts a t).any (isLast ts) ||
    (isLast ts a &&
      someFrom (fun v => setTo ts a a v t || receives ts a a v t) 0 a)

def handlerAt (ts : List Token) (r : Nat) : Option Entry :=
  if registers ts r then
    match one ts (handles ts r) with
    | some t =>
      (textAt ts r).bind fun n => (textAt ts t).map
        (.handler n (if After ts t (.punct '.') then textAt ts (t - 2) else none))
    | none => (textAt ts r).map .handlerGap
  else none

/-- The name at `i` starts with an ASCII capital. -/
def exported (ts : List Token) (i : Nat) : Bool := ts[i]?.any fun t => t.text.head?.any Char.isUpper

/-- `func (x *T)`, `func (x T)`, `func (*T)` or `func (T)`, with `T` at `t`. -/
def receiver (ts : List Token) (t : Nat) : Bool :=
  (4 ≤ t && At ts (t - 4) [.word "func", .punct '(', .ident, .punct '*', .ident, .punct ')']) ||
    (3 ≤ t && At ts (t - 3) [.word "func", .punct '(', .ident, .ident, .punct ')']) ||
    (3 ≤ t && At ts (t - 3) [.word "func", .punct '(', .punct '*', .ident, .punct ')']) ||
    (2 ≤ t && At ts (t - 2) [.word "func", .punct '(', .ident, .punct ')'])

/-- A result starts at `i`: a bracket or a comma stands before it. -/
def startsResult (ts : List Token) (i : Nat) : Bool := After ts i (.punct '(') || After ts i (.punct ',')

/-- The result that ends before `z` is `error` or `err error`, and not `[]error` or `chan error`. -/
def isError (ts : List Token) (z : Nat) : Bool :=
  After ts z (.word "error") && (startsResult ts (z - 1) ||
    (After ts (z - 1) .ident && !After ts (z - 1) (.word "chan") && startsResult ts (z - 2)))

/-- The results after the parameters that end at `e` are `error` or `(…, error)`. -/
def failsLast (ts : List Token) (e : Nat) : Bool :=
  At ts (e + 1) [.word "error"] || (At ts (e + 1) [.punct '('] && (close ts (e + 2)).any fun z =>
    isError ts z || (After ts z (.punct ',') && isError ts (z - 1)))

def methodAt (ts : List Token) (m : Nat) : Option Entry :=
  if 2 ≤ m && receiver ts (m - 2) && At ts m [.ident, .punct '('] && exported ts m &&
      (close ts (m + 2)).any (failsLast ts) then
    (packageName ts).bind fun p => (textAt ts (m - 2)).bind fun t => (textAt ts m).map (.method p t)
  else none

/-- What the file states at the name at `i`. -/
def entriesAt (ts : List Token) (i : Nat) : List Entry :=
  (registrationAt ts i).toList ++ (handlerAt ts i).toList ++ (methodAt ts i).toList

def Entry.observation : Entry → Mitos.Observation
  | .registration none r => { type := "grpc.registration", fields := [field "register" r] }
  | .registration (some q) r =>
    { type := "grpc.registration", fields := [field "package" q, field "register" r] }
  | .registrationGap r => { type := "grpc.registration-gap", fields := [field "register" r] }
  | .handler r none t =>
    { type := "grpc.handler", fields := [field "register" r, field "type" t] }
  | .handler r (some q) t =>
    { type := "grpc.handler"
      fields := [field "register" r, field "package" q, field "type" t] }
  | .handlerGap r => { type := "grpc.handler-gap", fields := [field "register" r] }
  | .method p t m =>
    { type := "go.method", fields := [field "package" p, field "type" t, field "method" m] }

/-- No type has a key: the file does not say which service a call registers. -/
def types : List Mitos.ObsType :=
  [{ name := "grpc.registration", scope := .runtime, site := "register"
     shapes := [{ fields := ["package", "register"], key := none },
       { fields := ["register"], key := none }] },
   { name := "grpc.registration-gap", scope := .runtime, site := "register", gap := true
     shapes := [{ fields := ["register"], key := none }] },
   { name := "grpc.handler", scope := .runtime, site := "register"
     shapes := [{ fields := ["register", "type"], key := none },
       { fields := ["register", "package", "type"], key := none }] },
   { name := "grpc.handler-gap", scope := .runtime, site := "register", gap := true
     shapes := [{ fields := ["register"], key := none }] },
   { name := "go.method", scope := .runtime, site := "method"
     shapes := [{ fields := ["package", "type", "method"], key := none }] }]

/-- `e` is what the file `s` states at one of its names. -/
def States (s : List Char) (e : Entry) : Prop :=
  ∃ i < (tokens s).length, e ∈ entriesAt (tokens s) i

def model : Mitos.Model where
  types := types
  Holds s o := ∃ e, States s.toList e ∧ o = e.observation

theorem conforms (e : Entry) : Mitos.Conforms types e.observation := by
  rcases e with ⟨_ | _, _⟩ | _ | ⟨_, _ | _, _⟩ | _ | _ <;> rfl

def Entry.site : Entry → Stretch
  | .registration _ r | .registrationGap r | .handler r _ _ | .handlerGap r => r
  | .method _ _ m => m

theorem site_observation (e : Entry) :
    Mitos.site? types e.observation = some ⟨e.site.1, String.utf8Len e.site.2⟩ := by
  rcases e with ⟨_ | _, _⟩ | _ | ⟨_, _ | _, _⟩ | _ | _ <;> rfl

def Entry.typeName : Entry → String
  | .registration .. => "grpc.registration"
  | .registrationGap _ => "grpc.registration-gap"
  | .handler .. => "grpc.handler"
  | .handlerGap _ => "grpc.handler-gap"
  | .method .. => "go.method"

theorem observation_type (e : Entry) : e.observation.type = e.typeName := by
  rcases e with ⟨_ | _, _⟩ | _ | ⟨_, _ | _, _⟩ | _ | _ <;> rfl

theorem mem_entriesAt {ts : List Token} {i : Nat} {e : Entry} :
    e ∈ entriesAt ts i ↔
      registrationAt ts i = some e ∨ handlerAt ts i = some e ∨ methodAt ts i = some e := by
  simp [entriesAt]

theorem registrationAt_parts {ts : List Token} {r : Nat} {e : Entry}
    (h : registrationAt ts r = some e) :
    ∃ n, textAt ts r = some n ∧
      (e = .registrationGap n ∨ ∃ q, e = .registration q n ∧ ∀ x ∈ q, textAt ts (r - 2) = some x) := by
  unfold registrationAt at h
  repeat' split at h
  · obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨n, hn, .inr ⟨some q, rfl, fun _ hx => by cases hx; exact hq⟩⟩
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨n, hn, .inl rfl⟩
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨n, hn, .inr ⟨none, rfl, fun _ hx => by cases hx⟩⟩
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨n, hn, .inl rfl⟩
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨n, hn, .inl rfl⟩
  · cases h

theorem handlerAt_parts {ts : List Token} {r : Nat} {e : Entry} (h : handlerAt ts r = some e) :
    ∃ n, textAt ts r = some n ∧ (e = .handlerGap n ∨ ∃ q t k, one ts (handles ts r) = some k ∧
      textAt ts k = some t ∧ e = .handler n q t ∧ ∀ x ∈ q, textAt ts (k - 2) = some x) := by
  unfold handlerAt at h
  split at h
  case isFalse => cases h
  split at h
  · rename_i k hk
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨n, hn, .inr ⟨_, t, k, hk, ht, rfl, fun x hx => ?_⟩⟩
    split at hx
    · exact hx
    · cases hx
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨n, hn, .inl rfl⟩

theorem methodAt_parts {ts : List Token} {m : Nat} {e : Entry} (h : methodAt ts m = some e) :
    ∃ p t n, packageName ts = some p ∧ textAt ts (m - 2) = some t ∧ textAt ts m = some n ∧
      e = .method p t n := by
  unfold methodAt at h
  split at h
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨p, t, n, hp, ht, hn, rfl⟩
  · cases h

/-- The site of each entry is the name at its position. -/
theorem entriesAt_site {ts : List Token} {i : Nat} {e : Entry} (h : e ∈ entriesAt ts i) :
    textAt ts i = some e.site := by
  rcases mem_entriesAt.1 h with h | h | h
  · obtain ⟨n, hn, rfl | ⟨q, rfl, -⟩⟩ := registrationAt_parts h <;> exact hn
  · obtain ⟨n, hn, rfl | ⟨q, t, k, -, -, rfl, -⟩⟩ := handlerAt_parts h <;> exact hn
  · obtain ⟨p, t, n, -, -, hn, rfl⟩ := methodAt_parts h
    exact hn

/-- Every field reads in the file. -/
theorem states_read {s : String} {e : Entry} (h : States s.toList e) :
    Mitos.FieldsRead s e.observation := by
  obtain ⟨i, -, h⟩ := h
  intro x hx
  rcases mem_entriesAt.1 h with h | h | h
  · obtain ⟨n, hn, rfl | ⟨_ | q, rfl, hq⟩⟩ := registrationAt_parts h <;>
      simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
    · subst hx; exact field_read _ (textAt_reads hn)
    · subst hx; exact field_read _ (textAt_reads hn)
    · rcases hx with rfl | rfl
      · exact field_read _ (textAt_reads (hq q rfl))
      · exact field_read _ (textAt_reads hn)
  · obtain ⟨n, hn, rfl | ⟨_ | q, t, k, -, ht, rfl, hq⟩⟩ := handlerAt_parts h <;>
      simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
    · subst hx; exact field_read _ (textAt_reads hn)
    · rcases hx with rfl | rfl
      · exact field_read _ (textAt_reads hn)
      · exact field_read _ (textAt_reads ht)
    · rcases hx with rfl | rfl | rfl
      · exact field_read _ (textAt_reads hn)
      · exact field_read _ (textAt_reads (hq q rfl))
      · exact field_read _ (textAt_reads ht)
  · obtain ⟨p, t, n, hp, ht, hn, rfl⟩ := methodAt_parts h
    simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact field_read _ (textAt_reads (packageName_text hp))
    · exact field_read _ (textAt_reads ht)
    · exact field_read _ (textAt_reads hn)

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
      | obtain ⟨_, -, rfl | ⟨_, rfl, -⟩⟩ := registrationAt_parts ha
      | obtain ⟨_, -, rfl | ⟨_, _, _, -, -, rfl, -⟩⟩ := handlerAt_parts ha
      | obtain ⟨_, _, _, -, -, -, rfl⟩ := methodAt_parts ha
  all_goals
    first
      | obtain ⟨_, -, rfl | ⟨_, rfl, -⟩⟩ := registrationAt_parts hb
      | obtain ⟨_, -, rfl | ⟨_, _, _, -, -, rfl, -⟩⟩ := handlerAt_parts hb
      | obtain ⟨_, _, _, -, -, -, rfl⟩ := methodAt_parts hb
  all_goals simp [observation_type, Entry.typeName] at ht

/-- A `Register…Server(` that is not declared there is never silent, and neither is its handler. -/
theorem registers_seen {ts : List Token} {r : Nat} {n : Stretch} (h : registers ts r = true)
    (hn : textAt ts r = some n) :
    (registrationAt ts r = some (.registrationGap n) ∨
        ∃ q, registrationAt ts r = some (.registration q n)) ∧
      (handlerAt ts r = some (.handlerGap n) ∨ ∃ q t, handlerAt ts r = some (.handler n q t)) := by
  constructor
  · simp only [registrationAt, h, ite_true, hn, Option.map_some]
    split
    · split
      · rename_i _ hq
        simp only [qualified, Bool.and_eq_true] at hq
        obtain ⟨q, hq⟩ := row_text hq.1.1.2
        exact .inr ⟨some q, by simp [hq]⟩
      · exact .inl rfl
    · split
      · exact .inr ⟨none, rfl⟩
      · exact .inl rfl
  · simp only [handlerAt, h, ite_true, hn, Option.map_some, Option.bind_some]
    split
    · rename_i t ht
      obtain ⟨u, hu⟩ : ∃ u, textAt ts t = some u :=
        ⟨_, by rw [textAt, List.getElem?_eq_getElem (one_eq_some_iff.1 ht).1]; rfl⟩
      exact .inr ⟨_, u, by simp [hu]; rfl⟩
    · exact .inl rfl
where
  /-- A row that is there has a token where it starts. -/
  row_text {ts : List Token} {i : Nat} {p : Pat} {ps : List Pat} (h : At ts i (p :: ps) = true) :
      ∃ q, textAt ts i = some q := by
    match hi : ts[i]? with
    | some t => exact ⟨(t.start, t.text), by simp [textAt, hi]⟩
    | none => simp [At, List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hi), Row] at h

/-- All `go.method` observations of a file share its package. -/
theorem states_package {s : List Char} {e : Entry} (h : States s e)
    (ht : e.observation.type = "go.method") :
    e.observation.field? "package" = (packageName (tokens s)).map (field "package") := by
  obtain ⟨i, -, h⟩ := h
  rcases mem_entriesAt.1 h with h | h | h
  · obtain ⟨_, -, rfl | ⟨_, rfl, -⟩⟩ := registrationAt_parts h <;>
      simp [observation_type, Entry.typeName] at ht
  · obtain ⟨_, -, rfl | ⟨_, _, _, -, -, rfl, -⟩⟩ := handlerAt_parts h <;>
      simp [observation_type, Entry.typeName] at ht
  · obtain ⟨p, t, n, hp, -, -, rfl⟩ := methodAt_parts h
    rw [hp]; rfl

/-- A golden file is exact when its observations are those of `es`, the entries at its positions. -/
theorem exact_of_entries {g : Mitos.GoldenFile} (es : List Entry)
    (hf : g.observations = es.map Entry.observation)
    (h : (List.range (tokens g.file.toList).length).flatMap (entriesAt (tokens g.file.toList)) = es) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  rw [hf, ← h]
  simp only [model, States, List.mem_map, List.mem_flatMap, List.mem_range, eq_comm]

end Models.GoGrpcServer
