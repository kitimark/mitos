module

public import Mitos.Core
public import Models.GoFiles
public import Models.GoPattern

@[expose] public section

/-!
# The ProtoRpc model

A `.proto` file declares the methods of a gRPC service. Each `rpc M (` directly in the body of a
top-level `service S {` is one `proto.rpc`, with the file's `package` when it has one. Its key is the
name that a call sends, `/package.S/M`, or `/S/M` without a package.

A `proto.rpc-gap` is an `rpc` whose package the model cannot give: the clause is there twice, or its
name has a space or a comment inside. Without the gap, the key would silently leave the package out.

The model reads the file through `GoLex`. Comments, identifiers, punctuation and strings in double
quotes have the same form in both languages, and a proto string in single quotes is a Go rune to the
lexer: one token, which hides what it holds. `GoLex` also skips a vertical tab and a form feed, which
are whitespace only in a `.proto` file.

One form differs. The value of an option may be a message in text format, where `#` starts a comment.
The lexer reads that comment as code, so a bracket or a backquote in it can hide the methods that
follow, and text in it can be read as a method.

The path policy is that of the Go files, so a file under `vendor/` is left out and one under `test/` is
a test. The model promises nothing on a file that `protoc` rejects.
-/

namespace Models.ProtoRpc

open Models.GoLex Models.GoPattern

/-- A `.proto` file, in the class the Go file policy gives its path. -/
def classify (path : String) : Mitos.FileClass :=
  if ".proto".toList.isSuffixOf path.toList then GoFiles.policy path else .other

theorem classify_cases :
    ["health.proto", "api/v1/health.proto", "examples/x.proto", "test/x.proto",
      "vendor/a/x.proto", "testdata/x.proto", ".x/x.proto", "x.pb.go", "x.proto.md",
      "proto"].map classify =
    [.read .source, .read .source, .read .example, .read .test, .excluded .vendored,
      .excluded .testdata, .excluded .ignored, .other, .other, .other] := by
  decide

/-- Every `.proto` path is read or its exclusion is named. -/
theorem classify_eq_other_iff {path : String} :
    classify path = .other ↔ ".proto".toList.isSuffixOf path.toList = false := by
  unfold classify
  cases ".proto".toList.isSuffixOf path.toList
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true, GoFiles.policy_ne_other, Bool.true_eq_false]

/-- A declared method: its package, when the file has one, its service and its name. -/
inductive Entry where
  | rpc (package : Option Stretch) (service method : Stretch)
  | gap (method : Stretch)
  deriving DecidableEq

/-- How many brackets are open before position `i`. A bracket that closes nothing counts for none. -/
def depth (ts : List Token) (i : Nat) : Nat :=
  (ts.take i).foldl (fun d t =>
    if t.isPunct '(' || t.isPunct '[' || t.isPunct '{' then d + 1
    else if t.isPunct ')' || t.isPunct ']' || t.isPunct '}' then d - 1
    else d) 0

/-- `a.b.c;` with nothing between its tokens: its text, from the start of `a`. -/
def dotted : List Token → Option Stretch
  | t :: d :: rest =>
    if t.kind == .ident then
      if d.isPunct ';' then some (t.start, t.text)
      else if d.isPunct '.' && d.start == t.start + String.utf8Len t.text then
        (dotted rest).bind fun p =>
          if p.1 == d.start + 1 then some (t.start, t.text ++ '.' :: p.2) else none
      else none
    else none
  | _ => none

/-- A `package` clause at `i`. -/
def clause (ts : List Token) (i : Nat) : Bool :=
  At ts i [.word "package", .ident] && depth ts i == 0

/-- The file's package: `some none` when it names none, and `none` when the model cannot tell. -/
def package? (ts : List Token) : Option (Option Stretch) :=
  if (List.range ts.length).any (clause ts) then
    ((one ts (clause ts)).bind fun i => dotted (ts.drop (i + 1))).map some
  else some none

/-- `service S {` stands at `s`, at the top level, and `q` is directly in its body. -/
def holds (ts : List Token) (q s : Nat) : Bool :=
  At ts s [.word "service", .ident, .punct '{'] && decide (s < q) && depth ts s == 0 &&
    depth ts q == 1 && (List.range q).all fun k => decide (k < s + 3) || decide (1 ≤ depth ts k)

/-- What the file states at the `rpc` at `q`. -/
def entryAt (ts : List Token) (q : Nat) : Option Entry :=
  if At ts q [.word "rpc", .ident, .punct '('] then do
    let s ← one ts (holds ts q)
    let v ← textAt ts (s + 1)
    let m ← textAt ts (q + 1)
    match package? ts with
    | some p => some (.rpc p v m)
    | none => some (.gap m)
  else none

def Entry.observation : Entry → Mitos.Observation
  | .rpc none s m => { type := "proto.rpc", fields := [field "service" s, field "method" m] }
  | .rpc (some p) s m =>
    { type := "proto.rpc", fields := [field "package" p, field "service" s, field "method" m] }
  | .gap m => { type := "proto.rpc-gap", fields := [field "method" m] }

def types : List Mitos.ObsType :=
  [{ name := "proto.rpc", scope := .runtime, site := "method"
     shapes := [
       { fields := ["package", "service", "method"]
         key := some { kind := "grpc-method", parts := [.lit "/", .field "package", .lit ".",
           .field "service", .lit "/", .field "method"] } },
       { fields := ["service", "method"]
         key := some { kind := "grpc-method", parts := [.lit "/", .field "service", .lit "/",
           .field "method"] } }] },
   { name := "proto.rpc-gap", scope := .runtime, site := "method", gap := true
     shapes := [{ fields := ["method"], key := none }] }]

/-- `e` is what the file `s` states at one of its `rpc`s. -/
def States (s : List Char) (e : Entry) : Prop :=
  ∃ q < (tokens s).length, entryAt (tokens s) q = some e

def model : Mitos.Model where
  types := types
  Holds s o := ∃ e, States s.toList e ∧ o = e.observation

theorem conforms (e : Entry) : Mitos.Conforms types e.observation := by
  rcases e with ⟨_ | _, _, _⟩ | _ <;> rfl

/-- The method's name. -/
def Entry.site : Entry → Stretch
  | .rpc _ _ m | .gap m => m

theorem site_observation (e : Entry) :
    Mitos.site? types e.observation = some ⟨e.site.1, String.utf8Len e.site.2⟩ := by
  rcases e with ⟨_ | _, _, _⟩ | _ <;> rfl

theorem dotted_reads {s : List Char} : ∀ {ts : List Token} {p : Stretch},
    (∀ t ∈ ts, t ∈ tokens s) → dotted ts = some p → Reads s p
  | t :: d :: rest, p, ht, h => by
    obtain ⟨pre, post, hs, ho⟩ := mem_tokens_anchor (ht t (by simp))
    have first : Reads s (t.start, t.text) := ⟨pre, post, hs, ho.symm⟩
    unfold dotted at h
    split at h
    case isFalse => cases h
    split at h
    · cases h
      exact first
    split at h
    case isFalse => cases h
    rename_i hd
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> cases h
    rename_i hstart
    simp only [Bool.and_eq_true, beq_iff_eq, Token.isPunct] at hd hstart
    obtain ⟨⟨-, hdot⟩, hd⟩ := hd
    obtain ⟨pre', post', hs', ho'⟩ := mem_tokens_anchor (ht d (by simp))
    have dot : Reads s (t.start + String.utf8Len t.text, ['.']) :=
      ⟨pre', post', by rw [← hdot]; exact hs', by rw [← hd]; exact ho'.symm⟩
    have rest := dotted_reads (fun u hu => ht u (by simp [hu])) hq
    rw [show t.text ++ '.' :: q.2 = t.text ++ ['.'] ++ q.2 by simp]
    refine (first.append dot).append ?_
    have : t.start + String.utf8Len (t.text ++ ['.']) = q.1 := by
      rw [hstart, hd, String.utf8Len_append]
      simp [Nat.add_assoc]
      decide
    rw [this]
    exact rest
  | [], _, _, h => by simp [dotted] at h
  | [_], _, _, h => by simp [dotted] at h

theorem package?_reads {s : List Char} {p : Stretch} (h : package? (tokens s) = some (some p)) :
    Reads s p := by
  unfold package? at h
  split at h
  · obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨i, -, hq⟩ := Option.bind_eq_some_iff.1 hq
    exact dotted_reads (fun t => List.mem_of_mem_drop) hq
  · cases h

/-- The parts of an entry, and where each stands. -/
theorem entryAt_parts {ts : List Token} {q : Nat} {e : Entry} (h : entryAt ts q = some e) :
    ∃ s v m, textAt ts (s + 1) = some v ∧ textAt ts (q + 1) = some m ∧
      ((∃ p, package? ts = some p ∧ e = .rpc p v m) ∨ package? ts = none ∧ e = .gap m) := by
  unfold entryAt at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s, -, v, hv, m, hm, h⟩ := h
    refine ⟨s, v, m, hv, hm, ?_⟩
    split at h <;> cases h
    · exact .inl ⟨_, by assumption, rfl⟩
    · exact .inr ⟨by assumption, rfl⟩
  · cases h

/-- Every field reads in the file. -/
theorem states_read {s : String} {e : Entry} (h : States s.toList e) :
    Mitos.FieldsRead s e.observation := by
  obtain ⟨q, -, h⟩ := h
  intro x hx
  obtain ⟨_, v, m, hv, hm, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ := entryAt_parts h
  · cases p with
    | none =>
      simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact field_read _ (textAt_reads hv)
      · exact field_read _ (textAt_reads hm)
    | some p =>
      simp only [Entry.observation, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact field_read _ (package?_reads hp)
      · exact field_read _ (textAt_reads hv)
      · exact field_read _ (textAt_reads hm)
  · cases List.mem_singleton.1 hx
    exact field_read _ (textAt_reads hm)

theorem entryAt_site {ts : List Token} {q : Nat} {e : Entry} (h : entryAt ts q = some e) :
    textAt ts (q + 1) = some e.site := by
  obtain ⟨_, v, m, -, hm, ⟨p, -, rfl⟩ | ⟨-, rfl⟩⟩ := entryAt_parts h <;> exact hm

/-- The start of a method's name belongs to one entry. -/
theorem states_unique {s : List Char} {a b : Entry} (ha : States s a) (hb : States s b)
    (h : a.site.1 = b.site.1) : a = b := by
  obtain ⟨f, -, ha⟩ := ha
  obtain ⟨g, -, hb⟩ := hb
  cases Nat.add_right_cancel (textAt_index (entryAt_site ha) (entryAt_site hb) h)
  exact Option.some.inj (ha.symm.trans hb)

/-- All `proto.rpc`s of a file share its package. -/
theorem states_package {s : List Char} {e : Entry} (h : States s e)
    (ht : e.observation.type = "proto.rpc") :
    e.observation.field? "package" = (package? (tokens s)).join.map (field "package") := by
  obtain ⟨q, -, h⟩ := h
  obtain ⟨_, v, m, -, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ := entryAt_parts h
  · rw [hp]; cases p <;> rfl
  · exact absurd ht (by simp [Entry.observation])

/-- A golden file is exact when its observations are those of `es`, the entries at its positions. -/
theorem exact_of_entries {g : Mitos.GoldenFile} (es : List Entry)
    (hf : g.observations = es.map Entry.observation)
    (h : (List.range (tokens g.file.toList).length).filterMap (entryAt (tokens g.file.toList)) = es) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  rw [hf, ← h]
  simp only [model, States, List.mem_map, List.mem_filterMap, List.mem_range, eq_comm]

end Models.ProtoRpc
