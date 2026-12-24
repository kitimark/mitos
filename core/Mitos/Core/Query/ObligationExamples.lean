module

public import Mitos.Core.Query.Bound
public import Mitos.Core.Query.Injective
public import Mitos.Core.Query.SchemaExamples

public section

/-! What `Correct` refuses: JSON that is no response, and programs that lose or misread one. -/

namespace Mitos.Query

open JsonText (Denotes)

/-- `Correct` is these six statements. -/
theorem correct_iff {decode print parse} : Correct ⟨decode, print, parse⟩ ↔
    SchemaExact encode decode ∧ PrintExact print ∧ PrintValid print ∧ ParseExact parse ∧
      ParseRefuses parse ∧ BytesRoundTrip Response.Fits print (·.bind parse) :=
  ⟨fun h => ⟨h .schema_exact, h .print_exact, h .print_valid, h .parse_exact, h .parse_refuses,
    h .bytes_round_trip⟩, fun ⟨a, b, c, d, e, f⟩ o => by cases o <;> assumption⟩

/-- The statements leave no choice: two correct codecs are the same functions. -/
theorem Correct.unique {p q : Programs} (hp : Correct p) (hq : Correct q) : p = q := by
  have ext {α β : Type} {f g : α → Option β} (h : ∀ a b, f a = some b ↔ g a = some b) : f = g :=
    funext fun a => Option.ext (h a)
  obtain ⟨d, w, r⟩ := p
  obtain ⟨d', w', r'⟩ := q
  simp only [Programs.mk.injEq]
  exact ⟨ext fun j r => (hp .schema_exact j r).trans (hq .schema_exact j r).symm,
    ext fun r b => (hp .print_exact r b).trans (hq .print_exact r b).symm,
    ext fun b r => (hp .parse_exact b r).trans (hq .parse_exact b r).symm⟩

/-! ## What an exact decoder refuses, without a word on round trips -/

section Refusals

variable {decode : J → Option Response} (h : SchemaExact encode decode)
include h

theorem SchemaExact.refuses {j : J} (hj : ∀ r, encode r ≠ j) : decode j = none :=
  Option.eq_none_iff_forall_ne_some.2 fun r hr => hj r ((h j r).1 hr).2

/-- A reference that names nothing, a status that the evidence does not carry, and whatever else
`Ok` refuses. -/
theorem SchemaExact.refuses_ill_formed {r : Response} (hr : ¬ r.Ok) : decode (encode r) = none :=
  Option.eq_none_iff_forall_ne_some.2 fun s hs =>
    hr (encode_injective ((h _ s).1 hs).2 ▸ ((h _ s).1 hs).1)

theorem SchemaExact.refuses_version {v : J} (hv : v ≠ .num 1) (ms) :
    decode (.obj (("version", v) :: ms)) = none :=
  h.refuses fun r he => by cases r <;> simp [encode, version] at he <;> exact hv he.1.symm

/-- The names of a document are these two, in this order. So it has no unknown, repeated or missing
field, and never a result beside an error. -/
theorem SchemaExact.names {ms r} (hr : decode (.obj ms) = some r) :
    ms.map Prod.fst = ["version", "result"] ∨ ms.map Prod.fst = ["version", "error"] := by
  have he := ((h _ r).1 hr).2
  cases r <;> simp only [encode, JsonText.Value.obj.injEq] at he <;> subst he <;> simp

/-- The same for the fields of a result. -/
theorem SchemaExact.result_names {ms r}
    (hr : decode (.obj [("version", .num 1), ("result", .obj ms)]) = some r) :
    ms.map Prod.fst =
      ["request", "verification", "answer", "coverage", "evidence", "diagnostics"] := by
  have he := ((h _ r).1 hr).2
  cases r with
  | result r => simp [encode, jResult] at he; simp [← he.2]
  | error e => simp [encode] at he

end Refusals

/-- An error is never taken for a result. -/
theorem ParseExact.error {parse : ByteArray → Option Response} (h : ParseExact parse) (e : Failure)
    {b : ByteArray} (hb : Denotes (encode (.error e)) b) : parse b = some (.error e) :=
  (h b _).2 ⟨trivial, Response.error_fits e, hb⟩

/-- A text of a response that is not well formed is refused, and not read as another one, given that
a text has one value (`Mitos.Proofs.JsonText.denotes_unique`). -/
theorem ParseExact.refuses {parse : ByteArray → Option Response} (h : ParseExact parse)
    (unique : ∀ {v w b}, Denotes v b → Denotes w b → v = w) {j : J} {b : ByteArray}
    (hb : Denotes j b) (hj : ∀ r : Response, r.Ok → encode r ≠ j) : parse b = none :=
  Option.eq_none_iff_forall_ne_some.2 fun r hr =>
    have ⟨ho, _, hd⟩ := (h b r).1 hr
    hj r ho (unique hd hb)

/-! ## Wrong programs -/

namespace Examples

/-- A decoder that does not ask for `Ok`. -/
theorem trusting_not_exact {decode : J → Option Response}
    (h : ∀ r, decode (encode r) = some r) : ¬ SchemaExact encode decode := fun hx => by
  have hr : ¬ (Response.result (twoGaps [1, 0])).Ok := disorder_refused _ (by simp)
  exact nomatch (hx.refuses_ill_formed hr).symm.trans (h _)

/-- A decoder that takes any version. -/
theorem any_version_not_exact {decode : J → Option Response}
    (h : ∀ v ms, decode (.obj (("version", v) :: ms)) = decode (.obj (("version", .num 1) :: ms))) :
    ¬ SchemaExact encode decode := fun hx => by
  have h1 : decode (.obj (("version", .num 1) :: _)) = _ :=
    (hx _ (.error ⟨.invalidRequest, ""⟩)).2 ⟨trivial, rfl⟩
  rw [← h (.num 2), hx.refuses_version (by simp)] at h1
  cases h1

/-- A printer that prints nothing is valid, and not exact. -/
theorem silent_printer : PrintValid (fun _ => none) ∧ ¬ PrintExact (fun _ => none) :=
  ⟨nofun, fun h => nomatch (h (.error ⟨.invalidRequest, ""⟩) _).2 ⟨Response.error_fits _, rfl⟩⟩

/-- A parser that reads nothing refuses all it should, and does not bring a response back. -/
theorem silent_parser {print : Response → Option ByteArray} :
    ParseRefuses (fun _ : ByteArray => none) ∧
      ¬ BytesRoundTrip Response.Fits print (·.bind fun _ => none) :=
  ⟨nofun, fun h => by
    have := h (.error ⟨.invalidRequest, ""⟩) trivial (Response.error_fits _)
    cases hp : print (.error ⟨.invalidRequest, ""⟩) <;> simp [hp] at this⟩

/-- A printer that writes a response with a number above the bound. -/
theorem boundless_printer {print : Response → Option ByteArray} {b : ByteArray}
    (h : print (.result { providers with coverage := ⟨maxNumber + 1, 0, []⟩ }) = some b) :
    ¬ PrintExact print := fun hx =>
  absurd ((hx _ b).1 h).1 (by decide +kernel)

/-- A printer that writes the text of another response. A parser with the same mistake would bring
the first one back, so no round trip refuses this. -/
theorem swapped_printer {print : Response → Option ByteArray}
    (unique : ∀ {v w b}, Denotes v b → Denotes w b → v = w) {r s : Response} {b : ByteArray}
    (hb : print r = some b) (hd : Denotes (encode s) b) (hne : r ≠ s) : ¬ PrintValid print :=
  fun hv => hne (encode_injective (unique (hv r b hb) hd))

/-- `trace` without the second support of `north`, and with all the evidence still there. -/
def lostWitness : Result := { oneSupport with evidence := trace.evidence }

/-- A printer that leaves out one of two supports, though the answer stays the same. -/
theorem dropping_printer {print : Response → Option ByteArray}
    (unique : ∀ {v w b}, Denotes v b → Denotes w b → v = w) {b : ByteArray}
    (hb : print (.result trace) = some b) (hd : Denotes (encode (.result lostWitness)) b) :
    ¬ PrintValid print :=
  swapped_printer unique hb hd (by decide +kernel)

end Examples

end Mitos.Query
