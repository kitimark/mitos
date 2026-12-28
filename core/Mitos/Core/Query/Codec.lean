module

public import Mitos.Core.Query.Check

@[expose] public section

/-!
# What a codec of responses must do

The statements hold for any type `J` of JSON values and any type `B` of bytes. The implementation
owes them for the functions that the command line calls (#1375).
-/

namespace Mitos.Query

variable {J B : Type}

/-- The schema decoder accepts exactly what the encoder writes for a well-formed response. It is the
round trip, and it also refuses all that `encode` does not write, such as another version or an
unknown or repeated field. What `encode` writes is the schema, and is stated apart. -/
def SchemaExact (encode : Response → J) (decode : J → Option Response) : Prop :=
  ∀ j r, decode j = some r ↔ r.Ok ∧ encode r = j

/-- Printing and reading the bytes that the command writes gives the response back. `Fits` is the
writer's bound on depth and numbers. -/
def BytesRoundTrip (Fits : Response → Prop) (print : Response → B) (parse : B → Option Response) :
    Prop :=
  ∀ r, r.Ok → Fits r → parse (print r) = some r

/-- Every response that the reader gives is well formed, whoever wrote the bytes. It says nothing
about which bytes the reader takes. -/
def ParseRefuses (parse : B → Option Response) : Prop :=
  ∀ b r, parse b = some r → r.Ok

theorem SchemaExact.injective {encode : Response → J} {decode : J → Option Response}
    (h : SchemaExact encode decode) {r s : Response} (hr : r.Ok) (hs : s.Ok)
    (he : encode r = encode s) : r = s :=
  Option.some.inj (((h _ r).2 ⟨hr, rfl⟩).symm.trans ((h _ s).2 ⟨hs, he.symm⟩))

theorem BytesRoundTrip.injective {Fits : Response → Prop} {print : Response → B}
    {parse : B → Option Response} (h : BytesRoundTrip Fits print parse) {r s : Response}
    (hr : r.Ok) (hs : s.Ok) (fr : Fits r) (fs : Fits s) (he : print r = print s) : r = s :=
  Option.some.inj ((h r hr fr).symm.trans (he ▸ h s hs fs))

/-- The two layers compose. For the general JSON codec, `write` is
`JsonText.encoding` and `Bounded` is `JsonText.Value.Fits`. -/
theorem SchemaExact.bytes {encode : Response → J} {decode : J → Option Response} {write : J → B}
    {read : B → Option J} {Bounded : J → Prop} (h : SchemaExact encode decode)
    (hj : ∀ j, Bounded j → read (write j) = some j) :
    BytesRoundTrip (fun r => Bounded (encode r)) (fun r => write (encode r))
        (fun b => (read b).bind decode) ∧
      ParseRefuses fun b => (read b).bind decode := by
  refine ⟨fun r hr hb => ?_, fun b r hb => ?_⟩
  · simp only [hj _ hb, Option.bind_some]
    exact (h _ r).2 ⟨hr, rfl⟩
  · obtain ⟨j, -, hd⟩ := Option.bind_eq_some_iff.1 hb
    exact ((h j r).1 hd).1

end Mitos.Query
