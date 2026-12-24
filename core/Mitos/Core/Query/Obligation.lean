module

public import Mitos.Core.Query.Schema
public import Mitos.Core.Query.Codec

@[expose] public section

/-!
# What the codec of responses owes

`Codec.lean` has the statements that hold for any JSON. These are about the bytes of
`Mitos.JsonText`, so a mistake that the printer and the parser share still fails one of them.
-/

namespace Mitos.Query

/-- Twelve levels hold every response (`Response.fits_iff`), so only a number can be too large. -/
def limits : JsonText.Limits := ⟨12, maxNumber⟩

def Response.Fits (r : Response) : Prop := (encode r).Fits limits

instance (r : Response) : Decidable r.Fits :=
  inferInstanceAs (Decidable ((encode r).Fits limits))

/-- The printer writes each response that fits, in the one encoding, and nothing for another. It
does not check `Ok`, which the query owes for its result. -/
def PrintExact (print : Response → Option ByteArray) : Prop :=
  ∀ r b, print r = some b ↔ r.Fits ∧ b = JsonText.encoding (encode r)

/-- What it prints is a JSON text (RFC 8259) of that response. -/
def PrintValid (print : Response → Option ByteArray) : Prop :=
  ∀ r b, print r = some b → JsonText.Denotes (encode r) b

/-- The parser takes every JSON text of a well-formed response that fits, however it is spaced and
escaped, and no other bytes. -/
def ParseExact (parse : ByteArray → Option Response) : Prop :=
  ∀ b r, parse b = some r ↔ r.Ok ∧ r.Fits ∧ JsonText.Denotes (encode r) b

/-- The codec that the core ships. The command line is to call `print`. -/
structure Programs where
  decode : J → Option Response
  print  : Response → Option ByteArray
  parse  : ByteArray → Option Response

/-- What the codec owes, one constructor for each obligation. -/
inductive Obligation where
  | schema_exact
  | print_exact
  | print_valid
  | parse_exact
  | parse_refuses
  | bytes_round_trip

def Obligation.Holds (p : Programs) : Obligation → Prop
  | .schema_exact     => SchemaExact encode p.decode
  | .print_exact      => PrintExact p.print
  | .print_valid      => PrintValid p.print
  | .parse_exact      => ParseExact p.parse
  | .parse_refuses    => ParseRefuses p.parse
  | .bytes_round_trip => BytesRoundTrip Response.Fits p.print (·.bind p.parse)

def Correct (p : Programs) : Prop := ∀ o : Obligation, o.Holds p

end Mitos.Query
