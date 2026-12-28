module

public section

/-!
`run/MitosRun/Sha256.lean`: SHA-256 (FIPS 180-4), for the name of a snapshot. A command that reads a
saved snapshot runs with no other program on its path, so it cannot ask `sha256sum`. No theorem is
stated: `run/RunTest/Suite/Digest.lean` holds the published vectors and compares the digests of texts of every length
up to three blocks with those of `sha256sum`.
-/

namespace MitosRun.Sha256

private def k : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private structure State where
  (a b c d e f g h : UInt32)

private def initial : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

@[inline] private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The big-endian word at byte `i`. -/
@[inline] private def word (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 <<< 24 ||| (b.get! (i + 1)).toUInt32 <<< 16 |||
    (b.get! (i + 2)).toUInt32 <<< 8 ||| (b.get! (i + 3)).toUInt32

/-- The block of 64 bytes at `at'`. `w` holds the last 16 words of the message schedule. -/
private def block (b : ByteArray) (at' : Nat) (s : State) : State := Id.run do
  let mut w := Array.replicate 16 (0 : UInt32)
  let mut t := s
  for i in [0:64] do
    let wi := if i < 16 then word b (at' + 4 * i) else
      let x := w[(i + 1) % 16]!
      let y := w[(i + 14) % 16]!
      w[i % 16]! + (rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)) + w[(i + 9) % 16]! +
        (rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10))
    w := w.set! (i % 16) wi
    let p := t.h + (rotr t.e 6 ^^^ rotr t.e 11 ^^^ rotr t.e 25) + ((t.e &&& t.f) ^^^ (~~~t.e &&& t.g)) +
      k[i]! + wi
    let q := (rotr t.a 2 ^^^ rotr t.a 13 ^^^ rotr t.a 22) +
      ((t.a &&& t.b) ^^^ (t.a &&& t.c) ^^^ (t.b &&& t.c))
    t := ⟨p + q, t.a, t.b, t.c, t.d + p, t.e, t.f, t.g⟩
  return ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩

/-- What follows the last whole block: its bytes, a one bit, zeros and the length in bits. -/
private def tail (b : ByteArray) : ByteArray := Id.run do
  let rest := b.size % 64
  let mut t := (b.extract (b.size - rest) b.size).push 0x80
  for _ in [0:(119 - rest) % 64] do t := t.push 0
  for i in [0:8] do t := t.push ((8 * b.size) >>> (8 * (7 - i))).toUInt8
  return t

/-- The digest of the bytes, in lowercase hex, as `sha256sum` prints it. -/
def hex (b : ByteArray) : String := Id.run do
  let mut s := initial
  for i in [0:b.size / 64] do s := block b (64 * i) s
  let t := tail b
  for i in [0:t.size / 64] do s := block t (64 * i) s
  let digit (x : UInt32) (n : Nat) := Nat.digitChar ((x >>> (28 - 4 * n).toUInt32) &&& 15).toNat
  return String.ofList <| [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].flatMap fun x =>
    (List.range 8).map (digit x)

end MitosRun.Sha256
