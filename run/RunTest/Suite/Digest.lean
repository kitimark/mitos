module

import MitosRun.Sha256
import RunTest.Record

/-!
`RunTest.Record.digest` gives the value of `record.tsv` that `mitos-gate suites verify` recomputes
from Git `HEAD`: a suite file's SHA-256 in lowercase hex. It reads it from `sha256sum`, so no
theorem can state it; this suite checks it on the FIPS 180-2 test vector `abc`.

`MitosRun.Sha256.hex` names a snapshot. FIPS 180-4 defines the function by the same steps, so the published
digests are the check: three of its examples, and `sha256sum` on every length up to three blocks.
-/

public section

namespace RunTest.Suite.Digest

/-- What `sha256sum` says of each length from 0 to 192, in one call. -/
private def lengths : IO Bool := IO.FS.withTempDir fun dir => do
  let texts := (List.range 193).map fun n => ByteArray.mk ((Array.range n).map fun i => UInt8.ofNat (i * 7 + n))
  let files := (List.range 193).map fun n => (dir / toString n)
  for (file, bytes) in files.zip texts do IO.FS.writeBinFile file bytes
  let out ← IO.Process.run { cmd := "sha256sum", args := (files.map (·.toString)).toArray }
  return (out.splitOn "\n").filterMap (fun l => if l.isEmpty then none else some (l.take 64).toString) ==
    texts.map MitosRun.Sha256.hex

def checks : IO (List (String × Bool)) := do
  let got ← IO.FS.withTempFile fun h file => do
    h.putStr "abc"
    h.flush
    Record.digest file
  let abc := "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  return [
    ("the digest of a file is its SHA-256 in lowercase hex", got == abc),
    ("the SHA-256 of a snapshot gives the published digests",
      MitosRun.Sha256.hex "abc".toUTF8 == abc &&
      MitosRun.Sha256.hex ByteArray.empty == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
      MitosRun.Sha256.hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
    ("the SHA-256 of every length up to three blocks is that of sha256sum", ← lengths)]

end RunTest.Suite.Digest
