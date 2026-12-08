module

import RunTest.Record

/-!
`RunTest.Record.digest` gives the value of `record.tsv` that `mitos-gate suites verify` recomputes
from Git `HEAD`: a suite file's SHA-256 in lowercase hex. It reads it from `sha256sum`, so no
theorem can state it; this suite checks it on the FIPS 180-2 test vector `abc`.
-/

public section

namespace RunTest.Suite.Digest

def checks : IO (List (String × Bool)) := do
  let got ← IO.FS.withTempFile fun h file => do
    h.putStr "abc"
    h.flush
    Record.digest file
  return [("the digest of a file is its SHA-256 in lowercase hex",
    got == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")]

end RunTest.Suite.Digest
