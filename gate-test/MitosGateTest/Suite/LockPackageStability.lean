module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
The lock stability cases from `gate/lock-package-test.sh`. Read the expected bytes from
the checkout before running the gate. Only the disposable copy receives writes.
-/

namespace MitosGateTest.Suite.LockPackageStability

def checkRun (name : String) (out : IO.Process.Output) (code : UInt32) (message : String) :
    CheckM Unit := do
  let text := out.stdout ++ "\n" ++ out.stderr
  expect s!"{name} exits {code}" (out.exitCode == code) s!"exit {out.exitCode}\n{text}"
  expectContains s!"{name} reports {message}" text message

def run (ctx : Context) : CheckM Unit := do
  let root ← IO.FS.realPath ctx.root
  let file := root / "statements.lock"
  let expected ← IO.FS.readBinFile file
  let checked ← Workspace.runGate root #["lock", "--check"] (some root)
    (timeoutMs := some Workspace.isolatedTimeoutMs)
  checkRun "lock --check on the checkout" checked 0 "statements.lock up to date"
  expect "lock --check leaves the checkout lock byte-identical" ((← IO.FS.readBinFile file) == expected)

  -- One extra newline changes no declaration. A normalized comparison would miss it,
  -- and a writer that does nothing would leave it in place.
  let stale := expected.push 10
  let (clean, rejected, repaired) ← Workspace.withIsolatedCore root fun copy => do
    let lp ← copy.leanPath
    let path := copy.dir / "statements.lock"
    let observe (args : Array String) := do
      let result ← copy.runGate lp args
      return (result, ← IO.FS.readBinFile path)
    let clean ← observe #["lock"]
    IO.FS.writeBinFile path stale
    let rejected ← observe #["lock", "--check"]
    IO.FS.writeBinFile path stale
    let repaired ← observe #["lock"]
    return (clean, rejected, repaired)

  checkRun "lock on the clean copy" clean.1 0 "wrote statements.lock"
  expect "lock regenerates the same statements.lock on the clean copy" (clean.2 == expected)
  checkRun "lock --check with one extra newline" rejected.1 1 "statements.lock is out of date"
  expect "lock --check leaves the stale lock untouched" (rejected.2 == stale)
  checkRun "lock on the stale copy" repaired.1 0 "wrote statements.lock"
  expect "lock removes the extra byte and restores every committed byte" (repaired.2 == expected)
  expect "the checkout lock stays untouched throughout" ((← IO.FS.readBinFile file) == expected)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockPackageStability
