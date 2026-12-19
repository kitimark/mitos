module

public import MitosGateTest.Workspace

@[expose] public section

/-!
IO for deterministic engineering-tool fixtures. Work in a chosen repository but with
a fresh home and no ambient credentials or event data. Pass synthetic values explicitly.
The adapters under test supply fake transports. This is not network isolation.
-/

namespace TestSupport

open MitosGateTest.Workspace

def offline (root : System.FilePath) (cmd : String) (args : Array String)
    (fixtureEnv : Array String := #[]) : IO IO.Process.Output :=
  IO.FS.withTempDir fun home => do
    let path := (← IO.getEnv "PATH").getD "/usr/bin:/bin"
    let leanPath := (← IO.getEnv "LEAN_PATH").getD ""
    runProc "/usr/bin/env" (#["-i", s!"HOME={home}", s!"PATH={path}", s!"LEAN_PATH={leanPath}",
      "LC_ALL=C"] ++ fixtureEnv ++ #[cmd] ++ args) (some root) (timeoutMs := some 120000)

/-- Pin the commands and fixtures used by a suite to the checkout named in its record.
`git diff` alone would accept an untracked file. -/
def tracked (root : System.FilePath) (paths : Array String) : IO Unit := do
  runOk "git" (#["--literal-pathspecs", "ls-files", "--error-unmatch", "--"] ++ paths) (some root)
  runOk "git" (#["--literal-pathspecs", "diff", "--exit-code", "HEAD", "--"] ++ paths) (some root)

end TestSupport
