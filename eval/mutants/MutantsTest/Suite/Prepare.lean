module

public import MutantsTest.Support
meta import MitosGateTest.Suite

@[expose] public section

/-!
`mitos-mutants --prepare` on every case of `eval/mutants/cases/`, and on every case of
`eval/mutants/cases-json/` and `eval/mutants/cases-response/` under the contracts of the two codecs: each case prepares as its manifest
says, and each obligation of the Challenge has a case that claims to break it. It judges nothing: the nightly does.
-/

namespace MutantsTest.Suite.Prepare

open MitosGateTest

def run (ctx : Context) : CheckM Unit := do
  let exe ← program "mitos-mutants"
  IO.FS.withTempDir fun tmp => do
    let r ← exec exe.toString #["--prepare", (tmp / "out").toString] ctx.root
    expect "every mutant case prepares as its manifest says, and a case claims every obligation"
      (r.code == 0) s!"exit {r.code}: {r.err}"
    let r ← exec exe.toString #["--prepare", (tmp / "json").toString, "--contract",
      "json", "--cases-dir", "eval/mutants/cases-json"] ctx.root
    expect "every case of the JSON codec prepares, and a case claims every one of its obligations"
      (r.code == 0) s!"exit {r.code}: {r.err}"
    let r ← exec exe.toString #["--prepare", (tmp / "response").toString, "--contract",
      "response", "--cases-dir", "eval/mutants/cases-response"] ctx.root
    expect "every case of the response codec prepares, and a case claims every one of its obligations"
      (r.code == 0) s!"exit {r.code}: {r.err}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MutantsTest.Suite.Prepare
