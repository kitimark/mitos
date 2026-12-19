module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import PR.Client
public import TestSupport.Offline

@[expose] public section

namespace PRTest.Suite.History

open MitosGateTest PR

structure Case where
  body : String
  land : String
  bench : String
  argv : List String
  deriving Lean.FromJson

def run (ctx : Context) : CheckM Unit := do
  let data := "tools/PRTest/grammar.json"
  let script := "tools/PRTest/history.py"
  TestSupport.tracked ctx.root #[data, script, "tools/PR/Commands.lean",
    ".github/scripts/land-command/land.py", "gate/land_local_git.py"]
  let raw ← IO.FS.readFile (ctx.root / data)
  let rows : List Case ← IO.ofExcept (Lean.Json.parse raw >>= Lean.fromJson?)
  expectEq "reviewed grammar cases" rows.length 20
  expectEq "four canonical comments" ((rows.filter (!·.argv.isEmpty)).map (·.body))
    ["/land", "/hold", "/bench", "/bench full"]
  let first : Comment := ⟨8, "/land", false⟩
  for c in rows do
    let name := reprStr c.body
    let land := match landWord c.body with
      | some .land => "/land" | some .hold => "/hold" | none => ""
    let bench := match benchWord c.body with
      | some .sample => "sample" | some .full => "full" | none => ""
    expectEq s!"Land grammar {name}" land c.land
    expectEq s!"benchmark grammar {name}" bench c.bench
    expectEq s!"original {name}" (visible 8 [{ first with body := c.body }]) (c.land == "/land")
    for edited in [false, true] do
      let later : Comment := ⟨9, c.body, edited⟩
      expectEq s!"Land with later {name}, edited={edited}" (visible 8 [later, first]) c.land.isEmpty
      expectEq s!"bench with later {name}, edited={edited}" (benchHistory [later, first]).length
        (if edited || c.bench.isEmpty then 0 else 1)
    unless c.argv.isEmpty do
      for post in [false, true] do
        let r := parse (c.argv ++ if post then ["--post"] else [])
        expectEq s!"CLI produces {name}, post={post}"
          (r.map fun req => (req.action.body, req.number, req.post)) (some (c.body, 42, post))
  expect "edited original cannot start Land" (!visible 8 [{ first with edited := true }])
  let retry := [first, ⟨9, "/hold", false⟩, ⟨10, "/land", false⟩, ⟨11, "/bench", false⟩]
  expect "retry after hold, followed by benchmark" (!visible 8 retry && visible 10 retry)
  let out ← TestSupport.offline ctx.root "python3" #["-IB", script]
  expect "trusted Land decisions using the same grammar"
    (out.exitCode == 0 && out.stdout ==
      "grammar and visibility\nedits, identities, holds and retries\nchanged heads\n")
    s!"exit {out.exitCode}: {out.stdout}{out.stderr}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end PRTest.Suite.History
