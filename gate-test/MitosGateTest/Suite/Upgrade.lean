module

public import MitosGate.Upgrade
public import MitosGateTest.Suite
meta import MitosGateTest.Suite

@[expose] public section

namespace MitosGateTest.Suite.Upgrade

open MitosGate.Upgrade

def run (_ : Context) : CheckM Unit := do
  for v in ["v4.0.0", "v4.36.0-rc2", "v4.37.0"] do
    expect s!"accept release {v}" (validVersion v)
  for v in ["", "v", "4.35.0", "v4.3", "v4.3.0-rc", "v4.3.0-rc2-rc3", "v4.3.0\n"] do
    expect s!"reject malformed tag {repr v}" (!validVersion v)
  let sha := String.ofList (List.replicate 40 'a')
  let commit := String.ofList (List.replicate 40 'b')
  let tag := sha ++ "\trefs/tags/v4.36.0\n"
  let peeled := commit ++ "\trefs/tags/v4.36.0^{}\n"
  expect "resolve the peeled commit of an annotated tag"
    ((resolve "v4.36.0" (tag ++ peeled)).toOption == some (some commit))
  for listing in [tag ++ tag, peeled, tag ++ peeled ++ peeled, tag.replace sha "abc", tag.replace "36" "37"] do
    expect "reject ambiguous or malformed tag output" (resolve "v4.36.0" listing).toOption.isNone
  let p : Pin := ⟨"mathlib", "url", "v4.36.0", sha⟩
  for pins in [[], [p, p], [{ p with name := "cslib" }], [{ p with inputRev := "v4.35.0" }],
      [{ p with rev := commit }], [{ p with url := "elsewhere" }]] do
    expect "missing, duplicate or inconsistent release pins fail" (!pinsOK [p] pins)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Upgrade
