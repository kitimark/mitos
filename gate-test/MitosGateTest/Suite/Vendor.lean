module

public import MitosGate.VendorCli
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

namespace MitosGateTest.Suite.Vendor

open MitosGate.Vendor
open MitosGate.Imports (vendorName)

def forms : CheckM Unit := do
  for s in ["attribute [local csimp]", "attribute [scoped csimp]", "@[scoped csimp]",
      "attribute    [fixture]", "attribute", "(csimp)", "run_elab", "run_meta", "#eval!",
      "open Fixture in #eval", "declare_decidable_uint_quantifiers",
      "declare_decidable_int_quantifiers", " term_elab]", "command_elab x"] do
    expect s!"startup form {s}" (startup s)
  for s in ["csimple", "run_metadata", "myattribute [fixture]", "#evaluation", "#eval!x", "#eval!!",
      "declare_decidable_int_quantifiers_aux"] do
    expect s!"longer identifier {s}" (!startup s)
  expect "every command is found after every modifier and after comments"
    (commands.all fun cmd => modifiers.all fun mod =>
      startup s!"  {mod} {cmd}:x" && startup s!"/- x -/ {mod}\tmeta {cmd} y")
  expect "line numbers, file names and text belong to the review"
    (inventory "X" "\nmeta initialize x\n\nattribute" == ["X:2:meta initialize x", "X:4:attribute"])

def formats (ctx : Context) : CheckM Unit := do
  let text ← IO.FS.readFile (ctx.root / root / "PIN")
  for (line, i) in (lines text).zipIdx do
    expect s!"PIN field {i} is mandatory"
      ((pin (text.replace line "")).toOption.isNone &&
       (pin (text.replace line (line ++ ";"))).toOption.isNone)
  let rows := lines (← IO.FS.readFile (ctx.root / root / "MANIFEST"))
  expect "accept the reviewed manifest with or without a final newline"
    ((manifest ("\n".intercalate rows)).toOption.map (·.files.length) == some 22)
  expect "reject a short manifest, repeated path, bad order or invalid digest"
    ([rows.tail, rows ++ rows, rows.reverse, rows.set 0 ("X" ++ rows.head!),
      rows.set 0 (rows.head! ++ " extra")].all fun xs =>
        (manifest ("\n".intercalate xs)).toOption.isNone)
  for s in ["", "/File", "dir/", "a//b", ".", "..", "x/../y", "x.y", "é", "a b", "a\\b", "a-b"] do
    expect s!"refuse unsafe path component {repr s}" (!safePath s!"{vendorName}/{s}.lean")
  expect "manifest paths and plain import components are distinct grammars"
    (safePath s!"{vendorName}/0/A_.lean" && !plain s!"{vendorName}.0.A_" &&
      plain s!"{vendorName}._A.a0")

/-- A rooted acyclic graph on three vertices has either both edges from the
root, or one edge from the root extended to a chain. The chain may also have
the direct edge to the final vertex. Check all 512 graphs, loops included. -/
def graphs : CheckM Unit := do
  let nodes := ["r", "a", "b"]
  let edges := nodes.flatMap fun x => nodes.map (x, ·)
  let all := edges.foldl (fun sets e => sets ++ sets.map (e :: ·)) [[]]
  let accepted := all.filter fun es => (Graph.mk nodes es).valid "r"
  let ra := ("r", "a")
  let rb := ("r", "b")
  let ab := ("a", "b")
  let ba := ("b", "a")
  let expected := [[ra, rb], [ra, ab], [rb, ba], [ra, rb, ab], [ra, rb, ba]]
  expect "exactly the five rooted DAGs pass"
    (all.length == 512 && accepted.length == 5 &&
      expected.all fun es => accepted.any fun xs => xs.length == es.length && es.all xs.contains)
  expect "duplicate public and meta edges preserve closure"
    ((Graph.mk nodes [ra, ra, ab]).valid "r")
  expect "a missing entry or dependency fails"
    (!(Graph.mk nodes [ra, ab]).valid "other" && !(Graph.mk ["r", "a"] [ra, ab]).valid "r")

def run (ctx : Context) : CheckM Unit := do
  forms
  formats ctx
  graphs
  let res ← Workspace.runGate ctx.root #["vendor", "check"] (some ctx.root) (timeoutMs := some 60000)
  let ok := res.exitCode == 0 && res.stdout.contains "21 modules, bytes and startup inventory checked"
  expect "verify the checkout offline" ok s!"{res.stdout}\n{res.stderr}"
  if ok then
    let build ← Workspace.runProc "lake" #["build", vendorName] (some ctx.root) (timeoutMs := some 480000)
    expect "build the reviewed library on the host toolchain" (build.exitCode == 0)
      s!"{build.stdout}\n{build.stderr}"
  let cases ← Workspace.runProc ".github/scripts/vendor-provenance.test.sh" #["--offline"]
    (some ctx.root) (timeoutMs := some 240000)
  expect "the gate rejects host mutations, including rehashed changes"
    (cases.exitCode == 0 && cases.stdout.contains "vendor: offline mutations passed")
    s!"{cases.stdout}\n{cases.stderr}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Vendor
