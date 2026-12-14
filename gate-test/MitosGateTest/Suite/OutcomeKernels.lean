module

public import Lean.Util.Path
public import MitosGate.Outcome
public import MitosGateTest.Suite
meta import MitosGateTest.Suite

@[expose] public section

/-!
`MitosGate.Accept.Outcome.kernels` names every kernel the pinned toolchain's `lake comparator` can
run: the bundled kernels of `bundledKernels` in Lake's `CLI/Check.lean`, read from the toolchain's
own source, and each kernel that file passes to `runExternalKernel` by name.
-/

namespace MitosGateTest.Suite.OutcomeKernels

open MitosGate

/-- The lines of every block that starts at a line beginning `def bundledKernels` and ends at the
next empty line, inclusive, as `sed -n '/^def bundledKernels/,/^$/p'` prints them. -/
def bundledBlock (lines : List String) : List String :=
  (lines.foldl (init := (false, ([] : List String))) fun (inside, out) l =>
    if inside then (l != "", out ++ [l])
    else if l.startsWith "def bundledKernels" then (true, out ++ [l])
    else (false, out)).2

/-- The name of a line that starts, after spaces, with `("name", #[`, the name holding no `"`. -/
def namedKernel (line : String) : Option String :=
  let rest := line.toList.dropWhile (· == ' ')
  match rest with
  | '(' :: '"' :: more =>
    let name := more.takeWhile (· != '"')
    if !name.isEmpty && (more.drop name.length).take 5 == "\", #[".toList then
      some (String.ofList name)
    else none
  | _ => none

/-- Every `runExternalKernel "name"` in `line`, the name non-empty and holding no `"`, in order. -/
def externalKernels (line : String) : List String :=
  (line.splitOn "runExternalKernel \"").tail.filterMap fun piece =>
    let name := piece.toList.takeWhile (· != '"')
    if !name.isEmpty && name.length < piece.length then some (String.ofList name) else none

def sortedUnique (xs : List String) : List String :=
  (xs.mergeSort fun a b => decide (a ≤ b)).eraseDups

def run (_ : Context) : CheckM Unit := do
  let sysroot ← Lean.findSysroot
  let check := sysroot / "src" / "lean" / "lake" / "Lake" / "CLI" / "Check.lean"
  unless ← check.pathExists do
    throw <| IO.userError s!"the toolchain has no Lake source at {check}"
  let lines := (← IO.FS.readFile check).splitOn "\n"
  let bundled := bundledBlock lines
  let entries := (bundled.filter fun l => (l.splitOn "(exe \"").length > 1).length
  let named := bundled.filterMap namedKernel
  let lakeKernels := sortedUnique (named ++ lines.flatMap externalKernels)
  let gateKernels := sortedUnique Accept.Outcome.kernels
  expect "Lake's source names Lean's own kernel" (lakeKernels.contains "Lean default")
    s!"Lake's kernels: {lakeKernels}"
  expect s!"a name is read from each of the {entries} kernels in bundledKernels ({named.length} read)"
    (entries > 0 && entries == named.length)
  expect "Outcome.kernels is readable" !gateKernels.isEmpty
  let missing := lakeKernels.filter (!gateKernels.contains ·)
  expect s!"every kernel Lake can run is in Outcome.kernels (missing: {if missing.isEmpty then "none" else ", ".intercalate missing})"
    missing.isEmpty

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.OutcomeKernels
