module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate imports` on the gate binary, run in scratch trees that each plant a few Lean files:
every layer's allowed and forbidden roots (Base, the YAML seam and the vendor, the core scopes,
the plugin surface, the shared table reader, `gate-test/` and the test-library firewall, and `Lake.Toml`, the one part of
Lake that `gate/` may import), that `core/.lake` is skipped but a
nested `.lake` or a lookalike is not, one diagnostic per file for the vendor's name, and that the
last line names every scope with the count. `imports --policy` prints all rows, every
package the root `lake-manifest.json` pins is a library root of the last row, an unknown option is
a usage error, and the repository itself has no violation.
-/

namespace MitosGateTest.Suite.Imports

open System (FilePath)

/-- The vendored parser's name, spelled so that this file does not contain it: `mitos-gate imports`
refuses a file under `gate-test/` that names it. -/
def vendor : String := "L4" ++ "YAML"

def summary : String := "import violation(s) in core/, gate/, gate-test/ and tools/"

def zero : String := s!"0 {summary}"

def nonEmptyLines (s : String) : List String :=
  (s.splitOn "\n").filter (· != "")

/-- `mitos-gate imports` in `dir` exits `code`, prints `pat`, ends with the summary line (with
`count` violations when given), and throws nothing. Standard error follows standard output, as
`2>&1` merged them for a run that writes nothing to standard error. -/
def check (root dir : FilePath) (name : String) (code : UInt32) (pat : String)
    (count : Option Nat := none) : CheckM Unit := do
  let out ← Workspace.runGate root #["imports"] (some dir) (timeoutMs := some 120000)
  let text := out.stdout ++ out.stderr
  let last := (nonEmptyLines text).getLast?.getD ""
  let why : Option String :=
    if out.exitCode != code then some s!"exit {out.exitCode}, expected {code}"
    else if !Workspace.has text pat then some s!"output does not contain: {pat}"
    else if !last.endsWith summary then some s!"last line does not name every scope: {last}"
    else if count.any (fun n => last != s!"{n} {summary}") then
      some s!"last line does not report exactly {count.getD 0} violation(s): {last}"
    else if Workspace.has text "uncaught exception" then some "uncaught exception"
    else none
  expect name why.isNone s!"{why.getD ""}; output: {text}"

/-- The rows `imports --policy` prints. -/
def expectedPolicy : String :=
  s!"core/Mitos/Core.lean and core/Mitos/Core/ (spec and plugin surface): Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Mitos.Core
core/Mitos/Impl and other core/: Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Mitos.Core, Mitos.Impl
core/Mitos/Proofs: Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Mitos.Core, Mitos.Impl, Mitos.Proofs
core/Challenge: Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Mitos.Core
core/MitosTable.lean and core/MitosTable/ (the shared table reader): Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli
core/MitosProtocol.lean and core/MitosProtocol/ (shared protocol): Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli
gate/MitosGate/Base.lean and gate/MitosGate/Base/: Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Lean.Data.Json, MitosGate.Base
gate/MitosGate/Yaml.lean: Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Lean, MitosGate, {vendor}
gate/vendor/l4yaml: Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Lean, {vendor}
other gate/: Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Lean, MitosGate, Lake.Toml, MitosTable, MitosProtocol.Identifier, MitosProtocol.PathList, MitosProtocol.PathClass, MitosProtocol.ByteSplit
tools/Bench/ and tools/PR/: Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Lean, MitosGate, Bench, PR
gate-test/, tools/BenchTest/, tools/PRTest/ and tools/TestSupport/ (lake test): Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Lean, MitosGate, MitosGateTest, Bench, PR, TestSupport
a judged plugin or model module: Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Mitos.Core, Models
a model's examples module: Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Mitos.Core
any other path: Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli
"

/-- The package names of the root `lake-manifest.json`: the lines `   "name": "<name>",` indented
three spaces, whose name holds no `"` and no `«`, as
`sed -n 's/^   "name": "\([^"«]*\)",$/\1/p'` reads them. -/
def pinnedNames (manifest : String) : List String :=
  (manifest.splitOn "\n").filterMap fun line =>
    let pre := "   \"name\": \""
    let cs := line.toList
    if pre.toList.isPrefixOf cs && ['"', ','].isSuffixOf cs then
      let mid := (cs.drop pre.length).dropLast.dropLast
      if cs.length ≥ pre.length + 2 && mid.all (fun c => c != '"' && c != '«') && !mid.isEmpty then
        some (String.ofList mid)
      else none
    else none

/-- The roots of the policy's last row, `any other path: …`, split at commas. -/
def otherPathRoots (policy : String) : List String :=
  (policy.splitOn "\n").flatMap fun line =>
    let pre := "any other path: "
    if line.startsWith pre then
      (String.ofList (line.toList.drop pre.length)).splitOn "," |>.map fun r =>
        String.ofList (r.toList.dropWhile (· == ' '))
    else []

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  IO.FS.withTempDir fun tmp => do
    let put (rel text : String) : IO Unit := Workspace.writeFile tmp rel text
    let rm (rel : String) : IO Unit := IO.FS.removeFile (tmp / rel)
    let mk (rel : String) : IO Unit := IO.FS.createDirAll (tmp / rel)
    let chk (name : String) (code : UInt32) (dir pat : String) (count : Option Nat := none) :=
      check root (tmp / dir) name code pat count

    put "bad/gate/MitosGate/Base/Bad.lean" "import MitosGate.Lint\n"
    chk "a Base file importing MitosGate.Lint fails and names the file and line" 1 "bad"
      "gate/MitosGate/Base/Bad.lean:1:"
    put "good/gate/MitosGate/Base/Good.lean" "import Std\nimport Lean.Data.Json\n"
    chk "a Base file importing Std and Lean.Data.Json passes" 0 "good" zero
    mk "none"
    chk "a missing Base directory passes" 0 "none" zero
    put "text/gate/MitosGate/Base/Text.lean" "import MitosGate.Base.Text\n"
    chk "MitosGate.Base.Text is allowed by name components" 0 "text" zero
    put "util/gate/MitosGate/Base/Util.lean" "import MitosGate.Util\n"
    chk "MitosGate.Util is not allowed under Base" 1 "util" "gate/MitosGate/Base/Util.lean:1:"
    put "baseline/gate/MitosGate/Base/Baseline.lean" "import MitosGate.Baseline\n"
    chk "MitosGate.Baseline is not a component prefix of MitosGate.Base" 1 "baseline"
      "gate/MitosGate/Base/Baseline.lean:1:"
    put "root/gate/MitosGate/Base.lean" "import MitosGate.Util\n"
    chk "a forbidden Base root import fails without a Base directory" 1 "root" "gate/MitosGate/Base.lean:1:"
    put "root/gate/MitosGate/Base/Leaf.lean" "import MitosGate.Base\n"
    chk "a child cannot import an unchecked Base root" 1 "root" "gate/MitosGate/Base.lean:1:"
    put "root/gate/MitosGate/Base.lean" "import Std\n"
    chk "a permitted Base root and a child importing it pass" 0 "root" zero

    for m in ["MitosGate.BaseX", "MitosGate.Base'", "Lean.Data.JsonRpc", "Lean", "Lake.Toml"] do
      put "lookalike/gate/MitosGate/Base/Lookalike.lean" s!"import {m}\n"
      chk s!"{m} is not allowed under Base" 1 "lookalike" "gate/MitosGate/Base/Lookalike.lean:1:"

    put "core/core/Mitos/LeanImport.lean" "import Lean\n"
    chk "a core violation is still reported when Base is absent" 1 "core" "core/Mitos/LeanImport.lean:1:"
    put "lake/core/.lake/packages/dep/Dep.lean" "import Lean\n"
    chk "a file under core/.lake is not checked" 0 "lake" zero
    put "nested-lake/core/Mitos/Impl/.lake/Bad.lean" "import Lean\n"
    chk "a nested .lake under core/Mitos is still checked" 1 "nested-lake" "core/Mitos/Impl/.lake/Bad.lean:1:"
    put "lake/core/Mitos/Bad.lean" "import Lean\n"
    chk "a core violation is reported next to a skipped core/.lake" 1 "lake" "core/Mitos/Bad.lean:1:" (some 1)

    put "vendor/gate/vendor/l4yaml/Bad.lean" "import MitosGate.Util\n"
    chk "a vendored gate import fails and names the file" 1 "vendor" "gate/vendor/l4yaml/Bad.lean:1:"
    for m in ["Init", "Std", "Lean", vendor, s!"{vendor}.Parser"] do
      put "vendor/gate/vendor/l4yaml/Bad.lean" s!"module\npublic import {m}\nmeta import {m}\n"
      chk s!"vendored public and meta imports of {m} pass" 0 "vendor" zero
    for m in [s!"{vendor}Extra", s!"{vendor}.«..».MitosGate.Util"] do
      put "vendor/gate/vendor/l4yaml/Bad.lean" s!"import {m}\n"
      chk s!"a vendored import of {m} fails" 1 "vendor" "gate/vendor/l4yaml/Bad.lean:1:"

    for source in [s!"def value := {vendor}.YamlValue", s!"-- {vendor}", s!"/- {vendor} -/", s!"def name := \"{vendor}\""] do
      put "seam/gate/MitosGate/Workflow/X.lean" s!"{source}\n"
      chk s!"a gate file containing {source} fails" 1 "seam" "gate/MitosGate/Workflow/X.lean:"
    put "seam/gate/MitosGate/Workflow/X.lean" s!"-- {vendor} {vendor}\ndef name := \"{vendor}\"\n"
    chk "multiple vendor mentions produce one diagnostic per file" 1 "seam" s!"1 {summary}"
    rm "seam/gate/MitosGate/Workflow/X.lean"
    put "seam/gate/MitosGate/Yaml.lean" s!"import {vendor}\n-- {vendor}.YamlValue\n"
    chk "the exact YAML seam may name the vendor" 0 "seam" zero
    put "seam/gate/MitosGate/Yaml.lean"
      s!"import {vendor}\nimport Mathlib.Data.List.Nodup\nimport Batteries.Data.List.Perm\nimport Cslib.Init\n"
    chk "the YAML seam may import the libraries" 0 "seam" zero (some 0)
    put "seam/gate/MitosGate/Yaml/Child.lean" s!"-- {vendor}\n"
    chk "the seam exemption does not cover a directory" 1 "seam" "gate/MitosGate/Yaml/Child.lean:"

    mk "exclusions/gate/vendorish"
    put "exclusions/gate/vendor/other/Allowed.lean" s!"-- {vendor}\n"
    chk "all vendors are outside the seam scan" 0 "exclusions" zero
    put "exclusions/gate/vendorish/Bad.lean" s!"-- {vendor}\n"
    chk "a vendor prefix lookalike is inside the seam scan" 1 "exclusions" "gate/vendorish/Bad.lean:"
    put "gate-root/gate/Main.lean" s!"-- {vendor}\n"
    chk "the seam scan includes files directly under gate" 1 "gate-root" "gate/Main.lean:"
    rm "gate-root/gate/Main.lean"
    put "gate-root/gate/README.md" s!"-- {vendor}\n"
    chk "the seam scan reads only Lean files" 0 "gate-root" zero

    for scope in ["Mitos/Proofs", "Mitos/Impl", "Mitos/Core", "Challenge", "Mitos", "Mitos/ProofsX"] do
      put s!"mathlib/core/{scope}/A.lean" "import Mathlib.Data.List.Nodup\nimport Cslib.Init\n"
      chk s!"core/{scope} may import Mathlib and Cslib" 0 "mathlib" zero (some 0)
      rm s!"mathlib/core/{scope}/A.lean"

    for m in ["Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient", "Cli"] do
      put "impl/core/Mitos/Impl/Resolve.lean" s!"import {m}\n"
      chk s!"Impl may import the pinned dependency {m}" 0 "impl" zero (some 0)
      put "impl/core/Mitos/Impl/Resolve.lean" s!"import {m}X.Foo\n"
      chk s!"Impl cannot import the lookalike {m}X.Foo" 1 "impl" "core/Mitos/Impl/Resolve.lean:1:" (some 1)
    for m in ["Mathlib.Data.List.Defs", "Batteries.Data.List.Perm"] do
      put "impl/core/Mitos/Impl/Resolve.lean" s!"import {m}\n"
      chk s!"Impl may import {m}" 0 "impl" zero (some 0)
    for m in ["MathlibX.Foo", "BatteriesX.Foo"] do
      put "impl/core/Mitos/Impl/Resolve.lean" s!"import {m}\n"
      chk s!"Impl cannot import {m}" 1 "impl" "core/Mitos/Impl/Resolve.lean:1:" (some 1)

    for m in ["Lean", "BatteriesX.Foo", "MathlibX.Foo"] do
      put "proofs/core/Mitos/Proofs/A.lean" s!"import {m}\n"
      chk s!"{m} is forbidden in Proofs" 1 "proofs" "core/Mitos/Proofs/A.lean:1:" (some 1)
    put "proofs/core/Mitos/Proofs/A.lean" "import Batteries.Data.List.Perm\n"
    chk "Proofs files may import Batteries" 0 "proofs" zero (some 0)
    put "proofs/core/Mitos/Proofs/A.lean" "import Mitos.Proofs.Foo\n"
    chk "Proofs files may import other proofs" 0 "proofs" zero (some 0)

    for scope in ["Mitos/Impl", "Challenge", "Mitos/Core", "Mitos"] do
      put s!"nonproofs/core/{scope}/A.lean" "import Mitos.Proofs.Foo\n"
      chk s!"core/{scope} cannot import Proofs" 1 "nonproofs" s!"core/{scope}/A.lean:1:" (some 1)
      rm s!"nonproofs/core/{scope}/A.lean"

    put "graph/core/Mitos/Core/Graph.lean" "import Mathlib.Data.List.Nodup\n"
    chk "a resolver-spec Mathlib import passes with no surface root" 0 "graph" zero (some 0)
    put "graph/core/Mitos/Core.lean" "import Init\n"
    chk "Graph may import Mathlib beside a surface root" 0 "graph" zero (some 0)
    put "fact/core/Mitos/Core.lean" "import Mitos.Core.Fact\n"
    put "fact/core/Mitos/Core/Fact.lean" "import Mathlib.Data.List.Nodup\n"
    chk "Fact may import Mathlib: the plugin surface takes the libraries" 0 "fact" zero (some 0)
    put "reach/core/Mitos/Core.lean" "import Mitos.Core.Fact\n"
    put "reach/core/Mitos/Core/Fact.lean" "import Mitos.Core.Graph\n"
    put "reach/core/Mitos/Core/Graph.lean" "import Mathlib.Data.List.Nodup\n"
    chk "the surface closure may reach Mathlib through a spec file" 0 "reach" zero (some 0)
    put "graph/core/Mitos/Core/Graph.lean" "import Batteries.Data.List.Perm\n"
    chk "Graph may import Batteries" 0 "graph" zero (some 0)
    for m in ["BatteriesX.Foo", "Lean"] do
      put "graph/core/Mitos/Core/Graph.lean" s!"import {m}\n"
      chk s!"Graph may not import {m}" 1 "graph" "core/Mitos/Core/Graph.lean:1:" (some 1)

    for file in ["MitosGate/Foo.lean", "Foo.lean"] do
      for m in ["Mathlib.Data.List.Nodup", "Batteries.Data.List.Perm", "Cslib.Init"] do
        put s!"gate-imports/gate/{file}" s!"import {m}\n"
        chk s!"{file} may import {m}" 0 "gate-imports" zero (some 0)
      put s!"gate-imports/gate/{file}" "import «Mathlib.Data.List.Nodup»\n"
      chk s!"{file} may not import a quoted «Mathlib.Data.List.Nodup»" 1 "gate-imports" s!"gate/{file}:1:" (some 1)
      put s!"gate-imports/gate/{file}" "import Lean.Elab.Command\n"
      chk s!"{file} may import Lean.Elab.Command" 0 "gate-imports" zero (some 0)
      for m in ["Lake.Toml", "Lake.Toml.Load"] do
        put s!"gate-imports/gate/{file}" s!"import {m}\n"
        chk s!"{file} may import {m}, the toolchain's TOML reader" 0 "gate-imports" zero (some 0)
      for m in ["Lake", "Lake.Load", "Lake.TomlX", "Lake.Config"] do
        put s!"gate-imports/gate/{file}" s!"import {m}\n"
        chk s!"{file} may not import {m}" 1 "gate-imports" s!"gate/{file}:1:" (some 1)
      rm s!"gate-imports/gate/{file}"

    for file in ["MitosTable.lean", "MitosTable/Row.lean"] do
      put s!"table/core/{file}" "import Mathlib.Data.List.Nodup\nimport Init.Data.List.SplitOn.Basic\n"
      chk s!"core/{file} may import the libraries" 0 "table" zero (some 0)
      for m in ["Mitos.Core", "Mitos.Impl.Resolve", "MitosGate.Util", "Lean", "Lean.Data.Json"] do
        put s!"table/core/{file}" s!"import {m}\n"
        chk s!"core/{file} may not import {m}" 1 "table" s!"core/{file}:1:" (some 1)
      rm s!"table/core/{file}"
    put "table/core/MitosTableX.lean" "import Mitos.Impl.Resolve\n"
    chk "a MitosTable lookalike is an implementation file" 0 "table" zero (some 0)
    rm "table/core/MitosTableX.lean"
    for scope in ["Mitos/Core", "Mitos/Impl", "Mitos/Proofs", "Challenge"] do
      put s!"table/core/{scope}/A.lean" "import MitosTable\n"
      chk s!"core/{scope} may not import the shared table reader" 1 "table" s!"core/{scope}/A.lean:1:" (some 1)
      rm s!"table/core/{scope}/A.lean"
    put "table/gate/MitosGate/Corpus.lean" "import MitosTable\n"
    chk "the gate may import the shared table reader" 0 "table" zero (some 0)
    put "table/gate/MitosGate/Corpus.lean" "import MitosTableX\n"
    chk "the gate may not import a lookalike of the shared table reader" 1 "table"
      "gate/MitosGate/Corpus.lean:1:" (some 1)
    rm "table/gate/MitosGate/Corpus.lean"
    for file in ["gate/MitosGate/Base/X.lean", "gate/vendor/l4yaml/X.lean", "gate-test/MitosGateTest/Suite/X.lean"] do
      put s!"table/{file}" "import MitosTable\n"
      chk s!"{file} may not import the shared table reader" 1 "table" s!"{file}:1:" (some 1)
      rm s!"table/{file}"

    let source := "protocol/core/MitosProtocol/Identifier.lean"
    put source "import Std\n"
    chk "the protocol may import libraries" 0 "protocol" zero (some 0)
    for m in ["Mitos.Core", "Mitos.Impl.Resolve", "MitosTable", "MitosGate.Accept", "MitosRun.Extract"] do
      put source s!"import {m}\n"
      chk s!"the protocol may not import {m}" 1 "protocol" "core/MitosProtocol/Identifier.lean:1:" (some 1)
    rm source
    let consumer := "protocol/gate/MitosGate/Accept.lean"
    put consumer "import MitosProtocol.Identifier\n"
    chk "the gate may import the identifier rule" 0 "protocol" zero (some 0)
    put consumer "import MitosProtocol.PathList\n"
    chk "the gate may import the path-list contract" 0 "protocol" zero (some 0)
    put consumer "import MitosProtocol.PathClass\n"
    chk "the gate may import the path-class contract" 0 "protocol" zero (some 0)
    put consumer "import MitosProtocol.ByteSplit\n"
    chk "the gate may import the byte splitters" 0 "protocol" zero (some 0)
    for m in ["MitosProtocol", "MitosProtocol.Other", "MitosProtocol.IdentifierX", "MitosProtocol.PathListX",
        "MitosProtocol.PathClassX", "MitosProtocol.ByteSplitX"] do
      put consumer s!"import {m}\n"
      chk s!"the gate may not import {m}" 1 "protocol" "gate/MitosGate/Accept.lean:1:" (some 1)
    rm consumer
    for file in ["core/Mitos/Core/A.lean", "core/Mitos/Impl/A.lean", "core/Mitos/Proofs/A.lean",
        "core/Challenge/A.lean", "gate/MitosGate/Base/A.lean", "gate/MitosGate/Yaml.lean",
        "gate/vendor/l4yaml/A.lean", "gate-test/A.lean"] do
      put s!"protocol/{file}" "import MitosProtocol.Identifier\n"
      chk s!"{file} may not import the identifier rule" 1 "protocol" s!"{file}:1:" (some 1)
      put s!"protocol/{file}" "import MitosProtocol.PathList\n"
      chk s!"{file} may not import the path-list contract" 1 "protocol" s!"{file}:1:" (some 1)
      put s!"protocol/{file}" "import MitosProtocol.PathClass\n"
      chk s!"{file} may not import the path-class contract" 1 "protocol" s!"{file}:1:" (some 1)
      put s!"protocol/{file}" "import MitosProtocol.ByteSplit\n"
      chk s!"{file} may not import the byte splitters" 1 "protocol" s!"{file}:1:" (some 1)
      rm s!"protocol/{file}"

    put "lake-prefix/core/.lakex/Bad.lean" "import Lean\n"
    chk "a core/.lake prefix lookalike is still checked" 1 "lake-prefix" "core/.lakex/Bad.lean:1:" (some 1)

    for d in ["c0b/core/Challenge", "c0b/core/Mitos/Core", "c0b/gate/MitosGate/Base", "c0b/gate/vendor/l4yaml"] do
      mk d
    for m in ["Mathlib.Data.List.Nodup", "Batteries.Data.List.Perm", "Cslib.Init"] do
      put "c0b/gate/MitosGate/Base/Source.lean" s!"import {m}\n"
      chk s!"Base may import {m}" 0 "c0b" zero (some 0)
      rm "c0b/gate/MitosGate/Base/Source.lean"
      put "c0b/gate/vendor/l4yaml/Source.lean" s!"import {m}\n"
      chk s!"the vendor layer may import {m}" 0 "c0b" zero (some 0)
      rm "c0b/gate/vendor/l4yaml/Source.lean"
      put "c0b/core/Challenge/Source.lean" s!"import {m}\n"
      chk s!"Challenge may import {m}" 0 "c0b" zero (some 0)
    put "c0b/core/Challenge/Source.lean" "import Mitos.Impl.Resolve\n"
    chk "Challenge cannot import Mitos.Impl.Resolve" 1 "c0b" "core/Challenge/Source.lean:1:" (some 1)
    put "c0b/core/Challenge/Source.lean" "import Mitos.Core.Spec\n"
    chk "Challenge may import the resolver spec" 0 "c0b" zero (some 0)
    put "c0b/core/Mitos/Core.lean" "import Mitos.Core.Fact\n"
    put "c0b/core/Mitos/Core/Fact.lean" "import Batteries.Data.List.Basic\n"
    chk "a surface file may import Batteries" 0 "c0b" zero (some 0)
    rm "c0b/core/Mitos/Core/Fact.lean"
    put "c0b/core/Mitos/Core.lean" "import Mathlib.Data.List.Nodup\n"
    chk "the plugin surface root may import Mathlib.Data.List.Nodup" 0 "c0b" zero (some 0)
    put "c0b/core/Mitos/Core.lean" "import Mitos.Impl.Resolve\n"
    chk "the plugin surface root may not import Mitos.Impl.Resolve" 1 "c0b" "core/Mitos/Core.lean:1:" (some 1)
    rm "c0b/core/Mitos/Core.lean"
    for m in ["MathlibX.Foo", "Mitos.Core", "Mitos.Impl.Resolve", "Mitos.Proofs.Resolver"] do
      put "c0b/gate/MitosGate/Source.lean" s!"import {m}\n"
      chk s!"the gate may not import {m}" 1 "c0b" "gate/MitosGate/Source.lean:1:" (some 1)
    rm "c0b/gate/MitosGate/Source.lean"

    put "bench/tools/BenchTest/Suite/Trial.lean" "import MitosGateTest.Suite\n"
    put "bench/tools/Bench/Acceptance.lean" "import MitosGate.AcceptanceEvidence\n"
    put "bench/tools/PRTest/Suite/Land.lean" "import PR.Client\nimport TestSupport.Offline\n"
    put "bench/tools/TestSupport/Offline.lean" "import MitosGateTest.Workspace\n"
    put "bench/tools/PR/Main.lean" "import PR.Client\n"
    chk "benchmark and test dependencies" 0 "bench" zero (some 0)
    for m in ["MitosGateTest.Suite", "BenchTest.Suite.Trial", "PRTest.Suite.Land", "TestSupport.Offline"] do
      for p in ["tools/Bench/Acceptance.lean", "tools/PR/Main.lean", "gate/MitosGate/Something.lean"] do
        put s!"bench/{p}" s!"import {m}\n"
        chk s!"{p} cannot import {m}" 1 "bench" s!"{p}:1:" (some 1)
        rm s!"bench/{p}"
    let suiteA := "gate-test/gate-test/MitosGateTest/Suite/A.lean"
    for m in ["Init", "Std", "Lean.Elab.Command", "MitosGate.SuitesCli", "MitosGateTest.Suite",
        "Mathlib.Data.List.Nodup", "Batteries.Data.List.Perm"] do
      put suiteA s!"import {m}\n"
      chk s!"gate-test may import {m}" 0 "gate-test" zero (some 0)
    for m in ["Mitos.Core", "Mitos.Core.Spec", "Mitos.Impl.Resolve", "Challenge.Resolver",
        "Models.ToyRequire", "MitosGateTestX.Suite", "MitosGateX.Util", "«MitosGateTest.Suite»",
        "Lake.Toml"] do
      put suiteA s!"import {m}\n"
      chk s!"gate-test may not import {m}" 1 "gate-test" "gate-test/MitosGateTest/Suite/A.lean:1:" (some 1)
    for m in [vendor, s!"{vendor}.Parser"] do
      put suiteA s!"import {m}\n"
      chk s!"gate-test may not import {m}, and may not name it" 1 "gate-test"
        "gate-test/MitosGateTest/Suite/A.lean:1:" (some 2)
    rm suiteA

    for file in ["MitosGate/Foo.lean", "MitosGate/Base/Foo.lean", "MitosGate/Yaml.lean",
        "vendor/l4yaml/Foo.lean", "Main.lean"] do
      for m in ["MitosGateTest", "MitosGateTest.Suite", "MitosGateTest.Suite.Reachability"] do
        put s!"firewall/gate/{file}" s!"import {m}\n"
        chk s!"gate/{file} may not import the test library ({m})" 1 "firewall" s!"gate/{file}:1:" (some 1)
      rm s!"firewall/gate/{file}"
    for file in ["MitosGateTest/Suite/X.lean", "MitosGate/Yaml.lean", "vendor/l4yaml/X.lean", "Root.lean"] do
      put s!"test-seam/gate-test/{file}" s!"-- {vendor}\n"
      chk s!"gate-test/{file} may not name the vendor, whatever its path" 1 "test-seam"
        s!"gate-test/{file}:" (some 1)
      rm s!"test-seam/gate-test/{file}"

  let policy ← Workspace.runGate root #["imports", "--policy"] (some root) (timeoutMs := some 120000)
  expect "imports --policy prints all 15 rows" (policy.exitCode == 0 && policy.stdout == expectedPolicy)
    s!"imports --policy changed (exit {policy.exitCode}): {policy.stdout}"
  let roots := otherPathRoots policy.stdout
  let pins := pinnedNames (← IO.FS.readFile (root / "lake-manifest.json"))
  expect "a package name is read from lake-manifest.json" (!pins.isEmpty)
    "no package name read from lake-manifest.json"
  for pkg in pins do
    expect s!"the pinned package {pkg} is a library root" (roots.any (·.toLower == pkg.toLower))
      s!"the pinned package {pkg} is not a library root"

  let out ← Workspace.runGate root #["imports", "--unknown"] (some root) (timeoutMs := some 120000)
  expect "imports rejects an unknown option with usage"
    (out.exitCode == 2 && Workspace.has (out.stdout ++ out.stderr) "mitos-gate imports [--policy]")
    s!"imports unknown option: exit {out.exitCode}"

  check root root "the repository reports no import violation" 0 zero

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Imports
