module

@[expose] public section

namespace MitosGate.Imports

def libraryRoots : List String :=
  ["Init", "Std", "Batteries", "Mathlib", "Cslib", "Aesop", "Qq", "Plausible", "ProofWidgets",
    "ImportGraph", "LeanSearchClient", "Cli"]

def vendorName : String := "L4" ++ "YAML"

def seamFile : System.FilePath := "gate/MitosGate/Yaml.lean"

/-- The TOML reader of the pinned toolchain's Lake, the one `lake` reads a `lakefile.toml` with.
The gate reads `run/lakefile.toml` with it (`MitosGate.RunBoundary`). Only this part of Lake is a
root: `Lake.Load` and the rest, which can elaborate a `lakefile.lean`, stay out of `gate/`. -/
def lakeToml : String := "Lake.Toml"

/-- The table reader the gate and the runner share (`core/MitosTable.lean`, its own library in
core's package). `run/` requires only `mitos-core`, and the gate imports no `Mitos.*` module, so it
lives in core's package under a root that is not `Mitos`. -/
def tableRoot : String := "MitosTable"

/-- The modules the gate imports from the neutral protocol library. -/
def identifierRoot : String := "MitosProtocol.Identifier"
def pathListRoot : String := "MitosProtocol.PathList"
def pathClassRoot : String := "MitosProtocol.PathClass"
def byteSplitRoot : String := "MitosProtocol.ByteSplit"

/-- The library of `lake test` (gate and engineering-tool tests), which `mitos-gate` never links. -/
def testRoot : String := "MitosGateTest"

inductive Layer where
  | spec
  | impl
  | proofs
  | table
  | protocol
  | base
  | seam
  | vendor
  | gate
  | tool
  | gateTest
  | plugin
  | examples
  | outside
  deriving DecidableEq, Repr

def Layer.own : Layer → List String
  | .spec => ["Mitos.Core"]
  | .impl => ["Mitos.Core", "Mitos.Impl"]
  | .proofs => ["Mitos.Core", "Mitos.Impl", "Mitos.Proofs"]
  | .table | .protocol => []
  | .base => ["Lean.Data.Json", "MitosGate.Base"]
  | .seam => ["Lean", "MitosGate", vendorName]
  | .vendor => ["Lean", vendorName]
  | .gate => ["Lean", "MitosGate", lakeToml, tableRoot, identifierRoot, pathListRoot,
    pathClassRoot, byteSplitRoot]
  | .tool => ["Lean", "MitosGate", "Bench", "PR"]
  | .gateTest => ["Lean", "MitosGate", testRoot, "Bench", "PR", "TestSupport"]
  | .plugin => ["Mitos.Core", "Models"]
  | .examples => ["Mitos.Core"]
  | .outside => []

def Layer.allowed (l : Layer) : List String := libraryRoots ++ l.own

def Layer.all : List Layer :=
  [.spec, .impl, .proofs, .table, .protocol, .base, .seam, .vendor, .gate, .tool, .gateTest, .plugin,
    .examples, .outside]

/-- The folder of `Plugins/` whose modules every plugin may import. No plugin has this name. -/
def sharedPlugins : String := "Shared"

/-- The roots in `Plugins/` that the file `rel` of the workspace may import when it is judged as a part
of `plugin`: the plugin's own modules and the shared ones, and in `Plugins/Shared/` only the shared
ones. -/
def pluginRoots (plugin rel : String) : List String :=
  let shared := "Plugins." ++ sharedPlugins
  if ["Plugins", sharedPlugins].isPrefixOf (rel.splitOn "/") then [shared]
  else ["Plugins." ++ plugin, shared]

/-- What the file `rel` of `plugin` may import. A model keeps the row `Layer.plugin` alone. -/
def pluginAllowed (plugin rel : String) : List String :=
  Layer.plugin.allowed ++ pluginRoots plugin rel

theorem Layer.mem_all (l : Layer) : l ∈ Layer.all := by
  cases l <;> decide

theorem libraries_everywhere (l : Layer) {r : String} (hr : r ∈ libraryRoots) :
    r ∈ l.allowed :=
  List.mem_append_left _ hr

/-- The first component of an import root. `Lint.moduleAllowed` matches an import against a root
component by component, so an import is allowed by a root only when their first components are
equal. -/
def rootHead (r : String) : List Char := r.toList.takeWhile (· != '.')

/-- Only the test layer may import the test library: no other layer, those of `gate/` included, has a
root whose first component is `MitosGateTest`. So nothing `mitos-gate` links imports a test
module. -/
theorem gate_never_imports_test (l : Layer) (hl : l ≠ .gateTest) :
    ∀ r ∈ l.allowed, rootHead r ≠ testRoot.toList := by
  cases l <;> first | exact absurd rfl hl | decide

/-- `gate-test/` imports no core module: no root it may import starts with `Mitos`. -/
theorem gateTest_never_imports_core :
    ∀ r ∈ Layer.gateTest.allowed, rootHead r ≠ "Mitos".toList := by
  decide

/-- `gate-test/` imports no vendored module directly; it reaches the vendor only through the seam. -/
theorem gateTest_never_imports_vendor :
    ∀ r ∈ Layer.gateTest.allowed, rootHead r ≠ vendorName.toList := by
  decide

/-- The shared table reader imports only the libraries: no core module, no gate module. -/
theorem table_imports_only_libraries : Layer.table.allowed = libraryRoots := by
  simp [Layer.allowed, Layer.own]

/-- Only the gate's own layer may import the shared table reader; core's layers never do, so the
spec does not depend on it. -/
theorem table_only_in_gate (l : Layer) (hl : l ≠ .gate) :
    ∀ r ∈ l.allowed, rootHead r ≠ tableRoot.toList := by
  cases l <;> first | exact absurd rfl hl | decide

/-- The protocol can depend on the pinned libraries alone. -/
theorem protocol_imports_only_libraries : Layer.protocol.allowed = libraryRoots := by
  simp [Layer.allowed, Layer.own]

/-- Among the layers checked here, only the gate may consume the protocol. -/
theorem protocol_only_in_gate (l : Layer) (hl : l ≠ .gate) :
    ∀ r ∈ l.allowed, rootHead r ≠ "MitosProtocol".toList := by
  cases l <;> first | exact absurd rfl hl | decide

theorem dependencies_everywhere (l : Layer) :
    ∀ r ∈ ["Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient", "Cli"],
      r ∈ l.allowed :=
  fun _ hr => libraries_everywhere l (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

inductive Reach where
  | file
  | tree

structure Row where
  path  : System.FilePath
  reach : Reach
  layer : Layer

def rows : List Row := [
  ⟨"core/Mitos/Core", .tree, .spec⟩,
  ⟨"core/Mitos/Proofs", .tree, .proofs⟩,
  ⟨"core/MitosTable", .tree, .table⟩,
  ⟨"core/MitosProtocol", .tree, .protocol⟩,
  ⟨"core", .tree, .impl⟩,
  ⟨"gate/MitosGate/Base", .tree, .base⟩,
  ⟨"gate/vendor/l4yaml", .tree, .vendor⟩,
  ⟨seamFile, .file, .seam⟩,
  ⟨"gate", .tree, .gate⟩,
  ⟨"gate-test", .tree, .gateTest⟩,
  ⟨"tools/Bench", .tree, .tool⟩,
  ⟨"tools/PR", .tree, .tool⟩,
  ⟨"tools/PRTest", .tree, .gateTest⟩,
  ⟨"tools/TestSupport", .tree, .gateTest⟩,
  ⟨"tools/BenchTest", .tree, .gateTest⟩]

def Row.matches (r : Row) (file : System.FilePath) : Bool :=
  match r.reach with
  | .file => r.path.components == file.components
  | .tree => r.path.components.isPrefixOf file.components ||
      (r.path.withExtension "lean").components == file.components

def layerOf (file : System.FilePath) : Layer :=
  ((rows.find? (·.matches file)).map (·.layer)).getD .outside

def allowedFor (file : System.FilePath) : List String :=
  (layerOf file).allowed

#guard rows.all fun r => r.path.components.head? != some "gate" ||
  r.layer.allowed.all fun root => (root.splitOn ".").head? != some "Mitos"

def Layer.place : Layer → String
  | .spec => "core/Mitos/Core.lean and core/Mitos/Core/ (spec and plugin surface)"
  | .impl => "core/Mitos/Impl and other core/"
  | .proofs => "core/Mitos/Proofs"
  | .table => "core/MitosTable.lean and core/MitosTable/ (the shared table reader)"
  | .protocol => "core/MitosProtocol.lean and core/MitosProtocol/ (shared protocol)"
  | .base => "gate/MitosGate/Base.lean and gate/MitosGate/Base/"
  | .seam => seamFile.toString
  | .vendor => "gate/vendor/l4yaml"
  | .gate => "other gate/"
  | .tool => "tools/Bench/ and tools/PR/"
  | .gateTest => "gate-test/, tools/BenchTest/, tools/PRTest/ and tools/TestSupport/ (lake test)"
  | .plugin => "a judged plugin or model module (a plugin's files also Plugins.<P> and Plugins.Shared, a shared module only Plugins.Shared)"
  | .examples => "a model's examples module"
  | .outside => "any other path"

def describe : List String :=
  Layer.all.map fun l => s!"{l.place}: {", ".intercalate l.allowed}"

def sayRoots : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => a ++ " and " ++ b
  | a :: rest => a ++ ", " ++ sayRoots rest

#guard libraryRoots == ["Init", "Std", "Batteries", "Mathlib", "Cslib", "Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient", "Cli"]

#guard sayRoots Layer.plugin.allowed ==
  "Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli, Mitos.Core and Models"

#guard ["Plugins/P.lean", "Plugins/P/Run.lean", "Plugins/P/Shared/Run.lean", "Plugins/SharedX/Run.lean",
    "Plugins/Shared/Go/Rows.lean"].map (pluginRoots "P") ==
  [["Plugins.P", "Plugins.Shared"], ["Plugins.P", "Plugins.Shared"], ["Plugins.P", "Plugins.Shared"],
    ["Plugins.P", "Plugins.Shared"], ["Plugins.Shared"]]

#guard allowedFor "core/Mitos/Impl/Resolve.lean" ==
  libraryRoots ++ ["Mitos.Core", "Mitos.Impl"]
#guard allowedFor "core/Mitos/Core/Graph.lean" == Layer.spec.allowed
#guard allowedFor "core/Mitos/Core.lean" == Layer.spec.allowed
#guard allowedFor "gate/MitosGate/Accept.lean" ==
  libraryRoots ++ ["Lean", "MitosGate", "Lake.Toml", "MitosTable", "MitosProtocol.Identifier",
    "MitosProtocol.PathList", "MitosProtocol.PathClass", "MitosProtocol.ByteSplit"]
#guard allowedFor "core/MitosProtocol.lean" == libraryRoots
#guard allowedFor "core/MitosProtocol/Identifier.lean" == libraryRoots
#guard allowedFor "core/MitosProtocolX.lean" == Layer.impl.allowed
#guard allowedFor "core/MitosTable.lean" == libraryRoots
#guard allowedFor "core/MitosTable/X.lean" == libraryRoots
#guard allowedFor "core/MitosTableX.lean" == Layer.impl.allowed
#guard allowedFor "gate/MitosGate/Base/Text.lean" == Layer.base.allowed
#guard allowedFor "gate/MitosGate/Base.lean" == Layer.base.allowed
#guard allowedFor "gate/vendor/l4yaml/Parser.lean" == Layer.vendor.allowed
#guard allowedFor "gate/MitosGate/Yaml.lean" ==
  libraryRoots ++ ["Lean", "MitosGate", vendorName]
#guard allowedFor "eval/score/Score.lean" == libraryRoots
#guard allowedFor "core/Mitos/CoreX.lean" == Layer.impl.allowed
#guard allowedFor "gate-test/MitosGateTest/Main.lean" ==
  libraryRoots ++ ["Lean", "MitosGate", "MitosGateTest", "Bench", "PR", "TestSupport"]
#guard allowedFor "gate-tests/X.lean" == libraryRoots
#guard allowedFor "gate/MitosGateTest/X.lean" == Layer.gate.allowed
#guard (rows.filter (·.layer == .gateTest)).map (·.path.toString) ==
  ["gate-test", "tools/PRTest", "tools/TestSupport", "tools/BenchTest"]
#guard allowedFor "tools/Bench/Main.lean" == Layer.tool.allowed
#guard allowedFor "tools/BenchTest/Suite/Compare.lean" == Layer.gateTest.allowed

theorem no_bench_test_import (l : Layer) :
    ∀ r ∈ l.allowed, rootHead r ≠ "BenchTest".toList := by
  cases l <;> decide

theorem no_pr_test_import (l : Layer) :
    ∀ r ∈ l.allowed, rootHead r ≠ "PRTest".toList := by
  cases l <;> decide

theorem no_production_test_support (l : Layer) (hl : l ≠ .gateTest) :
    ∀ r ∈ l.allowed, rootHead r ≠ "TestSupport".toList := by
  cases l <;> first | exact absurd rfl hl | decide

end MitosGate.Imports
