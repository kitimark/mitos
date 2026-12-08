namespace MitosGate.Imports

def toolchainRoots : List String := ["Init", "Std"]

def packageRoots : List String := ["Batteries", "Mathlib"]

def libraryRoots : List String := toolchainRoots ++ packageRoots

def vendorName : String := "L4" ++ "YAML"

def seamFile : System.FilePath := "gate/MitosGate/Yaml.lean"

/-- The library of `lake test` (`gate-test/`), which `mitos-gate` never links. -/
def testRoot : String := "MitosGateTest"

inductive Layer where
  | spec
  | surface
  | impl
  | proofs
  | challenge
  | base
  | seam
  | vendor
  | gate
  | gateTest
  | plugin
  | examples
  | outside
  deriving DecidableEq, Repr

def Layer.allowed : Layer → List String
  | .spec => libraryRoots ++ ["Mitos.Core"]
  | .surface => toolchainRoots ++ ["Mitos.Core"]
  | .impl => libraryRoots ++ ["Mitos.Core", "Mitos.Impl"]
  | .proofs => libraryRoots ++ ["Mitos.Core", "Mitos.Impl", "Mitos.Proofs"]
  | .challenge => toolchainRoots ++ ["Mitos.Core"]
  | .base => toolchainRoots ++ ["Lean.Data.Json", "MitosGate.Base"]
  | .seam => libraryRoots ++ ["Lean", "MitosGate", vendorName]
  | .vendor => toolchainRoots ++ ["Lean", vendorName]
  | .gate => libraryRoots ++ ["Lean", "MitosGate"]
  | .gateTest => libraryRoots ++ ["Lean", "MitosGate", testRoot]
  | .plugin => toolchainRoots ++ ["Mitos.Core", "Models"]
  | .examples => ["Init", "Mitos.Core"]
  | .outside => []

def Layer.all : List Layer :=
  [.spec, .surface, .impl, .proofs, .challenge, .base, .seam, .vendor, .gate, .gateTest, .plugin,
    .examples, .outside]

theorem Layer.mem_all (l : Layer) : l ∈ Layer.all := by
  cases l <;> decide

def Layer.closed : List Layer :=
  [.surface, .challenge, .base, .vendor, .plugin, .examples, .outside]

theorem closed_never_package (l : Layer) (hl : l ∈ Layer.closed) (r : String)
    (hr : r ∈ packageRoots) : r ∉ l.allowed := by
  simp only [Layer.closed, List.mem_cons, List.not_mem_nil, or_false] at hl
  simp only [packageRoots, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> decide

theorem open_on_libraries (l : Layer) (hl : l ∉ Layer.closed) (r : String)
    (hr : r ∈ libraryRoots) : r ∈ l.allowed := by
  simp only [libraryRoots, toolchainRoots, packageRoots, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  cases l <;> first
    | exact absurd (by decide) hl
    | (rcases hr with rfl | rfl | rfl | rfl <;> decide)

/-- The first component of an import root. `Lint.moduleAllowed` matches an import against a root
component by component, so an import is allowed by a root only when their first components are
equal. -/
def rootHead (r : String) : List Char := r.toList.takeWhile (· != '.')

/-- Only `gate-test/` may import the test library: no other layer, those of `gate/` included, has a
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
  ⟨"core/Challenge", .tree, .challenge⟩,
  ⟨"core", .tree, .impl⟩,
  ⟨"gate/MitosGate/Base", .tree, .base⟩,
  ⟨"gate/vendor/l4yaml", .tree, .vendor⟩,
  ⟨seamFile, .file, .seam⟩,
  ⟨"gate", .tree, .gate⟩,
  ⟨"gate-test", .tree, .gateTest⟩]

def Row.matches (r : Row) (file : System.FilePath) : Bool :=
  match r.reach with
  | .file => r.path.components == file.components
  | .tree => r.path.components.isPrefixOf file.components ||
      (r.path.withExtension "lean").components == file.components

inductive Closure where
  | reached (paths : List String)
  | unreadable

def layerOf (file : System.FilePath) (rel : String) (surface : Closure) : Layer :=
  match rows.find? (·.matches file) with
  | some { layer := .spec, .. } =>
    match surface with
    | .reached paths => if paths.contains rel then .surface else .spec
    | .unreadable => .surface
  | some r => r.layer
  | none => .outside

def allowedFor (file : System.FilePath) (rel : String) (surface : Closure) : List String :=
  (layerOf file rel surface).allowed

theorem layerOf_surface_of_mem {file : System.FilePath} {rel : String} {reached : List String}
    (hspec : (rows.find? (·.matches file)).map Row.layer = some .spec)
    (hmem : reached.contains rel = true) :
    layerOf file rel (.reached reached) = .surface := by
  unfold layerOf
  cases h : rows.find? (·.matches file) with
  | none => simp [h] at hspec
  | some r =>
    obtain ⟨p, e, l⟩ := r
    simp only [h, Option.map_some, Option.some.injEq] at hspec
    subst hspec
    simpa using hmem

theorem layerOf_unreadable_of_spec {file : System.FilePath} {rel : String}
    (hspec : (rows.find? (·.matches file)).map Row.layer = some .spec) :
    layerOf file rel .unreadable = .surface := by
  unfold layerOf
  cases h : rows.find? (·.matches file) with
  | none => simp [h] at hspec
  | some r =>
    obtain ⟨p, e, l⟩ := r
    simp only [h, Option.map_some, Option.some.injEq] at hspec
    subst hspec
    rfl
#guard rows.all fun r => r.path.components.head? != some "gate" ||
  r.layer.allowed.all fun root => (root.splitOn ".").head? != some "Mitos"

def Layer.place : Layer → String
  | .spec => "core/Mitos/Core outside the closure (resolver spec)"
  | .surface => "closure of core/Mitos/Core.lean (plugin surface)"
  | .impl => "core/Mitos/Impl and other core/"
  | .proofs => "core/Mitos/Proofs"
  | .challenge => "core/Challenge"
  | .base => "gate/MitosGate/Base.lean and gate/MitosGate/Base/"
  | .seam => seamFile.toString
  | .vendor => "gate/vendor/l4yaml"
  | .gate => "other gate/"
  | .gateTest => "gate-test/ (lake test)"
  | .plugin => "a judged plugin or model module"
  | .examples => "a model's examples module"
  | .outside => "any other path"

def describe : List String :=
  Layer.all.map fun l => s!"{l.place}: {", ".intercalate l.allowed}"

def sayRoots : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => a ++ " and " ++ b
  | a :: rest => a ++ ", " ++ sayRoots rest

#guard sayRoots Layer.surface.allowed == "Init, Std and Mitos.Core"
#guard sayRoots Layer.plugin.allowed == "Init, Std, Mitos.Core and Models"

#guard allowedFor "core/Mitos/Impl/Resolve.lean" "Mitos/Impl/Resolve.lean" .unreadable ==
  ["Init", "Std", "Batteries", "Mathlib", "Mitos.Core", "Mitos.Impl"]
#guard allowedFor "core/Mitos/Core/Graph.lean" "Mitos/Core/Graph.lean"
  (.reached ["Mitos/Core.lean"]) == Layer.spec.allowed
#guard allowedFor "core/Mitos/Core/Fact.lean" "Mitos/Core/Fact.lean"
  (.reached ["Mitos/Core.lean", "Mitos/Core/Fact.lean"]) == Layer.surface.allowed
#guard allowedFor "core/Mitos/Core/Graph.lean" "Mitos/Core/Graph.lean" .unreadable ==
  Layer.surface.allowed
#guard allowedFor "core/Challenge/Resolver.lean" "Challenge/Resolver.lean" .unreadable ==
  Layer.challenge.allowed
#guard allowedFor "gate/MitosGate/RunLog.lean" "" .unreadable ==
  ["Init", "Std", "Batteries", "Mathlib", "Lean", "MitosGate"]
#guard allowedFor "gate/MitosGate/Base/Text.lean" "" .unreadable == Layer.base.allowed
#guard allowedFor "gate/vendor/l4yaml/Parser.lean" "" .unreadable == Layer.vendor.allowed
#guard allowedFor "gate/MitosGate/Yaml.lean" "" .unreadable ==
  ["Init", "Std", "Batteries", "Mathlib", "Lean", "MitosGate", vendorName]
#guard allowedFor "eval/score/Score.lean" "" .unreadable == []
#guard allowedFor "core/Mitos/Core.lean" "Mitos/Core.lean" (.reached ["Mitos/Core.lean"]) ==
  Layer.surface.allowed
#guard allowedFor "core/Mitos/Core.lean" "Mitos/Core.lean" .unreadable == Layer.surface.allowed
#guard allowedFor "gate/MitosGate/Base.lean" "" .unreadable == Layer.base.allowed
#guard allowedFor "core/Mitos/CoreX.lean" "Mitos/CoreX.lean" .unreadable == Layer.impl.allowed
#guard allowedFor "gate-test/MitosGateTest/Main.lean" "" .unreadable ==
  ["Init", "Std", "Batteries", "Mathlib", "Lean", "MitosGate", "MitosGateTest"]
#guard allowedFor "gate-tests/X.lean" "" .unreadable == []
#guard allowedFor "gate/MitosGateTest/X.lean" "" .unreadable == Layer.gate.allowed
#guard (rows.filter (·.layer == .gateTest)).map (·.path.toString) == ["gate-test"]

end MitosGate.Imports
