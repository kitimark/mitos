module

public import Mitos.Core
public import Models.GoFiles

@[expose] public section

/-!
# The file policy of a Lean repository

A Lean model reads a file's bytes and never its path. This policy says what the path adds, by its
folders and its file name alone (#1390). The first rule that applies decides.

1. A name that is not a module's, `<name>.lean`, is `other`. So is `lakefile.lean`, which is a program
   that Lake runs and not a module of a library.
2. Under `eval/cheats`, or `cases`, `cases-json`, `cases-response`, `cases-snapshot`,
   `cases-query` or `cases-modules` in `eval/mutants`, at the root of the repository, or under a folder
   `testdata` at any depth, the file is a `fixture`: an attack or a mutant that a check must refuse, or
   another input of a test.
3. Under a folder `vendor`, it is a copy of another project's code: `vendored`. Unlike Go's, it is read,
   because a Lake target builds it as it builds the repository's own.
4. Under a folder named `test`, `tests`, `gate-test` or `TestSupport`, or one whose name ends in `Test`
   or `Tests`, such as `RunTest`, it is a `test`.
5. So is the root module of such a library, such as `run/RunTest.lean`: a name that ends in `Test.lean`
   or `Tests.lean` with no capitalised folder above it. A module below a library's own folder is not
   one, such as Mathlib's `Mathlib/Analysis/Calculus/DerivativeTest.lean`. The path cannot tell those
   from a test kept beside the code, such as Mathlib's `Cache/Test.lean`, which is `source` here.
6. Any other file is `source`.

Names are compared exactly, with their case. The policy excludes no file, and it never says `example` or
`generated`: Mitos ships the models under `examples/acme`, and Lean has no name that says a tool wrote
the file. A file that says so in its first line is `source` here.
-/

namespace Models.LeanFiles

open Mitos (Role FileClass)

/-- Whether the name is that of a module's file. -/
def isModuleFile (name : List Char) : Bool :=
  ".lean".toList.isSuffixOf name && name != ".lean".toList && name != "lakefile.lean".toList

/-- The folders, from the root, whose files a check must refuse. -/
def attackFolders : List (List (List Char)) :=
  [["eval", "cheats"], ["eval", "mutants", "cases"], ["eval", "mutants", "cases-json"],
    ["eval", "mutants", "cases-response"], ["eval", "mutants", "cases-snapshot"],
    ["eval", "mutants", "cases-query"], ["eval", "mutants", "cases-modules"]].map (·.map String.toList)

def isFixture (dirs : List (List Char)) : Bool :=
  attackFolders.any (·.isPrefixOf dirs) || decide ("testdata".toList ∈ dirs)

def isVendored (dirs : List (List Char)) : Bool := decide ("vendor".toList ∈ dirs)

/-- The folder names that say their code is for tests, apart from the endings. -/
def testFolders : List (List Char) :=
  ["test", "tests", "gate-test", "TestSupport"].map String.toList

def endsInTest (name : List Char) : Bool :=
  "Test".toList.isSuffixOf name || "Tests".toList.isSuffixOf name

def isTestFolder (d : List Char) : Bool := decide (d ∈ testFolders) || endsInTest d

def capitalised (d : List Char) : Bool := d.head?.any Char.isUpper

/-- The file is the root module of a library of tests. -/
def isTestRoot (dirs : List (List Char)) (name : List Char) : Bool :=
  endsInTest (name.take (name.length - ".lean".length)) && !dirs.any capitalised

def role (dirs : List (List Char)) (name : List Char) : Role :=
  if isFixture dirs then .fixture
  else if isVendored dirs then .vendored
  else if dirs.any isTestFolder || isTestRoot dirs name then .test
  else .source

/-- The class of a path in a repository that holds Lean code. -/
def classify (path : String) : FileClass :=
  let (dirs, name) := GoFiles.parts path
  if isModuleFile name then .read (role dirs name) else .other

theorem classify_read_iff {path : String} {r : Role} :
    classify path = .read r ↔ isModuleFile (GoFiles.parts path).2 = true ∧
      role (GoFiles.parts path).1 (GoFiles.parts path).2 = r := by
  unfold classify
  cases h : isModuleFile (GoFiles.parts path).2 <;> simp [h]

/-- The policy leaves out a path only for its name, and never says that it excludes one. -/
theorem classify_eq_other_iff {path : String} :
    classify path = .other ↔ isModuleFile (GoFiles.parts path).2 = false := by
  unfold classify
  cases h : isModuleFile (GoFiles.parts path).2 <;> simp [h]

theorem classify_ne_excluded (path : String) (why : Mitos.Exclusion) :
    classify path ≠ .excluded why := by
  unfold classify
  cases h : isModuleFile (GoFiles.parts path).2 <;> simp [h]

theorem role_eq_fixture_iff {dirs : List (List Char)} {name : List Char} :
    role dirs name = .fixture ↔
      (∃ d ∈ attackFolders, d <+: dirs) ∨ "testdata".toList ∈ dirs := by
  have : role dirs name = .fixture ↔ isFixture dirs = true := by
    unfold role
    cases isFixture dirs <;> cases isVendored dirs <;>
      cases (dirs.any isTestFolder || isTestRoot dirs name) <;> simp
  rw [this]
  simp only [isFixture, Bool.or_eq_true, List.any_eq_true, List.isPrefixOf_iff_prefix,
    decide_eq_true_eq]

/-- A copy is `vendored` unless a check must refuse it, whatever test folder it brings along. -/
theorem role_eq_vendored_iff {dirs : List (List Char)} {name : List Char} :
    role dirs name = .vendored ↔ isFixture dirs = false ∧ "vendor".toList ∈ dirs := by
  have : role dirs name = .vendored ↔ isFixture dirs = false ∧ isVendored dirs = true := by
    unfold role
    cases isFixture dirs <;> cases isVendored dirs <;>
      cases (dirs.any isTestFolder || isTestRoot dirs name) <;> simp
  rw [this, isVendored, decide_eq_true_eq]

theorem role_eq_test_iff {dirs : List (List Char)} {name : List Char} :
    role dirs name = .test ↔ isFixture dirs = false ∧ isVendored dirs = false ∧
      ((∃ d ∈ dirs, isTestFolder d = true) ∨ isTestRoot dirs name = true) := by
  rw [← List.any_eq_true, ← Bool.or_eq_true]
  unfold role
  cases isFixture dirs <;> cases isVendored dirs <;>
    cases (dirs.any isTestFolder || isTestRoot dirs name) <;> simp

/-- An import of a file read as `source` is not from an attack, a copy or a test. -/
theorem role_eq_source_iff {dirs : List (List Char)} {name : List Char} :
    role dirs name = .source ↔ isFixture dirs = false ∧ isVendored dirs = false ∧
      (∀ d ∈ dirs, isTestFolder d = false) ∧ isTestRoot dirs name = false := by
  have : (∀ d ∈ dirs, isTestFolder d = false) ↔ dirs.any isTestFolder = false := by simp
  rw [this, ← Bool.or_eq_false_iff]
  unfold role
  cases isFixture dirs <;> cases isVendored dirs <;>
    cases (dirs.any isTestFolder || isTestRoot dirs name) <;> simp

theorem role_ne_example (dirs : List (List Char)) (name : List Char) :
    role dirs name ≠ .example ∧ role dirs name ≠ .generated := by
  unfold role
  cases isFixture dirs <;> cases isVendored dirs <;>
    cases (dirs.any isTestFolder || isTestRoot dirs name) <;> simp

theorem classify_cases :
    ["core/Mitos/Core/Role.lean", "gate/Main.lean", "examples/acme/Models/GoMod.lean",
      "Mathlib.lean", "gate/vendorish/A.lean", "docs/eval/cheats/A.lean", "Latest/A.lean",
      "lakefile.lean", "sub/lakefile.lean", "lakefile.lean/A.lean", "lean-toolchain", "A.lean.orig",
      "src/.lean", "", "mylakefile.lean", "eval/oracle/leanimport/parse.lean"].map classify =
    [.read .source, .read .source, .read .source,
      .read .source, .read .source, .read .source, .read .source,
      .other, .other, .read .source, .other, .other,
      .other, .other, .read .source, .read .source] := by
  decide

theorem classify_fixture_cases :
    ["eval/cheats/sorry/Plugins/ToyRequire.lean", "eval/mutants/cases/all_confirmed/Refute.lean",
      "eval/mutants/cases-json/pair_raw_control/Refute.lean",
      "eval/mutants/cases-response/parse_guesses/Refute.lean",
      "eval/mutants/cases-snapshot/read_takes_a_file_twice/Refute.lean",
      "eval/mutants/cases-query/second_target_hidden/Refute.lean",
      "eval/mutants/cases-modules/two_imports_merged/Refute.lean",
      "eval/oracle/leandecl/testdata/cases/old/demo/Demo/Gone.lean", "eval/cheats/a/vendor/B.lean",
      "vendor/x/testdata/A.lean", "gate-test/testdata/A.lean", "eval/cheats.lean",
      "eval/mutants/Mutants/Lint.lean", "eval/cheatsheet/A.lean"].map classify =
    [.read .fixture, .read .fixture, .read .fixture, .read .fixture, .read .fixture,
      .read .fixture, .read .fixture, .read .fixture, .read .fixture, .read .fixture, .read .fixture,
      .read .source, .read .source, .read .source] := by
  decide

theorem classify_vendored_cases :
    ["gate/vendor/l4yaml/L4YAML/Parser.lean", "vendor/x/test/A.lean", "vendor/x/XTest.lean",
      "Vendor/A.lean", "gate/MitosGate/Vendor.lean"].map classify =
    [.read .vendored, .read .vendored, .read .vendored, .read .source, .read .source] := by
  decide

theorem classify_test_cases :
    ["gate-test/MitosGateTest/Main.lean", "gate-test/LintLibraries.lean", "run/RunTest/Suite/Git.lean",
      "tools/TestSupport/Offline.lean", "BatteriesTest/array.lean", "CslibTests/LTS.lean",
      "test/A.lean", "a/tests/A.lean", "run/RunTest.lean", "CslibTests.lean", "Test.lean",
      "Mathlib/Analysis/Calculus/DerivativeTest.lean", "Cache/Test.lean", "tools/Bench/Main.lean",
      "Contest/A.lean", "Testing/A.lean", "run/Latest.lean", "gate/MitosGate/FooTest.lean",
      "Foo/bar/XTest.lean", "myLib/XTest.lean"].map classify =
    [.read .test, .read .test, .read .test, .read .test, .read .test, .read .test,
      .read .test, .read .test, .read .test, .read .test, .read .test,
      .read .source, .read .source, .read .source,
      .read .source, .read .source, .read .source, .read .source,
      .read .source, .read .test] := by
  decide

end Models.LeanFiles
