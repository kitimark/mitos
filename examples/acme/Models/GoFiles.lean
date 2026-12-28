module

public import Mitos.Core

@[expose] public section

/-!
# The file policy of a Go repository

The Go models read a file's bytes and never its path. This policy says what the path adds, by its
folders and its file name alone. The first rule that applies decides.

1. Under a folder `vendor`, the file is a copy of another repository's code: `vendored`.
2. Under a folder `testdata`, it is a test's input, which package patterns such as `./...` leave out:
   `testdata`.
3. Under a folder whose name starts with `_` or `.`, or with such a name itself, those patterns
   leave it out too: `ignored`.
4. A name that ends in `_test.go` is a `test`.
5. Under a folder `example` or `examples`, it is an `example`.
6. Under a folder named `test`, `tests`, `testing`, `testutil`, `testutils`, `mock`, `mocks`, `fake`
   or `fakes`, it is a `test`: a helper or a test double that other tests import.
7. A name that ends in `.pb.go` or `.pb.gw.go`, or a `.go` name that starts with `zz_generated.`,
   is `generated`.
8. Any other file is `source`.

Names are compared exactly, with their case. A package under rule 2 or 3 can still be built when an
import names it, and the policy leaves it out all the same. The policy does not see what a path does not say: a
generated file with another name, or a test helper or test double outside `_test.go` and those
folders, is `source`. A production package under one of those folders is `test`, such as
`golang.org/x/tools/go/analysis/passes/tests`.
-/

namespace Models.GoFiles

open Mitos (Role Exclusion FileClass)

/-- `cs` cut at each `/`. `List.splitOn` gives the same list (`segments_eq_splitOn`), but its module
does not expose its body, so `decide` cannot run it in the tables below. -/
def segments : List Char → List (List Char)
  | [] => [[]]
  | c :: cs => if c == '/' then [] :: segments cs else (segments cs).modifyHead (c :: ·)

theorem segments_eq_splitOn (cs : List Char) : segments cs = cs.splitOn '/' := by
  induction cs with
  | nil => simp [segments]
  | cons c cs ih => rw [segments, ih, List.splitOn_cons_eq_ite_modifyHead]

/-- The folders of a path, from the root, and its file name. -/
def parts (path : String) : List (List Char) × List Char :=
  let ps := segments path.toList
  (ps.dropLast, ps.getLastD [])

def hidden (name : List Char) : Bool := name.head? == some '_' || name.head? == some '.'

def exclusion (dirs : List (List Char)) (name : List Char) : Option Exclusion :=
  if "vendor".toList ∈ dirs then some .vendored
  else if "testdata".toList ∈ dirs then some .testdata
  else if hidden name || dirs.any hidden then some .ignored
  else none

def isTest (name : List Char) : Bool := "_test.go".toList.isSuffixOf name

def isExample (dirs : List (List Char)) : Bool :=
  decide ("example".toList ∈ dirs) || decide ("examples".toList ∈ dirs)

/-- The folder names that say their code is for tests. -/
def testFolders : List (List Char) :=
  ["test", "tests", "testing", "testutil", "testutils", "mock", "mocks", "fake", "fakes"].map
    String.toList

def inTestFolder (dirs : List (List Char)) : Bool := dirs.any fun d => decide (d ∈ testFolders)

def isGenerated (name : List Char) : Bool :=
  ".pb.go".toList.isSuffixOf name || ".pb.gw.go".toList.isSuffixOf name ||
    ("zz_generated.".toList.isPrefixOf name && ".go".toList.isSuffixOf name)

def role (dirs : List (List Char)) (name : List Char) : Role :=
  if isTest name then .test
  else if isExample dirs then .example
  else if inTestFolder dirs then .test
  else if isGenerated name then .generated
  else .source

/-- The class of a file that a Go model reads by its name. -/
def policy (path : String) : FileClass :=
  let (dirs, name) := parts path
  match exclusion dirs name with
  | some why => .excluded why
  | none => .read (role dirs name)

theorem exclusion_eq_none_iff {dirs : List (List Char)} {name : List Char} :
    exclusion dirs name = none ↔ "vendor".toList ∉ dirs ∧ "testdata".toList ∉ dirs ∧
      hidden name = false ∧ ∀ d ∈ dirs, hidden d = false := by
  unfold exclusion
  generalize "vendor".toList = v
  generalize "testdata".toList = t
  split
  · simp [*]
  · split
    · simp [*]
    · split
      · rename_i h
        simp only [Bool.or_eq_true, List.any_eq_true] at h
        simp only [reduceCtorEq, false_iff, not_and]
        rintro - - hn hd
        rcases h with h | ⟨d, hm, h⟩
        · simp [hn] at h
        · simp [hd d hm] at h
      · simp_all

/-- No file under `vendor`, `testdata` or a folder that Go skips is read, in any role. -/
theorem policy_read_iff {path : String} {r : Role} :
    policy path = .read r ↔ ("vendor".toList ∉ (parts path).1 ∧ "testdata".toList ∉ (parts path).1 ∧
      hidden (parts path).2 = false ∧ ∀ d ∈ (parts path).1, hidden d = false) ∧
      role (parts path).1 (parts path).2 = r := by
  rw [← exclusion_eq_none_iff]
  unfold policy
  cases h : exclusion (parts path).1 (parts path).2 <;> simp [h]

/-- The policy answers for every path it is asked about: a file is read or its exclusion is named. -/
theorem policy_ne_other (path : String) : policy path ≠ .other := by
  unfold policy
  cases h : exclusion (parts path).1 (parts path).2 <;> simp [h]

/-- The class of a path in a model that reads it only when `reads` holds. -/
def policyIf (reads : Bool) (path : String) : Mitos.FileClass :=
  if reads then policy path else .other

/-- A path that such a model reads is read or its exclusion is named. -/
theorem policyIf_eq_other_iff {reads : Bool} {path : String} :
    policyIf reads path = .other ↔ reads = false := by
  cases reads <;> simp [policyIf, policy_ne_other]

theorem role_eq_test_iff {dirs : List (List Char)} {name : List Char} :
    role dirs name = .test ↔
      isTest name = true ∨ isExample dirs = false ∧ inTestFolder dirs = true := by
  unfold role
  cases isTest name <;> cases isExample dirs <;> cases inTestFolder dirs <;>
    cases isGenerated name <;> simp

/-- A fact of a file read as `source` is not from a test, a test folder, an example or a generated
file. -/
theorem role_eq_source_iff {dirs : List (List Char)} {name : List Char} :
    role dirs name = .source ↔ isTest name = false ∧ isExample dirs = false ∧
      inTestFolder dirs = false ∧ isGenerated name = false := by
  unfold role
  cases isTest name <;> cases isExample dirs <;> cases inTestFolder dirs <;>
    cases isGenerated name <;> simp

theorem policy_cases :
    ["main.go", "pkg/server.go", "vendored/x.go", "pkg/vendor.go", "mytestdata/x.go",
      "pkg/server_test.go", "examples/server_test.go", "_test.go/x.go", "test.go",
      "examples/helloworld/main.go", "pkg/example/main.go", "example.go", "example_test.go",
      "api/health.pb.go", "api/health.pb.gw.go", "pkg/zz_generated.deepcopy.go",
      "examples/api/health.pb.go", "health_pb.go"].map policy =
    [.read .source, .read .source, .read .source, .read .source, .read .source,
      .read .test, .read .test, .excluded .ignored, .read .source,
      .read .example, .read .example, .read .source, .read .test,
      .read .generated, .read .generated, .read .generated,
      .read .example, .read .source] := by
  decide

/-- Every test folder counts, at any depth and also for a generated file. A name that only contains
one of the names does not. -/
theorem policy_test_folder_cases :
    ["test/images/agnhost/main.go", "tests/framework/cluster.go", "pkg/testing/x.go",
      "pkg/testutil/x.go", "internal/testutils/rls/fake_server.go", "client/v3/mock/server.go",
      "util/db/mocks/DB.go", "pkg/fake/runtime.go", "pkg/client/fakes/x.go", "test/api/x.pb.go",
      "examples/test/x.go", "test/examples/x.go", "vendor/test/x.go", "test/testdata/x.go",
      "contest/x.go", "pkg/grpctesting/stub_server.go", "Test/x.go", "pkg/test.go",
      "pkg/mock_x.go"].map policy =
    [.read .test, .read .test, .read .test,
      .read .test, .read .test, .read .test,
      .read .test, .read .test, .read .test, .read .test,
      .read .example, .read .example, .excluded .vendored, .excluded .testdata,
      .read .source, .read .source, .read .source, .read .source,
      .read .source] := by
  decide

theorem policy_excluded_cases :
    ["vendor/k8s.io/api/x.go", "staging/vendor/x_test.go", "vendor/testdata/x.go",
      "pkg/testdata/src/main.go", "testdata/examples/x.go", "_examples/main.go", ".github/x.go",
      "pkg/_x.go", "pkg/.x.go", "Vendor/x.go", "Testdata/x.go"].map policy =
    [.excluded .vendored, .excluded .vendored, .excluded .vendored,
      .excluded .testdata, .excluded .testdata, .excluded .ignored, .excluded .ignored,
      .excluded .ignored, .excluded .ignored, .read .source, .read .source] := by
  decide

end Models.GoFiles
