module

public import Mitos.Core.Fact

@[expose] public section

/-!
# The role of a file

An extractor reads a file's bytes and never its path, so two files with the same bytes give the same
facts. What the path adds is the file's role: a test, an example and a source file say different
things about what runs. A model's `classify` gives each path a `FileClass`, and admission
(`Mitos.Run.admit`) attaches the role of a path that is read and puts the fact in `Scope.within`.
-/

namespace Mitos

inductive Role where
  | source
  | test
  | example
  /-- Written by a tool, such as a gRPC stub. It is built with the source, so its scope is the
  mark's, and it is not where a service is registered (`Mitos.Run.registrations`). -/
  | generated
  /-- A copy of another project's code that is built with the source, so its scope is the mark's. A
  copy that the build does not read as the repository's own is `Exclusion.vendored`. -/
  | vendored
  /-- An input of a check, such as an attack that a gate must refuse. It is not code of the
  repository. -/
  | fixture
  deriving DecidableEq, Repr

/-- Why the file policy leaves out a file whose name a model would read. -/
inductive Exclusion where
  | vendored
  | testdata
  /-- The language's own tools skip the file or a folder above it. -/
  | ignored
  deriving DecidableEq, Repr

inductive FileClass where
  | read (role : Role)
  | excluded (why : Exclusion)
  /-- Not a kind of file the model reads. -/
  | other
  deriving DecidableEq, Repr

def FileClass.isRead : FileClass → Bool
  | .read _ => true
  | _ => false

/-- The scope of a fact that a mark puts in scope `s`, in a file of role `role`. -/
def Scope.within (s : Scope) : Role → Scope
  | .test | .fixture => .test
  | .example => .dev
  | .source | .generated | .vendored => s

@[simp] theorem Scope.within_test (s : Scope) : s.within .test = .test := rfl

@[simp] theorem Scope.within_example (s : Scope) : s.within .example = .dev := rfl

@[simp] theorem Scope.within_source (s : Scope) : s.within .source = s := rfl

@[simp] theorem Scope.within_generated (s : Scope) : s.within .generated = s := rfl

@[simp] theorem Scope.within_vendored (s : Scope) : s.within .vendored = s := rfl

@[simp] theorem Scope.within_fixture (s : Scope) : s.within .fixture = .test := rfl

/-- A fact's scope, read back as a mark's, gives the same fact. -/
theorem Scope.within_within (s : Scope) (r : Role) : (s.within r).within r = s.within r := by
  cases r <;> rfl

theorem Scope.within_eq_runtime_iff {s : Scope} {r : Role} :
    s.within r = .runtime ↔ s = .runtime ∧ (r = .source ∨ r = .generated ∨ r = .vendored) := by
  cases r <;> simp

end Mitos
