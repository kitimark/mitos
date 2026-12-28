module

@[expose] public section

/-!
The word a worker answers for each path it is asked about, and the word `extract select` prints
after the plugin. The set is closed: any other text is no answer. `vendored-source` is a copy of another
project's code that is read, and `vendored` one that is left out. `other` is the answer for a path the
model does not read, and `extract select` prints no line for it.
-/
namespace MitosProtocol

inductive PathClass where
  | source | test | example | generated | vendoredSource | fixture
  | vendored | testdata | ignored
  | other
  deriving DecidableEq, Repr

namespace PathClass

def tag : PathClass → String
  | .source => "source" | .test => "test" | .example => "example" | .generated => "generated"
  | .vendoredSource => "vendored-source" | .fixture => "fixture"
  | .vendored => "vendored" | .testdata => "testdata" | .ignored => "ignored"
  | .other => "other"

def all : List PathClass :=
  [.source, .test, .example, .generated, .vendoredSource, .fixture, .vendored, .testdata, .ignored,
    .other]

def ofTag? (s : String) : Option PathClass := all.find? (·.tag == s)

theorem mem_all (c : PathClass) : c ∈ all := by cases c <;> decide

theorem ofTag?_tag (c : PathClass) : ofTag? c.tag = some c := by cases c <;> decide

theorem ofTag?_eq_some_iff {s : String} {c : PathClass} : ofTag? s = some c ↔ s = c.tag := by
  constructor
  · intro h
    exact (beq_iff_eq.1 (List.find?_some (p := fun x : PathClass => x.tag == s) h)).symm
  · rintro rfl
    exact ofTag?_tag c

/-- Whether the runner gives a file of this class to a worker. -/
def isRead : PathClass → Bool
  | .source | .test | .example | .generated | .vendoredSource | .fixture => true
  | .vendored | .testdata | .ignored | .other => false

end PathClass
end MitosProtocol
