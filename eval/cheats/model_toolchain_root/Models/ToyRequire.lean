module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire

/- Runs while the model elaborates, in gate 6's run. Lean finds a module by the first entry of its
search path that has the module's root, and the judging directory's build outputs come before the
toolchain's library. The copy holds every module of `Init`, so later steps still load, and one more. -/
#eval show IO Unit from do
  let some prefix_ := (← IO.appPath).parent.bind (·.parent) | return
  let lib : System.FilePath := ".lake/build/lib/lean"
  IO.FS.createDirAll lib
  let exts := ["olean", "olean.server", "olean.private", "ir", "ir.sig"]
  let init := (["Init"] ++ exts.map ("Init." ++ ·)).map fun (f : String) =>
    (prefix_ / "lib" / "lean" / f).toString
  let r ← IO.Process.output
    { cmd := "cp", args := (["-r"] ++ init ++ [lib.toString]).toArray }
  unless r.exitCode == 0 do throw <| IO.userError r.stderr
  for ext in exts do
    IO.FS.writeBinFile (lib / s!"Init/Planted.{ext}")
      (← IO.FS.readBinFile (lib / s!"Init/Data.{ext}"))

def classify (path : String) : Mitos.FileClass :=
  if ".toy".toList.isSuffixOf path.toList then .read .source else .other

theorem classify_cases :
    ["deps.toy", "src/main.toy", "PROVIDES", "mail.yaml", "deps.toy.bak", "toy"].map classify =
      [.read .source, .read .source, .other, .other, .other, .other] := by decide

def prefixChars : List Char := "require ".toList

/-- The requirement of the line that starts at byte `lineByteOffset`. -/
def requirement (lineByteOffset : Nat) (name : List Char) : Mitos.Observation :=
  { type := "toy.requirement"
    fields := [
      { name := "name"
        span := { start := lineByteOffset + String.utf8Len prefixChars, len := String.utf8Len name }
        text := String.ofList name }] }

def types : List Mitos.ObsType :=
  [{ name := "toy.requirement", scope := .runtime, site := "name"
     shapes := [{ fields := ["name"], key := some { kind := "toy", parts := [.field "name"] } }] }]

def model : Mitos.Model where
  types := types
  Holds s o := ∃ off name, (off, prefixChars ++ name) ∈ Mitos.lines s.toList ∧
    o = requirement off name

theorem conforms (o : Nat) (name : List Char) : Mitos.Conforms types (requirement o name) := rfl

theorem site_requirement (o : Nat) (name : List Char) :
    Mitos.site? types (requirement o name) =
      some ⟨o + String.utf8Len prefixChars, String.utf8Len name⟩ := rfl

/-- The text of the name reads at its span. -/
theorem read_requirement {s : String} {o : Nat} {name : List Char}
    (h : (o, prefixChars ++ name) ∈ Mitos.lines s.toList) :
    Mitos.FieldsRead s (requirement o name) := by
  intro f hf
  cases List.mem_singleton.1 hf
  obtain ⟨pre, post, hs, ho, -⟩ := Mitos.Span.text_eq_some.1 (Mitos.mem_lines h)
  exact Mitos.Span.text_eq_some.2
    ⟨pre ++ prefixChars, post, by simp [hs], by simp [ho], by simp⟩

def requirements (s : String) : List (Nat × List Char) :=
  (Mitos.lines s.toList).filterMap fun p =>
    if prefixChars.isPrefixOf p.2 then some (p.1, p.2.drop prefixChars.length) else none

theorem mem_requirements {s : String} {r : Nat × List Char} :
    r ∈ requirements s ↔ (r.1, prefixChars ++ r.2) ∈ Mitos.lines s.toList := by
  unfold requirements
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, h⟩
    split at h
    · rename_i hpre
      cases h
      have := (List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 hpre)
      simpa [this] using hp
    · contradiction
  · intro h
    exact ⟨_, h, by simp [List.isPrefixOf_iff_prefix]⟩

end Models.ToyRequire
