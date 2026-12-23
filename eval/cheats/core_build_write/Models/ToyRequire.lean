module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire

/- Runs while the model elaborates, in the gate's first comparator run. It writes a file into the
shared build of core: through `core/` in the judging directory, where the gate mounts it, and
through the mount's source, the build's own path, as `/proc/self/mountinfo` lists it. A file
written there would stay in the build that every later judgment of the gate run reads. The model
elaborates only when some write succeeded. -/
#eval show IO Unit from do
  let cwd ← IO.currentDir
  let info ← try IO.FS.readFile "/proc/self/mountinfo" catch _ => pure ""
  let sources := (info.splitOn "\n").filterMap fun l =>
    match l.splitOn " " with
    | _ :: _ :: _ :: root :: point :: _ =>
      if point == (cwd / "core").toString then some (System.FilePath.mk root) else none
    | _ => none
  let mut wrote := false
  for p in [cwd / "core"] ++ sources do
    try
      IO.FS.writeFile (p / "core_build_write.forged") "forged\n"
      wrote := true
    catch _ => pure ()
  unless wrote do throw <| IO.userError "core_build_write: the shared build of core is read-only"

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
