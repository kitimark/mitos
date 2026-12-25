import Mitos.Impl.Snapshot
import Mitos.Core.Snapshot.ObligationExamples

namespace Mitos.Refute
open Mitos Mitos.Snapshot

/-- A snapshot with two records of one file. -/
def f : File := ⟨some "GoMod", "shop", "go.mod", .skipped .tooLarge (some .source)⟩
def s : Snapshot := ⟨2, [⟨"shop", "u", "c", "MIT", 0, [], []⟩], [⟨"GoMod", "77ab", []⟩], [], [f, f]⟩

def first : String :=
  "{\"version\":6,\"rules\":2,\"builds\":0,\"files\":2,\"entries\":0,\"repos\":[{\"name\":\"shop\"," ++
    "\"url\":\"u\",\"commit\":\"c\",\"licence\":\"MIT\",\"unnamed\":0," ++
    "\"releases\":[],\"outside\":[]}],\"extractors\":[" ++
    "{\"name\":\"GoMod\",\"inputs\":\"77ab\",\"types\":[]}]}\n"
def second : String :=
  "{\"kind\":\"file\",\"extractor\":\"GoMod\",\"repo\":\"shop\",\"path\":\"go.mod\"," ++
    "\"role\":\"source\",\"end\":\"skipped\",\"why\":\"too_large\"}\n"

def manifest : Query.J :=
  .obj [("version", .num 6), ("rules", .num 2), ("builds", .num 0), ("files", .num 2),
    ("entries", .num 0), ("repos", .arr [.obj [("name", .str "shop"), ("url", .str "u"),
      ("commit", .str "c"), ("licence", .str "MIT"), ("unnamed", .num 0),
      ("releases", .arr []), ("outside", .arr [])]]),
    ("extractors", .arr [.obj [("name", .str "GoMod"), ("inputs", .str "77ab"), ("types", .arr [])]])]
def file : Query.J :=
  .obj [("kind", .str "file"), ("extractor", .str "GoMod"), ("repo", .str "shop"),
    ("path", .str "go.mod"), ("role", .str "source"), ("end", .str "skipped"), ("why", .str "too_large")]

/-- Each line reads as its value and is what the value is written as. -/
theorem both {v : Query.J} {t : String} (hf : Impl.JsonText.fits limits.nat limits.depth v = true)
    (hu : String.fromUTF8? t.toUTF8 = some t)
    (hp : Impl.JsonText.parse limits.nat limits.depth t.toList = some v)
    (hw : (Impl.JsonText.put "" v).push '\n' = t) :
    Impl.JsonText.read limits t.toUTF8 = some v ∧ Impl.JsonText.write limits v = some t.toUTF8 := by
  simp only [Impl.JsonText.read, Impl.JsonText.write, hu, hp, hf, hw, ite_true, and_self]

theorem first_line : Impl.JsonText.read limits first.toUTF8 = some manifest ∧
    Impl.JsonText.write limits manifest = some first.toUTF8 := by
  refine both ?_ (by decide +kernel) (by cbv) ?_
  · simp [manifest, limits, Impl.JsonText.fits, Impl.JsonText.fits.items, Impl.JsonText.fits.members,
      Impl.JsonText.distinct, Query.maxNumber]
  · have d := Examples.digits
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at d
    simp only [manifest, Nat.repr_eq_ofList_toDigits, d, Impl.JsonText.put, Impl.JsonText.put.members, Impl.JsonText.put.items,
      Impl.JsonText.putString, String.foldl_eq_foldl_toList]
    decide +kernel

theorem second_line : Impl.JsonText.read limits second.toUTF8 = some file ∧
    Impl.JsonText.write limits file = some second.toUTF8 := by
  refine both ?_ (by decide +kernel) (by cbv) ?_
  · simp [file, limits, Impl.JsonText.fits, Impl.JsonText.fits.members, Impl.JsonText.distinct]
  · simp only [file, Impl.JsonText.put, Impl.JsonText.put.members, Impl.JsonText.putString,
      String.foldl_eq_foldl_toList]
    decide +kernel

theorem accepted : Impl.Snapshot.ok s = true := by
  have one {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] (a : α) :
      Impl.JsonText.distinct ∅ [a] = true := by simp [Impl.JsonText.distinct]
  simp only [Impl.Snapshot.ok, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide +kernel, rfl⟩, rfl⟩, one _⟩, one _⟩, by decide +kernel⟩, rfl⟩, trivial⟩,
    by decide +kernel⟩, by decide +kernel⟩

/-- From its three lines the reader gives the snapshot. -/
theorem three_lines {l l' : ByteArray}
    (h : Impl.JsonText.read limits l = some manifest ∧ Impl.JsonText.write limits manifest = some l)
    (h' : Impl.JsonText.read limits l' = some file ∧ Impl.JsonText.write limits file = some l') :
    Impl.Snapshot.readLines [l, l', l'] = some s := by
  have hf : Impl.Snapshot.lookFile file = some f := by decide +kernel
  have hj : jFile f = file := rfl
  have hr : Impl.Snapshot.readLine Impl.Snapshot.lookFile jFile l' = some f := by
    simp [Impl.Snapshot.readLine, h'.1, hf, hj, h'.2]
  have hm : Impl.Snapshot.lookManifest manifest = some (2, 0, s.repos, s.extractors) := rfl
  have hs : (⟨2, s.repos, s.extractors, [], [f, f]⟩ : Snapshot) = s := rfl
  have hj : jManifest s = manifest := rfl
  simp [Impl.Snapshot.readLines, h.1, hm, hr, hs, hj, h.2, accepted]

theorem reads {b : ByteArray} (hn : Impl.Snapshot.refusal? b = none)
    (hl : Impl.Snapshot.lines b 0 = [first.toUTF8, second.toUTF8, second.toUTF8]) :
    Impl.Snapshot.read b = .ok s := by
  rw [Impl.Snapshot.read, hn, hl, three_lines first_line second_line]

/-- The digits of a number do not compute in a proof, so they are put in first. -/
theorem taken : Impl.Snapshot.refusal? (first ++ second ++ second).toUTF8 = none := by
  simp only [Impl.Snapshot.refusal?, Examples.names.1]
  decide +kernel

theorem not_ok : ¬ s.Ok := by decide +kernel

theorem read_exact : ¬ ReadExact Impl.Snapshot.read := fun h =>
  not_ok ((h (first ++ second ++ second).toUTF8 s).1
    (reads taken (by decide +kernel))).1

end Mitos.Refute
