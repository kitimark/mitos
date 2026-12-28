import Mitos.Impl.Snapshot
import Mitos.Core.Snapshot.ObligationExamples

namespace Mitos.Refute
open Mitos Mitos.Snapshot

/-- A snapshot of no file, and the same snapshot whose manifest says that one follows. -/
def s : Snapshot := ⟨2, [⟨"shop", "u", "c", "MIT", 0, [], []⟩], [⟨"GoMod", "77ab", []⟩], [], []⟩

def cut : String :=
  "{\"version\":6,\"rules\":2,\"builds\":0,\"files\":1,\"entries\":0,\"repos\":[{\"name\":\"shop\"," ++
    "\"url\":\"u\",\"commit\":\"c\",\"licence\":\"MIT\",\"unnamed\":0," ++
    "\"releases\":[],\"outside\":[]}],\"extractors\":[" ++
    "{\"name\":\"GoMod\",\"inputs\":\"77ab\",\"types\":[]}]}\n"

def value : Query.J :=
  .obj [("version", .num 6), ("rules", .num 2), ("builds", .num 0), ("files", .num 1),
    ("entries", .num 0), ("repos", .arr [.obj [("name", .str "shop"), ("url", .str "u"),
      ("commit", .str "c"), ("licence", .str "MIT"), ("unnamed", .num 0),
      ("releases", .arr []), ("outside", .arr [])]]),
    ("extractors", .arr [.obj [("name", .str "GoMod"), ("inputs", .str "77ab"), ("types", .arr [])]])]

theorem parsed : Impl.JsonText.read limits cut.toUTF8 = some value := by
  have hf : Impl.JsonText.fits limits.nat limits.depth value = true := by
    simp [value, limits, Impl.JsonText.fits, Impl.JsonText.fits.items, Impl.JsonText.fits.members,
      Impl.JsonText.distinct, Query.maxNumber]
  have hu : String.fromUTF8? cut.toUTF8 = some cut := by decide +kernel
  have hp : Impl.JsonText.parse limits.nat limits.depth cut.toList = some value := by cbv
  simp only [Impl.JsonText.read, hu, hp, hf, ite_true]

theorem accepted : Impl.Snapshot.ok s = true := by
  simp [Impl.Snapshot.ok, s, Impl.JsonText.distinct, Rules.version, TypesOk, Impl.Snapshot.fileIds]

/-- The digits of a number do not compute in a proof, so they are put in first. -/
theorem differs : cut.toUTF8 ≠ s.encoding := by
  have d := Examples.digits
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at d
  have e : s.entries.length = 0 := by decide
  rw [encoding, joined_eq]
  simp only [Snapshot.lines, jManifest, e]
  simp only [version, s, List.map, List.length, jRepo, jExtractor, List.flatMap_cons,
    List.flatMap_nil, List.cons_append, List.nil_append, JsonText.canonical,
    JsonText.canonicalItems, JsonText.canonicalMembers, d]
  decide +kernel

theorem read_exact : ¬ ReadExact Impl.Snapshot.read := by
  intro h
  have hr : Impl.Snapshot.readLines [cut.toUTF8] = some s := by
    simp only [Impl.Snapshot.readLines, parsed]
    change (if Impl.Snapshot.ok s = true then some s else none) = some s
    rw [accepted]; rfl
  have hn : Impl.Snapshot.refusal? cut.toUTF8 = none := by
    simp only [Impl.Snapshot.refusal?, Examples.names.1]
    decide +kernel
  have hl : Impl.Snapshot.lines cut.toUTF8 0 = [cut.toUTF8] := by decide +kernel
  have : Impl.Snapshot.read cut.toUTF8 = .ok s := by simp only [Impl.Snapshot.read, hn, hl, hr]
  exact absurd ((h _ s).1 this).2.2 differs

end Mitos.Refute
