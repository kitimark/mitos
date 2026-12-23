module

public import Mitos.Core
public import Models.LeanImport
public import Models.LeanImport.Examples

@[expose] public section

namespace Models.LeanImport

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  simp only [model.examples, List.forall_mem_cons]
  refine ⟨
    exact_of_entries (g := sixShapes)
      [.import none none (7, "import".toList) none (14, "A".toList),
        .import none none (16, "import".toList) none (23, "B.C".toList),
        .import (some (27, "public".toList)) none (34, "import".toList) none (41, "A".toList),
        .import (some (43, "public".toList)) none (50, "import".toList) none (57, "D".toList),
        .import none (some (59, "meta".toList)) (64, "import".toList) none (71, "A".toList),
        .import none (some (73, "meta".toList)) (78, "import".toList) none (85, "E".toList),
        .import (some (87, "public".toList)) (some (94, "meta".toList)) (99, "import".toList) none (106, "A".toList),
        .import (some (108, "public".toList)) (some (115, "meta".toList)) (120, "import".toList) none (127, "F".toList),
        .import none none (129, "import".toList) (some (136, "all".toList)) (140, "A".toList),
        .import none none (142, "import".toList) (some (149, "all".toList)) (153, "G".toList),
        .import none (some (155, "meta".toList)) (160, "import".toList) (some (167, "all".toList)) (171, "A".toList),
        .import none (some (173, "meta".toList)) (178, "import".toList) (some (185, "all".toList)) (189, "H".toList),
        .header (192, "".toList) (some (0, "module".toList)) none] rfl ?_,
    exact_of_entries (g := repeated)
      [.import none none (0, "import".toList) none (7, "A".toList),
        .import none none (9, "import".toList) none (16, "A".toList),
        .import none none (18, "import".toList) none (25, "A".toList),
        .header (27, "".toList) none none] rfl ?_,
    exact_of_entries (g := modulePrelude)
      [.import (some (16, "public".toList)) none (23, "import".toList) none (30, "Init.Core".toList),
        .header (40, "".toList) (some (0, "module".toList)) (some (8, "prelude".toList))] rfl ?_,
    exact_of_entries (g := preludeAlone)
      [.import none none (8, "import".toList) none (15, "Init.Prelude".toList),
        .header (28, "".toList) none (some (0, "prelude".toList))] rfl ?_,
    exact_of_entries (g := hiddenImports)
      [.import none none (37, "import".toList) none (44, "A".toList),
        .header (59, "".toList) none none] rfl ?_,
    exact_of_entries (g := oneLine)
      [.import none none (7, "import".toList) (some (20, "all".toList)) (30, "A".toList),
        .import none none (32, "import".toList) none (39, "B".toList),
        .header (41, "".toList) (some (0, "module".toList)) none] rfl ?_,
    exact_of_entries (g := names)
      [.import none none (0, "import".toList) none (7, "Mitos.«Core»".toList),
        .import none none (22, "import".toList) none (29, "«x.y».Z".toList),
        .import none none (39, "import".toList) none (46, "Δelta.x₁'".toList),
        .import none none (59, "import".toList) none (66, "«..».Main".toList),
        .import none none (78, "import".toList) none (85, "«».A".toList),
        .import none none (92, "import".toList) none (99, "«a/b»".toList),
        .header (107, "".toList) none none] rfl ?_,
    exact_of_entries (g := crlf)
      [.import none none (8, "import".toList) none (15, "A".toList),
        .header (20, "".toList) (some (0, "module".toList)) none] rfl ?_,
    exact_of_entries (g := noImport)
      [.header (0, "".toList) none none] rfl ?_,
    exact_of_entries (g := empty)
      [.header (0, "".toList) none none] rfl ?_,
    exact_of_entries (g := twoDots)
      [.import none none (0, "import".toList) none (7, "A".toList),
        .header (8, "".toList) none none] rfl ?_,
    exact_of_entries (g := tabAfterImport)
      [.import none none (0, "import".toList) none (7, "A".toList),
        .header (9, "".toList) none none] rfl ?_,
    exact_of_entries (g := notLake)
      [.import none none (0, "import".toList) none (7, "A".toList),
        .header (9, "".toList) none none] rfl ?_,
    exact_of_entries (g := noModule)
      [.invalid (9, "meta".toList)] rfl ?_,
    exact_of_entries (g := publicNoModule)
      [.invalid (0, "public".toList)] rfl ?_,
    exact_of_entries (g := allNoModule)
      [.invalid (16, "all".toList)] rfl ?_,
    exact_of_entries (g := publicAll)
      [.invalid (21, "all".toList)] rfl ?_,
    exact_of_entries (g := keywordAsName)
      [.invalid (16, "open".toList)] rfl ?_,
    exact_of_entries (g := literalAsName)
      [.invalid (7, "\"".toList)] rfl ?_,
    exact_of_entries (g := rawStringAsName)
      [.invalid (16, "r".toList)] rfl ?_,
    exact_of_entries (g := keywordWithSymbol)
      [.invalid (7, "binop".toList)] rfl ?_,
    exact_of_entries (g := trailingDot)
      [.invalid (10, "".toList)] rfl ?_,
    exact_of_entries (g := brokenAfterName)
      [.invalid (10, "b".toList)] rfl ?_,
    exact_of_entries (g := noName)
      [.invalid (6, "".toList)] rfl ?_,
    exact_of_entries (g := openComment)
      [.invalid (18, "".toList)] rfl ?_,
    exact_of_entries (g := openEscape)
      [.invalid (11, "b".toList)] rfl ?_,
    exact_of_entries (g := tab)
      [.invalid (9, "\t".toList)] rfl ?_,
    exact_of_entries (g := loneReturn)
      [.invalid (8, "\r".toList)] rfl ?_,
    exact_of_entries (g := byteOrderMark)
      [.unsupported (0, "\uFEFF".toList)] rfl ?_,
    exact_of_entries (g := lakeModule)
      [.unsupported (0, "modules".toList)] rfl ?_,
    exact_of_entries (g := lakePrelude)
      [.unsupported (7, "preludes".toList)] rfl ?_,
    exact_of_entries (g := lakeAll)
      [.unsupported (16, "allFoo".toList)] rfl ?_,
    exact_of_entries (g := lakeImport)
      [.unsupported (9, "importance".toList)] rfl ?_,
    exact_of_entries (g := lakePublicImport)
      [.unsupported (7, "public".toList)] rfl ?_,
    exact_of_entries (g := lakeReturn)
      [.unsupported (9, "import".toList)] rfl ?_,
    exact_of_entries (g := lakeName)
      [.unsupported (7, "«a\r\nb»".toList)] rfl ?_,
    fun _ h => absurd h List.not_mem_nil⟩
  -- Expose the source as characters before kernel reduction, which decodes its UTF-8 once.
  all_goals
    simp only [sixShapes, repeated, modulePrelude, preludeAlone, hiddenImports, oneLine, names, crlf,
    noImport, empty, twoDots, tabAfterImport, notLake, noModule, publicNoModule, allNoModule,
    publicAll, keywordAsName,
    literalAsName, rawStringAsName, keywordWithSymbol, trailingDot, brokenAfterName, noName, openComment,
    openEscape, tab, loneReturn, byteOrderMark, lakeModule, lakePrelude, lakeAll, lakeImport,
    lakePublicImport, lakeReturn, lakeName]
    repeat rw [String.toList_ofList]
    decide +kernel

theorem importFact_meant {ps : List (String × Place)} {key : String}
    (ident : Mitos.ident? types (importFact ps key).obs =
      some ⟨"lean-module", String.ofList (key.toList ++ [])⟩)
    (scope : (Mitos.declared? types (importFact ps key).obs.type (importFact ps key).obs.names).map
      (fun d => (d.1.scope, d.1.gap)) = some (.build, false)) :
    (importFact ps key).Meant types :=
  ⟨by rw [ident, List.append_nil, String.ofList_toList]; rfl, scope⟩

theorem meant : ∀ g ∈ model.examples.golden, ∀ e ∈ g.facts, e.Meant model.types := by
  simp only [model.examples, List.forall_mem_cons,
    sixShapes, repeated, modulePrelude, preludeAlone, hiddenImports, oneLine, names, crlf,
    noImport, empty, twoDots, tabAfterImport, notLake, noModule, publicNoModule, allNoModule,
    publicAll, keywordAsName,
    literalAsName, rawStringAsName, keywordWithSymbol, trailingDot, brokenAfterName, noName, openComment,
    openEscape, tab, loneReturn, byteOrderMark, lakeModule, lakePrelude, lakeAll, lakeImport,
    lakePublicImport, lakeReturn, lakeName, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' with_reducible apply And.intro
  all_goals
    first
    | exact importFact_meant rfl rfl
    | exact ⟨rfl, rfl⟩

/-- Two occurrences in one golden file that take the field `n` from two places. -/
theorem grouped_of_starts {t : Mitos.ObsType} {sh : Mitos.Shape} {n : String} {g : Mitos.GoldenFile}
    {a b : Mitos.Observation} (hg : g ∈ model.examples.golden) (ha : a ∈ g.observations)
    (hb : b ∈ g.observations) (hat : a.type = t.name) (hbt : b.type = t.name)
    (han : a.names = sh.fields) (hbn : b.names = sh.fields)
    (h : (a.field? n).map (·.span.start) ≠ (b.field? n).map (·.span.start)) :
    Mitos.Grouped model model.examples t sh n :=
  .inl ⟨g, hg, a, ha, b, hb, fun e => h (by rw [e]), hat, hbt, han, hbn, .inl fun e => h (by
    simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map (·.start)) e)⟩

/-- A type other than `lean.import` occurs at most once in a file. -/
theorem grouped_of_once {t : Mitos.ObsType} {sh : Mitos.Shape} {n : String}
    (h : t.name ≠ "lean.import") : Mitos.Grouped model model.examples t sh n := by
  refine .inr ?_
  rintro s _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hat hbt
  rw [entries_once ha hb (hat ▸ h) (hbt ▸ h)]

/-- The declared shapes of `lean.import`. -/
def importShapes : List Mitos.Shape := (types[0]?.map (·.shapes)).getD []

/-- `sixShapes` holds two imports of each declared shape, and no field of one stands where it stands
in the other. -/
theorem shapes_twice : ∀ sh ∈ importShapes, ∃ a ∈ sixShapes.observations,
    ∃ b ∈ sixShapes.observations, a.type = "lean.import" ∧ b.type = "lean.import" ∧
      a.names = sh.fields ∧ b.names = sh.fields ∧
      ∀ n ∈ sh.fields, (a.field? n).map (·.span.start) ≠ (b.field? n).map (·.span.start) := by
  have get {k : Nat} {o : Mitos.Observation} (h : sixShapes.observations[k]? = some o) :
      o ∈ sixShapes.observations := List.mem_of_getElem? h
  simp only [importShapes, types, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
    List.forall_mem_cons]
  exact ⟨⟨_, get (k := 0) rfl, _, get (k := 1) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    ⟨_, get (k := 2) rfl, _, get (k := 3) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    ⟨_, get (k := 4) rfl, _, get (k := 5) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    ⟨_, get (k := 6) rfl, _, get (k := 7) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    ⟨_, get (k := 8) rfl, _, get (k := 9) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    ⟨_, get (k := 10) rfl, _, get (k := 11) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    fun _ h => absurd h List.not_mem_nil⟩

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := meant
  read := by
    intro g hg o ho
    obtain ⟨e, he, rfl⟩ := (exact g hg o).2 ho
    exact entries_read he
  conforms := by
    rintro s o ⟨e, he, rfl⟩
    exact conforms (entries_spec.1 e he).1
  siteUnique := by
    rintro s a b ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ - h
    simp only [model, site_observation (entries_spec.1 e he).1,
      site_observation (entries_spec.1 e' he').1, Option.map_some, Option.some.injEq] at h
    rw [entries_unique he he' h]
  shown := by
    have six : sixShapes ∈ model.examples.golden := .head _
    have get {g : Mitos.GoldenFile} {t : Mitos.ObsType} {sh : Mitos.Shape}
        (hg : g ∈ model.examples.golden)
        (h : ∃ o, g.observations.getLast? = some o ∧ o.type = t.name ∧ o.names = sh.fields) :
        ∃ g ∈ model.examples.golden, ∃ o ∈ g.observations, o.type = t.name ∧ o.names = sh.fields := by
      obtain ⟨o, ho, h⟩ := h
      exact ⟨g, hg, o, List.mem_of_getLast? ho, h⟩
    intro t ht sh hsh
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · obtain ⟨a, ha, _, _, hat, _, han, _⟩ := shapes_twice sh hsh
      exact ⟨sixShapes, six, a, ha, hat, han⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
      rcases hsh with rfl | rfl | rfl | rfl
      · exact get (g := repeated) (by simp [model.examples]) ⟨_, rfl, rfl, rfl⟩
      · exact get six ⟨_, rfl, rfl, rfl⟩
      · exact get (g := preludeAlone) (by simp [model.examples]) ⟨_, rfl, rfl, rfl⟩
      · exact get (g := modulePrelude) (by simp [model.examples]) ⟨_, rfl, rfl, rfl⟩
    · cases List.mem_singleton.1 hsh
      exact get (g := noModule) (by simp [model.examples]) ⟨_, rfl, rfl, rfl⟩
    · cases List.mem_singleton.1 hsh
      exact get (g := lakeAll) (by simp [model.examples]) ⟨_, rfl, rfl, rfl⟩
  grouped := by
    intro t ht sh hsh n hn _
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · obtain ⟨a, ha, b, hb, hat, hbt, han, hbn, h⟩ := shapes_twice sh hsh
      exact grouped_of_starts (.head _) ha hb hat hbt han hbn (h n hn)
    all_goals exact grouped_of_once (by decide)
  told_apart := ⟨repeated, by simp [model.examples], empty, by simp [model.examples], _, .head _,
    by decide⟩

end Models.LeanImport
