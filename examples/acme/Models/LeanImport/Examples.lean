module

public import Mitos.Core

@[expose] public section

namespace Models.LeanImport

/-- A word of a file and the text of the file before it. -/
abbrev Place : Type := String × String

def fields (ps : List (String × Place)) : List Mitos.Field :=
  ps.map fun (name, pre, text) => ⟨name, .after pre text, text⟩

/-- The golden fact of an import. Its key is written out by hand. -/
def importFact (ps : List (String × Place)) (key : String) : Mitos.GoldenFact where
  obs := ⟨"lean.import", fields ps⟩
  ident := some { kind := "lean-module", key := key }
  scope := .build

/-- The golden fact of a header that Lean and Lake read alike. -/
def headerFact (ps : List (String × Place)) : Mitos.GoldenFact where
  obs := ⟨"lean.header", fields ps⟩
  ident := none
  scope := .build

/-- The golden fact of a header that Lean refuses. -/
def invalidFact (at' : Place) : Mitos.GoldenFact where
  obs := ⟨"lean.header-invalid", fields [("at", at')]⟩
  ident := none
  scope := .build
  gap := true

/-- The golden fact of a header that Lake reads otherwise. -/
def unsupportedFact (at' : Place) : Mitos.GoldenFact where
  obs := ⟨"lean.header-unsupported", fields [("at", at')]⟩
  ident := none
  scope := .build
  gap := true

/-! ## Headers that both read alike -/

/-- Each set of modifiers that Lean takes, twice. Imports of one module with other modifiers are other
imports. -/
def sixShapes : Mitos.GoldenFile where
  file := "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport all G\nmeta import all A\nmeta import all H\n\ndef x := 1\n"
  facts :=
    [ importFact [("import", "module\n", "import"), ("name", "module\nimport ", "A")] "A",
      importFact
        [ ("import", "module\nimport A\n", "import"),
          ("name", "module\nimport A\nimport ", "B.C") ] "B.C",
      importFact
        [ ("public", "module\nimport A\nimport B.C\n", "public"),
          ("import", "module\nimport A\nimport B.C\npublic ", "import"),
          ("name", "module\nimport A\nimport B.C\npublic import ", "A") ] "A",
      importFact
        [ ("public", "module\nimport A\nimport B.C\npublic import A\n", "public"),
          ("import", "module\nimport A\nimport B.C\npublic import A\npublic ", "import"),
          ("name", "module\nimport A\nimport B.C\npublic import A\npublic import ", "D") ] "D",
      importFact
        [ ("meta", "module\nimport A\nimport B.C\npublic import A\npublic import D\n", "meta"),
          ("import", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta ", "import"),
          ("name", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import ", "A") ] "A",
      importFact
        [ ("meta", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\n", "meta"),
          ("import", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta ", "import"),
          ("name", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import ", "E") ] "E",
      importFact
        [ ("public", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\n", "public"),
          ("meta", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic ", "meta"),
          ("import", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta ", "import"),
          ("name", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import ", "A") ] "A",
      importFact
        [ ("public", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\n", "public"),
          ("meta", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic ", "meta"),
          ("import", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta ", "import"),
          ("name", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import ", "F") ] "F",
      importFact
        [ ("import", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\n", "import"),
          ("all", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport ", "all"),
          ("name", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all ", "A") ] "A",
      importFact
        [ ("import", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\n", "import"),
          ("all", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport ", "all"),
          ("name", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport all ", "G") ] "G",
      importFact
        [ ("meta", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport all G\n", "meta"),
          ("import", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport all G\nmeta ", "import"),
          ("all", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport all G\nmeta import ", "all"),
          ("name", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport all G\nmeta import all ", "A") ] "A",
      importFact
        [ ("meta", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport all G\nmeta import all A\n", "meta"),
          ("import", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport all G\nmeta import all A\nmeta ", "import"),
          ("all", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport all G\nmeta import all A\nmeta import ", "all"),
          ("name", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport all G\nmeta import all A\nmeta import all ", "H") ] "H",
      headerFact
        [ ("end", "module\nimport A\nimport B.C\npublic import A\npublic import D\nmeta import A\nmeta import E\npublic meta import A\npublic meta import F\nimport all A\nimport all G\nmeta import all A\nmeta import all H\n\n", ""),
          ("module", "", "module") ] ]

/-- With no `module`. A repeated import is another occurrence. -/
def repeated : Mitos.GoldenFile where
  file := "import A\nimport A\nimport A\n"
  facts :=
    [ importFact [("import", "", "import"), ("name", "import ", "A")] "A",
      importFact [("import", "import A\n", "import"), ("name", "import A\nimport ", "A")] "A",
      importFact
        [ ("import", "import A\nimport A\n", "import"),
          ("name", "import A\nimport A\nimport ", "A") ] "A",
      headerFact [("end", "import A\nimport A\nimport A\n", "")] ]

def modulePrelude : Mitos.GoldenFile where
  file := "module\n\nprelude\npublic import Init.Core\n"
  facts :=
    [ importFact
        [ ("public", "module\n\nprelude\n", "public"),
          ("import", "module\n\nprelude\npublic ", "import"),
          ("name", "module\n\nprelude\npublic import ", "Init.Core") ] "Init.Core",
      headerFact
        [ ("end", "module\n\nprelude\npublic import Init.Core\n", ""),
          ("module", "", "module"),
          ("prelude", "module\n\n", "prelude") ] ]

def preludeAlone : Mitos.GoldenFile where
  file := "prelude\nimport Init.Prelude\n"
  facts :=
    [ importFact
        [ ("import", "prelude\n", "import"),
          ("name", "prelude\nimport ", "Init.Prelude") ] "Init.Prelude",
      headerFact [("end", "prelude\nimport Init.Prelude\n", ""), ("prelude", "", "prelude")] ]

/-- Comments hide what they hold, at any depth. The header ends before a doc comment. -/
def hiddenImports : Mitos.GoldenFile where
  file := "-- import No\n/- /- a -/ import No -/ import A -- import No\n/-- import No -/\ndef x := 1\n"
  facts :=
    [ importFact
        [ ("import", "-- import No\n/- /- a -/ import No -/ ", "import"),
          ("name", "-- import No\n/- /- a -/ import No -/ import ", "A") ] "A",
      headerFact [("end", "-- import No\n/- /- a -/ import No -/ import A -- import No\n", "")] ]

/-- No line end is needed, and a comment may stand between any two words. -/
def oneLine : Mitos.GoldenFile where
  file := "module import/- a -/all/- b -/A import B\n"
  facts :=
    [ importFact
        [ ("import", "module ", "import"),
          ("all", "module import/- a -/", "all"),
          ("name", "module import/- a -/all/- b -/", "A") ] "A",
      importFact
        [ ("import", "module import/- a -/all/- b -/A ", "import"),
          ("name", "module import/- a -/all/- b -/A import ", "B") ] "B",
      headerFact
        [ ("end", "module import/- a -/all/- b -/A import B\n", ""),
          ("module", "", "module") ] ]

/-- The key keeps the name as written, and offsets are bytes. The rule table refuses the parts of the last
three, not the model. -/
def names : Mitos.GoldenFile where
  file := "import Mitos.«Core»\nimport «x.y».Z\nimport Δelta.x₁'\nimport «..».Main\nimport «».A\nimport «a/b»\n"
  facts :=
    [ importFact [("import", "", "import"), ("name", "import ", "Mitos.«Core»")] "Mitos.«Core»",
      importFact
        [ ("import", "import Mitos.«Core»\n", "import"),
          ("name", "import Mitos.«Core»\nimport ", "«x.y».Z") ] "«x.y».Z",
      importFact
        [ ("import", "import Mitos.«Core»\nimport «x.y».Z\n", "import"),
          ("name", "import Mitos.«Core»\nimport «x.y».Z\nimport ", "Δelta.x₁'") ] "Δelta.x₁'",
      importFact
        [ ("import", "import Mitos.«Core»\nimport «x.y».Z\nimport Δelta.x₁'\n", "import"),
          ("name", "import Mitos.«Core»\nimport «x.y».Z\nimport Δelta.x₁'\nimport ", "«..».Main") ] "«..».Main",
      importFact
        [ ("import", "import Mitos.«Core»\nimport «x.y».Z\nimport Δelta.x₁'\nimport «..».Main\n", "import"),
          ("name", "import Mitos.«Core»\nimport «x.y».Z\nimport Δelta.x₁'\nimport «..».Main\nimport ", "«».A") ] "«».A",
      importFact
        [ ("import", "import Mitos.«Core»\nimport «x.y».Z\nimport Δelta.x₁'\nimport «..».Main\nimport «».A\n", "import"),
          ("name", "import Mitos.«Core»\nimport «x.y».Z\nimport Δelta.x₁'\nimport «..».Main\nimport «».A\nimport ", "«a/b»") ] "«a/b»",
      headerFact
        [ ("end", "import Mitos.«Core»\nimport «x.y».Z\nimport Δelta.x₁'\nimport «..».Main\nimport «».A\nimport «a/b»\n", "") ] ]

def crlf : Mitos.GoldenFile where
  file := "module\r\nimport A\r\n\r\ndef x := 1\r\n"
  facts :=
    [ importFact [("import", "module\r\n", "import"), ("name", "module\r\nimport ", "A")] "A",
      headerFact [("end", "module\r\nimport A\r\n\r\n", ""), ("module", "", "module")] ]

/-- An import after the header is none, and Lean refuses the file there. -/
def noImport : Mitos.GoldenFile where
  file := "def x := 1\nimport A\n"
  facts :=
    [ headerFact [("end", "", "")] ]

def empty : Mitos.GoldenFile where
  file := ""
  facts :=
    [ headerFact [("end", "", "")] ]

/-- Lean reads the import before two dots, and refuses the file at the dots. -/
def twoDots : Mitos.GoldenFile where
  file := "import A..B\n"
  facts :=
    [ importFact [("import", "", "import"), ("name", "import ", "A")] "A",
      headerFact [("end", "import A", "")] ]

/-- A tab after the `import` of a later import ends the header before that word. Lake stops there too. -/
def tabAfterImport : Mitos.GoldenFile where
  file := "import A\nimport\tB\n"
  facts :=
    [ importFact [("import", "", "import"), ("name", "import ", "A")] "A",
      headerFact [("end", "import A\n", "")] ]

/-- A declaration after the header may start as `public` does. -/
def notLake : Mitos.GoldenFile where
  file := "import A\npublication B\n"
  facts :=
    [ importFact [("import", "", "import"), ("name", "import ", "A")] "A",
      headerFact [("end", "import A\n", "")] ]

/-! ## Headers that Lean refuses -/

/-- Lean refuses a modifier in a file with no `module`. -/
def noModule : Mitos.GoldenFile where
  file := "import A\nmeta import B\n"
  facts :=
    [ invalidFact ("import A\n", "meta") ]

/-- `public` and `all` are modifiers too. -/
def publicNoModule : Mitos.GoldenFile where
  file := "public import A\n"
  facts :=
    [ invalidFact ("", "public") ]

def allNoModule : Mitos.GoldenFile where
  file := "import A\nimport all B\n"
  facts :=
    [ invalidFact ("import A\nimport ", "all") ]

/-- Lean refuses `all` on a `public import`. -/
def publicAll : Mitos.GoldenFile where
  file := "module\npublic import all A\n"
  facts :=
    [ invalidFact ("module\npublic import ", "all") ]

/-- A keyword is no name. The import before it is not read either. -/
def keywordAsName : Mitos.GoldenFile where
  file := "import A\nimport open\n"
  facts :=
    [ invalidFact ("import A\nimport ", "open") ]

def literalAsName : Mitos.GoldenFile where
  file := "import \"A\"\n"
  facts :=
    [ invalidFact ("import ", "\"") ]

/-- Lean looks for a raw string before a name, and `r` alone would be one. Lake reads `r`. -/
def rawStringAsName : Mitos.GoldenFile where
  file := "import A\nimport r#\"B\"#\n"
  facts :=
    [ invalidFact ("import A\nimport ", "r") ]

/-- `binop%` is one token of Lean, and `binop` alone would be a name. -/
def keywordWithSymbol : Mitos.GoldenFile where
  file := "import binop%\n"
  facts :=
    [ invalidFact ("import ", "binop") ]

def trailingDot : Mitos.GoldenFile where
  file := "import A.\n"
  facts :=
    [ invalidFact ("import A.\n", "") ]

/-- A word that touches the name is read with it. -/
def brokenAfterName : Mitos.GoldenFile where
  file := "import A«b\n"
  facts :=
    [ invalidFact ("import A«", "b") ]

def noName : Mitos.GoldenFile where
  file := "import"
  facts :=
    [ invalidFact ("import", "") ]

def openComment : Mitos.GoldenFile where
  file := "import A /- /- -/\n"
  facts :=
    [ invalidFact ("import A /- /- -/\n", "") ]

def openEscape : Mitos.GoldenFile where
  file := "import A.«b\n"
  facts :=
    [ invalidFact ("import A.«", "b") ]

def tab : Mitos.GoldenFile where
  file := "import A\n\timport B\n"
  facts :=
    [ invalidFact ("import A\n", "\t") ]

/-- Lake takes it for a blank. -/
def loneReturn : Mitos.GoldenFile where
  file := "import A\rimport B\n"
  facts :=
    [ invalidFact ("import A", "\r") ]

/-! ## Headers that Lake reads otherwise -/

def byteOrderMark : Mitos.GoldenFile where
  file := "\uFEFFimport A\n"
  facts :=
    [ unsupportedFact ("", "\uFEFF") ]

/-- Lake reads `module` here. -/
def lakeModule : Mitos.GoldenFile where
  file := "modules A\n"
  facts :=
    [ unsupportedFact ("", "modules") ]

/-- Lake reads `prelude` here. -/
def lakePrelude : Mitos.GoldenFile where
  file := "module\npreludes A\n"
  facts :=
    [ unsupportedFact ("module\n", "preludes") ]

/-- Lake reads `all Foo` here. -/
def lakeAll : Mitos.GoldenFile where
  file := "import A\nimport allFoo\n"
  facts :=
    [ unsupportedFact ("import A\nimport ", "allFoo") ]

/-- Lake reads an import of `ance` here. -/
def lakeImport : Mitos.GoldenFile where
  file := "import A\nimportance B\n"
  facts :=
    [ unsupportedFact ("import A\n", "importance") ]

/-- Lake reads an import of `s` here. -/
def lakePublicImport : Mitos.GoldenFile where
  file := "module\npublic meta imports B\n"
  facts :=
    [ unsupportedFact ("module\n", "public") ]

/-- Lake reads the second import, and Lean ends the header before it. -/
def lakeReturn : Mitos.GoldenFile where
  file := "import A\nimport\rB\n"
  facts :=
    [ unsupportedFact ("import A\n", "import") ]

/-- Lean reads a line feed in this name, and Lake reads the CRLF. -/
def lakeName : Mitos.GoldenFile where
  file := "import «a\r\nb»\n"
  facts :=
    [ unsupportedFact ("import ", "«a\r\nb»") ]

def model.examples : Mitos.ModelExamples where
  golden :=
    [ sixShapes, repeated, modulePrelude, preludeAlone, hiddenImports, oneLine, names, crlf,
      noImport, empty, twoDots, tabAfterImport, notLake, noModule, publicNoModule, allNoModule,
      publicAll, keywordAsName, literalAsName, rawStringAsName, keywordWithSymbol,
      trailingDot, brokenAfterName, noName, openComment, openEscape, tab, loneReturn, byteOrderMark, lakeModule, lakePrelude,
      lakeAll, lakeImport, lakePublicImport, lakeReturn, lakeName ]

end Models.LeanImport
