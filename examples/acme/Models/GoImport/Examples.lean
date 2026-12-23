module

public import Mitos.Core

@[expose] public section

namespace Models.GoImport

/-- The golden fact of an import of `package` with no alias, written after `before`. -/
def imports (before package : String) : Mitos.GoldenFact where
  obs := ⟨"go.import", [⟨"package", .after before package, package⟩]⟩
  ident := some { kind := "go-package", key := package }
  scope := .runtime

/-- The golden fact of an import of `package` as `alias`, which is written after `before`, with
`between` from the alias to the path. -/
def importsAs (before alias between package : String) : Mitos.GoldenFact where
  obs := ⟨"go.import", [⟨"alias", .after before alias, alias⟩,
    ⟨"package", .after (before ++ alias ++ between) package, package⟩]⟩
  ident := some { kind := "go-package", key := package }
  scope := .runtime

/-- One import, the path in plain quotes. -/
def singleImport : Mitos.GoldenFile where
  file := "package p\n\nimport \"fmt\"\n"
  facts := [imports "package p\n\nimport \"" "fmt"]

/-- A group of imports with a blank line between two of them. -/
def groupImport : Mitos.GoldenFile where
  file := "package main\n\nimport (\n\t\"fmt\"\n\t\"net/http\"\n\n\t\"github.com/spf13/cobra\"\n)\n"
  facts :=
    [ imports "package main\n\nimport (\n\t\"" "fmt",
      imports "package main\n\nimport (\n\t\"fmt\"\n\t\"" "net/http",
      imports "package main\n\nimport (\n\t\"fmt\"\n\t\"net/http\"\n\n\t\"" "github.com/spf13/cobra" ]

/-- A blank, a dot and a named alias, in a group and alone. -/
def aliasedImports : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t_ \"embed\"\n\t. \"strings\"\n\tf \"fmt\"\n)\n\nimport m \"math\"\nimport . \"os\"\n"
  facts :=
    [ importsAs "package p\n\nimport (\n\t" "_" " \"" "embed",
      importsAs "package p\n\nimport (\n\t_ \"embed\"\n\t" "." " \"" "strings",
      importsAs "package p\n\nimport (\n\t_ \"embed\"\n\t. \"strings\"\n\t" "f" " \"" "fmt",
      importsAs "package p\n\nimport (\n\t_ \"embed\"\n\t. \"strings\"\n\tf \"fmt\"\n)\n\nimport " "m" " \"" "math",
      importsAs "package p\n\nimport (\n\t_ \"embed\"\n\t. \"strings\"\n\tf \"fmt\"\n)\n\nimport m \"math\"\nimport " "." " \"" "os" ]

/-- `import "C"` is a path like any other. The preamble comment, which holds an import that is not one, is no token. -/
def cgoPreamble : Mitos.GoldenFile where
  file := "package p\n\n/*\n#include <stdio.h>\n// import \"notreal\"\n*/\nimport \"C\"\n\nimport \"unsafe\"\n"
  facts :=
    [ imports "package p\n\n/*\n#include <stdio.h>\n// import \"notreal\"\n*/\nimport \"" "C",
      imports "package p\n\n/*\n#include <stdio.h>\n// import \"notreal\"\n*/\nimport \"C\"\n\nimport \"" "unsafe" ]

/-- An import in a comment, a string or a raw string is no import. -/
def importInCommentOrString : Mitos.GoldenFile where
  file := "package p\n\n// import \"commented/out\"\n/* import \"block/comment\" */\n\nimport \"strings\"\n\nvar s = \"import \\\"in/a/string\\\"\"\nvar r = `import \"in/a/raw/string\"`\n"
  facts :=
    [ imports "package p\n\n// import \"commented/out\"\n/* import \"block/comment\" */\n\nimport \"" "strings" ]

/-- A path with an escape has a value that differs from its text, so it is not read. A raw path beside it is read. -/
def escapedPathIsNotRead : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"\\x66mt\"\n\t\"net/\\u0068ttp\"\n\t`os`\n)\n"
  facts := [imports "package p\n\nimport (\n\t\"\\x66mt\"\n\t\"net/\\u0068ttp\"\n\t`" "os"]

/-- A raw string drops its carriage returns from its value, so a path that has one differs from its text. -/
def rawPathWithCarriageReturnIsNotRead : Mitos.GoldenFile where
  file := "package p\n\nimport `a\rb`\nimport \"c\"\n"
  facts := [imports "package p\n\nimport `a\rb`\nimport \"" "c"]

/-- Offsets are bytes: `é` is two. -/
def nonAsciiPath : Mitos.GoldenFile where
  file := "package p\n\nimport \"example.com/café\"\nimport \"é\"\n"
  facts :=
    [ imports "package p\n\nimport \"" "example.com/café",
      imports "package p\n\nimport \"example.com/café\"\nimport \"" "é" ]

/-- A carriage return ends no path and moves no offset. -/
def crlfLines : Mitos.GoldenFile where
  file := "package p\r\n\r\nimport (\r\n\t\"crlf/one\"\r\n\t\"crlf/two\"\r\n)\r\n"
  facts :=
    [ imports "package p\r\n\r\nimport (\r\n\t\"" "crlf/one",
      imports "package p\r\n\r\nimport (\r\n\t\"crlf/one\"\r\n\t\"" "crlf/two" ]

/-- A build constraint is a comment: the import below it is read. -/
def buildTag : Mitos.GoldenFile where
  file := "//go:build ignore\n\npackage main\n\nimport \"os\"\n\nfunc main() { os.Exit(0) }\n"
  facts := [imports "//go:build ignore\n\npackage main\n\nimport \"" "os"]

/-- Comments between `import`, an alias and a path hide nothing. -/
def commentsBetweenTokens : Mitos.GoldenFile where
  file := "package p\n\nimport /* a */ x /* b */ \"a\"\nimport ( // c\n\t/* d */ \"b\" // e\n)\n"
  facts :=
    [ importsAs "package p\n\nimport /* a */ " "x" " /* b */ \"" "a",
      imports "package p\n\nimport /* a */ x /* b */ \"a\"\nimport ( // c\n\t/* d */ \"" "b" ]

/-- Semicolons and missing spaces: `import("a";"b")` and `import"c"`. -/
def separatorsAreOptional : Mitos.GoldenFile where
  file := "package p\n\nimport(\"a\";\"b\")\nimport\"c\"\n"
  facts :=
    [ imports "package p\n\nimport(\"" "a",
      imports "package p\n\nimport(\"a\";\"" "b",
      imports "package p\n\nimport(\"a\";\"b\")\nimport\"" "c" ]

/-- The empty path names no module. -/
def emptyPathIsNotRead : Mitos.GoldenFile where
  file := "package p\n\nimport \"\"\nimport \"x\"\n"
  facts := [imports "package p\n\nimport \"\"\nimport \"" "x"]

/-- After the closing parenthesis, and after a single import, a string literal is no path. -/
def stringsAfterImportsAreNotPaths : Mitos.GoldenFile where
  file := "package p\n\nimport (\"a\")\nimport \"b\"\n\nvar s = \"c\"\nvar t = []string{\"d\", \"e\"}\n"
  facts :=
    [ imports "package p\n\nimport (\"" "a",
      imports "package p\n\nimport (\"a\")\nimport \"" "b" ]

/-- A file with no import has no fact. -/
def noImports : Mitos.GoldenFile where
  file := "package p\n\nvar s = \"fmt\"\n"
  facts := []

/-- `import` as part of a longer name is no keyword, and a string after it is no path. -/
def importLikeNames : Mitos.GoldenFile where
  file := "package p\n\nvar imports = \"x\"\nvar important = \"y\"\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden :=
    [ singleImport,
      groupImport,
      aliasedImports,
      cgoPreamble,
      importInCommentOrString,
      escapedPathIsNotRead,
      rawPathWithCarriageReturnIsNotRead,
      nonAsciiPath,
      crlfLines,
      buildTag,
      commentsBetweenTokens,
      separatorsAreOptional,
      emptyPathIsNotRead,
      stringsAfterImportsAreNotPaths,
      noImports,
      importLikeNames ]

end Models.GoImport
