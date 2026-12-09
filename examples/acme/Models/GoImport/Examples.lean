module

public import Mitos.Core

@[expose] public section

namespace Models.GoImport

/-- One import, the path in plain quotes. -/
def singleImport : Mitos.GoldenFile where
  file := "package p\n\nimport \"fmt\"\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "fmt" },
        span := .after "package p\n\nimport \"" "fmt", scope := .runtime } ]

/-- A group of imports with a blank line between two of them. -/
def groupImport : Mitos.GoldenFile where
  file := "package main\n\nimport (\n\t\"fmt\"\n\t\"net/http\"\n\n\t\"github.com/spf13/cobra\"\n)\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "fmt" },
        span := .after "package main\n\nimport (\n\t\"" "fmt", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "net/http" },
        span := .after "package main\n\nimport (\n\t\"fmt\"\n\t\"" "net/http", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "github.com/spf13/cobra" },
        span := .after "package main\n\nimport (\n\t\"fmt\"\n\t\"net/http\"\n\n\t\"" "github.com/spf13/cobra", scope := .runtime } ]

/-- A blank, a dot and a named alias, in a group and alone. The alias is not a fact. -/
def aliasedImports : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t_ \"embed\"\n\t. \"strings\"\n\tf \"fmt\"\n)\n\nimport m \"math\"\nimport . \"os\"\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "embed" },
        span := .after "package p\n\nimport (\n\t_ \"" "embed", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "strings" },
        span := .after "package p\n\nimport (\n\t_ \"embed\"\n\t. \"" "strings", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "fmt" },
        span := .after "package p\n\nimport (\n\t_ \"embed\"\n\t. \"strings\"\n\tf \"" "fmt", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "math" },
        span := .after "package p\n\nimport (\n\t_ \"embed\"\n\t. \"strings\"\n\tf \"fmt\"\n)\n\nimport m \"" "math", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "os" },
        span := .after "package p\n\nimport (\n\t_ \"embed\"\n\t. \"strings\"\n\tf \"fmt\"\n)\n\nimport m \"math\"\nimport . \"" "os", scope := .runtime } ]

/-- `import "C"` is a path like any other. The preamble comment, which holds an import that is not one, is no token. -/
def cgoPreamble : Mitos.GoldenFile where
  file := "package p\n\n/*\n#include <stdio.h>\n// import \"notreal\"\n*/\nimport \"C\"\n\nimport \"unsafe\"\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "C" },
        span := .after "package p\n\n/*\n#include <stdio.h>\n// import \"notreal\"\n*/\nimport \"" "C", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "unsafe" },
        span := .after "package p\n\n/*\n#include <stdio.h>\n// import \"notreal\"\n*/\nimport \"C\"\n\nimport \"" "unsafe", scope := .runtime } ]

/-- An import in a comment, a string or a raw string is no import. -/
def importInCommentOrString : Mitos.GoldenFile where
  file := "package p\n\n// import \"commented/out\"\n/* import \"block/comment\" */\n\nimport \"strings\"\n\nvar s = \"import \\\"in/a/string\\\"\"\nvar r = `import \"in/a/raw/string\"`\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "strings" },
        span := .after "package p\n\n// import \"commented/out\"\n/* import \"block/comment\" */\n\nimport \"" "strings", scope := .runtime } ]

/-- A path with an escape has a value that differs from its text, so it has no fact. A raw path beside it is read. -/
def escapedPathIsNotRead : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"\\x66mt\"\n\t\"net/\\u0068ttp\"\n\t`os`\n)\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "os" },
        span := .after "package p\n\nimport (\n\t\"\\x66mt\"\n\t\"net/\\u0068ttp\"\n\t`" "os", scope := .runtime } ]

/-- A raw string drops its carriage returns from its value, so a path that has one differs from its text. -/
def rawPathWithCarriageReturnIsNotRead : Mitos.GoldenFile where
  file := "package p\n\nimport `a\rb`\nimport \"c\"\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "c" },
        span := .after "package p\n\nimport `a\rb`\nimport \"" "c", scope := .runtime } ]

/-- Offsets are bytes: `é` is two. -/
def nonAsciiPath : Mitos.GoldenFile where
  file := "package p\n\nimport \"example.com/café\"\nimport \"é\"\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "example.com/café" },
        span := .after "package p\n\nimport \"" "example.com/café", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "é" },
        span := .after "package p\n\nimport \"example.com/café\"\nimport \"" "é", scope := .runtime } ]

/-- A carriage return ends no path and moves no offset. -/
def crlfLines : Mitos.GoldenFile where
  file := "package p\r\n\r\nimport (\r\n\t\"crlf/one\"\r\n\t\"crlf/two\"\r\n)\r\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "crlf/one" },
        span := .after "package p\r\n\r\nimport (\r\n\t\"" "crlf/one", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "crlf/two" },
        span := .after "package p\r\n\r\nimport (\r\n\t\"crlf/one\"\r\n\t\"" "crlf/two", scope := .runtime } ]

/-- A build constraint is a comment: the import below it is read. -/
def buildTag : Mitos.GoldenFile where
  file := "//go:build ignore\n\npackage main\n\nimport \"os\"\n\nfunc main() { os.Exit(0) }\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "os" },
        span := .after "//go:build ignore\n\npackage main\n\nimport \"" "os", scope := .runtime } ]

/-- Comments between `import`, an alias and a path hide nothing. -/
def commentsBetweenTokens : Mitos.GoldenFile where
  file := "package p\n\nimport /* a */ x /* b */ \"a\"\nimport ( // c\n\t/* d */ \"b\" // e\n)\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "a" },
        span := .after "package p\n\nimport /* a */ x /* b */ \"" "a", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "b" },
        span := .after "package p\n\nimport /* a */ x /* b */ \"a\"\nimport ( // c\n\t/* d */ \"" "b", scope := .runtime } ]

/-- Semicolons and missing spaces: `import("a";"b")` and `import"c"`. -/
def separatorsAreOptional : Mitos.GoldenFile where
  file := "package p\n\nimport(\"a\";\"b\")\nimport\"c\"\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "a" },
        span := .after "package p\n\nimport(\"" "a", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "b" },
        span := .after "package p\n\nimport(\"a\";\"" "b", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "c" },
        span := .after "package p\n\nimport(\"a\";\"b\")\nimport\"" "c", scope := .runtime } ]

/-- The empty path names no module. -/
def emptyPathIsNotRead : Mitos.GoldenFile where
  file := "package p\n\nimport \"\"\nimport \"x\"\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "x" },
        span := .after "package p\n\nimport \"\"\nimport \"" "x", scope := .runtime } ]

/-- After the closing parenthesis, and after a single import, a string literal is no path. -/
def stringsAfterImportsAreNotPaths : Mitos.GoldenFile where
  file := "package p\n\nimport (\"a\")\nimport \"b\"\n\nvar s = \"c\"\nvar t = []string{\"d\", \"e\"}\n"
  facts :=
    [ { kind := .requires, ident := { kind := "go-module", key := "a" },
        span := .after "package p\n\nimport (\"" "a", scope := .runtime },
      { kind := .requires, ident := { kind := "go-module", key := "b" },
        span := .after "package p\n\nimport (\"a\")\nimport \"" "b", scope := .runtime } ]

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
