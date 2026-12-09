module

public import Mitos.Core

@[expose] public section

namespace Models.GoEnv

/-- One `os.Getenv` with a literal key. -/
def singleGetenv : Mitos.GoldenFile where
  file := "package main\n\nimport \"os\"\n\nfunc main() { _ = os.Getenv(\"HOME\") }\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "HOME" },
        span := .after "package main\n\nimport \"os\"\n\nfunc main() { _ = os.Getenv(\"" "HOME", scope := .runtime } ]

/-- `os.LookupEnv` reads its key like `Getenv`. -/
def lookupEnv : Mitos.GoldenFile where
  file := "package main\n\nimport \"os\"\n\nfunc main() {\n\tv, ok := os.LookupEnv(\"PATH\")\n\t_, _ = v, ok\n}\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "PATH" },
        span := .after "package main\n\nimport \"os\"\n\nfunc main() {\n\tv, ok := os.LookupEnv(\"" "PATH", scope := .runtime } ]

/-- A group, an alias and the name `os` that no longer means the package. -/
def importGroupAndAlias : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"fmt\"\n\tsys \"os\"\n)\n\nvar a = sys.Getenv(\"A\")\nvar b = os.Getenv(\"B\")\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "A" },
        span := .after "package p\n\nimport (\n\t\"fmt\"\n\tsys \"os\"\n)\n\nvar a = sys.Getenv(\"" "A", scope := .runtime } ]

/-- After a dot import of `os`, a bare `Getenv` is a call, and `x.Getenv` is not. -/
def dotImport : Mitos.GoldenFile where
  file := "package p\n\nimport . \"os\"\n\nvar a = Getenv(\"A\")\nvar b = x.Getenv(\"B\")\nvar c = LookupEnv(\"C\")\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "A" },
        span := .after "package p\n\nimport . \"os\"\n\nvar a = Getenv(\"" "A", scope := .runtime },
      { kind := .requires, ident := { kind := "env", key := "C" },
        span := .after "package p\n\nimport . \"os\"\n\nvar a = Getenv(\"A\")\nvar b = x.Getenv(\"B\")\nvar c = LookupEnv(\"" "C", scope := .runtime } ]

/-- Without an import of `os`, `os.Getenv` is a call on something else. -/
def noOsImport : Mitos.GoldenFile where
  file := "package p\n\nimport \"os/exec\"\n\nvar a = os.Getenv(\"A\")\n"
  facts := []

/-- The blank import of `os` gives no name. -/
def blankImport : Mitos.GoldenFile where
  file := "package p\n\nimport _ \"os\"\n\nvar a = os.Getenv(\"A\")\nvar b = _.Getenv(\"B\")\n"
  facts := []

/-- A call in a comment or a string literal is no call. -/
def commentOrString : Mitos.GoldenFile where
  file := "package p\n\nimport \"os\"\n\n// os.Getenv(\"A\")\n/* os.Getenv(\"B\") */\nvar s = \"os.Getenv(\\\"C\\\")\"\nvar t = `os.Getenv(\"D\")`\nvar e = os.Getenv(\"E\")\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "E" },
        span := .after "package p\n\nimport \"os\"\n\n// os.Getenv(\"A\")\n/* os.Getenv(\"B\") */\nvar s = \"os.Getenv(\\\"C\\\")\"\nvar t = `os.Getenv(\"D\")`\nvar e = os.Getenv(\"" "E", scope := .runtime } ]

/-- Only a call with exactly one string literal argument has a fact. -/
def argumentIsNotOneLiteral : Mitos.GoldenFile where
  file := "package p\n\nimport \"os\"\n\nvar a = os.Getenv(name)\nvar b = os.Getenv(\"A\" + \"B\")\nvar c = os.Getenv(\"C\", \"D\")\nvar d = os.Getenv('x')\nvar e = os.Getenv()\nvar f = os.Getenv(\"F\")\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "F" },
        span := .after "package p\n\nimport \"os\"\n\nvar a = os.Getenv(name)\nvar b = os.Getenv(\"A\" + \"B\")\nvar c = os.Getenv(\"C\", \"D\")\nvar d = os.Getenv('x')\nvar e = os.Getenv()\nvar f = os.Getenv(\"" "F", scope := .runtime } ]

/-- A key with an escape has no fact; a raw key does. -/
def escapedKeyIsNotRead : Mitos.GoldenFile where
  file := "package p\n\nimport \"os\"\n\nvar a = os.Getenv(\"A\\x42\")\nvar b = os.Getenv(`RAW\\X`)\nvar c = os.Getenv(\"PLAIN\")\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "RAW\\X" },
        span := .after "package p\n\nimport \"os\"\n\nvar a = os.Getenv(\"A\\x42\")\nvar b = os.Getenv(`" "RAW\\X", scope := .runtime },
      { kind := .requires, ident := { kind := "env", key := "PLAIN" },
        span := .after "package p\n\nimport \"os\"\n\nvar a = os.Getenv(\"A\\x42\")\nvar b = os.Getenv(`RAW\\X`)\nvar c = os.Getenv(\"" "PLAIN", scope := .runtime } ]

/-- A raw key with a carriage return has no fact. -/
def carriageReturnRawKeyIsNotRead : Mitos.GoldenFile where
  file := "package p\n\nimport \"os\"\n\nvar a = os.Getenv(`A\rB`)\nvar b = os.Getenv(`C`)\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "C" },
        span := .after "package p\n\nimport \"os\"\n\nvar a = os.Getenv(`A\rB`)\nvar b = os.Getenv(`" "C", scope := .runtime } ]

/-- Other functions of `os`, and names that only look like readers, are no reads. -/
def otherFunctionsAreNotReads : Mitos.GoldenFile where
  file := "package p\n\nimport \"os\"\n\nvar a = os.Setenv(\"A\", \"x\")\nvar b = os.ExpandEnv(\"B\")\nvar c = os.Environ()\nvar d = os.GetenvAll(\"C\")\nvar e = os.Getenv2(\"D\")\nvar f = os.getenv(\"E\")\nvar g = os.Getenv(\"G\")\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "G" },
        span := .after "package p\n\nimport \"os\"\n\nvar a = os.Setenv(\"A\", \"x\")\nvar b = os.ExpandEnv(\"B\")\nvar c = os.Environ()\nvar d = os.GetenvAll(\"C\")\nvar e = os.Getenv2(\"D\")\nvar f = os.getenv(\"E\")\nvar g = os.Getenv(\"" "G", scope := .runtime } ]

/-- A name behind another selector is not the package. -/
def qualifiedNameIsNotOs : Mitos.GoldenFile where
  file := "package p\n\nimport \"os\"\n\nvar a = x.os.Getenv(\"A\")\nvar b = (os).Getenv(\"B\")\nvar c = f().Getenv(\"C\")\nvar d = os.Getenv(\"D\")\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "D" },
        span := .after "package p\n\nimport \"os\"\n\nvar a = x.os.Getenv(\"A\")\nvar b = (os).Getenv(\"B\")\nvar c = f().Getenv(\"C\")\nvar d = os.Getenv(\"" "D", scope := .runtime } ]

/-- Offsets are bytes, so a non-ASCII character moves a span by its size. -/
def nonAsciiKeyAndOffset : Mitos.GoldenFile where
  file := "package p\n\nimport \"os\"\n\nvar é = os.Getenv(\"É\")\nvar ü = os.LookupEnv(\"ÜBER\")\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "É" },
        span := .after "package p\n\nimport \"os\"\n\nvar é = os.Getenv(\"" "É", scope := .runtime },
      { kind := .requires, ident := { kind := "env", key := "ÜBER" },
        span := .after "package p\n\nimport \"os\"\n\nvar é = os.Getenv(\"É\")\nvar ü = os.LookupEnv(\"" "ÜBER", scope := .runtime } ]

/-- Carriage returns between lines are whitespace. -/
def crlfLines : Mitos.GoldenFile where
  file := "package p\r\n\r\nimport \"os\"\r\n\r\nvar a = os.Getenv(\"A\")\r\nvar b = os.Getenv(\"B\")\r\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "A" },
        span := .after "package p\r\n\r\nimport \"os\"\r\n\r\nvar a = os.Getenv(\"" "A", scope := .runtime },
      { kind := .requires, ident := { kind := "env", key := "B" },
        span := .after "package p\r\n\r\nimport \"os\"\r\n\r\nvar a = os.Getenv(\"A\")\r\nvar b = os.Getenv(\"" "B", scope := .runtime } ]

/-- Comments and line breaks inside the call are no tokens. -/
def commentsInsideCall : Mitos.GoldenFile where
  file := "package p\n\nimport \"os\"\n\nvar a = os. /* x */ Getenv(\n\t// key\n\t\"A\", /* trailing */\n)\nvar b = os /* y */ . LookupEnv ( \"B\" )\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "A" },
        span := .after "package p\n\nimport \"os\"\n\nvar a = os. /* x */ Getenv(\n\t// key\n\t\"" "A", scope := .runtime },
      { kind := .requires, ident := { kind := "env", key := "B" },
        span := .after "package p\n\nimport \"os\"\n\nvar a = os. /* x */ Getenv(\n\t// key\n\t\"A\", /* trailing */\n)\nvar b = os /* y */ . LookupEnv ( \"" "B", scope := .runtime } ]

/-- A file can import `os` twice; each name reads. -/
def twoNamesForOs : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"os\"\n\to \"os\"\n)\n\nvar a = os.Getenv(\"A\")\nvar b = o.Getenv(\"B\")\nvar c = p.Getenv(\"C\")\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "A" },
        span := .after "package p\n\nimport (\n\t\"os\"\n\to \"os\"\n)\n\nvar a = os.Getenv(\"" "A", scope := .runtime },
      { kind := .requires, ident := { kind := "env", key := "B" },
        span := .after "package p\n\nimport (\n\t\"os\"\n\to \"os\"\n)\n\nvar a = os.Getenv(\"A\")\nvar b = o.Getenv(\"" "B", scope := .runtime } ]

/-- The empty key has no fact. -/
def emptyKeyIsNotRead : Mitos.GoldenFile where
  file := "package p\n\nimport \"os\"\n\nvar a = os.Getenv(\"\")\nvar b = os.Getenv(\"B\")\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "B" },
        span := .after "package p\n\nimport \"os\"\n\nvar a = os.Getenv(\"\")\nvar b = os.Getenv(\"" "B", scope := .runtime } ]

/-- `os` after other specs of a group, behind a comment. -/
def importInGroupAfterOthers : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\ta \"x\"\n\t_ \"y\"\n\t// the os package\n\t\"os\"\n)\n\nvar v = os.Getenv(\"V\")\n"
  facts :=
    [ { kind := .requires, ident := { kind := "env", key := "V" },
        span := .after "package p\n\nimport (\n\ta \"x\"\n\t_ \"y\"\n\t// the os package\n\t\"os\"\n)\n\nvar v = os.Getenv(\"" "V", scope := .runtime } ]

/-- A file with no call has no fact. -/
def noReads : Mitos.GoldenFile where
  file := "package p\n\nimport \"os\"\n\nvar s = \"HOME\"\nvar f = os.Args\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden :=
    [ singleGetenv,
      lookupEnv,
      importGroupAndAlias,
      dotImport,
      noOsImport,
      blankImport,
      commentOrString,
      argumentIsNotOneLiteral,
      escapedKeyIsNotRead,
      carriageReturnRawKeyIsNotRead,
      otherFunctionsAreNotReads,
      qualifiedNameIsNotOs,
      nonAsciiKeyAndOffset,
      crlfLines,
      commentsInsideCall,
      twoNamesForOs,
      emptyKeyIsNotRead,
      importInGroupAfterOthers,
      noReads ]

end Models.GoEnv
