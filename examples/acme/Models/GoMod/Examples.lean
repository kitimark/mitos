module

public import Mitos.Core

@[expose] public section

namespace Models.GoMod

/-- The golden fact of a `module` line whose path is `path`, written after `before`. -/
def declares (before path : String) : Mitos.GoldenFact where
  obs := ⟨"go.module", [⟨"module", .after before path, path⟩]⟩
  ident := some { kind := "go-module", key := path }
  scope := .runtime

/-- The golden fact of a required `path`, written after `before`, and of the version token that
follows it after `between`. -/
def requires (before path between version : String) : Mitos.GoldenFact where
  obs := ⟨"go.requirement", [⟨"module", .after before path, path⟩,
    ⟨"version", .after (before ++ path ++ between) version, version⟩]⟩
  ident := some { kind := "go-module", key := path }
  scope := .runtime

def wholeFile : Mitos.GoldenFile where
  file := "module example.com/app\n\ngo 1.22\n\nrequire (\n\texample.com/lib v1.2.0\n\n\
      \texample.com/util v0.4.1 // indirect\n)\n\nreplace example.com/lib => ../lib\n"
  facts :=
    [ declares "module " "example.com/app",
      requires "module example.com/app\n\ngo 1.22\n\nrequire (\n\t" "example.com/lib" " " "v1.2.0",
      requires "module example.com/app\n\ngo 1.22\n\nrequire (\n\texample.com/lib v1.2.0\n\n\t"
        "example.com/util" " " "v0.4.1" ]

def commentedOutLine : Mitos.GoldenFile where
  file := "// require example.com/lib v1.2.0\n"
  facts := []

def excludeBlockIsNotRequired : Mitos.GoldenFile where
  file := "require (\n\texample.com/lib v1.2.0\n)\n\nexclude (\n\texample.com/lib v1.3.0\n)\n"
  facts := [requires "require (\n\t" "example.com/lib" " " "v1.2.0"]

def moduleBlock : Mitos.GoldenFile where
  file := "module (\n\texample.com/app\n)\n"
  facts := [declares "module (\n\t" "example.com/app"]

def quotedPath : Mitos.GoldenFile where
  file := "require \"example.com/lib\" v1.2.0\nrequire example.com/util \"v0.4.1\"\n"
  facts :=
    [ requires "require \"" "example.com/lib" "\" " "v1.2.0",
      requires "require \"example.com/lib\" v1.2.0\nrequire " "example.com/util"
        " " "\"v0.4.1\"" ]

def wrongArgumentCount : Mitos.GoldenFile where
  file := "module example.com/app v1.2.0\nrequire example.com/lib\n\
      require example.com/util v0.4.1 v0.4.2\n"
  facts := []

def commentTouchingPath : Mitos.GoldenFile where
  file := "module example.com/app// the app\n"
  facts := [declares "module " "example.com/app"]

def carriageReturnIsNotInPath : Mitos.GoldenFile where
  file := "module example.com/app\r\nrequire example.com/lib v1.2.0\r\n"
  facts :=
    [ declares "module " "example.com/app",
      requires "module example.com/app\r\nrequire " "example.com/lib" " " "v1.2.0" ]

def parenTouchingVerb : Mitos.GoldenFile where
  file := "require(\n\texample.com/lib v1.2.0\n)\n"
  facts := [requires "require(\n\t" "example.com/lib" " " "v1.2.0"]

def charOffsetNotByteOffset : Mitos.GoldenFile where
  file := "// café\nrequire example.com/é v1.2.0\n"
  facts := [requires "// café\nrequire " "example.com/é" " " "v1.2.0"]

def lonePunctuationIsNotAPath : Mitos.GoldenFile where
  file := "module ,\n"
  facts := []

def quoteInsidePath : Mitos.GoldenFile where
  file := "module example.com/it's\n"
  facts := []

def quotedModulePath : Mitos.GoldenFile where
  file := "module \"example.com/app\"\n"
  facts := [declares "module \"" "example.com/app"]

def quotesHoldOneToken : Mitos.GoldenFile where
  file := "require \"example.com/my lib//(x)\" v1.2.0\n"
  facts := [requires "require \"" "example.com/my lib//(x)" "\" " "v1.2.0"]

def quoteTouchingVersion : Mitos.GoldenFile where
  file := "require \"example.com/lib\"v1.2.0\n"
  facts := [requires "require \"" "example.com/lib" "\"" "v1.2.0"]

def escapedPathIsNotRead : Mitos.GoldenFile where
  file := "require \"example.com/l\\x69b\" v1.2.0\n"
  facts := []

/-- The version is the whole token, with its quotes and its escape. -/
def escapedVersionIsRaw : Mitos.GoldenFile where
  file := "require example.com/lib \"v1\\x2e2.0\"\n"
  facts := [requires "require " "example.com/lib" " " "\"v1\\x2e2.0\""]

def emptyQuotesAreNotAPath : Mitos.GoldenFile where
  file := "module \"\"\nrequire \"\" v1.2.0\n"
  facts := []

def quotedVerbIsNotAVerb : Mitos.GoldenFile where
  file := "\"require\" example.com/lib v1.2.0\n"
  facts := []

def unclosedQuoteIsNotAPath : Mitos.GoldenFile where
  file := "module \"example.com/app\n"
  facts := []

def quoteInsideWordOpensNoString : Mitos.GoldenFile where
  file := "require example.com/lib\"v1.2.0\"\n"
  facts := []

def backquotedPathIsNotRead : Mitos.GoldenFile where
  file := "module `example.com/app`\n"
  facts := []

def doubleQuoteInsidePath : Mitos.GoldenFile where
  file := "module example.com/a\"b\n"
  facts := []

def singleQuotedPathIsNotRead : Mitos.GoldenFile where
  file := "module 'example.com/app'\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden :=
    [ wholeFile, commentedOutLine, excludeBlockIsNotRequired, moduleBlock, quotedPath,
      wrongArgumentCount, commentTouchingPath, carriageReturnIsNotInPath, parenTouchingVerb,
      charOffsetNotByteOffset, lonePunctuationIsNotAPath, quoteInsidePath, quotedModulePath,
      quotesHoldOneToken, quoteTouchingVersion, escapedPathIsNotRead, escapedVersionIsRaw,
      emptyQuotesAreNotAPath, quotedVerbIsNotAVerb, unclosedQuoteIsNotAPath,
      quoteInsideWordOpensNoString, backquotedPathIsNotRead, doubleQuoteInsidePath,
      singleQuotedPathIsNotRead ]

end Models.GoMod
