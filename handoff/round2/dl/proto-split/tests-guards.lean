import Cli.Imports
/-! Six lines on functions that are pure today, for four mutants that every suite lets through.
    lake --dir cli env lean tests-guards.lean -/
open Cli

private def lib (name : String) (globs : List String) (needs : List String := []) : Target := { name, src := "a", globs, needs }
private def p : Package := { dir := "a", name := "a", defaults := ["A"], targets := [lib "A" ["A.*"] ["B", "data"], lib "B" ["B"]], inputs := [("data", "a/data/")] }
private def q : Package := { dir := "q", name := "q", deps := ["a", "b"] }
private def b : Package := { dir := "b", name := "b", targets := [{ name := "A", src := "b", globs := ["A.Base"], needs := [] }] }
private def all := ["a/A.lean", "a/A/Base.lean", "a/B.lean", "b/A/Base.lean"]
private def has : FileSet := .ofList all

-- `A.*` is the module itself and all below it.
#guard (globFiles all has "a" "A.*").mergeSort == ["a/A.lean", "a/A/Base.lean"]
-- What a target needs is built and read too.
#guard ((buildOf [p] all has p ["@default"]).roots, (buildOf [p] all has p ["@default"]).reads) == (["a/A.lean", "a/A/Base.lean", "a/B.lean"], ["a/data/"])
-- A name that nothing defines is said. A name of another package is not.
#guard (buildOf [p] all has p ["Gone"]).unknown == ["Gone"] && (buildOf [p] all has p ["@test"]).unknown == ["a test driver"]
#guard (buildOf [p, q] all has q ["a/B"]).roots == ["a/B.lean"]
-- Two packages that `q` sees have the file. Both can be meant.
#guard resolver [p, b, q] has "q/X.lean" "A.Base" == ["a/A/Base.lean", "b/A/Base.lean"]
#guard resolver [p, b, q] has "alone.lean" "B" == ["a/B.lean"]
