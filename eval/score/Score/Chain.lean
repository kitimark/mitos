module

public import Mitos.Core.Graph
public import Mitos.Core.Observation
public import Mitos.Core.Spec.Run
import Mitos.Core.Lines

public section

namespace Score.Chain

open Mitos

def reads (path : String) : Bool := path == "CHAIN" || path == "CHAIN.ai"

/-- What a `CHAIN` file declares: a need of a name, a binding of a name to a service, and a service. -/
def types : List ObsType :=
  let type (name site kind : String) (fields : List String) : ObsType :=
    { name, scope := .runtime, site, shapes := [⟨fields, some ⟨kind, [.field site]⟩⟩] }
  [type "env.need" "key" "env" ["key"], type "env.bind" "key" "env" ["key", "target"],
    type "svc.have" "name" "svc" ["name"]]

def origin (repo path : String) : Assumption :=
  if path == "CHAIN.ai" then .ai s!"{repo}/{path}"
  else .humanDeclaredOutsideSource s!"{repo}/{path}"

private def needsChars : List Char := "needs ".toList

private def bindsChars : List Char := "binds ".toList

private def servesChars : List Char := "serves ".toList

private def trim (l : List Char) : List Char :=
  ((l.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

private def keySpan (o : Nat) (verb rest : List Char) : Span :=
  { start := o + String.utf8Len verb + String.utf8Len (rest.takeWhile Char.isWhitespace),
    len := String.utf8Len (trim rest) }

private def ofLine (o : Nat) (l : List Char) : Option Run.Mark :=
  if needsChars.isPrefixOf l then
    let rest := l.drop needsChars.length
    if (trim rest).isEmpty then none
    else some ⟨"env.need", [("key", keySpan o needsChars rest)]⟩
  else if bindsChars.isPrefixOf l then
    let (key, rest) := (l.drop bindsChars.length).span (· != ' ')
    if key.isEmpty || (trim rest).isEmpty then none
    else some ⟨"env.bind", [("key", ⟨o + String.utf8Len bindsChars, String.utf8Len key⟩),
      ("target", keySpan o (bindsChars ++ key) rest)]⟩
  else if servesChars.isPrefixOf l then
    let rest := l.drop servesChars.length
    if (trim rest).isEmpty then none
    else some ⟨"svc.have", [("name", keySpan o servesChars rest)]⟩
  else none

def marks (text : String) : List Run.Mark :=
  (lines text.toList).filterMap fun (o, l) => ofLine o l

/-- Each mark with the text at each of its spans. -/
def seen (text : String) : List (String × List (String × Span × Option String)) :=
  (marks text).map fun m =>
    (m.type, m.fields.map fun (n, sp) => (n, sp, (sp.text text.toList).map String.ofList))

theorem types_ok : TypesOk types := by decide

theorem reads_cases :
    ["CHAIN", "CHAIN.ai", "sub/CHAIN", "CHAIN.bak", "PROVIDES"].map reads =
      [true, true, false, false, false] := by decide

theorem marks_line_forms :
    seen "needs A\nbinds A db\nserves db\n# needs B\n" =
      [("env.need", [("key", ⟨6, 1⟩, some "A")]),
        ("env.bind", [("key", ⟨14, 1⟩, some "A"), ("target", ⟨16, 2⟩, some "db")]),
        ("svc.have", [("name", ⟨26, 2⟩, some "db")])] := by decide

theorem origin_cases :
    origin "deploy" "CHAIN" = .humanDeclaredOutsideSource "deploy/CHAIN" ∧
      origin "deploy" "CHAIN.ai" = .ai "deploy/CHAIN.ai" := by decide

theorem skips_incomplete_bindings :
    marks "binds A\nbinds A \nbinds A  \nbinds  db\n" = [] := by
  decide

theorem skips_blank_keys :
    marks "needs \nneeds  \nserves \nserves \t\n" = [] := by
  decide

theorem trims_binding_target :
    seen "binds A db \nbinds A  db\n" =
      [("env.bind", [("key", ⟨6, 1⟩, some "A"), ("target", ⟨8, 2⟩, some "db")]),
        ("env.bind", [("key", ⟨18, 1⟩, some "A"), ("target", ⟨21, 2⟩, some "db")])] := by decide

theorem trims_keys :
    seen "needs A \nneeds  A\r\nserves db\t\nserves  db\n" =
      [("env.need", [("key", ⟨6, 1⟩, some "A")]), ("env.need", [("key", ⟨16, 1⟩, some "A")]),
        ("svc.have", [("name", ⟨26, 2⟩, some "db")]), ("svc.have", [("name", ⟨38, 2⟩, some "db")])] := by
  decide

/-- Every mark is of a type and shape that `types` declares, so a need is of an `env` key in runtime
scope. -/
theorem marks_declared {text : String} {m : Run.Mark} (h : m ∈ marks text) :
    (declared? types m.type (m.fields.map (·.1))).isSome := by
  obtain ⟨⟨o, l⟩, -, hl⟩ := List.mem_filterMap.1 h
  simp only [ofLine] at hl
  repeat' split at hl
  all_goals first | cases hl; rfl | cases hl

end Score.Chain
