module

public import Lean.Data.Json
public import MitosGate.Base.Text
public import MitosGate.Watch.Time
import all MitosGate.Base.Text

@[expose] public section

namespace MitosGate.Watch.Gh

open Lean (Json)

structure Answer where
  date : Option Epoch
  json : Json

def stripCr (line : List Char) : List Char :=
  if line.getLast? = some '\r' then line.dropLast else line

def dateValue? (line : List Char) : Option (List Char) :=
  match line.span (· != ':') with
  | (name, _ :: value) =>
    if name.map Char.toLower = "date".toList then some (value.dropWhile (· == ' ')) else none
  | _ => none

def frameChars (cs : List Char) : Except String (Epoch × List Char) :=
  match ((cs.splitOn '\n').map stripCr).span (· != []) with
  | (_, []) => .error "no empty line ends the headers"
  | (headers, _ :: _) =>
    match headers.filterMap dateValue? with
    | [value] =>
      match ofHttpDate? value with
      | some t =>
        .ok (t, ['\n'].intercalate ((cs.splitOn '\n').drop (headers.length + 1)))
      | none => .error "no Date header"
    | [] => .error "no Date header"
    | _ => .error "more than one Date header"

def frame (text : String) : Except String (Epoch × String) :=
  (frameChars text.toList).map fun (t, body) => (t, String.ofList body)

end MitosGate.Watch.Gh

namespace MitosGate.Watch.Fixture

open Gh

def included : String :=
  "HTTP/2.0 200 OK\nContent-Type: application/json\r\ndate: Sat, 28 Nov 2026 18:48:24 GMT\r\n" ++
    "Etag: W/\"a:b\"\r\n\r\n{\"commit\":\r\n{}}"

theorem frameKeepsTheBodysBytes :
    (frame included).toOption = some (⟨1795891704⟩, "{\"commit\":\r\n{}}") := by
  decide +kernel

theorem frameRefusesNoDate :
    (frame "HTTP/2.0 200 OK\nEtag: x\r\n\r\n{}").toOption = none := by
  decide +kernel

theorem frameRefusesADateInTheBodyOnly :
    (frame "HTTP/2.0 200 OK\n\r\nDate: Sat, 28 Nov 2026 18:48:24 GMT\r\n\r\n{}").toOption =
      none := by
  decide +kernel

theorem frameRefusesTwoDates :
    (frame ("HTTP/2.0 200 OK\nDate: Sat, 28 Nov 2026 18:48:24 GMT\r\n" ++
      "Date: Sat, 28 Nov 2026 18:48:25 GMT\r\n\r\n{}")).toOption = none := by
  decide +kernel

theorem frameRefusesNoEmptyLine :
    (frame "HTTP/2.0 200 OK\nDate: Sat, 28 Nov 2026 18:48:24 GMT\r\n{}").toOption = none := by
  decide +kernel

end MitosGate.Watch.Fixture
