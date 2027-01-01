module

public import CliTest.Kit
public import Cli.Route

public section

/-! What `Op.meets` says of two operations, against a plain matcher that looks at the text of each and tries every short request. -/

namespace CliTest.Suite
open Cli.Route

/-- Whether a request fits a path, both as text between the slashes. -/
private def plain : List String → List String → Bool
  | "{prefix}" :: ps, xs => (List.range (xs.length + 1)).any fun k => plain ps (xs.drop k)
  | ["{**}"], xs => xs != []
  | [], xs => xs == []
  | "{}" :: ps, x :: xs => x != "" && plain ps xs
  | p :: ps, x :: xs => p == x && plain ps xs
  | _, [] => false

/-- With one `/` more or less at the end. -/
private def other (xs : List String) : List String := if xs.getLast? == some "" then xs.dropLast else xs ++ [""]

/-- The method and the parts of each name. `loose` says if `GET` takes `HEAD` too, and another `/` at the end does not matter. -/
private def fits (name : String × List String) (loose : Bool) (request : String × List String) : Bool :=
  (name.1 == "*" || name.1 == request.1 || loose && name.1 == "GET" && request.1 == "HEAD") && (plain name.2 request.2 || loose && plain name.2 (other request.2))

private def lists (letters : List String) : Nat → List (List String)
  | 0 => [[]]
  | n + 1 => (lists letters n).flatMap fun xs => letters.map (· :: xs)

/-- `c` and `PUT` stand in no name. A name has at most two parts and a `{**}`, so a request with four parts is long enough to tell two names apart. -/
private def requests : List (String × List String) :=
  ["GET", "HEAD", "POST", "PUT"].flatMap fun m => ([1, 2, 3, 4].flatMap (lists ["a", "b", "c", ""])).map (m, ·)

private def roll (n : Nat) : StateM StdGen Nat := modifyGet fun g => randNat g 0 (n - 1)

private def makeName : StateM StdGen (String × List String) := do
  let m := ["GET", "GET", "HEAD", "POST", "*"].getD (← roll 5) "GET"
  let parts ← (List.range (← roll 3)).mapM fun _ => return ["a", "b", "{}"].getD (← roll 3) "a"
  let front := if (← roll 6) == 0 && parts.any (· != "{}") then ["{prefix}"] else []
  let back := match ← roll 6 with | 0 => ["{**}"] | 1 => if parts == [] then [] else [""] | _ => []
  return (m, front ++ parts ++ back)

private def written (n : String × List String) : String := s!"{n.1} /{"/".intercalate n.2}"

def requests_ : Suite where
  name := "Requests"
  run _ := do
    let names := (((List.range 1200).mapM fun _ => makeName).run (mkStdGen 1970)).1
    let mut (wrong, said) := (#[], #[])
    for (c, s) in (names.take 600).zip (names.drop 600) do
      let (some a, some b) := (Op.of? (written c), Op.of? (written s)) | wrong := wrong.push s!"{written c} or {written s} is not read"; continue
      -- The request for `/` has one empty part, and a name without parts is `/`.
      let (c', s') := (if c.2 == [] then (c.1, [""]) else c, if s.2 == [] then (s.1, [""]) else s)
      let sent := requests.filter (fits c' false)
      let taken := sent.filter (fits s' true)
      let prefixed := (c.2 ++ s.2).contains "{prefix}"
      let want : Meets := if taken.isEmpty then .no else if !prefixed && sent.all (fits s' false) then .surely else .canBe
      said := said.push want
      if a.meets b != want then wrong := wrong.push s!"{written c} to {written s}: {repr (a.meets b)}, and not {repr want}"
    expectEq "the same as the plain matcher" wrong.toList []
    -- Without enough of each the test would say nothing.
    for m in [Meets.surely, .canBe, .no] do expect s!"{repr m} is there often" ((said.filter (· == m)).size > 40) s!"{(said.filter (· == m)).size}"

end CliTest.Suite
