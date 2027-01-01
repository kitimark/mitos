module

public import Ir.Rows.Basic

public section

/-!
# The texts that Go puts together in the library

`fmt.Sprintf("/users/%d", id)` is `"/users/"` and something, and `path.Join(a, b)` is `a`, one `/` and `b`. What a format says is in a text, so this is no row: it reads the
constant text at each call and writes the joins. The call itself stays, since it can run `String` of what it gets, and only its text comes from here.
-/

namespace Ir.Rows.Format
open Ir

/-- Stands for exactly one `/`, whatever stands beside it (`Web.glue`). -/
def oneSlash : String := "\u0004"

inductive Piece where
  | text (s : String)
  | arg (i : Nat)      -- the text of this argument
  | other              -- a number, or a form that is not followed
  deriving Repr, BEq

/-- The pieces of a format of `fmt`. `%v` and `%s` are the argument itself if that is a text. -/
def pieces (s : String) : List Piece := go s.toList "" 0 []
where
  /-- `now` is the text so far, and `i` the next argument. -/
  go : List Char → String → Nat → List Piece → List Piece
  | [], now, _, out => (.text now :: out).reverse
  | '%' :: '%' :: r, now, i, out => go r (now.push '%') i out
  | '%' :: c :: r, now, i, out =>
    if c == 's' || c == 'v' then go r "" (i + 1) (.arg i :: .text now :: out)
    else if c.isAlpha then go r "" (i + 1) (.other :: .text now :: out)
    -- A width, or an argument by its number: all behind it is not known.
    else (.other :: .text now :: out).reverse
  | c :: r, now, i, out => go r (now.push c) i out

#guard pieces "/a/%d/b%%%s" == [.text "/a/", .other, .text "/b%", .arg 1, .text ""] && pieces "x" == [.text "x"] && pieces "a%5d" == [.text "a", .other]

/-- The step that puts these places together in `d`. `nr`: of the step that they come from. -/
def joined (u : String) (nr : Nat) (d : Name) (ps : List Name) : List Step :=
  let at' (k : Nat) : Name := ⟨u, "", s!"‹{u} {nr}› text {k}"⟩
  match ps with
  | [] => []
  | p :: rest =>
    let (steps, last, _) := rest.foldl (fun (steps, last, k) q => (.join (at' k) last q :: steps, at' k, k + 1)) (([], p, 0) : List Step × Name × Nat)
    (Step.copy d last :: steps).reverse

def withFormats (u : Unit) : Unit :=
  if !u.steps.any (fun | .call c => c.callee.static.any fun f => ["fmt.Sprintf", "path.Join", "path/filepath.Join", "net/url.JoinPath"].contains f | _ => false) then u else
  let text := textOf u
  -- How many elements the list at a place has, if one step says it.
  let lists := group (·.1) (u.steps.filterMap fun | .is d (.obj _ n) => some (d, some n, none) | .copy d s => some (d, none, some s) | _ => none)
  let rec size : Nat → Name → Option Nat
    | 0, _ => none
    | k + 1, p => match lists.getD p [] with | [(_, some n, _)] => some n | [(_, _, some s)] => size k s | _ => none
  { u with steps := u.steps.zipIdx.flatMap fun (s, nr) => match s with
    | .call c =>
      let new (what : String) : Name := ⟨u.name, "", s!"‹{u.name} {nr}› {what}"⟩
      let element (xs : Name) (i : Nat) : Name × List Step := (new s!"element {i}", [.load (new s!"element {i}") xs s!"[{i}]"])
      let constant (i : Nat) (t : String) : Name × List Step := (new s!"constant {i}", [.is (new s!"constant {i}") (.text t)])
      let made (d : Name) (ps : List (Name × List Step)) : List Step :=
        .call { c with outs := ⟨"", "", ""⟩ :: c.outs.drop 1 } :: ps.flatMap (·.2) ++ joined u.name nr d (ps.map (·.1))
      let slashes (d : Name) (ps : List (Name × List Step)) : List Step :=
        let (n, one) := constant 0 oneSlash
        .call { c with outs := ⟨"", "", ""⟩ :: c.outs.drop 1 } :: one ++ ps.flatMap (·.2) ++ joined u.name nr d ((ps.map (·.1)).intersperse n ++ if ps.length == 1 then [n] else [])
      match c.callee.static, c.args, c.outs with
      | some "fmt.Sprintf", f :: more, d :: _ => match text.ask f with
        | some t => made d ((pieces t).zipIdx.map fun (p, i) => match p, more with
          | .text t, _ => constant i t
          | .arg k, xs :: _ => element xs k
          | _, _ => (new "other", [.is (new "other") (.mix ["", ""])]))
        | none => [s]
      | some "path.Join", [xs], d :: _ | some "path/filepath.Join", [xs], d :: _ => match size 8 xs with
        | some n => if n == 0 || n > 12 then [s] else slashes d ((List.range n).map (element xs))
        | none => [s]
      | some "net/url.JoinPath", [x, xs], d :: _ => match size 8 xs with
        | some n => if n == 0 || n > 12 then [s] else slashes d ((x, []) :: (List.range n).map (element xs))
        | none => [s]
      | _, _, _ => [s]
    | s => [s] }

/-- These write the texts of somebody else into the struct that they get: a file of settings, a request, the environment. -/
def fills : List String := ["encoding/json.Unmarshal", "(*encoding/json.Decoder).Decode", "encoding/xml.Unmarshal", "gopkg.in/yaml.Unmarshal", "sigs.k8s.io/yaml.Unmarshal", "(*gopkg.in/yaml.Decoder).Decode", "github.com/BurntSushi/toml.Unmarshal",
  "github.com/BurntSushi/toml.DecodeFile", "github.com/BurntSushi/toml.Decode", "github.com/kelseyhightower/envconfig.Process", "github.com/caarlos0/env.Parse", "github.com/spf13/viper.Unmarshal", "(*github.com/spf13/viper.Viper).Unmarshal"]

/-- Each field of such a struct can have another text then. Its fields are the places of this unit that begin with its name. -/
def withFills (canon : String → String) (u : Unit) : Unit :=
  let given := u.steps.flatMap fun | .call c => if c.callee.static.any fun f => fills.contains (canon f) then c.args else [] | _ => []
  if given.isEmpty then u else
  let from' := group (·.1) (u.steps.filterMap fun | .is d (.obj o _) => some (d, o, true) | .copy d s => some (d, s, false) | _ => none)
  let rec objects : Nat → Name → List Name
    | 0, _ => []
    | n + 1, p => (from'.getD p []).flatMap fun (_, x, isObject) => if isObject then [x] else objects n x
  let os := (given.flatMap (objects 6)).eraseDups.map (·.text ++ ".")
  let fields := (u.steps.filterMap fun | .is d _ | .copy d _ => if os.any (d.text.startsWith ·) then some d else none | _ => none).eraseDups
  { u with steps := u.steps ++ fields.map fun d => .is d (.mix ["", ""]) }

end Ir.Rows.Format
