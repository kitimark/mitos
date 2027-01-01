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

/-- The path of a gateway of gRPC, which is a small program of pairs: 1 is any part, 2 the text with this number, and 3 all that is left. 4 and 5 only name parts that are there. -/
def program (ops : String) : Option (List Piece) := do
  let ns ← (ops.splitOn " ").mapM (·.toNat?)
  let rec go : List Nat → Option (List Piece)
    | [] => some []
    | k :: n :: r => do
      let more ← go r
      match k with
      | 0 | 4 | 5 => some more
      | 1 => some (.text "/*" :: more)
      | 2 => some (.text "/" :: .arg n :: more)
      | 3 => some (.text "/**" :: more)
      | _ => none
    | _ => none
  go ns

#guard program "2 0 2 1 1 0 4 1 5 2" == some [.text "/", .arg 0, .text "/", .arg 1, .text "/*"] && program "2 0 3 0" == some [.text "/", .arg 0, .text "/**"] && program "9 0" == none && program "2" == none

/-- The step that puts these places together in `d`. `nr`: of the step that they come from. -/
def joined (u : String) (nr : Nat) (d : Name) (ps : List Name) : List Step :=
  let at' (k : Nat) : Name := ⟨u, "", s!"‹{u} {nr}› text {k}"⟩
  match ps with
  | [] => []
  | p :: rest =>
    let (steps, last, _) := rest.foldl (fun (steps, last, k) q => (.join (at' k) last q :: steps, at' k, k + 1)) (([], p, 0) : List Step × Name × Nat)
    (Step.copy d last :: steps).reverse

def newPattern : String := "github.com/grpc-ecosystem/grpc-gateway/runtime.NewPattern"

def withFormats (canon : String → String) (u : Unit) : Unit :=
  let pattern (c : Call) : Bool := c.callee.static.any fun f => f.endsWith "/runtime.NewPattern" && canon f == newPattern
  if !u.steps.any (fun | .call c => pattern c || c.callee.static.any fun f => ["fmt.Sprintf", "path.Join", "path/filepath.Join", "net/url.JoinPath"].contains f | _ => false) then u else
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
      if pattern c then match c.args, c.outs with
        | [_, ops, pool, verb], d :: _ => match (text.ask ops).bind program, text.ask verb with
          | some ps, some v => made d ((ps ++ [Piece.text (if v == "" then "" else ":" ++ v)]).zipIdx.map fun ((p : Piece), i) => match p with
            | .text t => constant i t
            | .arg k => (new s!"part {i}", [.load (new s!"part {i}") pool s!"[{k}]"])
            | .other => (new "other", [.is (new "other") (.mix ["", ""])]))
          | _, _ => [s]
        | _, _ => [s]
      else match c.callee.static, c.args, c.outs with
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

/-- `a.set` of `*a.set`, `[]a.set` and `*[]a.set`. -/
def pointed (t : String) : String := Id.run do
  let mut t := t
  for _ in [0:8] do t := if t.startsWith "*" then (t.drop 1).copy else if t.startsWith "[]" then (t.drop 2).copy else t
  return t

/-- Each field of such a struct can have another text then, and so can each field of a struct in it. The reader says by its type what the function gets, and a struct that
somebody has the address of has all that `far T.f` has. -/
def withFills (canon : String → String) (us : List Unit) : List Unit :=
  let given := us.flatMap fun u => u.steps.flatMap fun | .call c => if c.callee.static.any fun f => fills.contains (canon f) then c.args else [] | _ => []
  if given.isEmpty then us else Id.run do
    let steps := us.flatMap (·.steps)
    let types := group (·.1) (steps.filterMap fun | .is d (.inst t) => some (d, some t, none) | .copy d s => some (d, none, some s) | _ => none)
    let rec of' : Nat → Name → List String
      | 0, _ => []
      | n + 1, p => (types.getD p []).flatMap fun
        | (_, some t, _) => [pointed t]
        | (_, _, some q) => of' n q
        | _ => []
    -- Where a struct can have been changed by its address: the place, and the name of the field for its type.
    let copies := steps.filterMap fun | .copy d s => if s.text.startsWith "far " then some (d, s, ".".intercalate (((s.text.drop 4).copy.splitOn ".").dropLast)) else none | _ => none
    let mut todo := (given.flatMap (of' 6)).eraseDups
    let mut done : List String := []
    let mut out : List Name := []
    for _ in [0:200] do
      let t :: more := todo | break
      todo := more
      if done.contains t then continue
      done := t :: done
      for (d, f, t') in copies do
        if t' == t then
          unless out.contains f do out := f :: out
        else if (d.text.splitOn s!".{t}.").length > 1 then todo := t' :: todo
    match us with
    | u :: more => return { u with steps := u.steps ++ out.map fun d => .is d (.mix ["", ""]) } :: more
    | [] => return []

/-- `${u}/a` and `u + "/a"` with a `URL` have its address in them, which the rows keep at ` text`. It is one more way to put the text together. Only for a program that makes one. -/
def withUrls (us : List Unit) : List Unit :=
  let makes (s : Step) : Bool := match s with | .call c => c.callee.static.any fun f => f == "library js.URL" || f.endsWith ".URL" && f.startsWith "library " | _ => false
  if !us.any fun u => u.steps.any makes then us else us.map fun u =>
    let constants : Std.HashSet Name := .ofList (u.steps.filterMap fun | .is d v => if v.words then some d else none | _ => none)
    { u with steps := u.steps.zipIdx.flatMap fun (s, nr) => match s with
      | .join d a b =>
        let part (i : Nat) (x : Name) (join : Name → Step) : List Step := if constants.contains x then [] else
          let y : Name := ⟨u.name, "", s!"‹{u.name} {nr}› {i}{ifAny}"⟩
          [.load y x " text", join y]
        s :: part 0 a (.join d · b) ++ part 1 b (.join d a ·)
      | s => [s] }

/-- `&server{mux: m}` leaves `prefix` out, and in Go it is the empty text then. The reader says only what somebody writes. So each struct that somebody fills and that lacks a
field has an empty one, if the program makes a text with this field. -/
def withUnset (us : List Unit) : List Unit :=
  let fields : Std.HashMap String Name := us.foldl (init := ∅) fun m u =>
    let reads : Std.HashMap Name (List Name) := group (·.1) (u.steps.filterMap fun | .copy d s => if s.text.startsWith "any " then some (d, s) else none | _ => none) |>.map fun _ xs => xs.map (·.2)
    u.steps.foldl (init := m) fun m s => match s with
      | .join _ a b => [a, b].foldl (fun m x => (reads.getD x []).foldl (fun m f => m.insertIfNew (f.text.drop 4).copy f) m) m
      | _ => m
  if fields.isEmpty then us else
  let front (t : String) : String × String := match (t.splitOn ".").reverse with | f :: r => (".".intercalate r.reverse, f) | [] => ("", "")
  let types : Std.HashMap String (List (String × Name)) := group (·.1) (fields.toList.map fun (f, n) => ((front f).1, (front f).2, n)) |>.map fun _ xs => xs.map (·.2)
  us.map fun u =>
    let filled := (u.steps.filterMap fun
      | .is d _ | .copy d _ => if d.text.startsWith "any " || d.text.startsWith "far " then none else
        -- `a.main.t5.a.server.mux` is the field of `a.main.t5`.
        let (x, f) := front d.text
        (types.toList.find? fun (t, _) => x.endsWith ("." ++ t)).map fun (t, _) => ((x, t), f)
      | _ => none)
    let more := (group (·.1) filled).toList.flatMap fun ((x, t), fs) =>
      (types.getD t []).flatMap fun (f, whole) => if fs.any (·.2 == f) then [] else
        let d : Name := { whole with text := x ++ "." ++ f }
        [.is d (.text ""), .copy whole d]
    if more.isEmpty then u else { u with steps := u.steps ++ more }

/-- `client.get(x)`, where a comment of generated code says which operation that is, has its answer. So that no code of the project makes such a part is no open place there.
The names are the same but for their spelling: `GetUser` and `get_user` are `getUser`. -/
def withTags (u : Unit) : Unit :=
  let text := textOf u
  let plain (s : String) := (s.toList.filter Char.isAlphanum).map Char.toLower
  let said := u.steps.filterMap fun
    | .call { callee := .known f, args := _ :: n :: _, site, .. } => if f.text == "library doc @generated from rpc" then (text.ask n).map fun t => (site.text, plain ((t.splitOn ".").getLastD "")) else none
    | _ => none
  if said.isEmpty then u else
  { u with steps := u.steps.filter fun
    | .dark _ why => !said.any fun (at_, m) => why.startsWith (at_ ++ " has .") && plain (((why.drop (at_.length + 6)).copy.splitOn ",").headD "") == m
    | _ => true }

end Ir.Rows.Format
