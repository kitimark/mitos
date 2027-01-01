module

public import Ir.Rows.ScriptNet
public import Ir.Rows.GoNet
public import Ir.Rows.C
public import Ir.Rows.Format

public section

/-! # The rows of all languages, and which one a name has -/

namespace Ir.Rows

def all : List Row := Script.all ++ Script.net ++ Go.all ++ Go.net ++ C.all

/-- A method of a library that has no row can still be one that the project gave this object. Then it runs, next to what the library does. -/
def ofObject (name : String) : Row :=
  { callee := "", word := "", more := true, body := [.load (.its "f") (.arg 0) (.fix s!".{name}"), .call (.own (.its "f")) [.arg 0, .from 1] [.out 0]] }

/-- `js axios.*.get` is for `js axios.Axios.get`. -/
def anyType (t : String) : String :=
  match t.splitOn "." with
  | p :: r@(_ :: _) => p ++ ".*." ++ r.getLast!
  | _ => t

def scripts (change : Row → Row := id) : Once Name (Option Row) :=
  let rs := (Script.all ++ Script.net).map change
  let exact := table rs (fun n => Script.canon n.text) fun _ => false
  let wide := table rs (fun n => anyType (Script.canon n.text)) fun _ => false
  ⟨fun n => exact.ask n <|> wide.ask n⟩

/-- `own`: a unit of the project. `beside`: somebody keeps a description, a prototype or a proxy beside an object. `hooked`: somebody has an accessor for this read or write. -/
def find (own : String → Bool) (beside : Bool) (hooked : String → Bool := fun _ => true) : Once Name (Option Row) :=
  let script := scripts (if beside then Script.deep else Script.shallow hooked)
  let go := table (Go.all ++ Go.net) (fun n => Go.canon n.text) own
  let c := table C.all (·.text) own
  Once.mk fun n =>
    if own n.unit then none
    else if n.unit == "library" then match script.ask n with
      | some r => some r
      | none => match (n.text.splitOn ".").reverse with
        | m :: _ :: _ => if n.text.startsWith "get " || n.text.startsWith "set " then none else some (ofObject m)
        | _ => none
    else if n.unit == "" && isPart n.text then
      if let some r := script.ask n then some r else if beside then match n.text.splitOn " " with | how :: rest => some (Script.part how (" ".intercalate rest)) | [] => none else none
    else if n.unit == "" then c.ask { n with text := C.canon n.text }
    else go.ask n

/-- These words keep something beside an object. -/
def besideWords : List String := ["defineProperty", "defineProperties", "assign", "create", "setPrototypeOf", "getPrototypeOf", "__defineGetter__", "__defineSetter__", "Proxy", "getOwnPropertyDescriptors"]

/-! ### Methods of a library that a value of an interface has

A call of an interface can go to a type of the library, `s.RegisterService` to `(*grpc.Server).RegisterService`. That method gets the steps of its row too, once for the
whole program. If the interface has a row of its own, that one says more, since it stands at the call: then the call goes on only to types of the project.
This pass is for the exact rule, which needs no promise of a reader. -/

def hosted (f : Name) : Name := { fact ("‹row› " ++ f.text) with word := "" }

/-- The function with the steps of this row. -/
def host (find : Name → Option Row) (nr : Nat) (f : Name) : List Step × List Fn :=
  match find f with
  | none => ([], [])
  | some r =>
    let h : Here := ⟨factUnit, nr, "", [], [], fun _ => none⟩
    let ps := (List.range r.arity).map fun i => h.own (.par "it" i)
    let os := (List.range r.results).map fun i => h.own (.res "it" i)
    let x := r.at' { h with args := ps, outs := os } (hosted f).text
    (unsaid ⟨find, fun _ => none, fun _ => false⟩ r ⟨h.its "it", .known f, ps, os⟩ ++ x.1, ⟨hosted f, "", true, ps, os⟩ :: x.2)

def methods (find : Name → Option Row) (us : List Unit) : List Unit :=
  let words := Std.HashSet.ofList (all.filterMap fun r => if r.more && r.callee.startsWith "(" && !r.callee.startsWith "(*" then some r.word else none)
  let fns := (us.flatMap fun u => u.impls.filterMap fun i => if (find i.fn).isSome then some i.fn else none).eraseDups
  let made := fns.zipIdx.map fun (f, k) => host find k f
  let unit := facts all
  us.map (fun u => { u with
    impls := u.impls.flatMap fun i => if (find i.fn).isSome then [{ i with fn := hosted i.fn }] else if words.contains i.word then [i, { i with word := ofProject i.word }] else [i]
    steps := u.steps.map fun
      | .call c => match c.callee with
        | .method p m => if words.contains m.word && (find m).any (·.more) then .call { c with callee := .method p { m with word := ofProject m.word } } else .call c
        | _ => .call c
      | s => s }) ++
  [{ unit with fns := unit.fns ++ made.flatMap (·.2), steps := made.flatMap (·.1) }]

/-- The functions of an object of a library that have a row, by their last name: `get` and the others of `library axios.axios`. What takes one off, as `const { get } = axios`
and `axios[key]` do, has that function then. -/
def membersOf : String → List (String × String) :=
  let rs := Script.net.filterMap fun r => if r.callee.startsWith "js " && !r.callee.startsWith "js get " && !r.callee.startsWith "js set " && r.callee != "js axios.*.use" then some (r.callee.drop 3).copy else none
  let front (t : String) := ".".intercalate (t.splitOn ".").dropLast
  let m := group front rs
  fun o =>
    if ["globalThis", "window", "self", "global"].contains o then rs.filterMap fun r => if ["fetch", "EventSource", "WebSocket"].contains r then some (r, s!"library js.{r}") else none else
    ((m.getD o [] ++ m.getD ((o.splitOn ".").head! ++ ".*") []).map fun r => let n := (r.splitOn ".").getLast!; (n, s!"library {o}.{n}")).eraseDups

/-- Each object of a library with its functions, once for the whole program. -/
def withMembers (us : List Unit) : List Unit := Id.run do
  let mut seen : Std.HashSet String := ∅
  let mut out := []
  for u in us do
    let mut more := []
    for s in u.steps do if let .is _ (.obj o _) := s then if o.unit == "library" && o.text.startsWith "library " && !seen.contains o.text then
      seen := seen.insert o.text
      for (n, f) in membersOf ((Script.canon o.text).drop 3).copy do
        -- A name that only a run knows can be each of them for the language itself. For a package it is not known, which is said below.
        for at_ in (["." ++ n] ++ if o.text.startsWith "library js." then ["{*}"] else []) do more := .is (o.sub at_) (.func ⟨"library", n, f⟩) :: more
      if o.text == "library axios.axios" || o.text == "library axios.default" then more := .is (o.sub ".defaults") (.obj ⟨"", "", "‹shared› axios"⟩ 0) :: more
      -- What a package has under a name that is computed, nobody says.
      unless o.text.startsWith "library js." do more := .is (o.sub "{*}") .any :: more
    out := (if more.isEmpty then u else { u with steps := u.steps ++ more }) :: out
  return out.reverse

/-- Variables of a library that hold an object of the rows. `http.Handle` writes into this one, and `http.DefaultServeMux.ServeHTTP` reads it. -/
def holds (s : Step) : Step := match s with
  | .is d (.obj o n) => if o.text == "outside" && d.text == "net/http.DefaultServeMux" then .is d (.obj ⟨"", "", "‹shared› " ++ d.text⟩ n) else s
  | _ => s

def grown (us : List Unit) (own : String → Bool) : List Unit :=
  let plain := scripts
  let names (s : Step) : List Name := match s with | .call c => (Callee.name c.callee).toList | .is _ (.func f) => [f] | _ => []
  let beside := us.any fun u => u.steps.any fun s => (names s).any fun n => n.unit == "library" && besideWords.contains (n.text.splitOn "." |>.getLast!) || n.unit == "" && (plain.ask n).isSome
  -- A read of a part runs nothing if no unit has a getter of this name and nobody keeps something beside an object. Most calls of a program in JavaScript are such ones.
  let hooks : Std.HashSet String := us.foldl (fun h u => u.impls.foldl (fun h i => h.insert i.word) h) ∅
  let idle (s : Step) : Bool := match s with | .call c => (match c.callee with | .method _ m => m.unit == "" && isPart m.text && !hooks.contains m.word | _ => false) | _ => false
  let us := if beside then us else us.map fun u => { u with steps := u.steps.filter (!idle ·) }
  let rows := find own beside hooks.contains
  let us := us.map fun u => { u with steps := u.steps.map holds }
  let us := withMembers (Format.withFills Go.canon (Format.withUrls (us.map (Format.withTags <| Format.withFormats Go.canon ·))))
  let f := rows.ask
  methods f (us.map (·.withRows f))

end Ir.Rows
