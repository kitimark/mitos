module

public section

/-!
# Which requests an HTTP operation stands for, and whether a client can come to a route

`GET /api/v1/rules/{}` is the operation of a client or of a server (`readers/README.md`, Names). It stands for a set of requests, and this file only compares two such
sets. `Cli/Proofs/Route.lean` says what each answer means.
-/

namespace Cli.Route

/-- **What a request is here, and all proofs rest on it.** A method in upper case, and the parts of the path between the slashes, each one decoded (`a%3Ab` is `a:b`). `/a/b/` has the
parts `a`, `b` and an empty one, and `/` has only an empty one. No host, no query, no header. -/
structure Request where
  method : String
  parts : List String
  deriving DecidableEq, Repr

inductive Seg where
  | text (s : String)
  /-- `{}`: one part that is not empty. -/
  | any
  deriving DecidableEq, Repr

def Seg.takes : Seg → String → Bool
  | .text s, x => s == x
  | .any, x => x != ""

inductive Path where
  | done
  /-- `{**}`: one or more parts. The last one can be empty, so `/a/{**}` takes `/a/`. -/
  | many
  | part (s : Seg) (rest : Path)
  deriving DecidableEq, Repr

def Path.takes : Path → List String → Bool
  | .done, xs => xs.isEmpty
  | .many, xs => !xs.isEmpty
  | .part .., [] => false
  | .part s p, x :: xs => s.takes x && p.takes xs

/-- The same if something can stand before it that only the run knows. -/
def Path.takesEnd (p : Path) : List String → Bool
  | [] => p.takes []
  | x :: xs => p.takes (x :: xs) || p.takesEnd xs

/-- The same with a `/` more or less at the end. Some routers take both, and the mux of Go sends `/a` on to `/a/`. -/
def Path.loose : Path → Path
  | .done => .part (.text "") .done
  | .part (.text "") .done => .done
  | .part s p => .part s p.loose
  | .many => .done

structure Op where
  /-- `none` is `*`, each method. -/
  method : Option String
  /-- `{prefix}` stands in front: no part or more, and only the run knows them. -/
  prefixed : Bool := false
  path : Path
  deriving DecidableEq, Repr

/-- The set of an operation. -/
def Op.takes (o : Op) (r : Request) : Bool :=
  o.method.all (· == r.method) && if o.prefixed then o.path.takesEnd r.parts else o.path.takes r.parts

def Op.loose (o : Op) : Op := { o with path := o.path.loose }

/-- What a server can take for this route. Go, and most others, answer `HEAD` with the route for `GET`, and the end can have another `/`. -/
def Op.mayTake (o : Op) (r : Request) : Bool :=
  let same (r : Request) := o.takes r || o.loose.takes r
  same r || r.method == "HEAD" && same { r with method := "GET" }

/-! ### Reading a name -/

private def braces (s : String) : Bool := s.contains '{' || s.contains '}'

private def pathOf : List String → Option Path
  | [] => some .done
  | ["{**}"] => some .many
  | [""] => some (.part (.text "") .done)
  | "{}" :: ps => (pathOf ps).map (.part .any)
  | p :: ps => if p == "" || braces p then none else (pathOf ps).map (.part (.text p))

/-- The parts that are written. -/
def Path.texts : Path → List String
  | .part (.text s) p => if s == "" then p.texts else s :: p.texts
  | .part .any p => p.texts
  | _ => []

/-- `none` if it is no operation of HTTP, or one that says nothing: a `{prefix}` before a path without a written part can be each route. -/
def Op.of? (name : String) : Option Op := do
  let [m, p] := name.splitOn " " | none
  guard (m == "*" || m != "" && m.all Char.isUpper)
  let method := if m == "*" then none else some m
  match p.splitOn "/" with
  | "" :: "{prefix}" :: ps => let path ← pathOf ps; guard (!path.texts.isEmpty); return { method, prefixed := true, path }
  | "" :: ps => return { method, path := ← pathOf ps }
  | _ => none

/-- Whether a name has the form of an operation of HTTP, also if it cannot be read. One of gRPC has no space. -/
def isHttp (name : String) : Bool := (name.splitOn " /").length > 1

/-! ### Comparing -/

/-- Whether some text is in both. -/
def Seg.meets : Seg → Seg → Bool
  | .text s, .text t => s == t
  | .text s, .any | .any, .text s => s != ""
  | .any, .any => true

/-- Whether each text of the first is in the second. -/
def Seg.within : Seg → Seg → Bool
  | .text s, .text t => s == t
  | .text s, .any => s != ""
  | .any, .text _ => false
  | .any, .any => true

def Path.meets : Path → Path → Bool
  | .done, .done | .many, .many | .many, .part .. | .part .., .many => true
  | .part s p, .part t q => s.meets t && p.meets q
  | _, _ => false

def Path.within : Path → Path → Bool
  | .done, .done | .many, .many | .part .., .many => true
  | .part s p, .part t q => s.within t && p.within q
  | _, _ => false

/-- Whether something that the first takes ends with something that the second takes. -/
def Path.endsIn (p q : Path) : Bool := p.meets q || match p with
  | .part _ p => p.endsIn q
  | .many => true
  | .done => false

/-- Whether two paths meet in a way in which both write the same part, somewhere behind the start of the second. -/
def Path.lineUp (p q : Path) : Bool :=
  let rec same : Path → Path → Bool
    | .part (.text s) p, .part (.text t) q => s == t || same p q
    | .part _ p, .part _ q => same p q
    | _, _ => false
  p.meets q && same p q || match q with
    | .part _ q => p.lineUp q
    | _ => false

/-- What is known of a request of a client and a route of a server. -/
inductive Meets where
  /-- The route takes each request that the client can send here. -/
  | surely
  | canBe
  /-- It takes none of them. -/
  | no
  deriving DecidableEq, Repr

def Op.methodMeets (c s : Op) : Bool := match c.method, s.method with
  | some m, some n => m == n || m == "HEAD" && n == "GET"
  | _, _ => true

def Op.pathMeets (c s : Op) : Bool := match c.prefixed, s.prefixed with
  | false, false => c.path.meets s.path
  | true, false => s.path.endsIn c.path
  | false, true => c.path.endsIn s.path
  | true, true => c.path.endsIn s.path || s.path.endsIn c.path

/-- Whether each request of the first is one of the second. With a `{prefix}` nobody knows. -/
def Op.within (c s : Op) : Bool := !c.prefixed && !s.prefixed && (s.method.isNone || c.method == s.method) && c.path.within s.path

def Op.meets (c s : Op) : Meets := if c.within s then .surely else if c.methodMeets s && (c.pathMeets s || c.pathMeets s.loose) then .canBe else .no

/-- Whether `s` is the route for this client also next to these others: it takes each request, and each other one that can take a request takes all that `s` takes. The mux of Go
gives a request to the most specific route. Another router takes the first one, and then this can be wrong, so the wider ones are not left out. -/
def Op.clear (c s : Op) (others : List Op) : Bool := c.meets s == .surely && others.all fun o => o == s || c.meets o == .no || s.within o

/-- Whether `s` writes no part and takes all that is below, as for the files of a page, and one of these others is narrower. Then nobody means `s`, whatever the router. -/
def Op.fallback (s : Op) (others : List Op) : Bool :=
  let rec deep : Path → Bool
    | .many => true
    | .part _ p => deep p
    | .done => false
  s.path.texts.isEmpty && deep s.path && others.any fun o => o.path.within s.path && !s.path.within o.path

/-- Whether the first writes the path of the second: each written part is the same, a value stands where the second has `{}`, and neither has more parts. `{}` against a written part is a
guess, and so is a written part against `{**}`. -/
def Path.same : Path → Path → Bool
  | .done, .done | .many, .many => true
  | .part s p, .part t q => s.within t && p.same q
  | _, _ => false

/-- The same path and method, whatever stands in front of the client's. -/
def Op.same (c s : Op) : Bool := !s.prefixed && (s.method.isNone || c.method == s.method) && c.path.same s.path

/-- Whether `s` is the route that this client writes: the same path, and no narrower one of the others has it too. -/
def Op.likely (c s : Op) (others : List Op) : Bool := c.same s && others.all fun o => o == s || !c.same o || s.within o

private def read! (n : String) : Op := (Op.of? n).getD ⟨some "?", false, .done⟩
private def try_ (c s : String) : Meets := (read! c).meets (read! s)

#guard try_ "GET /a/b" "GET /a/{}" == .surely && try_ "GET /a/{}" "GET /a/b" == .canBe && try_ "GET /a/b" "POST /a/b" == .no && try_ "GET /a/b" "* /a/b" == .surely
#guard try_ "GET /a" "GET /a/{**}" == .canBe && try_ "GET /a/" "GET /a/{**}" == .surely && try_ "GET /a/" "GET /a" == .canBe && try_ "GET /a" "GET /a/" == .canBe && try_ "GET /a" "GET /a" == .surely && try_ "GET /a/b/c" "GET /a/{**}" == .surely && try_ "GET /" "* /{**}" == .surely && try_ "GET /" "GET /{}" == .no
#guard try_ "HEAD /a" "GET /a" == .canBe && try_ "GET /{prefix}/a" "GET /x/a" == .canBe && try_ "GET /{prefix}/a" "GET /a" == .canBe && try_ "GET /{prefix}/a" "GET /b" == .no
#guard ["GET /{prefix}/{}", "GET /a{}", "GET a", "get /a", "GET //a", "GET /{**}/a", "GET /{prefix}/", "p.S/Get", "GET /{id}"].all (Op.of? · == none)
#guard (read! "* /{**}").fallback [read! "GET /a", read! "* /{**}"] && !(read! "* /{**}").fallback [read! "* /{**}"] && !(read! "GET /a/{**}").fallback [read! "GET /a/b"]
#guard isHttp "GET /{prefix}/{}" && !isHttp "p.S/Get"
#guard (read! "GET /a/new").clear (read! "GET /a/new") [read! "GET /a/new", read! "GET /a/{}"] && !(read! "GET /a/new").clear (read! "GET /a/{}") [read! "GET /a/new", read! "GET /a/{}"]

#guard let same (c s : String) := (read! c).same (read! s)
  same "GET /{prefix}/api/a/{}" "GET /api/a/{}" && same "GET /a/5" "* /a/{}" && !same "GET /a/{}" "GET /a/b" && !same "GET /a/b" "GET /a/{**}" && !same "GET /a/" "GET /a" && !same "HEAD /a" "GET /a"
#guard (read! "GET /a/new").likely (read! "GET /a/new") [read! "GET /a/{}"] && !(read! "GET /a/new").likely (read! "GET /a/{}") [read! "GET /a/new"]

end Cli.Route
