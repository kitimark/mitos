module

public import Cli.Repo
meta import Cli.Repo

public section

/-!
# The rule book: each sentence that an answer of `ask` and `uses` can say about itself

A **rule** says how a link was found, or why one can be missing. An answer has two lines of doubt, and both cite rules:

- **missing**: a rule that `opens` names a place where a link can be missing, and a look at it settles that. A rule with `unless` is a sentence that a person
  checks once, such as one about a library. An answer with only such rules says "none, unless …".
- **wrong**: a rule that `finds` links says how sure they are (`Grade`).

No other file has such a sentence. This one knows no graph and no syntax. Which rule a link or a hole has is in `Cli/Graded.lean`.
-/

namespace Cli.Book

/-- How sure a link is. -/
inductive Grade where
  /-- The code names the thing at this place. -/
  | written
  /-- A type or a function that is stored fits there, so it can run. Nobody saw that it does. -/
  | fits
  /-- One of many that fit, or only something general leads there. -/
  | wide
  /-- Only a library leads there, if it runs what it was given. Nobody read what it does with that. -/
  | given
  deriving DecidableEq, Repr, Inhabited, Hashable

def Grade.word : Grade → String | .written => "written" | .fits => "fits" | .wide => "wide" | .given => "only by a library"

def Grade.rank : Grade → Nat | .written => 0 | .fits => 1 | .wide => 2 | .given => 3

/-- A way is as sure as its weakest step. -/
def Grade.with (a b : Grade) : Grade := if a.rank ≤ b.rank then b else a

inductive Effect where
  | finds (g : Grade)
  | unless
  | opens
  deriving DecidableEq, Repr, Hashable

structure Rule where
  id : String
  says : String
  effect : Effect
  /-- What to do about it. -/
  next : String := ""
  deriving DecidableEq, Repr, Hashable

/-- So many targets of one source are a group in which few are meant. In etcd 19 of 1,221 sources have more, with a quarter of all links that only fit. -/
def many : Nat := 10

def names : Rule := ⟨"names", "the code names it", .finds .written, ""⟩
def fits : Rule := ⟨"fits", "it goes through an interface or a stored function, and this one fits", .finds .fits, ""⟩
def handed : Rule := ⟨"handed", "the line does not write its name, as where a library is known to call the value", .finds .fits, ""⟩
def oneOfMany : Rule := ⟨"one-of-many", s!"it is one of more than {many} that fit there", .finds .wide, ""⟩
/-- `Route.clear_narrowest`. -/
def route : Rule := ⟨"route", "the route takes each request that is sent there, and no narrower one is known", .finds .written, ""⟩
def oneRoute : Rule := ⟨"one-route", "the route can take a request that is sent there, and it need not", .finds .fits, ""⟩
def strangeRoute : Rule := ⟨"strange-route", "the route takes the request only if a prefix that nobody knows has its name, or if a narrower one does not", .finds .wide, ""⟩
/-- An interceptor, or code for tests. The reader says what it is. -/
def general : Rule := ⟨"general", "only something general leads there", .finds .wide, ""⟩

/-! The next two are **exceptions to what a reader is trusted for**, and no holes. A reader does not look for such links, and it prints no hole for them. So
`complete` can be true next to them, and no theorem speaks of them: `Honest` in `Cli/Claims.lean` holds only if `T` leaves them out. An answer that needs one says
it (`lacks_also`). -/

/-- Where data goes that nobody follows. With HTTP followed, this is a library that no reader knows. -/
def away (http : Bool) : String := "a queue, a log, a database or " ++ if http then "HTTP that mitos does not know" else "HTTP"

/-- What a value does that leaves the code. One goroutine sends it, and another one acts on it. Which one, no type says. -/
def data (http : Bool := false) : Rule := ⟨"data", s!"the code hands it on as data, through {away http}", .unless, "a [[link]] in mitos.toml adds such a way"⟩
def noTrace : Rule := ⟨"no-trace", "Lean takes it by itself, as an instance or a `simp` theorem, in a way that leaves no trace", .unless, ""⟩

/-- Whether a function of a library sends a request over HTTP, by the names that the readers give. It is a written list: a client that is not on it is not seen.
TypeScript is not on it, since its reader says of each request which operation it is, or that this is not known. -/
def sendsHttp (name : String) : Bool :=
  ["net/http.Get", "net/http.Head", "net/http.Post", "net/http.PostForm", "net/http.RoundTripper.RoundTrip", "net/http.Transport.RoundTrip",
    "net/http/httputil.ReverseProxy.ServeHTTP", "net/http/httputil.NewSingleHostReverseProxy"].contains name || name.startsWith "net/http.Client."

#guard sendsHttp "net/http.Get" && sendsHttp "net/http.Client.Do" && !sendsHttp "net/http.NewRequest" && !sendsHttp "js.fetch"

/-- Libraries for clients. Whoever uses a function of one can send a request. -/
def clients : List String := ["github.com/go-resty/resty", "resty.dev", "github.com/hashicorp/go-retryablehttp", "golang.org/x/net/context/ctxhttp", "github.com/imroc/req", "github.com/dghubble/sling",
  "github.com/parnurzeal/gorequest", "github.com/levigross/grequests", "github.com/carlmjohnson/requests", "github.com/gojek/heimdall", "github.com/gorilla/websocket.Dialer",
  "github.com/coder/websocket.Dial", "nhooyr.io/websocket.Dial", "github.com/valyala/fasthttp.Client", "github.com/valyala/fasthttp.HostClient", "github.com/valyala/fasthttp.Do",
  "github.com/valyala/fasthttp.DoTimeout", "github.com/valyala/fasthttp.Get", "github.com/valyala/fasthttp.GetTimeout", "github.com/valyala/fasthttp.Post"]

/-- What tells a browser to send the next request. -/
def redirects : List String := ["net/http.Redirect", "net/http.RedirectHandler", "github.com/gin-gonic/gin.Context.Redirect", "github.com/labstack/echo/v4.Context.Redirect"]

/-- The same, and what only makes a request: another function can send it, or a test hands it to a server itself. No reader for Go says which operation it is, so each one is a doubt.
That of `httptest.NewRequest` is none here: the rows follow it to what serves it, and say a doubt of their own (`Project.madeRequests` in Ir/Rows/Operations.lean). -/
def asksHttp (name : String) : Bool :=
  -- Few names of a project are of this library.
  name.startsWith "net/http" && (sendsHttp name || ["net/http.NewRequest", "net/http.NewRequestWithContext", "net/http.ReadRequest"].contains name) ||
    redirects.contains name || clients.any fun c => (name.dropPrefix? c).any fun rest => rest.isEmpty || rest.startsWith "." || rest.startsWith "/"

#guard asksHttp "net/http.Get" && !asksHttp "net/http/httptest.NewRequest" && asksHttp "net/http/httputil.ReverseProxy.ServeHTTP" && !asksHttp "net/http.HandleFunc" && asksHttp "github.com/go-resty/resty/v2.Request.Get" && asksHttp "net/http.Redirect" && asksHttp "github.com/valyala/fasthttp.Do" && !asksHttp "github.com/valyala/fasthttp.Server.Serve"

/-! The rules of holes. A reader gives a reason in words and no rule yet, so `signs` are the words by which a reason is known. The first that fits counts. -/

/-- What is said of a part of a project whose values nobody could follow to the end. -/
def tooMany : String := "this part of the project has too many values to follow"

private def opened : List (List String × Rule) := [
  ([tooMany], ⟨"too-large", "a part of the project is too large to follow", .opens, "ask `mitos uses`, which needs no values, or let it go on for longer with MITOS_FACTS=<number> if there is memory for it"⟩),
  -- Nothing is to be repaired there. The reason itself says how to wait for it.
  (["did not end in time"], ⟨"too-slow", "a reader needs longer", .opens, ""⟩),
  ([" failed: "], ⟨"reader-failed", "a reader did not run", .opens, "repair what the reader misses (`mitos doctor`), then ask again"⟩),
  (["could not be loaded"], ⟨"not-loaded", "a part of the code could not be loaded", .opens, "make that part load, or read it yourself"⟩),
  (["is not built", "changed since it was built", "was built before"], ⟨"not-built", "a file is not built", .opens, "build the project, then ask again"⟩),
  (["Clang is here without its own headers"], ⟨"clang-headers", "Clang has no headers of its own", .opens, "install the headers of Clang, or name another Clang in CLANG"⟩),
  (["does not compile"], ⟨"broken", "code does not compile", .opens, "repair that code, or read it yourself"⟩),
  (["and no reader says anything of it"], ⟨"not-read", "a file that no reader reads has the word", .opens, "read the lines of these files that are listed here as text"⟩),
  (["There is no node_modules"], ⟨"no-packages", "the packages are not installed", .opens, "install the packages, then ask again: without them many types are `any`"⟩),
  (["nobody read `"], ⟨"nobody-read", "nobody read this relation", .opens, ""⟩)]

def place : Rule := ⟨"place", "a place that could not be followed", .opens, ""⟩

private def contains (text part : String) : Bool := (text.splitOn part).length > 1

/-- The rule of a hole, by its reason in words. -/
def ofReason (why : String) : Rule := ((opened.find? fun (signs, _) => signs.any (contains why)).map (·.2)).getD place

/-- What a reader itself says of a hole: a sentence that a person can check once. If it is true, no link is missing there. -/
def told (sentence : String) : Rule := ⟨"reader: " ++ sentence, sentence, .unless, ""⟩

/-- What nothing in the project calls, somebody else can call: a library is made for that. -/
def strangers : String := "a test or code outside of the project calls what nothing here calls"

/-- And one that somebody calls here too can get something else from there. That is a way that nobody here knows, so an answer with it is not complete. -/
def gives : String := "code outside of the project gives a function something else than what is given here"

/-- Whether a sentence is about code outside of the project. -/
def Rule.outside (r : Rule) : Bool := r == told strangers || r == told gives

/-- Why somebody can call it. -/
def uncalled : String := "nothing that was read calls this"

/-- Why somebody can give it something else. -/
def given : String := "can get something else from code outside of the project"

def book : List Rule := [names, fits, handed, oneOfMany, route, oneRoute, strangeRoute, general, data, noTrace] ++ opened.map (·.2) ++ [place]

#guard (book.map (·.id)).Nodup
#guard (ofReason "a.go has the word F, and no reader says anything of it").id == "not-read" && (ofReason "a.ts:4 calls f of a value whose type is any").id == "place"
#guard (opened.map (·.2)).all fun r => r.effect == .opens

/-! ### The question -/

inductive Asks where
  | uses | signature | usedBy | reaches | reachedFrom | leads (back : Bool)
  deriving DecidableEq

def Asks.text : Asks → String
  | .uses => "who uses it" | .signature => "what must I edit with a new signature" | .usedBy => "what does it use"
  | .reaches => "what does it reach" | .reachedFrom => "what reaches it" | .leads false => "does it lead there" | .leads true => "does it come from there"

/-! ### The line "missing" -/

/-- Reasons of one rule. -/
structure Doubt where
  rule : Rule
  /-- What the readers say, in their words. -/
  reasons : List String := []

inductive Word where
  /-- The walk met no hole, and no sentence is needed. -/
  | none
  | unless
  /-- What a type checker resolves is listed, and nobody can know all else. -/
  | resolved
  | canBe
  deriving DecidableEq

def Word.text : Word → String | .none => "none" | .unless => "unless" | .resolved => "resolved" | .canBe => "can be"

/-- What an answer says of names that it lacks. -/
structure Lacks where
  word : Word
  /-- What opens it. -/
  opens : List Doubt := []
  /-- The sentences that have to be true. After `resolved` they are the places that were not resolved and can reach the name. -/
  cites : List Doubt := []
  /-- Who resolved what is listed. -/
  by_ : List String := []

/-- The same reasons with the ones first that `far` puts near. It is an order and no choice: `Doubt.sorted_mem`. -/
def Doubt.sorted (far : String → Nat) (d : Doubt) : Doubt :=
  let rows := d.reasons.map fun r => (far r, r)
  { d with reasons := (rows.mergeSort fun a b => a.1 ≤ b.1).map (·.2) }

/-- Another order of the reasons has the same reasons. -/
theorem Doubt.sorted_mem {far : String → Nat} {d : Doubt} {r : String} : r ∈ (d.sorted far).reasons ↔ r ∈ d.reasons := by
  simp [Doubt.sorted, List.mem_mergeSort]

/-- The rule with the nearest reason comes first. -/
def Lacks.sorted (far : String → Nat) (l : Lacks) : Lacks :=
  let near (d : Doubt) := (d.reasons.head?.map far).getD 1000000000 -- a sentence without a place comes last
  { l with opens := (l.opens.map (·.sorted far)).mergeSort (fun a b => near a ≤ near b), cites := (l.cites.map (·.sorted far)).mergeSort fun a b => near a ≤ near b }

#guard let far (s : String) := if s == "near" then 0 else 1
  let l : Lacks := { word := .canBe, opens := [⟨names, ["a", "b"]⟩, ⟨fits, ["c", "near"]⟩] }
  ((l.sorted far).opens.map fun d => (d.rule.id, d.reasons)) == [("fits", ["near", "c"]), ("names", ["a", "b"])]

/-- A sentence, and where it is about. -/
def Doubt.cited (d : Doubt) : String :=
  -- One place that can be read says more than a number, and a reason starts with its place.
  let at_ (d : Doubt) := ((d.reasons.headD "").splitOn " ").headD "" |> fun p => if p.contains ':' then some p else none
  d.rule.says ++ match d.reasons.length, at_ d with
    | 0, _ | 1, none => ""
    | 1, some p => s!", as at {p}"
    | n, none => s!" ({n} places)"
    | n, some p => s!" ({n} places, such as {p})"

/-- After "missing: none" and after "no": the same words, so the two never say different things. -/
def Lacks.cited (l : Lacks) : String :=
  if l.word == .resolved then s!", as far as {" and ".intercalate l.by_} resolves" else
  if l.cites.isEmpty then "" else s!", unless {", or ".intercalate ((l.cites.take 4).map (·.cited) ++ if l.cites.length > 4 then [s!"{l.cites.length - 4} more sentences do not hold (--json)"] else [])}"

/-- Whether code outside of the project can change the answer. -/
def Lacks.free (l : Lacks) : Bool := l.cites.any (·.rule.outside)

/-- For a question from one thing of the project to another one it does not matter that somebody else calls something on the way. It only does what that one hands over. -/
def Lacks.within (l : Lacks) : Lacks :=
  let cites := l.cites.filterMap fun d => if d.rule != told strangers then some d else
    match d.reasons.filter (!·.endsWith uncalled) with | [] => none | rs => some { d with reasons := rs }
  { l with cites, word := if l.word == .unless && cites.isEmpty then .none else l.word }

/-- What code outside can do is no doubt about the code that was read, so it has a line of its own. -/
def Lacks.text (l : Lacks) : String :=
  let (free, rest) := l.cites.partition (·.rule.outside)
  let others := { l with cites := rest }
  match l.word with
  | .none => "missing: none"
  | .unless => (if rest.isEmpty then "missing: none in the code that was read" else "missing: none" ++ others.cited) ++ String.join (free.map fun d => s!"\nunless {d.cited}")
  | .resolved => s!"missing: none that {" or ".intercalate l.by_} resolves" ++ if l.cites.isEmpty then "" else ". Not resolved, and can reach it:"
  | .canBe =>
    let n := (l.opens.map (·.reasons.length)).sum
    s!"missing: can be, for {if n == 1 then "this reason" else s!"{n} reasons"}{if rest.isEmpty || !l.by_.isEmpty then "" else s!". Else none{others.cited}"}"

#guard let a : Doubt := ⟨told strangers, ["a.go:3 x"]⟩; let b : Doubt := ⟨noTrace, []⟩
  ({ word := .unless, cites := [a] } : Lacks).text == s!"missing: none in the code that was read\nunless {strangers}, as at a.go:3" &&
    ({ word := .unless, cites := [a, b] } : Lacks).text == s!"missing: none, unless {noTrace.says}\nunless {strangers}, as at a.go:3" &&
    ({ word := .canBe, opens := [⟨place, ["y"]⟩], cites := [a] } : Lacks).text == "missing: can be, for this reason"

/-! ### The first line -/

/-- How many there are. If more are unsure than sure, one number would say too much: in graphql-js 3,099 names were 30 that the code writes. An answer with at most
`listed` names shows each in its group, and needs no second number. -/
def counts (listed sure unsure : Nat) (all sureText unsureText : String) : String :=
  if unsure ≤ sure || sure + unsure ≤ listed then all else s!"{if sure == 0 then "none" else sureText} written, and {unsureText} less sure"

#guard counts 25 20 30 "50 users" "20 users" "30 users" == "20 users written, and 30 users less sure" && counts 25 30 3069 "3099 names" "30 names" "3069 names" == "30 names written, and 3069 names less sure"
#guard counts 25 0 26 "26 users" "0 users" "26 users" == "none written, and 26 users less sure" && counts 25 0 25 "25 users" "" "" == "25 users" && counts 25 30 30 "60 users" "" "" == "60 users"

/-! ### The line "wrong" -/

/-- How many of the names rest on what. -/
structure Weak where
  /-- Who has the names that are sure (`sureBy`). -/
  by_ : String := "the code writes"
  of_ : Nat
  fits : Nat := 0
  wide : Nat := 0
  /-- Whether one of them is a route that only can take a request. -/
  routes : Bool := false
  /-- Whether a library got one of them, in an answer that has no list of its own for these. -/
  library : Bool := false
  /-- Steps that only a library can take. -/
  given : Nat := 0
  /-- Names that only a library leads to. They are apart in a list, and no part of `of_`. -/
  apart : Nat := 0

/-- Where a sure link stands. In Lean it is in a term, also if a tactic put it there and no line writes it, or in an attribute that the compiled file keeps, such
as the C name of an `extern`, or only in the source. -/
def sureBy : (readers : List String) → String
  | [] => "mitos.toml has"
  | ["lean"] => "the compiled files or the source have"
  | _ => "the code writes"

/-- What is said of a way that only a library can go on. -/
def onlyByLibrary : String := ", only if a library runs what it was given"

/-- `what` is "names" or "steps". -/
def Weak.text (w : Weak) (what : String := "names") : String :=
  let part (n : Nat) := if n == w.of_ && n > 1 then s!"all {n} {what}" else s!"{n} of {w.of_} {what}"
  let fits := if w.fits == 0 then [] else [s!"can be for {part w.fits}: the code gets there only through an interface or a stored function{if w.library then ", or a library gets the value" else ""}{if w.routes then ", or a request can also go to another route" else ""}"]
  let wide := if w.wide == 0 then [] else [s!"likely for {part w.wide}, each one of many that fit or behind something general"]
  let given := if w.given == 0 then [] else [s!"can be for {part w.given}: only a library can take it"]
  "wrong: " ++ (if w.fits + w.wide + w.given == 0 then s!"none, {w.by_} {if w.of_ == 1 then "it" else s!"each of the {w.of_} {what}"}" else "; ".intercalate (fits ++ wide ++ given)) ++
    if w.apart == 0 then "" else s!"; {w.apart} more {if w.apart == 1 then "rests" else "rest"} on a library"

#guard ({ of_ := 3, fits := 1 } : Weak).text == "wrong: can be for 1 of 3 names: the code gets there only through an interface or a stored function"

/-- A way in the code is not a run. -/
def conditions : String := ". Whether its conditions hold is not checked"

/-! ### The line "basis" -/

/-- What the facts of one source rest on. -/
private def source (who : String) : String :=
  if who == "lean" then "what Lean compiled"
  else if who.startsWith "TypeScript" then who ++ ", whose types a cast can break"
  else match who.dropSuffix? " (proved)", who.dropSuffix? " (not proved)" with
    | some n, _ => s!"{n}, with a proof that Lean checked"
    | _, some n => s!"{n}, without a proof"
    | _, _ => who

/-- The word "proved" stands only next to the walk: the readers are tested, and nothing more. -/
def basis (sources : List String) (calls : Bool) (http : Bool := false) : List String :=
  sources.map source ++ (if calls then [s!"only what the code calls or names, and no data that goes through {away http}"] else []) ++
    [if sources.all (· == "mitos.toml") then "walk proved" else "walk proved, readers tested"]

#guard basis ["acme (proved)"] false == ["acme, with a proof that Lean checked", "walk proved, readers tested"]

end Cli.Book
