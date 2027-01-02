module

public import Ir.Rows.Go

public section

/-!
# HTTP and gRPC in Go

What a row tells of a protocol is a call of a function with the name of the fact, and `Protocol.lean` says what the arguments mean:

- `sends HTTP`: method, address, base address, options
- `serves HTTP`: the way in which the router writes a path, method, path, what runs, router
- `sends gRPC`: connection, operation
- `serves gRPC`: server, description, implementation; and `serves one gRPC`: operation, what runs

A router is an object. ` at` is its path below the router in ` up`, ` root` is there if a server has it, and ` around` is what it runs around each handler.
-/

namespace Ir.Rows.Go
open Ir.Rows

/-- A new router. `alone`: it is a whole server, so if nobody puts it into something it stands at the root. -/
def router (d : Own) (alone := false) : List Do := .make d "router" :: to d " top" (.own d) :: if alone then [.text (l "root") "", to d " alone" (v "root")] else []
/-- `c` stands in `r` at this path. -/
def below (c r : At) (path : Option At) : List Do :=
  [to c " up" r] ++ match path with | some p => [to c " at" p] | none => [.text (l "empty") "", to c " at" (v "empty")]
/-- The handler `h` stands in `r`. Some routers are more than one object, such as one of Prometheus with a prefix, and then it is the first of them that stands there. -/
def stood (h : At) (place := "stood") : List Do := [at' (l place) h " top"]
def mounted (h r : At) (path : Option At) : List Do := stood h ++ below (v "stood") r path
/-- All routers above `r`, and `r`. -/
def line (r : At) : List Do := [.put (l "line") r, at' (l "line") (v "line") " up"]
/-- It is known that requests come to this handler at the root. -/
def atRoot (h : At) : List Do := [.text (l "root") "", to h " root" (v "root")] ++ stood h "at the root" ++ [to (v "at the root") " root" (v "root")]

/-- This handler gets this request, so it stands where the request stands. -/
def stands (h q : At) : List Do := [at' (l "at root") q " root", to h " root" (v "at root"), to h " via" q]
/-- Somebody hands a request to this router itself. It can come to each route. The request says where it stands: one that is made by hand, as in a test, at the root, and one
that a handler got where that handler stands. -/
def asked (h : At) : List Do := stands h (a 2) ++ [at' (l "routes") h " routes", run (v "routes")]

/-- Runs a handler with a request: a function, or a value of the project with `ServeHTTP`. A router below has its own routes with their whole paths. -/
def handle (h : At) (args : List At) : List Do := [run h args, .method h (ofProject "ServeHTTP") (h :: args) []]
/-- The handler of a server. Each path comes to it, so one that is no router serves them all. The server makes the request, at the root. -/
def serverOf (h : At) : List Do :=
  atRoot h ++ [.tell "serves each HTTP" [h], .foreign (l "w"), .make (l "request") "request", to (v "request") " root" (v "root")] ++ handle h [v "w", v "request"]
/-- A request that comes through this router, by this path. It stands between the two like a router. -/
def through (self : At) (path : Option At) (within : Option At := none) : List Do :=
  .make (l "request") "request" :: below (v "request") self path ++ within.toList.map (to (v "request") " within")

/-- The fact of a route. Who registers it leads to the handler: requests come because of that. `runs` is what a request starts, and `handler` the part of it that is for this route alone. -/
def route (dialect : String) (self : At) (method path handler : At) (runs : List Do) : List Do × List Made :=
  ([.text (l "dialect") dialect, .give (l "route") "route", .tell "serves HTTP" [v "dialect", method, path, v "route", self, handler], run (v "route") []] ++
    line self ++ [to (v "line") " routes" (v "route")],
   [{ name := "route", params := 0, outs := 0, body := .foreign (l "w") :: runs }])

def request : List At := [v "w", v "request"]
/-- Middleware that gets a handler and gives one: `func(http.Handler) http.Handler`. -/
def wrapped (self h : At) (within : Option At := none) : List Do :=
  through self none within ++ line self ++ [at' (l "around") (v "line") " around", .put (l "h") h, run (v "around") [v "h"] [l "h"]] ++ handle (v "h") request
/-- Middleware that gets the same as the handler. -/
def beside (self h : At) : List Do := line self ++ [at' (l "around") (v "line") " around", at' (l "each") h "[*]", run (v "around") [v "w"], run (v "each") [v "w"], run h [v "w"]]

def verbs : List (String × String) := ["Get", "Head", "Post", "Put", "Patch", "Delete", "Options", "Connect", "Trace", "Query"].map fun n => (n, n.toUpper)

/-- A row for a method that adds a route. `at' 1` is the first argument. -/
def adds (type : String) (name : String) (dialect : String) (method : Option String) (m path h : Nat) (how : At → At → List Do) (more : List Do := []) : Row :=
  let (b, made) := route dialect (a 0) (match method with | some _ => v "method" | none => if m == 0 then no else a m) (a path) (a h) (how (a 0) (a h))
  row s!"(*{type}).{name}" ((match method with | some t => if t == "" then [] else [.text (l "method") t] | none => []) ++ b ++ more) made

/-! ### The server of Go's library -/

def netServer : List Row :=
  let mux := "net/http.ServeMux"
  let shared : At := v "mux"
  let top (name : String) : Row :=
    let (b, made) := route "go" shared no (a 0) (a 1) (wrapped shared (a 1))
    row s!"net/http.{name}" ([.shared (l "mux") "net/http.DefaultServeMux"] ++ atRoot shared ++ b ++ mounted (a 1) shared (some (a 0)) ++ [to shared " top" shared]) made
  let read (body : At) : List Do := [.foreign (l "bytes"), .method body "Read" [body, v "bytes"] [], .method body "Close" [body] []]
  -- A router in a router of this kind sees the whole path, so it stands at the same place.
  -- It gets only the requests that the pattern takes (` within`).
  [row "net/http.NewServeMux" (router out), adds mux "Handle" "go" (some "") 0 1 2 (wrapped · · (some (a 1))) (mounted (a 2) (a 0) none ++ [to (v "stood") " within" (a 1)]), adds mux "HandleFunc" "go" (some "") 0 1 2 (wrapped · ·), top "Handle", top "HandleFunc",
   -- The handler behind it gets its place from the request, and the prefix is only for what comes through here.
   row "net/http.StripPrefix" [.give out "strip"],
   row "net/http/httptest.NewRequest" (.make out "request" :: .tell "makes a request" [.own out] :: atRoot (.own out) ++ read (a 2)), row "net/http/httptest.NewRequestWithContext" (.make out "request" :: .tell "makes a request" [.own out] :: atRoot (.own out) ++ read (a 3)),
   -- The same request. The library keeps what stands in the new context.
   { row "(*net/http.Request).WithContext" [.put out (a 0)] with more := true }, { row "(*net/http.Request).Clone" [.put out (a 0)] with more := true },
   row "net/http.NotFoundHandler" [.make out "handler"], row "net/http.TimeoutHandler" [.put out (a 0), .give out "strip"], row "net/http.MaxBytesHandler" [.put out (a 0), .give out "strip"], row "net/http.AllowQuerySemicolons" [.put out (a 0), .give out "strip"],
   row "(net/http.HandlerFunc).ServeHTTP" [.tell "serves each HTTP" [a 0, a 2], run (a 0) [a 1, a 2]], row "(*net/http.ServeMux).ServeHTTP" (asked (a 0)),
   { row "(net/http.Handler).ServeHTTP" (asked (a 0) ++ [.tell "serves each HTTP" [a 0, a 2], run (a 0) [a 1, a 2]]) with more := true },
   row "net/http.ListenAndServe" (serverOf (a 1)), row "net/http.ListenAndServeTLS" (serverOf (a 3)), row "net/http.Serve" (serverOf (a 1)),
   { row "net/http/httptest.NewServer" (serverOf (a 0)) with more := true }, { row "net/http/httptest.NewUnstartedServer" (serverOf (a 0)) with more := true },
   { row "(*net/http.Server).ListenAndServe" ([at' (l "h") (a 0) ".net/http.Server.Handler"] ++ serverOf (v "h")) with more := true },
   { row "(*net/http.Server).Serve" ([at' (l "h") (a 0) ".net/http.Server.Handler"] ++ serverOf (v "h")) with more := true },
   { callee := "set net/http.Server", word := "", body := atRoot (a 0), more := true }].map fun r =>
    match ["net/http.TimeoutHandler", "net/http.StripPrefix", "net/http.MaxBytesHandler", "net/http.AllowQuerySemicolons"].find? (· == r.callee) with
    | some n => { r with made := [{ name := "strip", params := 2, outs := 0, body := .foreign (l "w") :: through (.own (.par "strip" 1)) (if n == "net/http.StripPrefix" then some (a 0) else none) ++ stands (a (if n == "net/http.StripPrefix" then 1 else 0)) (v "request") ++ handle (a (if n == "net/http.StripPrefix" then 1 else 0)) request }] }
    | none => r

def netClient : List Row :=
  let send (name : String) (method : Option String) (m url : Nat) : List Row :=
    let body : List Do := (match method with | some t => [.text (l "method") t] | none => []) ++ [.tell "sends HTTP" [if method.isSome then v "method" else a m, a url, no, no]]
    [{ row name body with more := true, results := 2 }]
  [("Get", "GET"), ("Head", "HEAD"), ("Post", "POST"), ("PostForm", "POST")].flatMap (fun (n, t) => send s!"net/http.{n}" (some t) 0 0 ++ send s!"(*net/http.Client).{n}" (some t) 0 1) ++
  -- A browser goes on to the address, with GET but for a few codes that keep the method. So it is a request like any other, and the address says whether somebody here serves it.
  [("net/http.Redirect", 2, true), ("net/http.RedirectHandler", 0, false), ("(*github.com/gin-gonic/gin.Context).Redirect", 2, true), ("(github.com/labstack/echo.Context).Redirect", 2, true)].map (fun (n, url, more) =>
    { row n ((if more then [] else [.make out "handler"]) ++ [.text (l "method") "GET", .tell "sends HTTP" [v "method", a url, no, no]]) with more }) ++
  -- A program can hand such a request to its own router too, and then it comes to the root.
  (send "net/http.NewRequest" none 0 1 ++ send "net/http.NewRequestWithContext" none 1 2).map fun r => { r with body := r.body ++ [.make out "request", .text (l "root") "", to out " root" (v "root")] }

/-! ### Routers of others -/

/-- A router of chi. What mounts it takes its own path away from the request. -/
def short (d : Own) : List Do := router d ++ [.text (l "yes") "yes", to d " relative" (v "yes")]
def chi : List Row :=
  ["Mux", "Router"].flatMap fun t =>
    let T := s!"github.com/go-chi/chi.{t}"
    let A (n : String) (m : Option String) (k p h : Nat) (more : List Do := []) := adds T n "brace" m k p h (wrapped · ·) more
    let part (path : Option At) : List Do := short out ++ below out (a 0) path
    let rs := verbs.map (fun (n, m) => A n (some m) 0 1 2) ++
      [A "Handle" (some "") 0 1 2, A "HandleFunc" (some "") 0 1 2, A "Method" none 1 2 3, A "MethodFunc" none 1 2 3, A "NotFound" (some "") 0 9 1, A "MethodNotAllowed" (some "") 0 9 1,
       let m := A "Mount" (some "") 0 1 2; { m with body := [.text (l "rest") "/*", .join (l "all") (a 1) (v "rest")] ++ m.body.map (fun | .tell w [d, x, _, r, s, h] => .tell w [d, x, v "all", r, s, h] | d => d) ++ stood (a 2) ++ [to (v "stood") " up" (a 0), to (v "stood") " mounted" (a 1)], made := m.made.map fun f => { f with body := f.body.map fun | .store (.own (.its "request")) (.fix " at") _ => to (v "request") " mounted" (a 1) | d => d } },
       row s!"(*{T}).Route" (part (some (a 1)) ++ [run (a 2) [out]]), row s!"(*{T}).Group" (part none ++ [run (a 1) [out]]),
       row s!"(*{T}).With" (part none ++ [at' (l "f") (a 1) "[*]", to out " around" (v "f")]), row s!"(*{T}).Use" [at' (l "f") (a 1) "[*]", to (a 0) " around" (v "f")],
       row s!"(*{T}).ServeHTTP" (asked (a 0))]
    if t == "Mux" then rs else rs.map fun r => { r with callee := r.callee.replace "(*" "(", more := true }
def chiNew : List Row := [row "github.com/go-chi/chi.NewRouter" (short out), row "github.com/go-chi/chi.NewMux" (short out)]

/-- The router of Prometheus. What `WithInstrumentation` gets runs around each handler, with the path as its first argument. With a prefix it is
the same router, so a request that one of them gets comes to the routes of all: ` top` is the first one. -/
def prometheus : List Row :=
  let P := "github.com/prometheus/common/route."
  let how (self h : At) : List Do := line self ++ [at' (l "instrument") (v "line") " instrument", .put (l "given") h, run (v "instrument") [v "w", h] [l "given"]] ++ wrapped self (v "given")
  [("Get", "GET"), ("Options", "OPTIONS"), ("Del", "DELETE"), ("Put", "PUT"), ("Post", "POST"), ("Head", "HEAD"), ("Query", "QUERY")].map (fun (n, m) => adds (P ++ "Router") n "colon" (some m) 0 1 2 how) ++
  -- It has the routes of the router that it came from, and is no other one.
  let same : List Do := [at' (l "top") (a 0) " top", to out " top" (v "top")]
  let router (d : Own) : List Do := [.make d "router"]
  [row s!"{P}New" (router out ++ [to out " top" (.own out)]), row s!"(*{P}Router).WithPrefix" (router out ++ below out (a 0) (some (a 1)) ++ same), row s!"(*{P}Router).WithInstrumentation" (router out ++ below out (a 0) none ++ same ++ [to out " instrument" (a 1)]),
   row s!"(*{P}Router).ServeHTTP" (at' (l "top") (a 0) " top" :: asked (v "top")), row s!"(*{P}Router).Redirect" []]

def gorilla : List Row :=
  let P := "github.com/gorilla/mux."
  let R (n : String) (b : List Do) := row s!"(*{P}Router).{n}" b
  let R' (n : String) (b : List Do) (m : List Made) := row s!"(*{P}Router).{n}" b m
  let T (n : String) (b : List Do) := row s!"(*{P}Route).{n}" b
  -- A route gets its method, its path and its handler one after the other, so the fact is told where it is made.
  let made (path : At) (h : Option At) (self : At) : List Do × List Made :=
    let (b, m) := route "brace" self (v "method") path (v "handler") (at' (l "handler") out " handler" :: wrapped self (v "handler"))
    ([.make out "route", to out " path" path, to out " router" self] ++ (match h with | some h => [to out " handler" h] | none => []) ++ [at' (l "method") out " method"] ++ b, m)
  let (h2, m2) := made (a 1) (some (a 2)) (a 0)
  let (p1, m1) := made (v "path") none (a 0)
  let path : Do := at' (l "path") out " path"
  let (nf, nfm) := route "brace" (.own out) no no (v "handler") (.put (l "handler") (.there ⟨"github.com/gorilla/mux", "NotFoundHandler", "any github.com/gorilla/mux.Router.NotFoundHandler"⟩) :: wrapped (.own out) (v "handler"))
  [row s!"{P}NewRouter" (router out ++ nf) nfm, R' "HandleFunc" h2 m2, R' "Handle" h2 m2, R' "Path" (p1 ++ [to out " path" (a 1), path]) m1, R' "PathPrefix" (p1 ++ [.text (l "rest") "/{rest:.*}", .join (l "all") (a 1) (v "rest"), to out " path" (v "all"), to out " prefix" (a 1), path]) m1,
   R' "Methods" (p1 ++ [at' (l "ms") (a 1) "[*]", to out " method" (v "ms"), path]) m1, R' "NewRoute" (p1 ++ [path]) m1, R' "Name" (p1 ++ [path]) m1, R "Use" [at' (l "f") (a 1) "[*]", to (a 0) " around" (v "f")], R "ServeHTTP" (asked (a 0)),
   T "Methods" [at' (l "ms") (a 1) "[*]", to (a 0) " method" (v "ms"), .put out (a 0)], T "Path" [to (a 0) " path" (a 1), .put out (a 0)], T "PathPrefix" [to (a 0) " prefix" (a 1), .put out (a 0)],
   T "Handler" [to (a 0) " handler" (a 1), .put out (a 0)], T "HandlerFunc" [to (a 0) " handler" (a 1), .put out (a 0)], T "Name" [.put out (a 0)], T "Queries" [.put out (a 0)], T "Host" [.put out (a 0)], T "Schemes" [.put out (a 0)], T "Headers" [.put out (a 0)],
   T "Subrouter" (router out ++ [at' (l "up") (a 0) " router", at' (l "pre") (a 0) " prefix"] ++ below out (v "up") (some (v "pre")))]

def gin : List Row :=
  let P := "github.com/gin-gonic/gin."
  ["Engine", "RouterGroup"].flatMap (fun t =>
    let T := P ++ t
    let A (n : String) (m : Option String) (k p h : Nat) := adds T n "colon" m k p h beside [.put out (a 0)]
    verbs.map (fun (_, m) => A m (some m) 0 1 2) ++
    [A "Handle" none 1 2 3, let m := A "Match" none 1 2 3; { m with body := at' (l "ms") (a 1) "[*]" :: m.body.map (fun | .tell w [d, _, p, r, s, h] => .tell w [d, v "ms", p, r, s, h] | d => d) }, A "Any" (some "") 0 1 2, A "NoRoute" (some "") 0 9 1, A "NoMethod" (some "") 0 9 1,
     row s!"(*{T}).Group" (router out ++ below out (a 0) (some (a 1)) ++ [at' (l "f") (a 2) "[*]", to out " around" (v "f")]), row s!"(*{T}).Use" [at' (l "f") (a 1) "[*]", to (a 0) " around" (v "f"), .put out (a 0)],
     row s!"(*{T}).ServeHTTP" (asked (a 0))]) ++
  ["IRouter", "IRoutes"].flatMap (fun t => verbs.map fun (_, m) => { adds (P ++ t) m "colon" (some m) 0 1 2 beside [.put out (a 0)] with callee := s!"({P}{t}).{m}", more := true }) ++
  [row s!"{P}New" (router out true), row s!"{P}Default" (router out true), row s!"{P}WrapF" [.give out "wrap"] [{ name := "wrap", params := 1, outs := 0, body := .foreign (l "w") :: .put (l "request") (v "w") :: handle (a 0) request }],
   row s!"{P}WrapH" [.give out "wrap"] [{ name := "wrap", params := 1, outs := 0, body := .foreign (l "w") :: .put (l "request") (v "w") :: handle (a 0) request }]]

def echo : List Row :=
  let P := "github.com/labstack/echo."
  -- `func(next HandlerFunc) HandlerFunc`, for the router and for this route only.
  let how (self h : At) : List Do := line self ++ [at' (l "around") (v "line") " around", at' (l "around") (a 3) "[*]", at' (l "around") (a 4) "[*]", .put (l "h") h, run (v "around") [v "h"] [l "h"], run (v "h") [v "w"]]
  ["Echo", "Group"].flatMap (fun t =>
    let T := P ++ t
    let A (n : String) (m : Option String) (k p h : Nat) := adds T n "colon" m k p h how
    verbs.map (fun (_, m) => A m (some m) 0 1 2) ++
    [A "Add" none 1 2 3, let m := A "Match" none 1 2 3; { m with body := at' (l "ms") (a 1) "[*]" :: m.body.map (fun | .tell w [d, _, p, r, s, h] => .tell w [d, v "ms", p, r, s, h] | d => d) }, A "Any" (some "") 0 1 2, A "RouteNotFound" (some "") 0 1 2,
     row s!"(*{T}).Group" (router out ++ below out (a 0) (some (a 1)) ++ [at' (l "f") (a 2) "[*]", to out " around" (v "f")]), row s!"(*{T}).Use" [at' (l "f") (a 1) "[*]", to (a 0) " around" (v "f")],
     row s!"(*{T}).Pre" [at' (l "f") (a 1) "[*]", to (a 0) " around" (v "f")], row s!"(*{T}).ServeHTTP" (asked (a 0))]) ++
  [row s!"{P}New" (router out true), row s!"{P}WrapHandler" [.give out "wrap"] [{ name := "wrap", params := 1, outs := 1, body := .foreign (l "w") :: .put (l "request") (v "w") :: handle (a 0) request }]]

/-- The gateway of gRPC. Its path is a small program, and `Format.lean` makes a text of it. -/
def gateway : List Row :=
  let P := "github.com/grpc-ecosystem/grpc-gateway/runtime."
  let M (n : String) (path : At) : Row :=
    let (b, made) := route "gateway" (a 0) (a 1) path (a 3) [run (a 3) [v "w", v "w", no]]
    row s!"(*{P}ServeMux).{n}" b made
  [row s!"{P}NewServeMux" (router out), M "Handle" (a 2), M "HandlePath" (a 2), row s!"(*{P}ServeMux).ServeHTTP" (asked (a 0)), row s!"{P}NewPattern" [], row s!"{P}MustPattern" [.put out (a 0)]]

/-! ### gRPC -/

/-- More methods than this in one service are an open place, since the steps below name each element of the list. -/
def methodsAtMost : Nat := 64
/-- What the server does with a description: it runs each handler with the implementation, and with what runs around it. Who asks for an operation is told. -/
def serve : Made :=
  let G := ".google.golang.org/grpc."
  let D (i : Nat) (kind : String) (h : At → List Do) : List Do := [at' (l s!"{kind} {i}") (v kind) s!"[{i}]{G}{if kind == "Methods" then "MethodDesc" else "StreamDesc"}.Handler"] ++ h (v s!"{kind} {i}")
  { name := "serve", params := 0, outs := 0
    body := [.foreign (l "lib"), .give (l "dec") "dec", at' (l "interceptor of streams") (a 0) " stream", at' (l "Methods") (a 1) s!"{G}ServiceDesc.Methods", at' (l "Streams") (a 1) s!"{G}ServiceDesc.Streams"] ++
      (List.range methodsAtMost).flatMap fun i => D i "Methods" (fun h => [.give (l s!"intercept {i}") s!"intercept {i}", run h [a 2, v "lib", v "dec", v s!"intercept {i}"]]) ++ D i "Streams" fun h => [run h [a 2, v "lib"], run (v "interceptor of streams") [a 2, v "lib", v "lib", h]] }
/-- The one that a generated handler gets: all of this server, one in the other. Each handler has its own, so what goes on from it is this operation. -/
def intercept (i : Nat) : Made :=
  let n := s!"intercept {i}"
  { name := n, params := 4, outs := 2
    body := [at' (l "interceptor") (a 0) " unary", run (v "interceptor") [p n 0, p n 1, p n 2, p n 3] [.res n 0, .res n 1], run (p n 3) [p n 0, p n 1] [.res n 0, .res n 1]] }

/-- What gRPC runs of something that looks on. Each is called by its name: a function of the project without arguments is no such one, also if code outside gives the connection. -/
def watched (x : At) : List Do := ["TagRPC", "HandleRPC", "TagConn", "HandleConn"].map fun m => .method x m [x, v "lib", v "lib"] []

def grpc : List Row :=
  let G := "google.golang.org/grpc."
  let conn := ["client unary", "client stream", "client stats"]
  let serv := ["unary", "stream", "stats"]
  let option (n : String) (field : String) (many : Bool) : Row := row s!"{G}{n}" [.make out "option", if many then at' (l "f") (a 0) "[*]" else .put (l "f") (a 0), to out s!" {field}" (v "f")]
  let built (i : Nat) (fields : List String) : List Do := [.make out "peer", at' (l "option") (a i) "[*]", .put (l "option") (a i)] ++ fields.flatMap fun f => [at' (l f) (v "option") s!" {f}", to out s!" {f}" (v f)]
  -- An interceptor gets the function that goes on. Where it goes is the operation, and that is told.
  -- `args` are the connection, the context, the operation, and for a call of one message what it sends and what it gets, or for a stream its description.
  let sendBy (callee : String) (conn ctx op : At) (message : List At) (more : Bool) : Row :=
    let field := if message.length == 1 then "client stream" else "client unary"
    { row callee ([.tell "sends gRPC" [conn, op], at' (l "interceptor") conn s!" {field}", .give (l "go on") "go on", .foreign (l "lib"),
          run (v "interceptor") ((if message.length == 1 then [ctx] ++ message ++ [v "lib", op] else [ctx, op] ++ message ++ [v "lib"]) ++ [v "go on", no]) [], at' (l "stats") conn " client stats"] ++ watched (v "stats"))
      [{ name := "go on", params := 7, outs := 2, body := [.foreign (.res "go on" 0)] }] with more, results := 2 }
  let send (callee : String) (op : Nat) (field : String) (more : Bool) : Row := sendBy callee (a 0) (a 1) (a op) (if field == "client unary" then [a 3, a 4] else [a 2]) more
  [option "UnaryInterceptor" "unary" false, option "ChainUnaryInterceptor" "unary" true, option "StreamInterceptor" "stream" false, option "ChainStreamInterceptor" "stream" true, option "StatsHandler" "stats" false,
   option "WithUnaryInterceptor" "client unary" false, option "WithChainUnaryInterceptor" "client unary" true, option "WithStreamInterceptor" "client stream" false, option "WithChainStreamInterceptor" "client stream" true,
   row s!"{G}WithStatsHandler" [.make out "option", to out " client stats" (a 0)],
   row s!"{G}NewServer" (built 0 serv), { row s!"{G}NewClient" (built 1 conn) with results := 2 }, { row s!"{G}Dial" (built 1 conn) with results := 2 }, { row s!"{G}DialContext" (built 2 conn) with results := 2 }] ++
  ["WithTransportCredentials", "WithInsecure", "WithPerRPCCredentials", "WithDefaultCallOptions", "WithKeepaliveParams", "WithResolvers", "WithBlock", "WithUserAgent", "WithAuthority", "WithMaxMsgSize", "WithInitialWindowSize",
   "WithInitialConnWindowSize", "WithReturnConnectionError", "Creds", "MaxRecvMsgSize", "MaxSendMsgSize", "MaxConcurrentStreams", "KeepaliveParams", "KeepaliveEnforcementPolicy", "ConnectionTimeout", "NumStreamWorkers", "ReadBufferSize", "WriteBufferSize",
   "InitialWindowSize", "InitialConnWindowSize", "SharedWriteBuffer", "WaitForHandlers"].map (fun f => row (G ++ f) [.make out "option"]) ++
  -- It runs this function to get a connection.
  ["WithContextDialer", "WithDialer"].map (fun f => row (G ++ f) [.foreign (l "lib"), run (a 0) [v "lib", v "lib"], .make out "option"]) ++
  [send s!"({G}ClientConnInterface).Invoke" 2 "client unary" true, send s!"(*{G}ClientConn).Invoke" 2 "client unary" false, send s!"({G}ClientConnInterface).NewStream" 3 "client stream" true, send s!"(*{G}ClientConn).NewStream" 3 "client stream" false,
   sendBy s!"{G}NewClientStream" (a 2) (a 0) (a 3) [a 1] false, sendBy s!"{G}Invoke" (a 4) (a 0) (a 1) [a 2, a 3] false] ++
  -- What generated code writes into these is only read there, and the rows above say what the server does with it.
  ["ServiceDesc", "MethodDesc", "StreamDesc", "UnaryServerInfo", "StreamServerInfo"].map (fun t => { callee := s!"set {G}{t}", word := "", body := [] }) ++
  ["Serve", "Stop", "GracefulStop", "GetServiceInfo", "ServeHTTP"].map (fun m => row s!"(*{G}Server).{m}" []) ++ ["Close", "Connect", "GetState", "Target"].map (fun m => row s!"(*{G}ClientConn).{m}" []) ++
  [(s!"({G}ServiceRegistrar).RegisterService", true), (s!"(*{G}Server).RegisterService", false)].map fun (c, more) => { row c ([.tell "serves gRPC" [a 0, a 1, a 2], .give (l "serve") "serve", run (v "serve") []]) (serve :: (List.range methodsAtMost).map intercept ++ [{ name := "dec", params := 1, body := [] }]) with more }

/-- Connect, version 1. A client is made for one operation, with its address. -/
def connect : List Row :=
  let P := "connectrpc.com/connect."
  let C (n : String) := row s!"(*{P}Client[Req, Res]).{n}" [at' (l "op") (a 0) " op", .tell "sends gRPC" [a 0, v "op"]]
  let H (n : String) : Row := row s!"{P}{n}" [.give (l "serve") "serve", .tell "serves one gRPC" [a 0, v "serve"], run (v "serve") [], .make out "handler"] [{ name := "serve", params := 0, outs := 0, body := [.foreign (l "w"), run (a 1) [v "w", v "w", v "w"]] }]
  row s!"{P}NewClient" [.make out "client", to out " op" (a 1)] :: ["CallUnary", "CallClientStream", "CallServerStream", "CallBidiStream", "CallClientStreamSimple", "CallBidiStreamSimple"].map (fun n => { C n with results := 2 }) ++
  ["NewUnaryHandler", "NewUnaryHandlerSimple", "NewClientStreamHandler", "NewClientStreamHandlerSimple", "NewServerStreamHandler", "NewServerStreamHandlerSimple", "NewBidiStreamHandler"].map H

/-- Connect, version 2. A call gets the operation in a struct, and a server a list of them with what serves each one. -/
def connect2 : List Row :=
  let P := "connectrpc.com/connect."
  let S := "connectrpc.com/connect/v2."
  let op (spec : At) : Do := at' (l "op") spec s!".{S}Spec.Procedure"
  let many := 32
  let one (i : Nat) : List Do := [at' (l s!"spec {i}") (a 1) s!"[{i}].{S}Method.Spec", at' (l s!"op {i}") (v s!"spec {i}") s!".{S}Spec.Procedure", at' (l s!"h {i}") (a 1) s!"[{i}].{S}Method.Handler",
    .tell "serves one gRPC" [v s!"op {i}", v s!"h {i}"], run (v s!"h {i}") [v "w", v s!"spec {i}", v "w"]]
  ["CallUnary", "CallServerStream", "CallClientStream", "CallBidiStream"].map (fun n => { row s!"(*{P}Client).{n}" [op (a 2), .tell "sends gRPC" [a 0, v "op"]] with results := 2 }) ++
  [row s!"(*{P}Server).Register" (.foreign (l "w") :: (List.range many).flatMap one),
   row s!"(*{P}Server).SetUnknownHandler" [.foreign (l "w"), .dark (l "op") "each operation that nothing else serves", .tell "serves one gRPC" [v "op", a 1], run (a 1) [v "w", v "w", v "w"]],
   row s!"{P}NewServer" [.make out "server"]] ++
  -- What is written into these only the rows above read.
  ["Spec", "Method"].map fun t => { callee := s!"set {P}{t}", word := "", body := [] }

/-- The exporters of OpenTelemetry with gRPC. Who makes one sends, later and by itself, to this one operation. The options of the connection can have code of the project.
An option without a row, such as `WithTLSCredentials`, gives what it gets to the library. -/
def otlp : List Row :=
  let fields := ["client unary", "client stats"]
  let on (f : String) (more : List Do) : List Do := at' (l "f") (v "d") s!" {f}" :: more
  [("trace/otlptracegrpc", "trace.v1.TraceService"), ("metric/otlpmetricgrpc", "metrics.v1.MetricsService"), ("log/otlploggrpc", "logs.v1.LogsService")].flatMap fun (p, service) =>
    let P := s!"go.opentelemetry.io/otel/exporters/otlp/otlp{p}."
    let option (n : String) (d : List Do) : Row := row (P ++ n) (.make out "option" :: d ++ fields.flatMap fun f => on f [to out s!" {f}" (v "f")])
    let sends (n : String) (i : Nat) : Row := { row (P ++ n) ([.text (l "op") s!"/opentelemetry.proto.collector.{service}/Export", .make (l "conn") "peer", at' (l "d") (a i) "[*]", .put (l "d") (a i), .tell "sends gRPC" [v "conn", v "op"],
        .foreign (l "lib"), .give (l "go on") "go on"] ++ on "client unary" [run (v "f") [v "lib", v "op", v "lib", v "lib", v "lib", v "go on", no] []] ++ on "client stats" (watched (v "f")))
      [{ name := "go on", params := 7, outs := 2, body := [.foreign (.res "go on" 0)] }] with results := i + 1 }
    [option "WithDialOption" [at' (l "d") (a 0) "[*]", .put (l "d") (a 0)], option "WithGRPCConn" [.put (l "d") (a 0)], sends "New" 1] ++
    ["WithInsecure", "WithEndpoint", "WithEndpointURL", "WithReconnectionPeriod", "WithCompressor", "WithHeaders", "WithMaxRequestSize", "WithServiceConfig", "WithTimeout", "WithRetry"].map (fun n => row (P ++ n) [.make out "option"]) ++
    if p.startsWith "trace" then [sends "NewClient" 0, sends "NewUnstarted" 0] else []

/-- Packages that use gRPC and are written by hand, but what they do is known: they send nothing themselves, and serve only what a row says. Any other one that is not read is an
open place where it is called. -/
def known : List String := ["google.golang.org/grpc/credentials", "google.golang.org/grpc/metadata", "google.golang.org/grpc/status", "google.golang.org/grpc/codes", "google.golang.org/grpc/peer", "google.golang.org/grpc/keepalive",
  "google.golang.org/grpc/encoding", "google.golang.org/grpc/connectivity", "google.golang.org/grpc/stats", "google.golang.org/grpc/tap", "google.golang.org/grpc/resolver", "google.golang.org/grpc/balancer", "google.golang.org/grpc/backoff",
  "google.golang.org/grpc/mem", "google.golang.org/grpc/grpclog", "google.golang.org/grpc/test/bufconn", "google.golang.org/grpc/health", "google.golang.org/grpc/reflection", "google.golang.org/genproto",
  "github.com/grpc-ecosystem/grpc-gateway/runtime", "github.com/grpc-ecosystem/go-grpc-middleware", "github.com/grpc-ecosystem/go-grpc-prometheus", "go.opentelemetry.io/contrib/instrumentation/google.golang.org/grpc/otelgrpc",
  "github.com/soheilhy/cmux", "go.opentelemetry.io/otel/exporters/otlp/otlptrace/otlptracegrpc", "go.opentelemetry.io/otel/exporters/otlp/otlpmetric/otlpmetricgrpc", "go.opentelemetry.io/otel/exporters/otlp/otlplog/otlploggrpc"]
def isKnown (u : String) : Bool := known.any fun k => u == k || u.startsWith (k ++ "/")
#guard isKnown "github.com/grpc-ecosystem/grpc-gateway/runtime" && isKnown "google.golang.org/grpc/credentials/insecure" && !isKnown "google.golang.org/grpc/healthy"

/-- gRPC asks a server for its health by itself if the program has the package for it and a configuration says so (`Project.watched`). -/
def around : List Row := [row "google.golang.org/grpc.WithDefaultServiceConfig" [.make out "option", .tell "asks for health" [a 0]]]

def net : List Row := netServer ++ netClient ++ chi ++ chiNew ++ prometheus ++ gorilla ++ gin ++ echo ++ gateway ++ grpc ++ connect ++ connect2 ++ otlp ++ around

end Ir.Rows.Go
