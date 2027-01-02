module

public import Ir.Rows.Script

public section

/-!
# HTTP in JavaScript: who sends, and who serves

`GoNet.lean` says what is told. A name with `*` for its type, `axios.*.get`, is for each type of that package, since packages give their types many names.

` text` is the address of a `URL`, ` url` and ` method` are those of a `Request`, and ` base` is the base address of a client.
-/

namespace Ir.Rows.Script
open Ir.Rows

/-- Between a base and an address that it is for, as `new URL(address, base)` puts them together. -/
def onBase : String := "\u0005"

/-- The address in `x`: a text, a `URL` or a `Request`. -/
def address (d : Own) (x : At) : List Do := texted x ++ [.put d x, at' d x " text", at' d x " url"]
/-- A part that an object of options has, also if it comes from another object there. -/
def option (d : Own) (o : At) (name : String) : List Do := [at' d o s!".{name}", at' d o "{?}", at' (l "more") o " parts", at' d (v "more") s!".{name}"]
def send (method url base options : At) : Do := .tell "sends HTTP" [method, url, base, options]

def fetches : List Row :=
  let body (url options : Nat) : List Do := address (l "url") (a url) ++ option (l "method") (a options) "method" ++ [at' (l "method") (a url) " method", send (v "method") (v "url") no (a options), .make out "response"]
  ["fetch", "undici.fetch", "undici-types.fetch", "node-fetch.default", "node-fetch.fetch", "cross-fetch.default", "cross-fetch.fetch", "isomorphic-fetch.default", "@microsoft/fetch-event-source.fetchEventSource"].map (row · (body 1 2)) ++
  [row "EventSource" (address (l "url") (a 1) ++ [send no (v "url") no no]), row "eventsource.EventSource" (address (l "url") (a 1) ++ [send no (v "url") no no]),
   -- A socket begins with a request of HTTP that no route of a page has, so nobody knows what it comes to.
   row "WebSocket" [.make out "socket", .dark (l "url") "the address of a socket", send no (v "url") no no],
   row "XMLHttpRequest.open" (address (l "url") (a 2) ++ [send (a 1) (v "url") no no]), row "Navigator.sendBeacon" (address (l "url") (a 1) ++ [.text (l "method") "POST", send (v "method") (v "url") no no]),
   row "Request" ([.make out "request"] ++ address (l "url") (a 1) ++ [to out " url" (v "url")] ++ option (l "method") (a 2) "method" ++ [at' (l "method") (a 1) " method", to out " method" (v "method")]),
   row "URL" ([.make out "url"] ++ address (l "url") (a 1) ++ address (l "base") (a 2) ++ [.without 2 (l "text") (v "url"), .text (l "on") onBase, .join (l "first") (v "base") (v "on"), .join (l "text") (v "first") (v "url"), to out " text" (v "text"), to out " bare" (v "text")]),
   { row "URL.href" [at' out (a 0) " text"] with callee := "js get URL.href" }, { row "URL.pathname" [at' out (a 0) " text"] with callee := "js get URL.pathname" }, row "URL.toString" [at' out (a 0) " text"], row "URL.toJSON" [at' out (a 0) " text"],
   -- Another path or another address. Which one that is, is not followed.
   { row "URL.pathname=" [.dark (l "text") "the new path of an address", to (a 0) " text" (v "text")] with callee := "js set URL.pathname" }, { row "URL.href=" [to (a 0) " text" (a 1)] with callee := "js set URL.href" },
   -- No name of an operation has a query.
   -- Who has these can put something behind the path, and what is added to the address later is a part of it.
   { row "URL.searchParams" [.make out "query", at' (l "bare") (a 0) " bare", .words (l "query") ["?", ""], .join (l "text") (v "bare") (v "query"), to (a 0) " text" (v "text")] with callee := "js get URL.searchParams" }] ++
  ["host", "hostname", "hash", "search", "port", "protocol", "origin", "username", "password"].map (fun p => { row s!"URL.{p}" [unknownText out] with callee := s!"js get URL.{p}" }) ++
  ["hash", "search", "username", "password"].map (fun p => { row s!"URL.{p}" (texted (a 1)) with callee := s!"js set URL.{p}" }) ++
  rows "URLSearchParams" ["get", "toString"] [unknownText out] ++ nothing "URLSearchParams" ["has", "delete", "sort"] ++ rows "URLSearchParams" ["append", "set"] (texted (a 1) ++ texted (a 2))

/-- What `fetch` gives. Its parts are data. -/
def answers : List Row :=
  let T (types : List String) (names : List String) (b : List Do) : List Row := ["", "undici.", "undici-types."].flatMap fun p => types.flatMap fun t => rows (p ++ t) names b
  let R := ["Body", "Response", "Request", "BodyReadable", "Dispatcher.ResponseData", "BodyMixin"]
  T R ["json", "text", "formData"] (data out) ++ T R ["blob", "arrayBuffer", "bytes"] [.make out "bytes"] ++ T ["Response", "Request"] ["clone"] [ret (a 0)] ++
  T ["Headers"] ["get", "getSetCookie"] [unknownText out] ++ T ["Headers"] ["has", "delete"] [] ++ T ["Headers"] ["set", "append"] (texted (a 1) ++ texted (a 2)) ++
  -- A message of a project can be in it: `new Response(JSON.stringify(x))`.
  T ["Response", "Headers"] [] [] ++ rows "ResponseConstructor" ["json", "error", "redirect"] [.make out "response"] ++
  (["ok", "status", "statusText", "type", "redirected"].map fun n => { row s!"Response.{n}" [unknownText out] with callee := s!"js get Response.{n}" })

/-- `http.request(url, options)`, where the address can be in the options too, in parts. -/
def node : List Row := ["http.request", "https.request", "http.get", "https.get"].map fun n =>
  row n (address (l "url") (a 1) ++ option (l "path") (a 1) "path" ++ option (l "path") (a 2) "path" ++ [.put (l "url") (v "path")] ++ option (l "method") (a 1) "method" ++ option (l "method") (a 2) "method" ++ [send (v "method") (v "url") no (a 2)] ++
    [.make out "request", .foreign (l "answer"), .call (a 2) [no, v "answer"] [], .call (a 3) [no, v "answer"] []])

/-- `axios.get(url, options)` and `axios({ url, method })`. An instance has the base address that `create` got. What changes the defaults changes all. -/
def axios : List Row :=
  let A (n : String) := row s!"axios.*.{n}"
  let verbs : List (String × Nat) := (["get", "delete", "head", "options"].map (·, 2)) ++ ["post", "put", "patch", "postForm", "putForm", "patchForm"].map (·, 3)
  -- `f`: each function of a client has places of its own.
  let base (f : String) (self : At) : List Do :=
    [at' (l (f ++ "base")) self " base", .shared (l "all") "axios", at' (l (f ++ "base")) (v "all") " base"] ++ [at' (l (f ++ "base")) self ".baseURL"] ++ option (l (f ++ "base")) (v "all") "baseURL"
  -- An interceptor gets the options and gives the ones that count.
  let final (f : String) (config : At) : List Do :=
    [.put (l (f ++ "final")) config, at' (l "use") (v "all") " use", .call (v "use") [no, config] [l (f ++ "given")]] ++ awaited (l (f ++ "final")) (v (f ++ "given")) ++ [.put (l (f ++ "final")) (v (f ++ "given"))] ++
    option (l (f ++ "url")) (v (f ++ "given")) "url" ++ option (l (f ++ "method")) (v (f ++ "given")) "method" ++ option (l (f ++ "base")) (v (f ++ "given")) "baseURL" ++
    option (l (f ++ "url")) (v (f ++ "final")) "url" ++ option (l (f ++ "method")) (v (f ++ "final")) "method" ++ option (l (f ++ "base")) (v (f ++ "final")) "baseURL"
  let verb (f : String) (self : At) (arg : Nat → At) (n : String) (options : Nat) : List Do :=
    base f self ++ [.text (l (f ++ "method")) ((n.replace "Form" "").toUpper), .put (l (f ++ "url")) (arg 1)] ++ option (l (f ++ "base")) (arg options) "baseURL" ++
      [.make (l (f ++ "config")) "config", to (v (f ++ "config")) ".url" (arg 1)] ++ final f (v (f ++ "config")) ++ [send (v (f ++ "method")) (v (f ++ "url")) (v (f ++ "base")) no]
  -- `axios(url, options)` and `axios(options)`. The first argument can be either.
  let whole (f : String) (self config more : At) : List Do :=
    base f self ++ [.put (l (f ++ "url")) config, at' (l (f ++ "method")) self " method"] ++ option (l (f ++ "method")) more "method" ++ option (l (f ++ "base")) more "baseURL" ++ final f config ++ [send (v (f ++ "method")) (v (f ++ "url")) (v (f ++ "base")) config]
  let par (n : String) (i : Nat) : At := .own (.par n i)
  verbs.map (fun (n, i) => A n (verb "" (a 0) a n i)) ++
  [A "request" (whole "" (a 0) (a 1) (a 2)), row "axios.axios" (whole "" (a 0) (a 1) (a 2)), row "axios.default" (whole "" (a 0) (a 1) (a 2)),
   -- The new client has its methods, for code that takes one of them, or that has another type for the client.
   { A "create" ([.give out "call", .make (l "client") "client", ret (v "client")] ++ option (l "base") (a 1) "baseURL" ++ option (l "method") (a 1) "method" ++ [to (v "client") " base" (v "base"), to (v "client") " method" (v "method"), to (v "client") ".defaults" (v "client"), .shared (l "all") "axios"] ++
       (("request", 0) :: verbs).flatMap fun (n, _) => [.give (l n) n, to (v "client") s!".{n}" (v n), to (v "client") "{*}" (v n)]) with
     made := [{ name := "call", params := 3, body := whole "call " (v "client") (par "call" 1) (par "call" 2) }, { name := "request", params := 3, body := whole "request " (v "client") (par "request" 1) (par "request" 2) }] ++
       verbs.map fun (n, i) => { name := n, params := 4, body := verb (n ++ " ") (v "client") (par n) n i } },
   A "use" [.shared (l "all") "axios", to (v "all") " use" (a 1)], { A "baseURL" [.shared (l "all") "axios", to (v "all") " base" (a 1)] with callee := "js set axios.*.baseURL" }]

def superagent : List Row :=
  ["get", "head", "options", "post", "put", "patch", "delete", "del"].map (fun n => row s!"superagent.*.{n}" [.text (l "method") (if n == "del" then "DELETE" else n.toUpper), send (v "method") (a 1) no no]) ++
  ["superagent.default", "superagent.agent", "superagent.request"].map fun n => row n [send (a 1) (a 2) no no]

/-- They call a function with the key, and nothing if it is empty. -/
def keyed : List Row :=
  ["swr.default", "swr.useSWR", "swr/immutable.default", "swr/infinite.default"].map fun n => row n [.put (l "key") (a 1), .call (a 1) [no] [l "key"], .call (a 2) [no, v "key"] [l "data"],
    .shared (l "given") "swr", .without 2 (l "other") (v "given"), at' (l "f") (v "other") ".fetcher", .call (v "f") [no, v "key"] [l "data"], to (v "data") " used" (v "key")]

/-- A component above gives a function for all that have none. -/
def given : List Row :=
  [row "swr.SWRConfig" [at' (l "value") (a 1) ".value", at' (l "f") (v "value") ".fetcher", .shared (l "given") "swr", to (v "given") ".fetcher" (v "f")],
   -- What makes an element calls the function of the component sooner or later. One that is a class stays with the library.
   { row "react.createElement" [.call (a 1) [no, a 2] []] with more := true }, { row "JSX" [.call (a 1) [no, a 2] []] with more := true }]

/-! ### gRPC -/

/-- protobuf-ts. A generated client hands the description of a method on, and that one knows its service. Who calls a member of a client sends too, by the comment of that member:
of a client that is only declared there is no more. An object that fits the type of a client is a double, and sends nothing. -/
def protobufTs : List Row :=
  let R (n : String) := "@protobuf-ts/runtime-rpc." ++ n
  let op (m : At) : List Do := [at' (l "service") m ".service", at' (l "type") (v "service") ".typeName", at' (l "name") m ".name", .text (l "slash") "/", .join (l "front") (v "type") (v "slash"), .join (l "op") (v "front") (v "name")]
  [row "doc @generated from protobuf rpc:" [.text (l "mark") dotted, .join (l "op") (v "mark") (a 1), .tell "sends gRPC" [a 0, v "op"]], row "doc given @generated from protobuf rpc:" [],
   row "doc own @generated from protobuf rpc:" [.text (l "mark") dotted, .join (l "op") (v "mark") (a 1), .tell "is for gRPC" [a 0, v "op"]],
   row (R "ServiceType") (born "service" ++ [to self ".typeName" (a 1), to self ".methods" (a 2), at' (l "method") (a 2) "[*]", to (v "method") ".service" self]),
   row (R "stackIntercept") (op (a 3) ++ [.tell "sends gRPC" [a 2, v "op"], at' (l "ones") (a 4) ".interceptors", at' (l "one") (v "ones") "[*]", .foreign (l "next")] ++
     ["interceptUnary", "interceptServerStreaming", "interceptClientStreaming", "interceptDuplex"].flatMap fun n => [at' (l "f") (v "one") s!".{n}", .call (v "f") [v "one", v "next", a 3, a 5, a 4] []])] ++
  ["typeName", "methods"].map (fun n => { row (R s!"*.{n}") [at' out (a 0) s!".{n}"] with callee := s!"js get @protobuf-ts/runtime-rpc.*.{n}" }) ++
  ["runtime-rpc", "grpc-transport", "grpcweb-transport", "grpc-backend", "twirp-transport"].flatMap fun p => ["unary", "serverStreaming", "clientStreaming", "duplex"].map fun n => row s!"@protobuf-ts/{p}.*.{n}" (op (a 1) ++ [.tell "sends gRPC" [a 0, v "op"]])

/-- Connect for JavaScript. The types of a service come from its description, and there the code that was generated says at each method which operation it is. The reader gives
what a comment says with `@generated from rpc`: at a call of such a member, and at an object that has one. -/
def connectEs : List Row :=
  let op : List Do := [.text (l "mark") dotted, .join (l "op") (v "mark") (a 1)]
  let serve (h : At) : Made := { name := "serve", params := 0, outs := 0, body := [.foreign (l "w"), .call h [no, v "w", v "w"] []] }
  [row "doc @generated from rpc" (op ++ [.tell "sends gRPC" [a 0, v "op"]]), row "doc own @generated from rpc" (op ++ [.tell "is for gRPC" [a 0, v "op"]]),
   row "doc given @generated from rpc" (op ++ [.give (l "serve") "serve", .tell "serves one gRPC" [v "op", v "serve"], .call (v "serve") [] []]) [serve (a 2)]] ++
  ["createClient", "createPromiseClient", "createCallbackClient", "makeAnyClient"].map (fun n =>
    -- Each member of a client sends. A call of one without a comment, as through `any`, is an operation that nobody knows.
    row s!"@connectrpc/connect.{n}" [.make out "client", .give (l "member") "member", to out "{?}" (v "member")]
      [{ name := "member", params := 2, outs := 1, body := [.dark (l "op") "a member of a client without the comment of generated code", .tell "sends gRPC" [v "op", v "op", .own (.par "member" 1)], .foreign (.res "member" 0)] }]) ++
  -- An object that somebody else gives can serve each operation of the service.
  [{ row "@connectrpc/connect.ConnectRouter.service" [.tell "serves gRPC by" [a 2], .foreign (l "w"), ret (a 0)] with more := true },
   { row "@connectrpc/connect.ConnectRouter.rpc" [.dark (l "op") "the description of a method", .give (l "serve") "serve", .tell "serves one gRPC" [v "op", v "serve"], .call (v "serve") [] [], ret (a 0)] [serve (a 2)] with more := true }]

/-! ### Servers -/

/-- A router, as in Go. -/
def router (d : Own) (root := false) : List Do := .make d "router" :: if root then [.text (l "root") "", to d " root" (v "root")] else []
def below (c r : At) (path : At) : List Do := [to c " up" r, to c " at" path]
def route (self method path : At) (runs : List Do) (dialect := "colon") (fact := "serves HTTP") (who : List At := []) : List Do × List Made :=
  ([.text (l "dialect") dialect, .give (l "route") "route", .give (l "next") "next", .tell fact ([v "dialect", method, path, v "route", self] ++ who), .call (v "route") [] []],
   -- A route runs each of its handlers, so `next()` says nothing more.
   [{ name := "route", params := 0, outs := 0, body := .foreign (l "w") :: runs }, { name := "next", params := 1, outs := 0, body := [] }])
/-- This one runs for each route of the router, so nothing that is said of it for one path leaves it out. -/
def everywhere (h : At) : Do := .tell "can serve HTTP" [no, no, no, no, a 0, h]
/-- Runs the handlers, and what this router and those above run around each one. -/
def handlers (self : At) (hs : List At) (args : List At) : List Do :=
  [.put (l "line") self, at' (l "line") (v "line") " up", at' (l "h") (v "line") " around"] ++ hs.flatMap (fun h => [.put (l "h") h, at' (l "h") h "[*]"]) ++ [at' (l "h") (v "h") "[*]", .call (v "h") (no :: args) []]
def verbs : List String := ["get", "head", "post", "put", "patch", "delete", "options"]

def express : List Row :=
  let w := v "w"
  let E (n : String) (b : List Do) (m : List Made) := ["express", "express-serve-static-core"].map fun p => row s!"{p}.*.{n}" b m
  let I (n : String) (b : List Do) (m : List Made) := ["express", "express-serve-static-core"].map fun p => row s!"{p}.IRoute.{n}" b m
  let verb (n : String) : List Row :=
    let method : List Do := if n == "all" then [] else [.text (l "method") n.toUpper]
    let m := if n == "all" then no else v "method"
    let (b, r) := route (a 0) m (a 1) (handlers (a 0) [.from 2] [w, w, v "next"]) (who := [.from 2])
    let (b', r') := route (a 0) m (v "here") (handlers (a 0) [.from 1] [w, w, v "next"]) (who := [.from 1])
    E n (method ++ b) r ++ I n (method ++ [.text (l "here") "", ret (a 0)] ++ b') r'
  (verbs ++ ["all"]).flatMap verb ++
  -- `use(path, router)`, `use(router)` and `use(handler)`. With a path the handler can answer by itself, there and below.
  let (b, r) := route (a 0) no (a 1) (handlers (a 0) [.from 1] [w, w, v "next"]) (dialect := "below") (fact := "can serve HTTP") (who := [.from 1])
  E "use" (b ++ [.text (l "here") "", .without 2 (l "alone") (a 1), .given 2 (l "path") (a 1)] ++ below (.from 2) (a 0) (v "path") ++ below (v "alone") (a 0) (v "here") ++ [to (a 0) " around" (.from 1), ret (a 0)]) r ++
  E "route" (router out ++ below out (a 0) (a 1)) [] ++ E "listen" [] [] ++
  ["express.e", "express.default", "express.express"].map (fun n => row n (router out true)) ++ ["express.Router", "express.e.Router", "express-serve-static-core.Router"].map fun n => row n (router out)

def fastify : List Row :=
  let F (n : String) (b : List Do) (m : List Made := []) := row s!"fastify.FastifyInstance.{n}" b m
  let run := handlers (a 0) [a 2, a 3, v "own"] [v "w", v "w", v "next"]
  (verbs.map fun n => let (b, r) := route (a 0) (v "method") (a 1) run (who := [a 2, a 3, v "own"]); F n ([.text (l "method") n.toUpper, at' (l "own") (a 2) ".handler"] ++ b) r) ++
  [let (b, r) := route (a 0) no (a 1) run (who := [a 2, a 3, v "own"]); F "all" b r,
   let (b, r) := route (a 0) (v "method") (v "url") run (who := [a 2, a 3, v "own"]); F "route" (option (l "method") (a 1) "method" ++ [at' (l "method") (v "method") "[*]"] ++ option (l "url") (a 1) "url" ++ option (l "own") (a 1) "handler" ++ b) r,
   F "register" (router (l "child") ++ option (l "prefix") (a 2) "prefix" ++ [.text (l "here") "", .without 2 (l "prefix") (v "here")] ++ below (v "child") (a 0) (v "prefix") ++ [.call (a 1) [no, v "child", a 2, no] []]),
   F "addHook" [to (a 0) " around" (a 2), everywhere (a 2)], F "listen" [], row "fastify.default" (router out true), row "fastify.fastify" (router out true)]

/-- Hono. An application is a router, also below another one. `get(path, …handlers)` gives the application back, and `get(…handlers)` is for the path that it had last. -/
def hono : List Row :=
  let route (self method path : At) (runs : List Do) (fact := "serves HTTP") (who : List At := []) := Script.route self method path runs "hono" fact who
  let H (n : String) (b : List Do) (m : List Made := []) := row s!"hono.*.{n}" b m
  let w := v "w"
  let run := handlers (a 0) [.from 2] [w, v "next"]
  -- Nobody has to put it anywhere: what it is given to, such as `serve`, is not followed.
  -- ` top` is the application that `basePath` was first asked of. All of them have their routes together, so who puts one below another application puts all there.
  let app (d : Own) : List Do := router d ++ [.text (l "empty") "", to d " alone" (v "empty"), to d " top" (.own d)]
  let verb (n : String) : Row :=
    let method : List Do := if n == "all" then [] else [.text (l "method") n.toUpper]
    let (b, r) := route (a 0) (if n == "all" then no else v "method") (v "path") (handlers (a 0) [.from 1] [w, v "next"]) (who := [.from 1])
    H n (method ++ [.given 2 (l "path") (a 1), to (a 0) " last" (v "path"), at' (l "last") (a 0) " last", .without 2 (l "path") (v "last"), ret (a 0)] ++ b) r
  (verbs ++ ["query", "all"]).map verb ++
  -- `use(path, …handlers)` and `use(…handlers)`. Such a handler can answer by itself, so the path is a route too.
  let (b, r) := route (a 0) no (a 1) (handlers (a 0) [.from 1] [w, v "next"]) "can serve HTTP" [.from 1]
  [H "use" ([to (a 0) " around" (.from 1), ret (a 0)] ++ b) r,
   H "on" ([.put (l "method") (a 1), at' (l "method") (a 1) "[*]", .put (l "path") (a 2), at' (l "path") (a 2) "[*]"] ++ (route (a 0) (v "method") (v "path") (handlers (a 0) [.from 3] [w, v "next"]) (who := [.from 3])).1 ++ [ret (a 0)])
     (route (a 0) no no (handlers (a 0) [.from 3] [w, v "next"])).2,
   H "route" ([at' (l "top") (a 2) " top", .make (l "place") "place"] ++ below (v "place") (a 0) (a 1) ++ [to (v "top") " up" (v "place"), ret (a 0)]), H "basePath" (router out ++ below out (a 0) (a 1) ++ [at' (l "top") (a 0) " top", to out " top" (v "top")]),
   H "mount" ([.text (l "rest") "/*", .join (l "path") (a 1) (v "rest"), ret (a 0)] ++ (route (a 0) no (v "path") run (who := [.from 2])).1) (route (a 0) no no run).2,
   -- A route comes to them if it throws or says so.
   H "notFound" [to (a 0) " around" (a 1), everywhere (a 1), ret (a 0)], H "onError" [to (a 0) " around" (a 1), everywhere (a 1), ret (a 0)],
   H "fetch" [.foreign out],
   -- A test asks the application itself, and a client of another program knows the operations by their types.
   H "request" (address (l "url") (a 1) ++ option (l "method") (a 2) "method" ++ [send (v "method") (v "url") no no, .foreign out]),
   row "hono/client.hc" [.make out "client", .dark (l "url") "the address of a client of Hono", send no (v "url") no no],
   row "hono/factory.createMiddleware" [ret (a 1)], H "createMiddleware" [ret (a 1)], H "createHandlers" [.make out "list", to out "[*]" (.from 1)], H "createApp" (app out),
   row "@hono/node-server.serve" [] ] ++
  -- What a handler gets. `get` and `set` have no row: a value that one handler puts there comes to another one.
  nothing "hono.Context" ["text", "json", "html", "body", "newResponse", "redirect", "header", "status", "notFound"] ++ rows "hono.HonoRequest" ["param", "query", "header"] [unknownText out] ++
  rows "hono.HonoRequest" ["queries", "json", "text", "arrayBuffer", "blob", "formData", "parseBody"] [.foreign out] ++
  ["hono.Hono", "hono/tiny.Hono", "hono/quick.Hono"].map fun n => row n (app out)

/-- A server of Node without a router takes each path. -/
def nodeServer : List Row :=
  ["http.createServer", "https.createServer", "http2.createServer"].map fun n =>
    let (b, r) := route (v "router") no no [.call (a 1) [no, v "w", v "w"] [], .call (a 2) [no, v "w", v "w"] []]
    row n (router (l "router") true ++ b) r

/-- Packages that serve, and have no rows here. Who uses one serves something that nobody reads. -/
def unreadServers : List String := ["koa", "koa-router", "@koa/router", "hono", "@hono/", "hapi", "@hapi/hapi", "restify", "polka", "h3", "itty-router", "elysia", "@nestjs/common", "@nestjs/core", "@trpc/server", "next/server"]
/-- What belongs to one of them and serves nothing: what a handler gets, and middleware. -/
def servesNothing : List String := ["hono.Context.", "hono.HonoRequest.", "@hono/zod-validator.", "@hono/standard-validator.", "@hono/valibot-validator.", "@hono/typebox-validator."] ++
  ["accepts", "adapter", "basic-auth", "bearer-auth", "body-limit", "cache", "combine", "compress", "context-storage", "cookie", "cors", "css", "csrf", "etag", "html", "http-exception", "ip-restriction", "jsx",
    "jwk", "jwt", "language", "logger", "method-override", "powered-by", "pretty-json", "request-id", "secure-headers", "streaming", "timeout", "timing", "trailing-slash", "validator"].map ("hono/" ++ · ++ ".")
/-- The one of them that has this function. -/
def unreadServer (f : String) : Option String :=
  if !f.startsWith "library " then none else
  let f := (f.drop 8).copy
  if servesNothing.any (fun p => f.startsWith p) then none else
  (unreadServers.find? fun p => f.startsWith (p ++ ".") || f.startsWith (p ++ "/") || p.endsWith "/" && f.startsWith p).map fun p => (p.dropEndWhile (· == '/')).copy
#guard unreadServer "library koa.default.use" == some "koa" && unreadServer "library @hono/zod-openapi.OpenAPIHono" == some "@hono" && unreadServer "library hono.Context.text" == none && unreadServer "library koalas.x" == none

/-- Options are plain objects: who writes a part of one runs nothing, and the part is in the step beside it. -/
def options : List Row :=
  let T (t : String) (ps : List String) : List Row := ps.map fun p => { row s!"{t}.{p}" [] with callee := s!"js set {t}.{p}" }
  T "RequestInit" ["method", "headers", "body", "credentials", "mode", "cache", "redirect", "signal", "keepalive"] ++
  ["axios.AxiosRequestConfig", "axios.InternalAxiosRequestConfig", "axios.RawAxiosRequestConfig", "axios.AxiosDefaults"].flatMap fun t =>
    T t (["url", "method", "headers", "params", "data", "timeout", "responseType", "withCredentials", "auth", "proxy", "signal", "validateStatus", "maxRedirects"] ++ if t == "axios.AxiosDefaults" then [] else ["baseURL"])

def net : List Row := options ++ fetches ++ answers ++ node ++ axios ++ superagent ++ keyed ++ given ++ protobufTs ++ connectEs ++ express ++ fastify ++ hono ++ nodeServer

end Ir.Rows.Script
