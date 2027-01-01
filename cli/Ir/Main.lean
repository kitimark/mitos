module

import Ir.Library
import Ir.Symbol
import Ir.Fast
import Ir.Found
import Ir.Go

/-! # The program of the trial -/

open Ir Std
open Cli.Codec (encode decode writeNat)

def grpc : Protocol where
  name := "gRPC"
  packages := ["google.golang.org/grpc"]
  sends := [
    { callee := "(google.golang.org/grpc.ClientConnInterface).Invoke", word := "Invoke", op := 2, around := ["client unary", "client stats"] },
    { callee := "(*google.golang.org/grpc.ClientConn).Invoke", word := "Invoke", op := 2, around := ["client unary", "client stats"] },
    { callee := "(google.golang.org/grpc.ClientConnInterface).NewStream", word := "NewStream", op := 3, around := ["client stream", "client stats"] },
    { callee := "(*google.golang.org/grpc.ClientConn).NewStream", word := "NewStream", op := 3, around := ["client stream", "client stats"] }]
  serves :=
    [("(google.golang.org/grpc.ServiceRegistrar).RegisterService", 1, 2), ("(*google.golang.org/grpc.Server).RegisterService", 1, 2)].flatMap fun (c, t, on) =>
    [("Methods", "MethodDesc.MethodName", "MethodDesc.Handler"), ("Streams", "StreamDesc.StreamName", "StreamDesc.Handler")].map fun (list, op, h) =>
    { callee := c, word := "RegisterService", table := t, on := on, service := ".google.golang.org/grpc.ServiceDesc.ServiceName",
      list := s!".google.golang.org/grpc.ServiceDesc.{list}", op := s!"google.golang.org/grpc.{op}", handler := s!"google.golang.org/grpc.{h}",
      around := [if list == "Methods" then "unary" else "stream", "stats"] }
  only := ["google.golang.org/grpc.MethodDesc.Handler", "google.golang.org/grpc.StreamDesc.Handler"]

/-- The second protocol is a table only: the reader, the meaning, the check and the theorem stay as they are. -/
def http : Protocol where
  name := "HTTP"
  packages := ["net/http"]
  ones := [{ callee := "(*net/http.ServeMux).HandleFunc", word := "HandleFunc", op := 1, handler := 2 },
    { callee := "net/http.HandleFunc", word := "HandleFunc", op := 0, handler := 1 }]

/-- What gRPC does with its options. Each row says what one function of the library puts into the object that it makes. -/
def grpcModels : List Model :=
  let g (f : String) := s!"google.golang.org/grpc.{f}"
  let opts (ks : List String) (i : Nat) := ks.map fun k => (k, Src.of i k)
  [ { callee := g "UnaryInterceptor", fields := [("unary", .arg 0)] }, { callee := g "ChainUnaryInterceptor", fields := [("unary", .each 0)] },
    { callee := g "StreamInterceptor", fields := [("stream", .arg 0)] }, { callee := g "ChainStreamInterceptor", fields := [("stream", .each 0)] },
    { callee := g "StatsHandler", fields := [("stats", .arg 0)] },
    { callee := g "NewServer", fields := opts ["unary", "stream", "stats"] 0 },
    { callee := g "WithUnaryInterceptor", fields := [("client unary", .arg 0)] }, { callee := g "WithChainUnaryInterceptor", fields := [("client unary", .each 0)] },
    { callee := g "WithStreamInterceptor", fields := [("client stream", .arg 0)] }, { callee := g "WithChainStreamInterceptor", fields := [("client stream", .each 0)] },
    { callee := g "WithStatsHandler", fields := [("client stats", .arg 0)] },
    { callee := g "NewClient", fields := opts ["client unary", "client stream", "client stats"] 1 },
    { callee := g "Dial", fields := opts ["client unary", "client stream", "client stats"] 1 },
    { callee := g "DialContext", fields := opts ["client unary", "client stream", "client stats"] 2 } ] ++
  -- Options that set nothing of this.
  ["WithTransportCredentials", "WithInsecure", "WithPerRPCCredentials", "WithDefaultCallOptions", "WithKeepaliveParams", "WithContextDialer", "WithResolvers",
   "WithDefaultServiceConfig", "WithBlock", "WithUserAgent", "WithAuthority", "WithMaxMsgSize", "WithInitialWindowSize", "WithInitialConnWindowSize", "WithReturnConnectionError",
   "Creds", "MaxRecvMsgSize", "MaxSendMsgSize", "MaxConcurrentStreams", "KeepaliveParams", "KeepaliveEnforcementPolicy", "ConnectionTimeout", "NumStreamWorkers",
   "ReadBufferSize", "WriteBufferSize", "InitialWindowSize", "InitialConnWindowSize", "SharedWriteBuffer", "WaitForHandlers"].map fun f => { callee := g f, fields := [] }

/-- What the C library calls nothing of, and hands to nobody: a person reads this row. What such a function gives back stays unknown. -/
def quiet : List String :=
  ["free", "realloc", "calloc", "malloc", "memset", "memcpy", "memmove", "memcmp", "memchr", "strlen", "strnlen", "strcmp", "strncmp", "strcasecmp", "strncasecmp", "strcpy", "strncpy",
   "strcat", "strncat", "strchr", "strrchr", "strstr", "strspn", "strcspn", "strpbrk", "strtok", "strtol", "strtoul", "strtoll", "strtoull", "strtod", "strdup", "strndup", "strerror",
   "atoi", "atol", "atof", "getenv", "printf", "fprintf", "sprintf", "snprintf", "vprintf", "vfprintf", "vsprintf", "vsnprintf", "puts", "fputs", "fputc", "putc", "putchar", "perror",
   "fopen", "fclose", "fread", "fwrite", "fgets", "fgetc", "getc", "fseek", "ftell", "rewind", "fflush", "feof", "ferror", "fileno", "sscanf", "fscanf", "__isoc99_sscanf", "__isoc99_fscanf",
   "open", "close", "read", "write", "pread", "pwrite", "lseek", "stat", "fstat", "lstat", "access", "unlink", "mkdir", "rmdir", "rename", "readlink", "getcwd", "fcntl", "ftruncate", "mmap",
   "munmap", "gettimeofday", "time", "localtime", "gmtime", "strftime", "utimes", "abort", "exit", "__assert_fail"]
/-- The same for the C++ library (libstdc++), by how the names for the linker start. The code of a template is read from its header, so only what is compiled into the library is here. -/
def quietCpp : List String :=
  ["_ZNSo", "_ZNSi", "_ZNSd", "_ZNKSo", "_ZNKSi", "_ZStlsI", "_ZStrsI", "_ZStls", "_ZSt4endl", "_ZSt5flush", "_ZSt7getline", "_ZSt16__ostream_insert",   -- streams
   "_ZNSt7__cxx11", "_ZNKSt7__cxx11", "_ZNKRSt7__cxx11", "_ZNSs", "_ZNKSs", "_ZNSaI", "_ZStplI", "_ZSteqI",                                             -- strings
   "_ZNSt13basic_filebuf", "_ZNSt14basic_ifstream", "_ZNSt14basic_ofstream", "_ZNSt13basic_fstream", "_ZNKSt14basic_", "_ZNSt9basic_ios", "_ZNKSt9basic_ios", "_ZNKSt8ios_base", "_ZNSt8ios_base",
   "_ZSt18_Rb_tree", "_ZSt29_Rb_tree", "_ZSt28_Rb_tree", "_ZNKSt8__detail", "_ZNSt8__detail15_List_node",                                             -- trees, hash tables and lists
   "_ZNSt9exception", "_ZNKSt9exception", "_ZNSt11logic_error", "_ZNSt13runtime_error", "_ZNSt12out_of_range", "_ZNSt16invalid_argument", "_ZNSt12length_error", "_ZNSt12domain_error", "_ZNSt8bad_cast", "_ZNSt9bad_alloc",
   "_ZNKSt13runtime_error", "_ZNKSt11logic_error", "_ZSt20__throw", "_ZSt19__throw", "_ZSt17__throw", "_ZSt21__throw", "_ZSt24__throw", "_ZSt25__throw", "_ZSt28__throw", "_ZSt16__throw", "_ZSt18__throw",
   "_ZNSt18condition_variable", "_ZNSt15__exception_ptr", "_ZNKSt15__exception_ptr", "_ZNSt6chrono", "_ZNSt6locale", "_ZNSt13random_device"]
/-- These keep an object with virtual methods, or run a function. -/
def loudCpp : List String := ["basic_streambuf", "_M_start_thread", "__once_proxy", "register_callback"]

def isQuiet (c : Call) : Bool := match c.callee with
  | .known f => f.unit == "" && (quiet.contains f.text || quietCpp.any (f.text.startsWith ·) && !loudCpp.any fun w => (f.text.splitOn w).length > 1)
  | _ => false

structure Pipe where
  send : Ask → IO Say

def recv (h : IO.FS.Stream) : IO Say := do
  let rec size (n k : Nat) : Nat → IO Nat
    | 0 => throw (.userError "the reader sent no size")
    | f + 1 => do
      let b ← h.read 1
      if b.size == 0 then throw (.userError "the reader stopped")
      let x := b[0]!.toNat
      if x < 128 then return n + x * k else size (n + (x - 128) * k) (k * 128) f
  let n ← size 0 1 10
  let mut b := ByteArray.emptyWithCapacity n
  while b.size < n do
    let c ← h.read (n - b.size).toUSize
    if c.size == 0 then throw (.userError "the reader stopped")
    b := b ++ c
  match decode say b with
  | some (.failed why) => throw (.userError why)
  | some s => return s
  | none => throw (.userError "what the reader sent is not of the schema")

def start (prog root : String) : IO (Pipe × IO _root_.Unit) := do
  let c ← IO.Process.spawn { cmd := prog, args := #[root], stdin := .piped, stdout := .piped, stderr := .inherit }
  let put (a : Ask) : IO _root_.Unit := do
    let b := encode ask a
    c.stdin.write (writeNat b.size .empty ++ b); c.stdin.flush
  return ({ send := fun a => do put a; recv (.ofHandle c.stdout) }, do put .stop; discard <| c.wait)

def short (s : String) : String := ((s.splitOn "/").getLast?.getD s).replace "(*" "" |>.replace "(" "" |>.replace ")" ""

def calls (s : State) : List (Ir.Unit × Call) := s.units.toList.flatMap fun u => u.steps.filterMap fun | .call c => some (u, c) | _ => none

structure Served where
  op : String
  handler : Name
  call : Call
structure Sent where
  op : Option String
  fn : String
  call : Call

def served (T : Protocol) (s : State) : List Served :=
  (calls s).flatMap fun (_, c) => T.serves.flatMap fun r => if c.callee.static == some r.callee then (rows s.sol r c).map fun (o, h) => ⟨o, h, c⟩ else []
def servedOne (T : Protocol) (s : State) : List (Option String × Option Name × Call) :=
  (calls s).flatMap fun (_, c) => T.ones.flatMap fun r => if c.callee.static == some r.callee then
    match c.args[r.op]?, c.args[r.handler]? with
    | some a, some b => (s.sol.vals a).flatMap fun x => (s.sol.vals b).map fun y =>
      (match x with | .text t => some t | _ => none, match y with | .func f => some f | _ => none, c)
    | _, _ => []
  else []
def sent (T : Protocol) (s : State) : List Sent :=
  (calls s).flatMap fun (_, c) => T.sends.flatMap fun r => if c.callee.static == some r.callee then
    match c.args[r.op]? with
    | none => []
    | some a => (texts s.sol a).map (⟨some ·, c.site.word, c⟩) ++ (if Val.any ∈ s.sol.vals a then [⟨none, c.site.word, c⟩] else [])
  else []

/-- The calls that serve or send the operation, with the object that can have something around it. -/
def around (T : Protocol) (s : State) (word : String) : List (List String × Call × Name) :=
  let hit (op : String) := (op.splitOn "/").getLast? == some word || op == word
  (calls s).flatMap fun (_, c) =>
    (T.serves.flatMap fun r => if c.callee.static == some r.callee && (rows s.sol r c).any (hit ·.1) then c.args[0]?.toList.map ((r.around, c, ·)) else []) ++
    (T.sends.flatMap fun r => if c.callee.static == some r.callee && (c.args[r.op]?.toList.any fun a => (texts s.sol a).any hit) then c.args[0]?.toList.map ((r.around, c, ·)) else [])

/-- Goes on through functions that only hand the call to a field. -/
def end' {R} (B : Tables R) (S : Sol) (cs : List (Ir.Unit × Call)) : Nat → List Name → List Name
  | 0, fs => fs
  | n + 1, fs => (fs.flatMap fun f => match cs.find? fun (_, c) => c.site.word == f.text && c.site.text == "" with
      | some (_, c) => if (S.vals (match c.callee with | .method p _ => p | _ => default)).contains .any then { f with text := f.text ++ ", OPEN" } :: end' B S cs n (targets B S c)
                       else end' B S cs n (targets B S c)
      | none => [f]).eraseDups

/-- The places that this value leads to: the parts of an object, also of a reader that puts each part at `{*}` too, and what a function gives back. -/
def onward (outs : Name → List Name) : Val → List Name
  | .obj o n => if o == outside then [] else ("{*}" :: parts "[*]" n).map (o.sub ·)
  | .func f => outs f
  | _ => []

/-- All places that can be reached from this value, through objects and through what a function there gives back. -/
def deepFrom (S : Sol) (outs : Name → List Name) (v : Val) : List Name := Id.run do
  let mut seen : HashSet Name := HashSet.ofList (onward outs v)
  let mut out := seen.toList
  let mut new := out
  for _ in [0:8] do
    let mut next := []
    for p in new do for v in S.vals p do for q in onward outs v do
      unless seen.contains q do seen := seen.insert q; out := q :: out; next := q :: next
    new := next
  return out
def deep (S : Sol) (outs : Name → List Name) (x : Name) : List Name := x :: (S.vals x).flatMap (deepFrom S outs)

/-- Functions of a library that keep argument `i`, and which calls can run it later. By default that is each call of the same type. -/
def keepRows : List (String × List String × Nat) :=
  [("flag.Var", ["flag.", "(*flag."], 0), ("(*flag.FlagSet).Var", ["flag.", "(*flag."], 1), ("flag.Func", ["flag.", "(*flag."], 2), ("flag.BoolFunc", ["flag.", "(*flag."], 2),
   ("log/slog.SetDefault", ["log/slog.", "log."], 0)]
/-- After these calls anything can be anywhere. -/
def wild : List String := ["(reflect.Value).Set", "(reflect.Value).SetPointer", "(reflect.Value).SetMapIndex", "(reflect.Value).Call"]

/-- Functions of Go's library that run what they get at once and keep nothing. A person checks each row. -/
def goRules : Rules where
  forgets := ["sort.", "slices.", "maps.", "fmt.", "log.Print", "log.Fatal", "log.Panic", "strings.", "bytes.", "strconv.", "errors.", "os.", "time.", "runtime", "io.", "encoding/binary."]
  dark := ["reflect.New", "reflect.NewAt", "reflect.Zero", "reflect.MakeFunc", "reflect.Copy"]
  opens f :=
    let t := if f.startsWith "(" then ((f.splitOn ").").head!.replace "(*" "").replace "(" "" else ""
    let p := if t == "" then f else t
    let dirs := p.splitOn "/"
    let pkg := String.intercalate "/" (dirs.dropLast ++ [((dirs.getLast!).splitOn ".").head!])
    s!"set {pkg}." :: if t == "" then [] else [s!"set {t}"]

/-- Where each function leads, and its open places, if only what gets outside can be called from there. -/
def linksExact (s : State) (S : Sol) (own : HashSet Name) (outsOf : Name → List Name) : HashMap String (List (String × String)) × HashMap String (List String) := Id.run do
  let fns := group (·.type) (s.units.toList.flatMap (·.impls))
  let outs := group (fun i : Impl => i.word) ((S.vals outside).flatMap fun | .inst t => fns.getD t [] | _ => [])
  let mut next : HashMap String (List (String × String)) := ∅
  let mut holes : HashMap String (List String) := ∅
  for (_, c) in calls s do
    let w := c.site.word
    let mut ts : List (String × String) := []
    let mut hs : List String := []
    let mut ran := false
    match c.callee with
    | .known f => if own.contains f then ts := [(f.text, "")] else ran := true
    | .value p => for v in S.vals p do match v with
      | .func f => if own.contains f then ts := (f.text, "") :: ts else ran := true
      | .any => hs := s!"{c.site.text} calls something that is not known" :: hs
      | .obj o _ => if o == outside then hs := s!"{c.site.text} calls a function that the library gives" :: hs else ran := true
      | _ => pure ()
    | .method p m =>
      ts := [(m.text, "")]
      for v in S.vals p do match v with
      | .inst t => for i in fns.getD t [] do if i.word == m.word then if own.contains i.fn then ts := (i.fn.text, "") :: ts else ran := true
      | .any => hs := s!"{c.site.text} calls something that is not known" :: hs
      | .obj o _ => if o == outside then ts := ((outs.getD m.word []).map fun i => (i.fn.text, "a value of a library has it")) ++ ts else ran := true
      | _ => pure ()
    if ran then
      for p in deep S outsOf ((box c).sub "[*]") do for v in S.vals p do match v with
        | .func f => ts := (f.text, "a library gets it") :: ts
        | .inst t => for i in fns.getD t [] do ts := (i.fn.text, "a library gets it") :: ts
        | .any => hs := s!"{c.site.text} gives a library something that is not known" :: hs
        | _ => pure ()
    next := next.insert w ((HashSet.ofList ts).toList ++ next.getD w [])
    unless hs.isEmpty do holes := holes.insert w (hs.eraseDups ++ holes.getD w [])
  return (next, holes)

/-- Does `a` lead to `b`? Only for the trial: reads the whole project. A call whose function is not known, and what a library gets, are marked. -/
def reach (prog root a b : String) : IO UInt32 := do
  let T : Protocol := { name := "", packages := [] }
  -- More than one reader: `go,c` and `dir,dir`. Each has its own units, and `bySymbol` joins them.
  let pipes ← ((prog.splitOn ",").zip (root.splitOn ",")).mapM fun (p, r) => start p r
  let stop := for (_, s) in pipes do s
  let only ← IO.getEnv "ONLY"
  let mut whose : List (Pipe × List String) := []
  for (p, _) in pipes do
    let .units ns ← p.send (.index []) | throw (.userError "no index")
    whose := (p, match only with | some w => ns.filter fun n => (w.splitOn ",").any (n.startsWith ·) | none => ns) :: whose
  let all := whose
  let names := whose.flatMap (·.2)
  let E : Ends := { limit := 100000
                    having := fun ws => return (← all.mapM fun (p, _) => do match ← p.send (.having ws) with | .having r => return r | _ => throw (.userError "no words")).flatten
                    read := fun us => do
                      let rs := (← all.mapM fun (p, ns) => do match ← p.send (.read (us.filter ns.contains)) with | .read r => return r | _ => throw (.userError "no units")).flatten
                      -- This question is not about texts, and a large program has thousands of them in one place.
                      return (rs ++ [bySymbol rs]).map (·.quiet) }
  let outsOf (t : HashMap Name (List Fn)) (f : Name) : List Name := (t.getD f []).flatMap fun F => F.outs.filter (·.text != "")
  let fnsOf (s : State) := HashSet.ofList (s.units.toList.flatMap fun u => u.fns.map (·.name))
  let t0 ← IO.monoMsNow
  let (_, s) ← (do modify fun s => { s with names := names, project := HashSet.ofList names }; discard <| readUnits E names : M _root_.Unit).run {}
  stop
  let t1 ← IO.monoMsNow
  let loud := a == "--links" || (← IO.getEnv "STOP").isSome
  if loud then IO.eprintln s!"read {s.units.size} units, {s.units.foldl (fun n u => n + u.steps.length) 0} steps in {t1-t0} ms"
  let exact := (← IO.getEnv "EXACT").isSome
  let lib' := (← IO.getEnv "API").isSome
  let (S, facts, net) := whole { goRules with stop := ((← IO.getEnv "STOP").bind String.toNat?).getD 1000000000, api := fun F => lib' && (F.name.word.toList.head?.any Char.isUpper) && !(F.name.unit.splitOn "/").any (· == "internal") } exact s.units
  if facts == 1 then IO.eprintln ""
  let t2 ← IO.monoMsNow
  if (← IO.getEnv "STOP").isSome then
    let mut top : Array (Nat × Nat × Nat × String) := #[]
    for i in [0:net.names.size] do
      let n := net.has[i]!.size; let e := net.to[i]!.size; let w := net.when[i]!.size
      if n * (e + w) > 200000 then top := top.push (n, e, w, net.names[i]!.text)
    IO.eprintln s!"{net.names.size} places, {net.edge.size} edges, {net.valOf.size} values, {top.size} large"
    for (n, e, w, t) in (top.insertionSort fun x y => x.1 * (x.2.1 + x.2.2.1) > y.1 * (y.2.1 + y.2.2.1)).toList.take 30 do IO.eprintln s!"{n} values, {e} out, {w} when  {t}"
  if b == "edges" && (← IO.getEnv "WHY") == some "?" then  -- which values are in the most places
    let mut n : Array Nat := Array.replicate net.valOf.size 0
    for h in net.has do for v in h do n := n.modify v (· + 1)
    for (k, v) in (n.zip net.valOf).insertionSort (fun x y => x.1 > y.1) |>.toList.take 40 do IO.println s!"{k} {(repr v).pretty 300}"
    return 0
  if b == "edges" then
    let any ← match ← IO.getEnv "WHY" with   -- another value, by a part of its text
      | none => pure (net.valIds.getD .any 0)
      | some w => pure <| (net.valOf.findIdx? fun v => (match v with | .obj o _ => o.text | .func f => f.text | .inst t => t | _ => "") == w).getD 0
    for u in s.units do for x in u.steps do if let .is d v := x then if net.valIds[v]? == some any then IO.println s!"IS\t{d.text}"
    for i in [0:net.names.size] do if net.has[i]!.contains any then
      IO.println s!"{net.names[i]!.text}\t{String.intercalate "\t" (net.to[i]!.toList.map fun j => net.names[j]!.text)}"
    return 0
  if loud then IO.eprintln s!"solved in {t2-t1} ms, {facts} facts"
  let B := s.read.tables
  let ok := exact || check T B S []
  if !ok then IO.eprintln "the check refuses it"
  let t3 ← IO.monoMsNow
  let own := fnsOf s
  let byName := group (·.name) (s.units.toList.flatMap (·.fns))
  let outs := outsOf byName
  let impls := s.units.toList.flatMap (·.impls)
  let mut next : HashMap String (List (String × String)) := ∅      -- from, to, why
  let mut holes : HashMap String (List String) := ∅
  -- What a library keeps, it can call from each later call of the same type or package.
  let keep : List (String × Name) := (calls s).flatMap fun (_, c) => match c.callee with
    | .known f => if f.text.startsWith "set " then c.args.map ((f.text.drop 4).toString, ·) else keepRows.filterMap fun (put, _, i) => if put == f.text then c.args[i]?.map (put, ·) else none
    | _ => []
  let held := keep.foldl (fun (h : HashMap String (List Name)) (k, a) => h.insert k (a :: h.getD k [])) ∅
  let into (f : String) : List Name := held.toList.flatMap fun (k, as) =>
    if f.startsWith "set " then [] else
    let gets := match keepRows.find? (·.1 == k) with | some (_, g, _) => g | none => if k.endsWith "." then [k, "*" ++ k] else [s!"(*{k}).", s!"({k})."]
    if gets.any (f.startsWith ·) then as else []
  let byType := group (·.type) impls
  let mut got : HashMap Val (List String × Bool) := ∅
  if exact then (next, holes) := linksExact s S own outs
  else for (_, c) in calls s do
    let w := c.site.word
    if let .method _ m := c.callee then next := next.insert w ((m.text, "") :: next.getD w [])
    let c := match c.callee with | .known f => if own.contains f then c else { c with args := c.args ++ into f.text } | _ => c
    let ts := targets B S c
    for t in ts do next := next.insert w ((t.text, "") :: next.getD w [])
    for t in ts do if !own.contains t && names.contains t.unit then holes := holes.insert w (s!"{c.site.text} calls {t.text}, which has no code" :: holes.getD w [])
    unless decide (Clear B S c) do holes := holes.insert w (s!"{c.site.text} calls something that is not known" :: holes.getD w [])
    if !isQuiet c && (ts.any (!own.contains ·) || !decide (Clear B S c)) then
      for x in c.args do if x.text != "" then
        -- Many arguments lead to the same objects, and the walk from there is long in a large program. So each object is asked once.
        let mut all : HashSet String := ∅
        let mut open' := false
        for v in S.vals x do
          let (fs, d) ← match got[v]? with
            | some r => pure r
            | none =>
              let mut fs : List String := []
              let mut dark := v == .any
              for p in deepFrom S outs v do for v in S.vals p do match v with
                | .func f => fs := f.text :: fs
                | .inst t => for i in byType.getD t [] do fs := i.fn.text :: fs
                | .any => dark := true
                | _ => pure ()
              match v with
                | .func f => fs := f.text :: fs
                | .inst t => for i in byType.getD t [] do fs := i.fn.text :: fs
                | _ => pure ()
              let r := ((HashSet.ofList fs).toList, dark)
              got := got.insert v r
              pure r
          all := all.insertMany fs
          open' := open' || d
        let fs := all.toList
        next := next.insert w (fs.map (·, "a library gets it") ++ next.getD w [])
        if open' then holes := holes.insert w (s!"{c.site.text} gives a library something that is not known" :: holes.getD w [])
  let all := s.units.toList.flatMap fun u => u.fns.map (·.name.text)
  let abs := ((calls s).filterMap fun (_, c) => match c.callee with | .method _ m => some m.text | _ => none).eraseDups
  let bare (s : String) := String.join ((s.splitOn "[").zipIdx.map fun (p, i) => if i == 0 then p else String.intercalate "]" ((p.splitOn "]").drop 1))
  let typed := s.units.toList.flatMap fun u => u.decls.map fun d => (d.shown, d.name.text)
  let shown (n : String) := typed.filterMap fun (s, t) =>
    let s := (s.takeWhile (· != '@')).copy
    if s == n || s.endsWith s!".{n}" || s.endsWith s!"/{n}" then some t else none
  let named (n : String) := if !(shown n).isEmpty then shown n else (all ++ abs).filter fun t => t == n || t.endsWith s!".{n}" || t.endsWith s!"/{n}" || ((bare t).replace "(*" "" |>.replace "(" "" |>.replace ")" "").endsWith s!".{n}"
  if let some w := ← IO.getEnv "SHOW" then
    for u in s.units do for x in u.steps do if ((repr x).pretty 100000).contains w then IO.println ((repr x).pretty 100000)
    for i in [0:net.names.size] do if net.names[i]!.text.contains w then IO.println s!"{net.names[i]!.text} = {(net.has[i]!.toList.map fun v => (repr net.valOf[v]!).pretty 100000)}"
  if a == "--links" then
    IO.eprintln s!"{s.units.size} units, {s.units.foldl (fun n u => n + u.steps.length) 0} steps, {all.length} functions, {holes.size} with an open place, {facts} facts, read {t1-t0} ms, solve {t2-t1} ms, check {t3-t2} ms: {ok}"
    for (f, ts) in next.toList do for (t, w) in ts.eraseDups do IO.println s!"{f}\t{t}\t{w}"
    for (f, hs) in holes.toList do for h in hs.eraseDups do IO.println s!"{f}\t?\t{h}"
    return 0
  let as := named a
  let bs := named b
  if as.isEmpty || (bs.isEmpty && b != "*") then IO.println s!"NAME {a} {as.length} {b} {bs.length}"; return 2
  let mut seen : HashSet String := HashSet.ofList as
  -- The language calls each init before main.
  let inits := if a == "main" then all.filter fun t => (t.splitOn ".init").length > 1 else []
  seen := seen.insertMany inits
  let mut todo := as ++ inits
  let mut hs : List String := ((calls s).filterMap fun (_, c) => c.callee.static.bind fun f => if wild.contains f then some s!"{c.site.text} calls {f}, which can change each value" else none).take 1
  for _ in [0:100000] do
    match todo with
    | [] => break
    | x :: r =>
      todo := r
      hs := holes.getD x [] ++ hs
      for (y, _) in next.getD x [] do unless seen.contains y do
        seen := seen.insert y; todo := y :: todo
  if b == "*" then
    for x in (all.filter seen.contains).eraseDups do IO.println x
    IO.println s!"{hs.eraseDups.length} holes, check {ok}"
    let vs := (calls s).filterMap fun (_, c) => match c.callee with | .value _ => some (c.site.text, (targets B S c).length, decide (Clear B S c)) | _ => none
    IO.println s!"{vs.length} calls of a value, {(vs.filter (!·.2.2)).length} open, targets: {(vs.map (·.2.1)).mergeSort}"
    if (← IO.getEnv "IR_EDGES").isSome then for (x, ys) in next do for (y, _) in ys.eraseDups do IO.println s!"EDGE {x} {y}"
    for h in hs.eraseDups.take 12 do IO.println s!"  {h}"
    return 0
  let yes := bs.any seen.contains
  IO.println s!"{if yes then "YES" else if hs.isEmpty then "NO" else "OPEN"} check {ok} {if yes then "" else (hs.eraseDups.take 2).toString}"
  return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["schema"] => IO.print Sch.goFile; return 0
  | ["reach", prog, root, a, b] => reach prog root a b
  | "who" :: prog :: root :: word :: flags =>
    let t0 ← IO.monoMsNow
    let T := if flags.contains "--http" then http else grpc
    let (pipe, stop) ← start prog root
    let .units names ← pipe.send (.index T.packages) | throw (.userError "no index")
    let E : Ends := {
      limit := if flags.contains "--all" then 1000000 else 60
      having := fun ws => do
        if flags.contains "--trace" then IO.eprintln s!"T having {" ".intercalate ws}"
        match ← pipe.send (.having ws) with
        | .having r => return r
        | _ => throw (.userError "no words")
      read := fun us => do
        if flags.contains "--trace" then IO.eprintln s!"T read {" ".intercalate us}"
        match ← pipe.send (.read us) with
        | .read r => return r.map (·.grow grpcModels)
        | _ => throw (.userError "no units") }
    -- The implementation of each handler, and who calls the function that sends.
    let hit (op : String) : Bool := (op.splitOn "/").getLast? == some word || op == word
    let more : M _root_.Unit := do
      let s ← get
      let hs := HashSet.ofList <| (served T s).filterMap fun x => if hit x.op then some x.handler.text else none
      let ss := HashSet.ofList <| (sent T s).filterMap fun x => if x.op.any hit then some x.fn else none
      let stubs := s.units.toList.flatMap fun u => u.fns.filter fun f => ss.contains f.name.text
      let words := HashSet.ofList (stubs.map (·.name.word))
      for (ks, c, a) in around T s word do
        want a
        for v in ← has a do if let .obj o _ := v then for k in ks do want (o.sub k)
      for (_, c) in calls s do
        if let .method p m := c.callee then
          if m.word == word && c.site.text == "" then want p   -- a struct that hands the call to its field
          if hs.contains c.site.word || words.contains m.word then want p
    let run : M _root_.Unit := do
      modify fun s => { s with names := names, project := HashSet.ofList names }
      if flags.contains "--whole" then discard <| readUnits E names
      askWords E (T.words.map (·.2)).eraseDups
      discard <| readUnits E ((← get).having.toList.flatMap (·.2))
      solve T E more
      -- The users of the stubs: units with the word of the function.
      let s ← get
      let ss := HashSet.ofList <| (sent T s).filterMap fun x => if x.op.any hit then some x.fn else none
      let ws := (s.units.toList.flatMap fun u => u.fns.filterMap fun f => if ss.contains f.name.text then some f.name.word else none).eraseDups
      askWords E ws
      if ← readUnits E (ws.flatMap fun w => s.having.getD w [] ++ []) then pure ()
      let s ← get
      if ← readUnits E (ws.flatMap fun w => s.having.getD w []) then solve T E more else solve T E more
    let (_, s) ← run.run {}
    stop
    let t1 ← IO.monoMsNow
    let B := s.read.tables
    let ok := check T B s.sol s.need.toList
    let t2 ← IO.monoMsNow
    let S := s.sol
    let sv := (served T s).filter (hit ·.op)
    let se := sent T s
    let ops := (sv.map (·.op) ++ se.filterMap fun x => x.op.filter hit).eraseDups
    if flags.contains "--break" then
      -- Takes one value away, each time another one. The check has to see it.
      let ps := s.need.toArray.filter fun p => !(S.vals p).isEmpty && Val.any ∉ S.vals p
      let mut caught := 0
      let mut n := 0
      for i in [0:200] do
        let p := ps[i * 7919 % ps.size]!
        let bad : Sol := { S with vals := fun q => if q == p then (S.vals q).drop 1 else S.vals q }
        n := n + 1
        unless check T B bad s.need.toList do caught := caught + 1
      IO.eprintln s!"took away one value {n} times: refused {caught}"
    let mut holes : List String := []
    if flags.contains "--http" then
      let mut ls : List String := []
      for (o, f, c) in servedOne T s do match o, f with
        | some o, some f => if hit o || word == "all" then ls := s!"{o}  {short f.text}  {(B.fns f).head?.map (·.line) |>.getD "?"}   by {c.site.text}" :: ls
        | _, _ => holes := s!"{c.site.text}  {o.getD "?"}  {(f.map (short ·.text)).getD "a handler that is not known"}" :: holes
      for l in ls.eraseDups.mergeSort do IO.println l
    for op in ops do
      IO.println op
      for x in sv do if x.op == op then
        for (_, c) in calls s do if c.site.word == x.handler.text then
          if let .method p m := c.callee then if some m.word == (op.splitOn "/").getLast? then
            if decide (Clear B S c) then
              for f in end' B S (calls s) 5 (targets B S c).eraseDups do
                let at' := (B.fns f).head?.map (·.line) |>.getD "not in this project"
                IO.println s!"  served by  {short f.text}  {at'}"
            else holes := s!"{c.site.text}  which server answers {op}" :: holes
      for fn in (se.filterMap fun x => if x.op == some op then some x.fn else none).eraseDups do
        let fs := s.units.toList.flatMap fun u => u.fns.filter (·.name.text == fn)
        for f in fs do
          let mut lines : List String := []
          for (_, c) in calls s do
            match c.callee with
            | .known g => if g == f.name then lines := s!"{c.site.text}  {short c.site.word}" :: lines
            | .method _ m =>
              if m.word == f.name.word && c.site.text != "" then
                if f.name ∈ targets B S c then lines := s!"{c.site.text}  {short c.site.word}" :: lines
                else if !decide (Clear B S c) && m.unit == f.name.unit then lines := s!"{c.site.text}  {short c.site.word}   can be" :: lines
            | _ => pure ()
          for l in lines.eraseDups.mergeSort do IO.println s!"  sent from  {l}"
          if lines.isEmpty then IO.println s!"  sent from  nowhere, only {short fn} in the generated client does"
    let mut rs : List String := []
    for (ks, c, a) in around T s word do
      if Open S a then holes := s!"{c.site.text}  what runs around it: the {if T.sends.any (c.callee.static == some ·.callee) then "connection" else "server"} is not known" :: holes
      for (o, _) in objs S a do for k in ks do
        for v in S.vals (o.sub k) do match v with
          | .func f => rs := s!"  around     {short f.text}  {(B.fns f).head?.map (·.line) |>.getD "?"}   {k}" :: rs
          | .inst t => rs := s!"  around     {short t}   {k}" :: rs
          | .any => holes := s!"{c.site.text}  what runs around it: {k}" :: holes
          | _ => pure ()
    for l in rs.eraseDups.mergeSort do IO.println l
    for x in se do if x.op.isNone then holes := s!"{x.call.site.text}  {short x.fn} sends an operation that is not known" :: holes
    if s.loose then holes := "a table of a server is made at run time" :: holes
    if ops.isEmpty && !flags.contains "--http" then IO.println s!"no operation {word} is sent or served"
    if holes.isEmpty && ok then IO.println "missing: none"
    else
      IO.println s!"missing: can be, {holes.eraseDups.length} places"
      for h in holes.eraseDups.take 5 do IO.println s!"  ? {h}"
    unless ok do IO.println "the check FAILED: this answer is not proved"
    if flags.contains "--trace" then IO.eprintln s!"T index {" ".intercalate names}"
    if flags.contains "--why" then
      for u in s.units do for x in u.steps do match x with
        | .is d v => if s.need.contains d then IO.eprintln s!"{d.text}  :=  {repr v |>.pretty 300}"
        | .copy d a => if s.need.contains d then IO.eprintln s!"{d.text}  <-  {a.text}   {if Val.any ∈ S.vals a then "ANY" else ""}"
        | _ => pure ()
      for p in s.need do if Val.any ∈ S.vals p then IO.eprintln s!"ANY {p.text}"
    if flags.contains "--stats" then
      let steps := s.units.foldl (fun n u => n + u.steps.length) 0
      IO.eprintln s!"read {s.units.size} of {names.length} units, {steps} steps, {s.need.size} places needed, {s.given.size} given up, {s.asked} requests, {s.rounds} rounds; {t1 - t0} ms, check {t2 - t1} ms: {ok}"
      if flags.contains "--units" then for u in s.units do IO.eprintln s!"  {u.name} {u.steps.length}"
    return if holes.isEmpty && ok then 0 else 3
  | _ => IO.eprintln "usage: mitos-ir who <reader> <project> <operation> [--stats] [--all]"; return 2
