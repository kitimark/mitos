module

import Ir.Symbol
import Ir.Shared
import Ir.Solved
import Ir.Fast
import Ir.Found
import Ir.Go
import Ir.Rows.All
import Ir.Rows.Rules

/-! # The program of the trial -/

open Ir Std
open Cli.Codec (encode decode writeNat)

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

def calls (s : State) : List (Ir.Unit × Call) := s.units.toList.flatMap fun u => u.steps.filterMap fun | .call c => some (u, c) | _ => none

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

/-- Does `a` lead to `b`? Only for the trial: reads the whole project. A call whose function is not known, and what a library gets, are marked. -/
def reach (prog root a b : String) : IO UInt32 := do
  let T : Protocol := { name := "", packages := [] }
  -- More than one reader: `go,c` and `dir,dir`. Each has its own units, and `bySymbol` joins them.
  let pipes ← ((prog.splitOn ",").zip (root.splitOn ",")).mapM fun (p, r) => start p r
  let stop := for (_, s) in pipes do s
  let only ← IO.getEnv "ONLY"
  let mut whose : List (Pipe × List String) := []
  for (p, _) in pipes do
    let .units ns _ ← p.send (.index []) | throw (.userError "no index")
    whose := (p, match only with | some w => ns.filter fun n => (w.splitOn ",").any (n.startsWith ·) | none => ns.filter (!·.endsWith " [test]")) :: whose
  let all := whose
  let names := whose.flatMap (·.2)
  let noRows := (← IO.getEnv "NOROWS").isSome
  let E : Ends := { limit := 100000
                    having := fun ws => return (← all.mapM fun (p, _) => do match ← p.send (.having ws) with | .having r => return r | _ => throw (.userError "no words")).flatten
                    read := fun us => do
                      let rs := (← all.mapM fun (p, ns) => do match ← p.send (.read (us.filter ns.contains)) with | .read r => return r | _ => throw (.userError "no units")).flatten
                      -- This question is not about texts, and a large program has thousands of them in one place.
                      let own := HashSet.ofList names
                      if (← IO.getEnv "ROWSTAT").isSome then
                        let mut n : HashMap Name (Nat × Ir.Unit × Call) := ∅
                        for u in rs do for s in u.steps do if let .call c := s then
                          let k := match c.callee with | .known f => f | .method _ m => m | .value _ => default
                          let (m, _, _) := n.getD k (0, u, c); n := n.insert k (m + 1, u, c)
                        for (k, m, u, c) in n.toList do
                          let g := (Rows.grown [{ u with steps := [.call c], fns := [], decls := [], refs := [], impls := [] }] own.contains).foldl (fun n u => n + u.steps.length) 0
                          IO.println s!"{m}\t{g}\t{m*g}\t{k.unit}\t{k.text}"
                        IO.Process.exit 0
                      let rs := if noRows then rs else Rows.grown rs own.contains
                      return (rs ++ [bySymbol rs]).map (·.quiet.shared) }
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
  let rules : Only.Rules := Rows.Rules.of (s.units.toList.map (·.name))
  let us := (s.units.toList).map (·.quiet)
  let used := HashSet.ofList (us.flatMap fun u => u.impls.map (·.fn) ++ u.steps.filterMap fun | .call { callee := .known f, .. } | .is _ (.func f) => some f | _ => none)
  let rules := if lib' then { rules with api := fun F => !used.contains F.name } else rules
  let code := Only.Code.of us
  let stop := ((← IO.getEnv "STOP").bind String.toNat?).getD 1000000000
  let (X, n) := if exact then Only.solved rules code us stop else default
  let (S, facts, net) := if exact then ({ vals := fun _ => [], need := fun _ => true, loose := false }, n, {}) else whole {} false s.units
  if facts == 1 then IO.eprintln ""
  let t2 ← IO.monoMsNow
  if exact && (← IO.getEnv "STOP").isSome then
    let mut by' : HashMap String (Nat × Nat × Nat) := ∅
    let mut top : Array (Nat × Nat × Nat × String) := #[]
    let inv := X.place.fold (fun (m : HashMap Nat Name) p i => m.insert i p) ∅
    let tag : Only.Act → String
      | .load .. => "load" | .store .. => "store" | .call .. => "call" | .away .. => "away" | .lent .. => "lent" | .out => "out" | .ran .. => "ran"
      | .fill .. => "fill" | .first => "first" | .look .. => "look" | .gain .. => "gain" | .into .. => "into"
    for i in [0:X.vals.size] do
      let n := X.vals[i]!.size; let w := X.acts[i]!.list; let e := X.to[i]!.size
      if n == 0 && e == 0 then continue
      for k in w do let t := "act " ++ tag X.act[k]!; let (a, b, c) := by'.getD t (0, 0, 0); by' := by'.insert t (a + 1, b + n, c)
      let t := ((inv[i]?).getD default).text
      let kind := if t.endsWith "if full" then "if full" else if t.endsWith "box[*]" then "box" else if (t.splitOn " put ").length > 1 then "put" else if t.startsWith "inside " then "inside" else if t.endsWith "]" then "elements" else "place"
      let (a, b, c) := by'.getD kind (0, 0, 0); by' := by'.insert kind (a + 1, b + n, c + n * e)
      if n * (w.length + e) > 2000 then top := top.push (n, w.length, e, t)
    for (t, a, b, c) in by'.toList do IO.eprintln s!"{t}: {a}, {b} values, {c} along edges"
    if (← IO.getEnv "NAMES").isSome then
      for (q, i) in X.place.toList do IO.println s!"{X.vals[i]!.size}\t{X.acts[i]!.size}\t{X.to[i]!.size}\t{q.text}"
      return 0
    IO.eprintln s!"{X.place.size} names, {inv.size} places, {X.val.size} values, {X.goes.size} ways, {X.vals.foldl (· + ·.size) 0} values at places"
    for (n, w, e, t) in (top.qsort fun x y => x.1 * (x.2.1 + x.2.2.1) > y.1 * (y.2.1 + y.2.2.1)).toList.take 25 do IO.eprintln s!"{n} values, {w} acts, {e} out  {t}"
    let big := (List.range X.vals.size).foldl (fun b i => if (((inv[i]?).getD default).text.endsWith "box[*]") && X.vals[i]!.size > X.vals[b]!.size then i else b) 0
    let what := X.vals[big]!.list.take 60 |>.map fun v => (repr X.val[v]!).pretty 100000
    IO.eprintln s!"the largest box: {((inv[big]?).getD default).text}\n  {String.intercalate "\n  " what}"
    return 0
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
  let ok := if exact then Only.closed rules code X us else check T B S []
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
  if exact then
    for (a, b, w) in X.goes do
      if b == "?" then holes := holes.insert a (w :: holes.getD a []) else next := next.insert a ((b, w) :: next.getD a [])
    -- Here nobody joins the operations of a protocol, so each place that sends one is open. `mitos-rows ask` joins them.
    for (_, c) in calls s do if let .known f := c.callee then
      if f.unit == Rows.factUnit && f.word.startsWith "sends " && c.site.unit != Rows.factUnit then holes := holes.insert c.site.word (s!"{c.site.text} {f.word}, and this question does not join that" :: holes.getD c.site.word [])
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
  let named (n : String) := if let [base, more] := n.splitOn "(of " then (all ++ abs).filter fun t => (shown base).any (· ++ "(of " ++ more == t) else
    (if !(shown n).isEmpty then shown n else (all ++ abs).filter fun t => t == n || t.endsWith s!".{n}" || t.endsWith s!"/{n}" || ((bare t).replace "(*" "" |>.replace "(" "" |>.replace ")" "").endsWith s!".{n}") |> fun ts => ts ++ abs.filter fun t => t.contains "(of " && ts.contains (t.splitOn "(of ").head!
  if (← IO.getEnv "ANY").isSome then -- where what is not known begins, and how far each of these gets
    let some any := X.valId[Val.any]? | return 0
    let has (i : Nat) := (Only.at' X.vals i).has any
    let inv := X.place.fold (fun (m : HashMap Nat Name) p i => m.insert i p) ∅
    let mut back : Array Nat := .replicate X.vals.size 0
    for i in [0:X.to.size] do if has i then for j in X.to[i]!.list do if has j then back := back.modify j (· + 1)
    IO.println s!"{((List.range X.vals.size).filter has).length} places of {X.vals.size}"
    let why := HashMap.ofList (us.flatMap fun u => u.steps.filterMap fun | .dark d w => (X.place[d]?).map (·, s!"{d.text}: {w}") | _ => none)
    let mut rows : Array (Nat × String) := #[]
    for i in [0:X.vals.size] do if has i && (back[i]! == 0 || why.contains i) then
      let mut seen : HashSet Nat := {i}
      let mut todo := [i]
      repeat
        let p :: r := todo | break
        todo := r
        for q in X.to[p]!.list do unless seen.contains q do seen := seen.insert q; todo := q :: todo
      rows := rows.push (seen.size, (why[i]?).getD s!"{((inv[i]?).getD default).text}: no step says it")
    for (n, t) in (rows.qsort fun a b => a.1 > b.1).toList.take 40 do IO.println s!"{n}  {t}"
    return 0
  if let some w := ← IO.getEnv "SHOW" then
    if exact then
      for (n, i) in X.place.toList do if (w.splitOn ";").contains n.text then
        IO.println s!"{n.text} = {String.intercalate "\n  " ((Only.at' X.vals i).list.map fun v => (repr X.val[v]!).pretty 100000)}"
      return 0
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
  | _ => IO.eprintln "usage: mitos-ir reach <reader> <project> <a> <b>"; return 2
