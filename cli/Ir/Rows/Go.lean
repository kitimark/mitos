module

public import Ir.Rows.Basic

public section

/-!
# What the library of Go does

Argument 0 of a method is its receiver. A list, a map and a channel have all that is in them at `[*]`. All that begins with a space is the library's own.
-/

namespace Ir.Rows.Go
open Ir.Rows

instance : Coe Own At := ⟨.own⟩
abbrev a (i : Nat) : At := .arg i
abbrev l (s : String) : Own := .its s
abbrev v (s : String) : At := .own (.its s)
abbrev out (i : Nat := 0) : Own := .out i
abbrev no : At := v "nothing"
abbrev p (f : String) (i : Nat) : At := .own (.par f i)
def at' (d : Own) (x : At) (path : String) : Do := .load d x (.fix path)
def to (x : At) (path : String) (s : At) : Do := .store x (.fix path) s
def run (f : At) (args : List At := []) (outs : List Own := []) : Do := .call f args outs

/-- `f`: a function with its package, `sort.Slice`, or a method, `(*sync.Once).Do`. -/
def row (f : String) (body : List Do) (made : List Made := []) (results : Nat := 1) : Row :=
  { callee := f, word := (((f.splitOn ".").getLast!).splitOn "[").head!, body, made, results }
def rows (pkg : String) (names : List String) (body : List Do) (made : List Made := []) : List Row := names.map fun n => row s!"{pkg}.{n}" body made

/-- A new list with these in it. -/
def list (d : Own) (xs : List At) : List Do := .make d s!"list {repr d}" :: xs.map (to d "[*]")
def each (d : String) (x : At) : Do := at' (l d) x "[*]"

/-! ### sync and sync/atomic -/

def atomic : List Row :=
  let T (t : String) : List Row :=
    let M (m : String) := row s!"(*sync/atomic.{t}).{m}"
    [M "Store" [to (a 0) " value" (a 1)], M "Load" [at' out (a 0) " value"], M "Swap" [to (a 0) " value" (a 1), at' out (a 0) " value"], M "CompareAndSwap" [to (a 0) " value" (a 2)]]
  T "Pointer[T]" ++ T "Value" ++
  -- The pointer itself is the place, so what is there has no name of its own.
  [row "sync/atomic.StorePointer" [to (a 0) "" (a 1)], row "sync/atomic.LoadPointer" [at' out (a 0) ""], row "sync/atomic.SwapPointer" [to (a 0) "" (a 1), at' out (a 0) ""],
   row "sync/atomic.CompareAndSwapPointer" [to (a 0) "" (a 2)]]

def sync : List Row :=
  let M (t : String) (ms : List String) (b : List Do) := ms.map fun m => row s!"(*sync.{t}).{m}" b
  let key : Part := .key " value" (a 1)
  M "Once" ["Do"] [run (a 1)] ++ M "WaitGroup" ["Go"] [run (a 1)] ++ M "WaitGroup" ["Add", "Done", "Wait"] [] ++ M "Mutex" ["Lock", "Unlock", "TryLock"] [] ++
  -- It gives what somebody put into it, or what its own `New` makes. The reader says what is in that field of each pool (`laid` in readers/go/place.go).
  M "Pool" ["Put"] [to (a 0) " value" (a 1)] ++ M "Pool" ["Get"] [at' out (a 0) " value", at' (l "new") (a 0) ".sync.Pool.New", run (v "new") [] [out]] ++
  M "RWMutex" ["Lock", "Unlock", "RLock", "RUnlock", "TryLock", "TryRLock"] [] ++ M "Cond" ["Wait", "Signal", "Broadcast"] [] ++
  [row "sync.OnceFunc" [.give out "once"] [{ name := "once", params := 0, outs := 0, body := [run (a 0)] }],
   row "sync.OnceValue" [.give out "once"] [{ name := "once", params := 0, body := [run (a 0) [] [.res "once" 0]] }],
   row "sync.OnceValues" [.give out "once"] [{ name := "once", params := 0, outs := 2, body := [run (a 0) [] [.res "once" 0, .res "once" 1]] }]] ++
  M "Map" ["Store"] [.store (a 0) key (a 2), to (a 0) " key" (a 1)] ++ M "Map" ["Load", "LoadAndDelete"] [.load out (a 0) key] ++
  M "Map" ["LoadOrStore", "Swap"] [.store (a 0) key (a 2), to (a 0) " key" (a 1), .load out (a 0) key] ++ M "Map" ["CompareAndSwap"] [.store (a 0) key (a 3)] ++
  M "Map" ["Delete", "CompareAndDelete", "Clear"] [] ++ M "Map" ["Range"] [at' (l "k") (a 0) " key", at' (l "x") (a 0) " value*", run (a 1) [v "k", v "x"]]

/-! ### Lists and maps -/

/-- Two elements of a list, for a function that compares them. -/
def compares (f : At) (x : At) : List Do := [each "e" x, run f [v "e", v "e"]]
/-- `func(yield func(T) bool)`: a walk through what is at `x`. `k` is for two values at once. -/
def walk (two : Bool) (x : At) : Made := { name := "walk", params := 1, outs := 0, body := [run (p "walk" 0) (if two then [x, x] else [x])] }
/-- What a walk gives comes to `d`. -/
def taken (name : String) (d : Own) : Made := { name, params := 2, body := [.put d (p name 0), .put d (p name 1)] }

def S (names : List String) (body : List Do) (made : List Made := []) : List Row := rows "slices" names body made
def C (names : List String) (body : List Do) (made : List Made := []) : List Row := rows "context" names body made

def lists : List Row :=
  let less (f : String) (data : At) : List Do := f.splitOn " " |>.map fun m => .method data m [data, no, no] []
  rows "sort" ["Slice", "SliceStable", "SliceIsSorted", "Search"] [run (a 1)] ++ rows "sort" ["Find"] [run (a 1)] ++
  rows "sort" ["Sort", "Stable", "IsSorted"] (less "Len Less Swap" (a 0)) ++ rows "sort" ["Reverse"] [.put out (a 0)] ++
  rows "sort" ["Strings", "Ints", "Float64s", "StringsAreSorted", "IntsAreSorted", "Float64sAreSorted", "SearchStrings", "SearchInts", "SearchFloat64s"] [] ++
  S ["SortFunc", "SortStableFunc", "IsSortedFunc"] (compares (a 1) (a 0)) ++ S ["MinFunc", "MaxFunc"] (compares (a 1) (a 0) ++ [.put out (v "e")]) ++
  S ["BinarySearchFunc"] [each "e" (a 0), run (a 2) [v "e", a 1]] ++ S ["IndexFunc", "ContainsFunc"] [each "e" (a 0), run (a 1) [v "e"]] ++
  S ["DeleteFunc"] [each "e" (a 0), run (a 1) [v "e"], .put out (a 0)] ++ S ["CompactFunc"] (compares (a 1) (a 0) ++ [.put out (a 0)]) ++
  S ["EqualFunc", "CompareFunc"] [each "x" (a 0), each "y" (a 1), run (a 2) [v "x", v "y"]] ++
  S ["Clone", "Compact", "Clip", "Grow", "Delete"] [.put out (a 0)] ++ S ["Concat"] ([each "l" (a 0), each "e" (v "l")] ++ list out [v "e"]) ++ S ["Insert", "Replace", "Repeat"] ([each "e" (.from 0)] ++ list out [v "e"] ++ [.put out (a 0)]) ++
  S ["Sort", "Reverse", "Contains", "Index", "Equal", "Compare", "IsSorted", "BinarySearch"] [] ++ S ["Min", "Max"] [each "e" (a 0), .put out (v "e")] ++
  (S ["Values", "All", "Backward"] [each "e" (a 0), .give out "walk"] [walk true (v "e")]) ++
  (S ["Collect"] (list out [v "e"] ++ [.give (l "take") "take", run (a 0) [v "take"]]) [taken "take" (l "e")]) ++
  (S ["Sorted"] (list out [v "e"] ++ [.give (l "take") "take", run (a 0) [v "take"]]) [taken "take" (l "e")]) ++
  (S ["SortedFunc", "SortedStableFunc"] (list out [v "e"] ++ [.give (l "take") "take", run (a 0) [v "take"], run (a 1) [v "e", v "e"]]) [taken "take" (l "e")]) ++
  (S ["AppendSeq"] (list out [v "e"] ++ [.put out (a 0), .give (l "take") "take", run (a 1) [v "take"]]) [taken "take" (l "e")]) ++
  (S ["Chunk"] ([each "e" (a 0)] ++ list (l "some") [v "e"] ++ [.give out "walk"]) [walk false (v "some")]) ++
  rows "maps" ["Keys", "Values", "All"] [each "e" (a 0), .give out "walk"] [walk true (v "e")] ++
  rows "maps" ["Collect"] (list out [v "e"] ++ [.give (l "take") "take", run (a 0) [v "take"]]) [taken "take" (l "e")] ++
  rows "maps" ["Insert"] [to (a 0) "[*]" (v "e"), .give (l "take") "take", run (a 1) [v "take"]] [taken "take" (l "e")] ++
  rows "maps" ["Clone"] [.put out (a 0)] ++ rows "maps" ["Copy"] [each "e" (a 1), to (a 0) "[*]" (v "e")] ++ rows "maps" ["DeleteFunc"] [each "e" (a 0), run (a 1) [v "e", v "e"]] ++
  rows "maps" ["EqualFunc"] [each "x" (a 0), each "y" (a 1), run (a 2) [v "x", v "y"]] ++ rows "maps" ["Equal"] [] ++
  [row "iter.Pull" [.give (l "take") "take", run (a 0) [v "take"], .give out "next", .give (out 1) "stop"]
    [taken "take" (l "e"), { name := "next", params := 0, outs := 2, body := [.put (.res "next" 0) (v "e")] }, { name := "stop", params := 0, outs := 0, body := [] }] 2,
   row "iter.Pull2" [.give (l "take") "take", run (a 0) [v "take"], .give out "next", .give (out 1) "stop"]
    [taken "take" (l "e"), { name := "next", params := 0, outs := 3, body := [.put (.res "next" 0) (v "e"), .put (.res "next" 1) (v "e")] }, { name := "stop", params := 0, outs := 0, body := [] }] 2] ++
  ["strings.Map"].map (fun f => row f [run (a 0), .words out ["", ""]]) ++
  rows "strings" ["IndexFunc", "LastIndexFunc", "ContainsFunc"] [run (a 1)] ++ rows "strings" ["TrimFunc", "TrimLeftFunc", "TrimRightFunc"] [run (a 1), .words out ["", ""]] ++
  rows "strings" ["FieldsFunc"] ([run (a 1), .words (l "e") ["", ""]] ++ list out [v "e"])

/-! ### Time and context -/

/-- A context stands for the one that it is made from too. The functions that wait for its end run when somebody ends it. -/
def context : List Row :=
  let under : List Do := ["Value", "Done", "Err", "Deadline"].map (fun m => .method (a 0) m [a 0, no] []) ++ [.make (l "made") "context", .put out (a 0), .put out (v "made"), to out " parent" (a 0)]
  -- Who ends it runs what waits for this one. What a library keeps at the context that it gave is its own.
  let ends : Made := { name := "cancel", params := 1, outs := 0, body := [at' (l "f") (v "made") " after", run (v "f")] }
  let withEnd := ["WithCancel", "WithTimeout", "WithDeadline", "WithCancelCause", "WithTimeoutCause", "WithDeadlineCause"]
  withEnd.map (fun f => row s!"context.{f}" (under ++ [.give (out 1) "cancel"]) [ends] 2) ++
  C ["WithValue"] (under ++ [.store out (.key " value" (a 1)) (a 2)]) ++
  -- A context of the project has its own `Value`, and that one runs too.
  [{ row "(context.Context).Value" [at' (l "up") (a 0) " parent", at' (l "up") (v "up") " parent", .load out (a 0) (.key " value" (a 1)), .load out (v "up") (.key " value" (a 1))] with more := true }] ++
  C ["AfterFunc"] [at' (l "up") (a 0) " parent", at' (l "up") (v "up") " parent", to (a 0) " after" (a 1), to (v "up") " after" (a 1), run (a 1), .give out "stop"] [{ name := "stop", params := 0, outs := 0, body := [] }] ++
  C ["WithoutCancel"] under ++ [row "time.AfterFunc" [run (a 1), .make out "timer"]] ++
  ["Stop", "Reset"].map (fun m => row s!"(*time.Timer).{m}" []) ++ rows "time" ["Sleep"] []

/-- And what is in these values: the elements, and what reflection finds in a field. -/
def deep (x : Own) : List Do := [at' x (.own x) " found"]
/-- What `fmt` runs to write these values. -/
def written (x : At) : List Do := ["Error", "String", "GoString"].map (fun m => .method x m [x] []) ++ [.foreign (l "state"), .method x "Format" [x, v "state", v "state"] []]

/-- **Reflection: what surely can be there.** A `reflect.Value` is the value itself, and so is a type. Each call stays (`more`), so what nobody knows of it is an open place as before.
These rows only find more: a field that `Set` fills, a function of `MakeFunc`, and a value that `New` makes of a type that the code names. -/
def reflected : List Row :=
  let R (n : String) (body : List Do) (made : List Made := []) : Row := { row n body made with more := true }
  let V (n : String) := "(reflect.Value)." ++ n
  let same := [.put out (a 0)]
  ["reflect.ValueOf", "reflect.TypeOf", "reflect.New", "reflect.Indirect", V "Interface", V "Addr", V "Convert", V "Type", "(reflect.Type).Elem"].map (fun n => R n same) ++
  ["Elem", "Field", "FieldByName", "FieldByIndex", "Index", "MapIndex"].map (fun n => R (V n) (same ++ [at' out (a 0) " found"])) ++
  -- It is not known which part this is, so it is each one.
  [R (V "Set") [to (a 0) "" (a 1), to (a 0) " fields" (a 1)],
   R "reflect.MakeFunc" [.give out "made"] [{ name := "made", params := 0, outs := 1, body := [.foreign (l "given"), run (a 1) [v "given"]] }]]

/-- `fmt` writes these values, and what reflection finds in them. It asks for no other method, so a `Close` of a value that is printed does not run. `Errorf` has no row: its
error keeps what it got. Whether a method runs is up to `fmt` and the format, so the steps are in a function
with the name of a box (`Program.isLib`): an answer says "only if a library runs what it was given", and what is not known behind it is no doubt about the code. -/
def printed : List Row :=
  let P (n : String) (i : Nat) (results : Nat) (to' : List Do := []) : Row :=
    { row ("fmt." ++ n) (each "value" (a i) :: deep (l "value") ++ [.give (l "writes") "writes box", run (v "writes") [] []])
        [{ name := "writes box", params := 0, outs := 0, body := to' ++ written (v "value") }] with results }
  let out' : List Do := [.foreign (l "text"), .method (a 0) "Write" [a 0, v "text"] []]
  [P "Print" 0 2, P "Println" 0 2, P "Printf" 1 2, P "Sprint" 0 1, P "Sprintln" 0 1, P "Sprintf" 1 1, P "Fprint" 1 2 out', P "Fprintln" 1 2 out', P "Fprintf" 2 2 out']

/-- hclog: a logger writes its values to what its options say. A logger of the project gets the call itself (`more`). -/
def hclog : List Row :=
  let P := "github.com/hashicorp/go-hclog."
  let L (n : String) (body : List Do) (made : List Made := []) : Row := { row s!"({P}Logger).{n}" body made with more := true }
  let own := ["output", "exclude", "time", "sub"]
  let fields := [("output", "Output"), ("exclude", "Exclude"), ("time", "TimeFn"), ("sub", "SubloggerHook")]
  let log (first : Nat) : List Do := [each "e" (a first), at' (l "value") (a 0) " value"] ++ deep (l "e") ++ deep (l "value") ++ written (v "e") ++ written (v "value") ++
    [.foreign (l "lib"), at' (l "output") (a 0) " output", .method (v "output") "Write" [v "output", v "lib"] [], at' (l "exclude") (a 0) " exclude", run (v "exclude") [v "lib", v "lib", a first], at' (l "time") (a 0) " time", run (v "time")]
  let below (more : List Do) : List Do := [.make out "logger"] ++ own.flatMap (fun f => [at' (l f) (a 0) s!" {f}", to out s!" {f}" (v f)]) ++ [at' (l "value") (a 0) " value", to out " value" (v "value")] ++ more ++ [run (v "sub") [out] [out]]
  ["New", "NewInterceptLogger"].map (fun n => row (P ++ n) (.make out "logger" :: fields.flatMap fun (f, g) => [at' (l f) (a 0) s!".{P}LoggerOptions.{g}", to out s!" {f}" (v f)])) ++
  ["NewNullLogger", "Default", "L"].map (fun n => row (P ++ n) [.make out "logger"]) ++
  ["Trace", "Debug", "Info", "Warn", "Error"].map (fun n => L n (log 2)) ++ [L "Log" (log 3), L "With" (below [each "e" (a 1), to out " value" (v "e")])] ++ ["Named", "ResetNamed"].map (fun n => L n (below [])) ++
  ["IsTrace", "IsDebug", "IsInfo", "IsWarn", "IsError", "Name", "SetLevel", "GetLevel"].map fun n => L n []

/-- `io` calls these methods of what it gets, and no other one, such as `Close`. An error that one of them gives can come back. -/
def io : List Row :=
  let bytes : Do := .foreign (l "bytes")
  let M (x : At) (word : String) (args : List At) : Do := .method x word (x :: args) [l "n", out 1]
  let copies : List Do := [bytes, M (a 1) "WriteTo" [a 0], M (a 0) "ReadFrom" [a 1], M (a 1) "Read" [v "bytes"], M (a 0) "Write" [v "bytes"]]
  (rows "io" ["ReadAll", "ReadFull", "ReadAtLeast"] [bytes, M (a 0) "Read" [v "bytes"]] ++ rows "io" ["Copy", "CopyN", "CopyBuffer"] copies ++
    rows "io" ["WriteString"] [bytes, M (a 0) "WriteString" [a 1], M (a 0) "Write" [v "bytes"]]).map ({ · with results := 2 })

def all : List Row := atomic ++ sync ++ io ++ lists ++ context ++ reflected ++ printed ++ hclog ++
  -- They hold nothing that runs.
  rows "context" ["Background", "TODO"] [.make out "context"] ++ [row "errors.New" [.make out "error"]]

/-- The same name for each major version: `(*github.com/go-chi/chi/v5.Mux).Get` is `(*github.com/go-chi/chi.Mux).Get`. -/
def canon (t : String) : String :=
  "/".intercalate <| (t.splitOn "/").foldl (init := []) fun done s =>
    let n := (s.drop 1).toString.toList.takeWhile Char.isDigit
    if !done.isEmpty && s.startsWith "v" && !n.isEmpty && (s.length == n.length + 1 || (s.drop (n.length + 1)).toString.startsWith ".") then
      match done.reverse with | x :: r => r.reverse ++ [x ++ (s.drop (n.length + 1)).toString] | [] => [s]
    else done ++ [s]

#guard canon "(*github.com/go-chi/chi/v5.Mux).Get" == "(*github.com/go-chi/chi.Mux).Get" && canon "github.com/a/v2/b.F" == "github.com/a/b.F" && canon "x/vault.F" == "x/vault.F"

end Ir.Rows.Go
