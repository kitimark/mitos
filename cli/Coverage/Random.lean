module

public import Coverage.Gaps
public import Coverage.Run

public section

/-!
# Programs that nobody chose

A person who writes a case knows what the reader can do. Here a number, the seed, puts a program together. `give` has a function, takes it through some steps,
such as a field, a map or a method behind an interface, and leaves it at a place, such as a parameter or a variable of the package. `start` takes it from there,
through more steps, and calls it. `start` never names what it calls. A second pair, `never` and `rest`, does the same with another function and is not
run. One of the two functions is `target`, so a way too many can show as well as a way that is lost. A run of the program decides what is true.

The seed chooses the place, the steps and their order. A person wrote down which steps there are, so a rate is about these steps and not about real code.
-/

namespace Coverage.Random
open Cli.Case (File)

/-- One step: a value that can be called goes in, and one that can be called comes out. In the texts `#` is the number of the step in the program, `@` is a name
that is new for each of the two functions, and `%` is the value that goes in. -/
structure Step where
  name : String
  imports : List String := []
  /-- What stands once at the top of the file, for both functions. -/
  top : String := ""
  /-- What stands in the body, before the value is used. -/
  body : String := ""
  value : String
  deriving Inhabited

/-- How the value is called in the end. -/
structure Last where
  name : String
  imports : List String := []
  top : String := ""
  body : String
  deriving Inhabited

/-- Where a value waits between two functions. `%` is the value in `put` and `arg`. -/
structure Place where
  name : String
  imports : List String := []
  /-- What stands once at the top of the file, for both pairs. -/
  top : String := ""
  /-- What stands at the top for each pair. -/
  own : String := ""
  put : String := ""
  /-- The parameters of `start`, and what it gets for them. -/
  param : String := ""
  arg : String := ""
  /-- What `start` does first to take it. -/
  take : String := ""
  value : String
  deriving Inhabited

structure Vocabulary where
  language : String
  places : Array Place
  steps : Array Step
  lasts : Array Last
  /-- A function with this name, parameters and body. -/
  function : (name param body : String) → String
  call : (function arg : String) → String
  file : (imports : List String) → (top : String) → File
  /-- What stands after each part of a body. In TypeScript a line that begins with a bracket would go on with the one above. -/
  after : String := ""

/-! ### Chance -/

/-- The next number, and one below `n` that comes from it. The factors are those of Knuth's MMIX. The lower digits of such a number repeat soon, so the upper ones count. -/
def draw (n : Nat) : StateM Nat Nat := modifyGet fun s =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((s / 2 ^ 32) % n, s)

/-- A number that is drawn is below its bound, so a step that is drawn is in the list. -/
theorem draw_lt {n : Nat} (h : 0 < n) (s : Nat) : (draw n s).1 < n := Nat.mod_lt _ h

private def pick {α : Type} [Inhabited α] (xs : Array α) : StateM Nat α := return xs[← draw xs.size]!

private def fill (number new value text : String) : String :=
  String.join (text.toList.map fun c => if c == '#' then number else if c == '@' then new else if c == '%' then value else c.toString)

#guard fill "3" "a3" "f" "x@ := T#{%}" == "xa3 := T3{f}"

structure Made where
  steps : List String
  files : List File
  /-- Who decides, if it is not the program itself: the row `truth` of the case. -/
  truth : Option String := none

/-- Who makes the programs of a language, one for each seed. -/
structure Maker where
  language : String
  program : Nat → Made

/-- The program of one seed. -/
def program (v : Vocabulary) (seed : Nat) : Made := Id.run do
  let act : StateM Nat Made := do
    -- Seeds next to each other begin alike, so the first numbers are thrown away.
    for _ in List.range 4 do discard <| draw 2
    let place ← pick v.places
    let before ← (List.range (← draw 3)).mapM fun _ => pick v.steps
    let behind ← (List.range (← draw 3)).mapM fun _ => pick v.steps
    let last ← pick v.lasts
    let gets := (← draw 3) != 0
    let steps := before ++ behind
    let n := steps.length
    -- The lines of some steps, and the value behind them. The number of the first step is `i`.
    let through (letter : String) (i : Nat) (steps : List Step) (value : String) : List String × String :=
      steps.zipIdx i |>.foldl (init := ([], value)) fun (lines, value) (s, i) =>
        let put := fill (toString i) s!"{letter}{i}" value
        (lines ++ [put s.body], put s.value)
    -- One pair: `giver` has the function and calls `taker`.
    let pair (function giver taker letter : String) : List String :=
      let at_ := fill (toString n) letter
      let (given, value) := through letter 0 before function
      let (taken, called) := through letter before.length behind (at_ "" place.value)
      let body (lines : List String) := (v.after ++ "\n").intercalate (lines.filter (· != ""))
      [at_ "" place.own, v.function giver "" (body (given ++ [at_ value place.put, v.call taker (at_ value place.arg)])),
        v.function taker (at_ "" place.param) (body (at_ "" place.take :: taken ++ [fill (toString (n + 1)) s!"{letter}{n + 1}" called last.body]))]
    let top := (steps.zipIdx.map fun (s, i) => fill (toString i) "" "" s.top) ++ [fill (toString n) "" "" place.top, fill (toString (n + 1)) "" "" last.top]
    let all := top ++ pair (if gets then "target" else "other") "give" "start" "a" ++ pair (if gets then "other" else "target") "never" "rest" "b"
    return ⟨s!"place: {place.name}" :: steps.map (·.name) ++ [s!"end: {last.name}"],
      [v.file ((place.imports ++ steps.flatMap (·.imports) ++ last.imports).mergeSort.eraseDups) ("\n\n".intercalate (all.filter (· != "")))], none⟩
  return (act.run seed).1

/-! ### Go -/

private def goStep (name value : String) (body top : String := "") (imports : List String := []) : Step := { name, value, body, top, imports }

def go : Vocabulary where
  language := "go"
  function name param body := s!"func {name}({param}) \{\n{body}\n}"
  call f arg := s!"{f}({arg})"
  file imports top := ⟨"a.go", s!"package main\n\nimport (\n{"\n".intercalate (imports.map fun i => s!"\t\"{i}\"")}\n)\n\n{top}\n
func other() \{}\n\nfunc target() \{ println(\"HIT\") }\n\nfunc main() \{ give() }".splitOn "\n"⟩
  places := #[
    { name := "parameter", param := "p func()", arg := "%", value := "p" },
    { name := "package variable", own := "var g@ func()", put := "g@ = %", value := "g@" },
    { name := "struct", top := "type P# struct{ f func() }", param := "p P#", arg := "P#{%}", value := "p.f" },
    { name := "pointer to a struct", top := "type P# struct{ f func() }", param := "p *P#", arg := "&P#{%}", value := "p.f" },
    { name := "field of a package variable", top := "type P# struct{ f func() }", own := "var g@ P#", put := "g@.f = %", value := "g@.f" },
    { name := "map of the package", own := "var g@ = map[string]func(){}", put := "g@[\"a\"] = %", value := "g@[\"a\"]" },
    { name := "list of the package", own := "var g@ []func()", put := "g@ = append(g@, %)", value := "g@[0]" },
    { name := "interface", top := "type I# interface{ Do() }\ntype P# struct{ f func() }\nfunc (p P#) Do() { p.f() }", param := "p I#", arg := "P#{%}", value := "p.Do" },
    { name := "interface of the package", top := "type I# interface{ Do() }\ntype P# struct{ f func() }\nfunc (p *P#) Do() { p.f() }", own := "var g@ I#", put := "g@ = &P#{%}", value := "g@.Do" },
    { name := "any", param := "p any", arg := "%", value := "p.(func())" },
    { name := "variadic", param := "p ...func()", arg := "nil, %", value := "p[1]" },
    { name := "map", param := "p map[int]func()", arg := "map[int]func(){1: %}", value := "p[1]" },
    { name := "list", param := "p []func()", arg := "[]func(){%}", value := "p[0]" },
    { name := "channel", own := "var g@ = make(chan func(), 1)", put := "g@ <- %", take := "c@ := <-g@", value := "c@" },
    { name := "function that gives it", param := "p func() func()", arg := "func() func() { return % }", value := "p()" },
    { name := "iterator", imports := ["iter"], param := "p iter.Seq[int]", arg := "func(y func(int) bool) { %(); y(1) }", value := "func() { for range p { } }" },
    { name := "error", top := "type E# struct{ f func() }\nfunc (e E#) Error() string { e.f(); return \"\" }", param := "p error", arg := "E#{%}", value := "func() { _ = p.Error() }" },
    { name := "any for fmt", imports := ["fmt"], top := "type P# struct{ f func() }\nfunc (p P#) String() string { p.f(); return \"\" }", param := "p any", arg := "P#{%}", value := "func() { _ = fmt.Sprint(p) }" },
    { name := "any for json", imports := ["encoding/json"], top := "type P# struct{ f func() }\nfunc (p P#) MarshalJSON() ([]byte, error) { p.f(); return []byte(\"1\"), nil }", param := "p any", arg := "[]P#{{%}}", value := "func() { json.Marshal(p) }" },
    { name := "io.Reader", imports := ["io"], top := "type P# struct{ f func() }\nfunc (p P#) Read([]byte) (int, error) { p.f(); return 0, io.EOF }", param := "p io.Reader", arg := "P#{%}", value := "func() { io.ReadAll(p) }" },
    { name := "http.Handler", imports := ["net/http"], param := "p http.Handler", arg := "http.HandlerFunc(func(http.ResponseWriter, *http.Request) { %() })", value := "func() { p.ServeHTTP(nil, nil) }" },
    { name := "context", imports := ["context"], param := "p context.Context", arg := "context.WithValue(context.Background(), 1, %)", value := "p.Value(1).(func())" },
    { name := "sync.Map", imports := ["sync"], own := "var g@ sync.Map", put := "g@.Store(1, %)", value := "func() { f, _ := g@.Load(1); f.(func())() }" },
    { name := "sync.Pool", imports := ["sync"], own := "var g@ sync.Pool", put := "g@.New = func() any { return % }", value := "g@.Get().(func())" }]
  steps := #[
    goStep "variable" "v@" "v@ := %",
    goStep "variable set later" "v@" "var v@ func()\nv@ = %",
    goStep "branch" "v@" "v@ := %\nif len(os.Args) > 99 { v@ = nil }" (imports := ["os"]),
    goStep "field" "s@.f" "s@ := S#{f: %}" "type S# struct{ f func() }",
    goStep "field set by pointer" "s@.f" "s@ := &S#{}\ns@.f = %" "type S# struct{ f func() }",
    goStep "field set by method" "s@.f" "s@ := &S#{}\ns@.set(%)" "type S# struct{ f func() }\nfunc (s *S#) set(f func()) { s.f = f }",
    goStep "embedded field" "s@.f" "s@ := S#{B#{%}}" "type B# struct{ f func() }\ntype S# struct{ B# }",
    goStep "map" "m@[\"a\"]" "m@ := map[string]func(){\"a\": %}",
    goStep "map set later" "m@[\"a\"]" "m@ := map[string]func(){}\nm@[\"a\"] = %",
    goStep "list" "l@[0]" "l@ := []func(){%}",
    goStep "append" "l@[0]" "var l@ []func()\nl@ = append(l@, %)",
    goStep "array" "l@[1]" "var l@ [2]func()\nl@[1] = %",
    goStep "loop over a list" "v@" "var v@ func()\nfor _, f := range []func(){%} { v@ = f }",
    goStep "closure" "func() { %() }",
    goStep "deferred closure" "func() { defer %() }",
    goStep "given back" "id#(%)" "" "func id#(f func()) func() { return f }",
    goStep "closure given back" "wrap#(%)" "" "func wrap#(f func()) func() { return func() { f() } }",
    goStep "generic" "id#(%)" "" "func id#[T any](x T) T { return x }",
    goStep "two results" "v@" "_, v@ := two#(%)" "func two#(f func()) (int, func()) { return 1, f }",
    goStep "named result" "named#(%)" "" "func named#(f func()) (g func()) { g = f; return }",
    goStep "variadic" "first#(%, nil)" "" "func first#(fs ...func()) func() { return fs[0] }",
    goStep "method value" "T#{%}.Do" "" "type T# struct{ f func() }\nfunc (t T#) Do() { t.f() }",
    goStep "method expression" "func() { T#.Do(T#{%}) }" "" "type T# struct{ f func() }\nfunc (t T#) Do() { t.f() }",
    goStep "interface" "i@.Do" "var i@ I# = T#{%}" "type I# interface{ Do() }\ntype T# struct{ f func() }\nfunc (t T#) Do() { t.f() }",
    goStep "interface with pointer" "i@.Do" "var i@ I# = &T#{%}" "type I# interface{ Do() }\ntype T# struct{ f func() }\nfunc (t *T#) Do() { t.f() }",
    goStep "interface asserted" "i@.(I#).Do" "var i@ any = T#{%}" "type I# interface{ Do() }\ntype T# struct{ f func() }\nfunc (t T#) Do() { t.f() }",
    goStep "interface that embeds" "S#{T#{%}}.Do" "" "type I# interface{ Do() }\ntype T# struct{ f func() }\nfunc (t T#) Do() { t.f() }\ntype S# struct{ I# }",
    goStep "any" "a@.(func())" "var a@ any = %",
    goStep "type switch" "v@" "var v@ func()\nswitch x := any(%).(type) { case func(): v@ = x }",
    goStep "named function type" "F#(%).Do" "" "type F# func()\nfunc (f F#) Do() { f() }",
    goStep "generic box" "b@.Get()" "b@ := Box#[func()]{%}" "type Box#[T any] struct{ x T }\nfunc (b Box#[T]) Get() T { return b.x }",
    goStep "generic method call" "func() { run#(T#{%}) }" "" "type T# struct{ f func() }\nfunc (t T#) Do() { t.f() }\nfunc run#[X interface{ Do() }](x X) { x.Do() }",
    goStep "channel" "(<-c@)" "c@ := make(chan func(), 1)\nc@ <- %",
    goStep "package variable" "g#" "set#(%)" "var g# func()\nfunc set#(f func()) { g# = f }",
    goStep "pointer to function" "(*p@)" "v@ := %\np@ := &v@",
    goStep "struct in a map" "m@[1].f" "m@ := map[int]S#{1: {%}}" "type S# struct{ f func() }",
    goStep "iterator" "v@" "var v@ func()\nfor f := range all#(%) { v@ = f }" "func all#(f func()) iter.Seq[func()] { return func(y func(func()) bool) { y(f) } }" ["iter"],
    goStep "sync.OnceFunc" "sync.OnceFunc(%)" (imports := ["sync"]),
    goStep "sync.Once" "func() { var o sync.Once; o.Do(%) }" (imports := ["sync"]),
    goStep "sync.Map" "v@.(func())" "var m@ sync.Map\nm@.Store(1, %)\nv@, _ := m@.Load(1)" (imports := ["sync"]),
    goStep "atomic.Pointer" "(*p@.Load())" "v@ := %\nvar p@ atomic.Pointer[func()]\np@.Store(&v@)" (imports := ["sync/atomic"]),
    goStep "context value" "c@.Value(1).(func())" "c@ := context.WithValue(context.Background(), 1, %)" (imports := ["context"]),
    goStep "fmt.Stringer" "func() { _ = fmt.Sprint(T#{%}) }" "" "type T# struct{ f func() }\nfunc (t T#) String() string { t.f(); return \"\" }" ["fmt"],
    goStep "json.Marshaler" "func() { json.Marshal(T#{%}) }" "" "type T# struct{ f func() }\nfunc (t T#) MarshalJSON() ([]byte, error) { t.f(); return []byte(\"1\"), nil }" ["encoding/json"],
    goStep "io.Reader" "func() { io.ReadAll(T#{%}) }" "" "type T# struct{ f func() }\nfunc (t T#) Read([]byte) (int, error) { t.f(); return 0, io.EOF }" ["io"],
    goStep "sort.Slice" "func() { sort.Slice([]int{2, 1}, func(i, j int) bool { %(); return i < j }) }" (imports := ["sort"]),
    goStep "slices.SortFunc" "func() { slices.SortFunc([]int{2, 1}, func(i, j int) int { %(); return i - j }) }" (imports := ["slices"]),
    goStep "errors.Is" "func() { errors.Is(E#{%}, io.EOF) }" "" "type E# struct{ f func() }\nfunc (e E#) Error() string { return \"\" }\nfunc (e E#) Is(error) bool { e.f(); return true }" ["errors", "io"],
    goStep "http.Handler" "func() { http.HandlerFunc(func(http.ResponseWriter, *http.Request) { %() }).ServeHTTP(nil, nil) }" (imports := ["net/http"]),
    goStep "reflect call" "func() { reflect.ValueOf(%).Call(nil) }" (imports := ["reflect"]),
    goStep "recover" "caught#(%)" "" "func caught#(f func()) (g func()) { defer func() { g = recover().(func()) }(); panic(f) }"]
  lasts := #[
    { name := "call", body := "%()" }, { name := "defer", body := "defer %()" }, { name := "goroutine", body := "done@ := make(chan int)\ngo func() { %(); close(done@) }()\n<-done@" },
    { name := "helper", body := "call#(%)", top := "func call#(f func()) { f() }" },
    { name := "two helpers", body := "call#(%)", top := "func call#(f func()) { last#(f) }\nfunc last#(f func()) { f() }" }]

/-! ### TypeScript -/

private def tsStep (name value : String) (body top : String := "") : Step := { name, value, body, top }

def ts : Vocabulary where
  language := "ts"
  after := ";"
  function name param body := s!"async function {name}({param}) \{\n{body}\n}"
  call f arg := s!"await {f}({arg})"
  file _ top := ⟨"a.ts", s!"type F = () => void\nfunction other() \{ }\nfunction target() \{ console.log(\"HIT\") }\n\n{top}\n\nexport \{ never }\nawait give()".splitOn "\n"⟩
  places := #[
    { name := "parameter", param := "p: F", arg := "%", value := "p" },
    { name := "module variable", own := "let g@: F = () => {}", put := "g@ = %", value := "g@" },
    { name := "module variable that can be empty", own := "let g@: F | undefined", put := "g@ = %", value := "g@!" },
    { name := "module variable with ??=", own := "let g@: F | undefined", put := "g@ ??= %", value := "g@!" },
    { name := "member of a module variable", own := "const g@: { f?: F } = {}", put := "g@.f = %", value := "g@.f!" },
    { name := "member two levels down", own := "const g@ = { a: { f: () => {} } }", put := "g@.a = { f: % }", value := "g@.a.f" },
    { name := "Map of the module", own := "const g@ = new Map<string, F>()", put := "g@.set(\"a\", %)", value := "g@.get(\"a\")!" },
    { name := "Set of the module", own := "const g@ = new Set<F>()", put := "g@.add(%)", value := "[...g@][0]!" },
    { name := "list of the module", own := "const g@: F[] = []", put := "g@.push(%)", value := "g@[0]!" },
    { name := "record of the module", own := "const g@: Record<string, F> = {}", put := "g@[\"a\"] = %", value := "g@[\"a\"]!" },
    { name := "options", param := "{ f: p }: { f: F }", arg := "{ f: % }", value := "p" },
    { name := "options that can be left out", param := "p?: { f?: F }", arg := "{ f: % }", value := "p!.f!" },
    { name := "object", param := "p: { f: F }", arg := "{ f: % }", value := "p.f" },
    { name := "record", param := "p: Record<string, F>", arg := "{ a: % }", value := "p[\"a\"]!" },
    { name := "tuple", param := "p: [number, F]", arg := "[1, %]", value := "p[1]" },
    { name := "list", param := "p: F[]", arg := "[%]", value := "p[0]!" },
    { name := "rest", param := "...p: F[]", arg := "%", value := "p[0]!" },
    { name := "class", top := "class P# { f: F; constructor(f: F) { this.f = f } go() { this.f() } }", param := "p: P#", arg := "new P#(%)", value := "(() => p.go())" },
    { name := "interface", top := "interface I# { go(): void }\nclass P# implements I# { f: F; constructor(f: F) { this.f = f } go() { this.f() } }", param := "p: I#", arg := "new P#(%)", value := "(() => p.go())" },
    { name := "interface of the module", top := "interface I# { go(): void }\nclass P# implements I# { f: F; constructor(f: F) { this.f = f } go() { this.f() } }", own := "let g@: I#", put := "g@ = new P#(%)", value := "(() => g@.go())" },
    { name := "interface with an object", top := "interface I# { go(): void }", param := "p: I#", arg := "{ go() { %() } }", value := "(() => p.go())" },
    { name := "class behind a type without a name", top := "class P# { f: F; constructor(f: F) { this.f = f } go() { this.f() } }", param := "p: { go(): void }", arg := "new P#(%)", value := "(() => p.go())" },
    { name := "getter behind an interface", top := "interface I# { readonly v: number }\nclass P# implements I# { f: F; constructor(f: F) { this.f = f } get v() { this.f(); return 1 } }", param := "p: I#", arg := "new P#(%)", value := "(() => { void p.v })" },
    { name := "any", param := "p: any", arg := "%", value := "p" },
    { name := "unknown", param := "p: unknown", arg := "%", value := "(p as F)" },
    { name := "function that gives it", param := "p: () => F", arg := "() => %", value := "p()" },
    { name := "promise", param := "p: Promise<F>", arg := "Promise.resolve(%)", take := "const v@ = await p", value := "v@" },
    { name := "iterable", param := "p: Iterable<number>", arg := "(function* () { %(); yield 1 })()", value := "(() => { for (const _ of p); })" },
    { name := "text of a value", top := "class P# { f: F; constructor(f: F) { this.f = f } toString() { this.f(); return \"\" } }", param := "p: P#", arg := "new P#(%)", value := "(() => `${p}`)" },
    { name := "value for JSON", top := "class P# { f: F; constructor(f: F) { this.f = f } toJSON() { this.f(); return 1 } }", param := "p: unknown", arg := "{ a: new P#(%) }", value := "(() => { JSON.stringify(p) })" },
    { name := "event target", param := "p: EventTarget", arg := "((e: EventTarget) => { e.addEventListener(\"a\", () => %()); return e })(new EventTarget())", value := "(() => { p.dispatchEvent(new Event(\"a\")) })" }]
  steps := #[
    tsStep "variable" "v@" "const v@ = %",
    tsStep "variable set later" "v@" "let v@: F = () => {}\nv@ = %",
    tsStep "??=" "v@" "let v@: F | undefined\nv@ ??= %",
    tsStep "conditional" "v@" "const v@ = Math.random() < 2 ? % : () => {}",
    tsStep "member" "o@.f" "const o@ = { f: % }",
    tsStep "member set later" "o@.f" "const o@: { f?: F } = {}\no@.f = %",
    tsStep "member two levels down" "o@.a.f" "const o@ = { a: { f: () => {} } }\no@.a = { f: % }",
    tsStep "spread" "o@.f" "const o@ = { ...{ f: % } }",
    tsStep "pattern" "f@" "const { f: f@ } = { f: % }",
    tsStep "Object.assign" "o@.f" "const o@ = Object.assign({ n: 1 }, { f: % })",
    tsStep "list" "l@[0]!" "const l@ = [%]",
    tsStep "push" "l@[0]!" "const l@: F[] = []\nl@.push(%)",
    tsStep "list pattern" "f@" "const [f@] = [%] as const",
    tsStep "tuple" "t@[1]" "const t@: [number, F] = [1, %]",
    tsStep "loop over a list" "v@" "let v@: F = () => {}\nfor (const f of [%]) v@ = f",
    tsStep "map of a list" "l@[0]!" "const l@ = [1].map(() => %)",
    tsStep "find" "[%].find(() => true)!",
    tsStep "Map" "m@.get(1)!" "const m@ = new Map<number, F>([[1, %]])",
    tsStep "Map.set" "m@.get(1)!" "const m@ = new Map<number, F>()\nm@.set(1, %)",
    tsStep "Set" "v@" "let v@: F = () => {}\nfor (const f of new Set([%])) v@ = f",
    tsStep "record" "r@[\"a\"]!" "const r@: Record<string, F> = { a: % }",
    tsStep "closure" "(() => { %() })",
    tsStep "given back" "id#(%)" "" "function id#(f: F): F { return f }",
    tsStep "closure given back" "wrap#(%)" "" "function wrap#(f: F): F { return () => { f() } }",
    tsStep "generic" "id#(%)" "" "function id#<T>(x: T): T { return x }",
    tsStep "rest" "first#(%)" "" "function first#(...fs: F[]): F { return fs[0]! }",
    tsStep "default" "or#(%)" "" "function or#(f: F, g = f): F { return g }",
    tsStep "options" "opt#({ f: % })" "" "function opt#({ f }: { f: F }): F { return f }",
    tsStep "optional option" "opt#({ f: % })" "" "function opt#(o?: { f?: F }): F { return o?.f ?? (() => {}) }",
    tsStep "bind" "%.bind(null)",
    tsStep "call" "(() => %.call(null))",
    tsStep "class field" "new K#(%).f" "" "class K# { f: F; constructor(f: F) { this.f = f } }",
    tsStep "method" "(() => new K#(%).go())" "" "class K# { private f: F; constructor(f: F) { this.f = f } go() { this.f() } }",
    tsStep "private field" "(() => new K#(%).go())" "" "class K# { f_: F; static made = 0; constructor(f: F) { this.f_ = f; K#.made++ } go() { const { f_ } = this; f_() } }",
    tsStep "method above" "(() => new K#(%).go())" "" "class B# { f: F; constructor(f: F) { this.f = f } go() { this.f() } }\nclass K# extends B# { }",
    tsStep "method below" "(() => new K#(%).run())" "" "abstract class B# { abstract go(): void; run() { this.go() } }\nclass K# extends B# { f: F; constructor(f: F) { super(); this.f = f } go() { this.f() } }",
    tsStep "interface" "(() => i@.go())" "const i@: I# = new K#(%)" "interface I# { go(): void }\nclass K# implements I# { f: F; constructor(f: F) { this.f = f } go() { this.f() } }",
    tsStep "interface with an object" "(() => i@.go())" "const f@ = %\nconst i@: I# = { go() { f@() } }" "interface I# { go(): void }",
    tsStep "type without a name" "(() => run#(new K#(%)))" "" "class K# { f: F; constructor(f: F) { this.f = f } go() { this.f() } }\nfunction run#(x: { go(): void }) { x.go() }",
    tsStep "type parameter" "(() => run#(new K#(%)))" "" "class K# { f: F; constructor(f: F) { this.f = f } go() { this.f() } }\nfunction run#<X extends { go(): void }>(x: X) { x.go() }",
    tsStep "getter" "o@.f" "const f@ = %\nconst o@ = { get f() { return f@ } }",
    tsStep "getter that runs" "(() => { void new K#(%).v })" "" "class K# { f: F; constructor(f: F) { this.f = f } get v() { this.f(); return 1 } }",
    tsStep "setter that runs" "(() => { new K#(%).v = 1 })" "" "class K# { f: F; constructor(f: F) { this.f = f } set v(_: number) { this.f() } }",
    tsStep "any" "a@" "const a@: any = %",
    tsStep "unknown and as" "(u@ as F)" "const u@: unknown = %",
    tsStep "narrowed" "v@" "const u@: unknown = %\nlet v@: F = () => {}\nif (typeof u@ === \"function\") v@ = u@ as F",
    tsStep "promise" "v@" "const v@ = await Promise.resolve(%)",
    tsStep "async function" "v@" "const v@ = await later#(%)" "async function later#(f: F): Promise<F> { return f }",
    tsStep "then" "(() => { void Promise.resolve(1).then(() => %()) })",
    tsStep "generator" "v@" "let v@: F = () => {}\nfor (const f of all#(%)) v@ = f" "function* all#(f: F) { yield f }",
    tsStep "iterator of a class" "(() => { for (const _ of new K#(%)); })" "" "class K# { f: F; constructor(f: F) { this.f = f } *[Symbol.iterator]() { this.f(); yield 1 } }",
    tsStep "toString" "(() => `${new K#(%)}`)" "" "class K# { f: F; constructor(f: F) { this.f = f } toString() { this.f(); return \"\" } }",
    tsStep "toJSON" "(() => { JSON.stringify(new K#(%)) })" "" "class K# { f: F; constructor(f: F) { this.f = f } toJSON() { this.f(); return 1 } }",
    tsStep "sort" "(() => { [2, 1].sort((a, b) => { %(); return a - b }) })",
    tsStep "module variable" "g#" "set#(%)" "let g#: F = () => {}\nfunction set#(f: F) { g# = f }",
    tsStep "event" "(() => { const e = new EventTarget(); e.addEventListener(\"a\", () => %()); e.dispatchEvent(new Event(\"a\")) })",
    tsStep "class in a table" "(() => new table#[\"k\"]!(%).go())" "" "class K# { f: F; constructor(f: F) { this.f = f } go() { this.f() } }\nconst table#: Record<string, new (f: F) => { go(): void }> = { k: K# }",
    tsStep "thrown" "caught#(%)" "" "function caught#(f: F): F { try { throw f } catch (e) { return e as F } }"]
  lasts := #[
    { name := "call", body := "%()" }, { name := "helper", body := "call#(%)", top := "function call#(f: F) { f() }" }, { name := "forEach", body := "[1].forEach(() => %())" },
    { name := "forEach of functions", body := "[%].forEach(f => f())" }, { name := "optional call", body := "const last@: F | undefined = %\nlast@?.()" },
    { name := "two helpers", body := "call#(%)", top := "function call#(f: F) { last#(f) }\nfunction last#(f: F) { f() }" }]

def vocabularies : List Vocabulary := [go, ts]

/-! ### Running them -/

private def textOf (files : List File) (steps : List String) (gets : Bool) (truth : Option String) : String :=
  String.join (files.map fun f => s!"== {f.path}\n{"\n".intercalate f.lines}\n") ++
    s!"== case\nform: {", ".intercalate steps}\ntrue: {if gets then "yes" else "no"}\n" ++ ((truth.map (s!"truth: {·}\n")).getD "")

/-- A program as a case. Nobody knows yet if it gets to `target`, so the run decides. -/
def caseOf (v : Maker) (seed : Nat) : Except String (Case × List String) := do
  let made := v.program seed
  let text := textOf made.files made.steps true made.truth
  return ({ ← readCase s!"{v.language}/random-{seed}" text with decided := false }, made.steps)

/-- What came of each program: its steps, what is true, and the two results. -/
structure Tried where
  name : String
  steps : List String
  gets : Bool
  results : Results
  /-- The program as the text of a case, so that one that shows a gap can go into `cases/`. -/
  text : String

/-- `count` programs with the seeds from `seed` on. A program that does not run is an error of ours, and never a result. -/
def tryAll (mitos : String) (v : Maker) (seed count : Nat) : IO (List Tried × List String) := do
  needTools mitos [v.language]
  let one (n : Nat) : IO (Except String Tried) := do
    match caseOf v n with
    | .error e => return .error s!"seed {n}: {e}"
    | .ok (c, steps) =>
      let r ← runCase mitos c
      match r.results with
      | .error e => return .error s!"seed {n}, {", ".intercalate steps}: {e}"
      | .ok results => return .ok ⟨c.name, steps, r.gets, results, let made := v.program n; textOf made.files steps r.gets made.truth⟩
  let seeds := (List.range count).map (seed + ·)
  let ran := (← (seeds.take 1).mapM one) ++ (← pool 4 (seeds.drop 1) one)
  return ((ran.filterMap (·.toOption)).mergeSort fun a b => a.name ≤ b.name, ran.filterMap fun | .error e => some e | .ok _ => none)

/-- The rate, and then for each step how many of the programs with it went wrong. A step that is often in a wrong program is where to look first. -/
def report (language : String) (ts : List Tried) : String :=
  let line (name : String) (rs : List Result) := cells (name :: resultCells rs)
  let part (what : String) (ts : List Tried) := [line s!"{what}, ask start --to target" (ts.map (·.results.to)), line s!"{what}, ask target --back" (ts.map (·.results.back))]
  let steps := ((ts.flatMap (·.steps.eraseDups)).eraseDups.map fun s =>
    let mine := ts.filter (·.steps.contains s)
    (s, mine.length, mine.countP fun t => t.results.worst == .missed || t.results.worst == .error, mine.countP (·.results.worst == .open_), mine.countP (·.results.worst == .tooWide))).mergeSort
      -- The share of the worst result decides first, and then the next one.
      fun (_, n, m, o, w) (_, k, l, p, x) => m * k > l * n || m * k == l * n && (o * k > p * n || o * k == p * n && w * k ≥ x * n)
  "\n".intercalate ([s!"## {language}\n", cells ("Programs" :: resultColumns), cells ("---" :: resultColumns.map fun _ => "---:")] ++
    part "all" ts ++ part "that get there" (ts.filter (·.gets)) ++ part "that do not" (ts.filter (!·.gets)) ++
    ["", cells ["Step", "programs with it", "missed", "open", "too wide"], cells ["---", "---:", "---:", "---:", "---:"]] ++
    steps.map fun (s, n, m, o, w) => cells [s, toString n, s!"{m} ({percent m n})", toString o, toString w]) ++ "\n"

end Coverage.Random
