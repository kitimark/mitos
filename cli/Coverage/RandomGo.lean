module

public import Coverage.Random

public section

/-!
# More of Go for the programs by chance

Forms of Go that a reader can get wrong: structs in structs, methods as values, generics with constraints, closures of a loop, `defer` and `recover`, `select`,
tables of functions, type switches, conversions, reflection, and libraries that call back.
-/

namespace Coverage.Random

private def st (name value : String) (body top : String := "") (imports : List String := []) : Step := { name, value, body, top, imports }

private def moreSteps : Array Step := #[
  -- Structs in structs
  st "method of a struct two levels down" "C#{&B#{A#{%}}}.Do" "" "type A# struct{ f func() }\nfunc (a A#) Do() { a.f() }\ntype B# struct{ A# }\ntype C# struct{ *B# }",
  st "promoted method behind an interface" "i@.Do" "var i@ I# = C#{&B#{A#{%}}}" "type I# interface{ Do() }\ntype A# struct{ f func() }\nfunc (a *A#) Do() { a.f() }\ntype B# struct{ A# }\ntype C# struct{ *B# }",
  st "method that hides one" "B#{A#{nil}, %}.Do" "" "type A# struct{ f func() }\nfunc (a A#) Do() { a.f() }\ntype B# struct { A#; g func() }\nfunc (b B#) Do() { b.g() }",
  st "embedded function type" "S#{F#(%)}.Do" "" "type F# func()\nfunc (f F#) Do() { f() }\ntype S# struct{ F# }",
  st "embedded function type behind an interface" "i@.Do" "var i@ I# = &S#{F#(%)}" "type I# interface{ Do() }\ntype F# func()\nfunc (f F#) Do() { f() }\ntype S# struct{ F# }",
  st "struct copied" "b@.f" "a@ := S#{%}\nb@ := a@\na@.f = nil" "type S# struct{ f func() }",
  st "struct in a struct copied" "c@.s.f" "var a@ O#\na@.s.f = %\nb@ := []O#{a@}\nc@ := b@[0]" "type S# struct{ f func() }\ntype O# struct { n int; s S# }",
  st "struct without a name" "a@.f" "a@ := struct { n int; f func() }{1, %}",
  st "list of pointers to structs" "l@[0].f" "l@ := []*S#{{}}\nfor _, s := range l@ { s.f = % }" "type S# struct{ f func() }",
  st "linked list" "last#(n@)" "n@ := &N#{nil, &N#{%, nil}}" "type N# struct { f func(); next *N# }\nfunc last#(n *N#) func() {\nfor n.next != nil { n = n.next }\nreturn n.f\n}",
  st "array of structs" "a@[1].f" "var a@ [3]S#\na@[1] = S#{%}" "type S# struct{ f func() }",
  st "address of an element" "a@[1]" "a@ := make([]func(), 2)\np@ := &a@[1]\n*p@ = %",
  st "address of a field" "s@.f" "var s@ S#\np@ := &s@.f\n*p@ = %" "type S# struct{ f func() }",
  st "pointer to a pointer" "(**q@)" "v@ := %\np@ := &v@\nq@ := &p@",
  st "swapped" "b@" "a@, b@ := %, func() {}\na@, b@ = b@, a@\na@, b@ = b@, a@\nb@ = a@",
  -- Methods as values
  st "method value of an interface" "m@" "var i@ I# = T#{%}\nm@ := i@.Do" "type I# interface{ Do() }\ntype T# struct{ f func() }\nfunc (t T#) Do() { t.f() }",
  st "method expression of an interface" "func() { I#.Do(T#{%}) }" "" "type I# interface{ Do() }\ntype T# struct{ f func() }\nfunc (t T#) Do() { t.f() }",
  st "method expression in a table" "func() { table#[\"a\"](&T#{%}) }" "" "type T# struct{ f func() }\nfunc (t *T#) Do() { t.f() }\nvar table# = map[string]func(*T#){\"a\": (*T#).Do}",
  st "method value bound before a change" "m@" "t@ := T#{%}\nm@ := t@.Do\nt@.f = nil" "type T# struct{ f func() }\nfunc (t T#) Do() { t.f() }",
  st "method that gives a method" "T#{%}.Get()" "" "type T# struct{ f func() }\nfunc (t T#) Do() { t.f() }\nfunc (t T#) Get() func() { return t.Do }",
  st "chain of methods" "(&B#{}).With(%).With(nil).f" "" "type B# struct{ f func() }\nfunc (b *B#) With(f func()) *B# { if f != nil { b.f = f }; return b }",
  st "options" "new#(with#(%)).f" "" "type O# struct{ f func() }\nfunc with#(f func()) func(*O#) { return func(o *O#) { o.f = f } }\nfunc new#(os ...func(*O#)) *O# {\no := &O#{}\nfor _, f := range os { f(o) }\nreturn o\n}",
  -- Generics
  st "constraint with a method and a type" "func() { run#(F#(%)) }" "" "type F# func()\nfunc (f F#) Do() { f() }\nfunc run#[X interface { ~func(); Do() }](x X) { x.Do() }",
  st "constraint for a pointer" "func() { run#[T#](%) }" "" "type T# struct{ f func() }\nfunc (t *T#) Set(f func()) { t.f = f }\nfunc (t *T#) Do() { t.f() }\nfunc run#[T any, P interface { *T; Set(func()); Do() }](f func()) { p := P(new(T)); p.Set(f); p.Do() }",
  st "generic list" "l@.At(0)" "var l@ L#[func()]\nl@.Push(%)" "type L#[T any] []T\nfunc (l *L#[T]) Push(x T) { *l = append(*l, x) }\nfunc (l L#[T]) At(i int) T { return l[i] }",
  st "generic map function" "map#([]int{1}, func(int) func() { return % })[0]" "" "func map#[A, B any](xs []A, f func(A) B) []B {\nvar out []B\nfor _, x := range xs { out = append(out, f(x)) }\nreturn out\n}",
  st "generic pair" "p@.Swap().a" "p@ := P#[int, func()]{1, %}" "type P#[A, B any] struct { a A; b B }\nfunc (p P#[A, B]) Swap() P#[B, A] { return P#[B, A]{p.b, p.a} }",
  st "generic interface" "i@.Get()" "var i@ I#[func()] = B#[func()]{%}" "type I#[T any] interface{ Get() T }\ntype B#[T any] struct{ x T }\nfunc (b B#[T]) Get() T { return b.x }",
  st "generic in a generic" "outer#(%)" "" "func inner#[T any](x T) T { y := x; return y }\nfunc outer#[T any](x T) T { return inner#(inner#(x)) }",
  st "generic struct that embeds" "g@.Get()" "g@ := G#[func()]{B#[func()]{%}}" "type B#[T any] struct{ x T }\nfunc (b B#[T]) Get() T { return b.x }\ntype G#[T any] struct{ B#[T] }",
  st "generic function as a value" "f@(%)" "f@ := id#[func()]" "func id#[T any](x T) T { return x }",
  st "zero and then set" "opt#(%)" "" "func opt#[T any](x T) T { var z T; z = x; return z }",
  st "generic tree" "t@.Find()" "t@ := (*T#[func()])(nil).Add(%)" "type T#[V any] struct { l, r *T#[V]; v V }\nfunc (t *T#[V]) Add(v V) *T#[V] {\nif t == nil { return &T#[V]{v: v} }\nt.l = t.l.Add(v)\nreturn t\n}\nfunc (t *T#[V]) Find() V { return t.v }",
  -- Closures, loops, defer
  st "closures of a loop" "l@[1]" "var l@ []func()\nfor i, f := range []func(){nil, %} { l@ = append(l@, func() { if i == 1 { f() } }) }",
  st "closure that changes a variable" "v@" "var v@ func()\nset@ := func(f func()) { v@ = f }\nset@(%)",
  st "counter that gives a closure" "next@()" "next@ := gen#(%)\nnext@()" "func gen#(f func()) func() func() { n := 0; return func() func() { n++; if n < 2 { return nil }; return f } }",
  st "recursive closure" "r@(3)" "var r@ func(int) func()\nr@ = func(n int) func() { if n == 0 { return % }; return r@(n - 1) }",
  st "defer that sets a result" "named#(%)" "" "func named#(f func()) (g func()) { defer func() { g = f }(); return nil }",
  st "defer with an argument" "late#(%)" "" "func late#(f func()) (g func()) { defer func(x func()) { g = x }(f); f = nil; return }",
  st "defer of a method" "func() { s := &S#{f: %}; func() { defer s.Close() }() }" "" "type S# struct{ f func() }\nfunc (s *S#) Close() error { s.f(); return nil }",
  st "recover of an error" "caught#(%)" "" "type E# struct{ f func() }\nfunc (E#) Error() string { return \"\" }\nfunc caught#(f func()) (g func()) {\ndefer func() {\nif e, ok := recover().(error); ok { var x E#; if errors.As(e, &x) { g = x.f } }\n}()\npanic(E#{f})\n}" ["errors"],
  st "error wrapped and found" "find#(%)" "" "type E# struct{ f func() }\nfunc (*E#) Error() string { return \"\" }\ntype W# struct{ error }\nfunc (w W#) Unwrap() error { return w.error }\nfunc find#(f func()) func() {\nerr := error(W#{&E#{f}})\nvar e *E#\nif errors.As(err, &e) { return e.f }\nreturn nil\n}" ["errors"],
  st "joined errors" "find#(%)" "" "type E# struct{ f func() }\nfunc (E#) Error() string { return \"\" }\nfunc find#(f func()) func() {\nvar e E#\nerrors.As(errors.Join(io.EOF, E#{f}), &e)\nreturn e.f\n}" ["errors", "io"],
  st "goto" "v@" "var v@ func()\nn@ := 0\nagain@:\nif n@ == 0 { v@ = %; n@++; goto again@ }",
  -- Channels
  st "select" "v@" "var v@ func()\nc@, d@ := make(chan func(), 1), make(chan int)\nc@ <- %\nselect {\ncase v@ = <-c@:\ncase <-d@:\n}",
  st "select that sends" "(<-c@)" "c@ := make(chan func(), 1)\nselect {\ncase c@ <- %:\ndefault:\n}",
  st "channel that is closed" "v@" "c@ := make(chan func(), 1)\nc@ <- %\nclose(c@)\nvar v@ func()\nfor f := range c@ { v@ = f }",
  st "channel of channels" "(<-(<-c@))" "c@ := make(chan chan func(), 1)\nd@ := make(chan func(), 1)\nc@ <- d@\nd@ <- %",
  st "channel of structs" "(<-c@).f" "c@ := make(chan S#, 1)\ngo func() { c@ <- S#{%} }()" "type S# struct{ f func() }",
  st "one way channels" "v@" "c@ := make(chan func(), 1)\nsend#(c@, %)\nv@ := get#(c@)" "func send#(c chan<- func(), f func()) { c <- f }\nfunc get#(c <-chan func()) func() { return <-c }",
  -- Tables
  st "table of structs" "table#(%)[\"b\"].f" "" "type S# struct { n int; f func() }\nfunc table#(f func()) map[string]S# { return map[string]S#{\"a\": {1, nil}, \"b\": {2, f}} }",
  st "map with a struct as the key" "m@[K#{1}]" "m@ := map[K#]func(){{1}: %}" "type K# struct{ n int }",
  st "map in a map" "m@[\"a\"][\"b\"]" "m@ := map[string]map[string]func(){}\nif m@[\"a\"] == nil { m@[\"a\"] = map[string]func(){} }\nm@[\"a\"][\"b\"] = %",
  st "key of a map" "v@" "var v@ func()\nfor k := range map[I#]bool{&T#{%}: true} { v@ = k.Do }" "type I# interface{ Do() }\ntype T# struct{ f func() }\nfunc (t *T#) Do() { t.f() }",
  st "list cut and copied" "d@[0]" "d@ := make([]func(), 1)\ncopy(d@, []func(){nil, %}[1:])",
  st "list with indexes" "[...]func(){2: %}[2]",
  st "append of a list" "l@[1]" "l@ := append([]func(){nil}, []func(){%}...)",
  st "slices.Concat" "slices.Concat([]func(){%}, nil)[0]" (imports := ["slices"]),
  st "slices.Collect" "slices.Collect(maps.Values(map[int]func(){1: %}))[0]" (imports := ["maps", "slices"]),
  st "slices.Insert and Reverse" "l@[1]" "l@ := slices.Insert([]func(){nil}, 0, %)\nslices.Reverse(l@)" (imports := ["slices"]),
  st "container/list" "l@.Front().Value.(func())" "l@ := list.New()\nl@.PushBack(%)" (imports := ["container/list"]),
  st "container/heap" "heap.Pop(h@).(T#).f" "h@ := &H#{}\nheap.Push(h@, T#{1, %})"
    "type T# struct { n int; f func() }\ntype H# []T#\nfunc (h H#) Len() int { return len(h) }\nfunc (h H#) Less(i, j int) bool { return h[i].n < h[j].n }\nfunc (h H#) Swap(i, j int) { h[i], h[j] = h[j], h[i] }\nfunc (h *H#) Push(x any) { *h = append(*h, x.(T#)) }\nfunc (h *H#) Pop() any { o := *h; x := o[len(o)-1]; *h = o[:len(o)-1]; return x }" ["container/heap"],
  st "heap that calls" "func() { h := &H#{1, 2}; less# = %; heap.Init(h) }" ""
    "var less# func()\ntype H# []int\nfunc (h H#) Len() int { return len(h) }\nfunc (h H#) Less(i, j int) bool { less#(); return h[i] < h[j] }\nfunc (h H#) Swap(i, j int) { h[i], h[j] = h[j], h[i] }\nfunc (h *H#) Push(x any) { *h = append(*h, x.(int)) }\nfunc (h *H#) Pop() any { o := *h; x := o[len(o)-1]; *h = o[:len(o)-1]; return x }" ["container/heap"],
  -- Types
  st "type switch on interfaces" "func() { do#(T#{%}) }" "" "type T# struct{ f func() }\nfunc (t T#) Close() { t.f() }\nfunc do#(x any) {\nswitch v := x.(type) {\ncase interface{ Open() }:\nv.Open()\ncase interface{ Close() }:\nv.Close()\n}\n}",
  st "type switch on two types" "func() { do#(&T#{%}) }" "" "type T# struct{ f func() }\nfunc (t *T#) Do() { t.f() }\nfunc do#(x any) {\nswitch v := x.(type) {\ncase T#, *T#:\nv.(interface{ Do() }).Do()\n}\n}",
  st "struct converted" "B#(a@).f" "a@ := A#{%}" "type A# struct{ f func() }\ntype B# struct{ f func() }",
  st "pointer converted" "(*B#)(a@).f" "a@ := &A#{%}" "type A# struct{ f func() }\ntype B# A#",
  st "list converted" "([]func())(l@)[0]" "l@ := Fs#{%}" "type Fs# []func()",
  st "interface to a smaller one" "s@.Do" "var b@ B# = T#{%}\nvar s@ S# = b@" "type S# interface{ Do() }\ntype B# interface { S#; More() }\ntype T# struct{ f func() }\nfunc (t T#) Do() { t.f() }\nfunc (T#) More() {}",
  st "interface in a struct in an interface" "o@.(W#).r.Do" "var o@ any = W#{T#{%}}" "type T# struct{ f func() }\nfunc (t T#) Do() { t.f() }\ntype W# struct{ r interface{ Do() } }",
  st "alias of a type" "A#{%}.f" "" "type T# struct{ f func() }\ntype A# = T#",
  st "type of a function" "h@(%)" "var h@ H# = func(f func()) func() { return f }" "type H# func(func()) func()",
  st "middle functions" "chain#(%, wrap#, wrap#)" "" "func wrap#(next func()) func() { return func() { next() } }\nfunc chain#(f func(), ms ...func(func()) func()) func() {\nfor _, m := range ms { f = m(f) }\nreturn f\n}",
  st "visitor" "func() { walk#(V#{%}, 2) }" "" "type Vis# interface{ Visit(int) Vis# }\ntype V# struct{ f func() }\nfunc (v V#) Visit(n int) Vis# { v.f(); return v }\nfunc walk#(v Vis#, n int) { if n > 0 && v != nil { walk#(v.Visit(n), n-1) } }",
  -- Reflection
  st "reflect method by name" "func() { reflect.ValueOf(T#{%}).MethodByName(\"Do\").Call(nil) }" "" "type T# struct{ F func() }\nfunc (t T#) Do() { t.F() }" ["reflect"],
  st "reflect field" "reflect.ValueOf(T#{%}).Field(0).Interface().(func())" "" "type T# struct{ F func() }" ["reflect"],
  st "reflect sets a field" "t@.F" "t@ := &T#{}\nreflect.ValueOf(t@).Elem().Field(0).Set(reflect.ValueOf(%))" "type T# struct{ F func() }" ["reflect"],
  st "reflect address of a field" "t@.F" "t@ := &T#{}\n*reflect.ValueOf(t@).Elem().Field(0).Addr().Interface().(*func()) = %" "type T# struct{ F func() }" ["reflect"],
  st "reflect map" "reflect.ValueOf(map[int]func(){1: %}).MapIndex(reflect.ValueOf(1)).Interface().(func())" (imports := ["reflect"]),
  st "template" "func() { template.Must(template.New(\"\").Parse(\"{{.Do}}\")).Execute(io.Discard, T#{%}) }" "" "type T# struct{ f func() }\nfunc (t T#) Do() string { t.f(); return \"\" }" ["io", "text/template"],
  -- Libraries that call back
  st "fmt.Formatter" "func() { _ = fmt.Sprint(T#{%}) }" "" "type T# struct{ f func() }\nfunc (t T#) Format(fmt.State, rune) { t.f() }" ["fmt"],
  st "Stringer in a struct" "func() { _ = fmt.Sprint(S#{T: T#{%}}) }" "" "type T# struct{ f func() }\nfunc (t T#) String() string { t.f(); return \"\" }\ntype S# struct { N int; T T# }" ["fmt"],
  st "TextMarshaler as a key" "func() { json.Marshal(map[T#]int{{&B#{%}}: 1}) }" "" "type B# struct{ f func() }\ntype T# struct{ b *B# }\nfunc (t T#) MarshalText() ([]byte, error) { t.b.f(); return []byte(\"1\"), nil }" ["encoding/json"],
  st "json.Unmarshaler" "func() { un# = %; var s S#; json.Unmarshal([]byte(`{\"T\":1}`), &s) }" "" "var un# func()\ntype T# struct{}\nfunc (*T#) UnmarshalJSON([]byte) error { un#(); return nil }\ntype S# struct{ T T# }" ["encoding/json"],
  st "io.Writer behind bufio" "func() { w := bufio.NewWriter(W#{%}); w.WriteString(\"x\"); w.Flush() }" "" "type W# struct{ f func() }\nfunc (w W#) Write(p []byte) (int, error) { w.f(); return len(p), nil }" ["bufio"],
  st "io.Copy with ReaderFrom" "func() { io.Copy(W#{%}, strings.NewReader(\"x\")) }" "" "type W# struct{ f func() }\nfunc (w W#) Write(p []byte) (int, error) { return len(p), nil }\nfunc (w W#) ReadFrom(io.Reader) (int64, error) { w.f(); return 0, nil }" ["io", "strings"],
  st "flag.Value" "func() { s := flag.NewFlagSet(\"\", flag.ContinueOnError); s.Var(V#{%}, \"v\", \"\"); s.Parse([]string{\"-v\", \"1\"}) }" "" "type V# struct{ f func() }\nfunc (V#) String() string { return \"\" }\nfunc (v V#) Set(string) error { v.f(); return nil }" ["flag"],
  st "sort.Sort of a reverse" "func() { sort.Sort(sort.Reverse(S#{%})) }" "" "type S# struct{ f func() }\nfunc (S#) Len() int { return 2 }\nfunc (s S#) Less(i, j int) bool { s.f(); return i < j }\nfunc (S#) Swap(i, j int) {}" ["sort"],
  st "strings.Map" "func() { strings.Map(func(r rune) rune { %(); return r }, \"x\") }" (imports := ["strings"]),
  st "regexp" "func() { regexp.MustCompile(\"x\").ReplaceAllStringFunc(\"x\", func(s string) string { %(); return s }) }" (imports := ["regexp"]),
  st "filepath.WalkDir" "func() { filepath.WalkDir(\".\", func(string, fs.DirEntry, error) error { %(); return fs.SkipAll }) }" (imports := ["io/fs", "path/filepath"]),
  st "context.AfterFunc" "func() { c, stop := context.WithCancel(context.Background()); d := make(chan int); context.AfterFunc(c, func() { %(); close(d) }); stop(); <-d }" (imports := ["context"]),
  st "time.AfterFunc" "func() { d := make(chan int); time.AfterFunc(0, func() { %(); close(d) }); <-d }" (imports := ["time"]),
  st "sync.OnceValue" "sync.OnceValue(func() func() { return % })()" (imports := ["sync"]),
  st "WaitGroup.Go" "func() { var w sync.WaitGroup; w.Go(%); w.Wait() }" (imports := ["sync"]),
  st "atomic.Value" "a@.Load().(func())" "var a@ atomic.Value\na@.Store(%)" (imports := ["sync/atomic"]),
  st "iter.Pull" "pull#(%)" "" "func pull#(f func()) func() { next, stop := iter.Pull(func(y func(func()) bool) { y(f) }); defer stop(); g, _ := next(); return g }" ["iter"],
  st "unsafe pointer" "(*(*func())(unsafe.Pointer(&v@)))" "v@ := %" (imports := ["unsafe"])]

private def morePlaces : Array Place := #[
  { name := "struct in a struct", top := "type Q# struct{ f func() }\ntype P# struct { n int; q Q# }", param := "p P#", arg := "P#{1, Q#{%}}", value := "p.q.f" },
  { name := "embedded in a pointer", top := "type Q# struct{ f func() }\nfunc (q *Q#) Do() { q.f() }\ntype P# struct{ *Q# }", param := "p P#", arg := "P#{&Q#{%}}", value := "p.Do" },
  { name := "generic parameter", top := "type P#[T any] struct{ x T }\nfunc (p *P#[T]) Get() T { return p.x }", param := "p *P#[func()]", arg := "&P#[func()]{%}", value := "p.Get()" },
  { name := "generic interface", top := "type I#[T any] interface{ Get() T }\ntype P#[T any] struct{ x T }\nfunc (p P#[T]) Get() T { return p.x }", param := "p I#[func()]", arg := "P#[func()]{%}", value := "p.Get()" },
  { name := "register of the package", top := "type R# struct{ m map[string]func() }\nfunc (r *R#) Add(n string, f func()) { if r.m == nil { r.m = map[string]func(){} }; r.m[n] = f }\nfunc (r *R#) Run(n string) { r.m[n]() }",
    own := "var g@ R#", put := "g@.Add(\"a\", %)", value := "func() { g@.Run(\"a\") }" },
  { name := "channel of structs", top := "type P# struct { n int; f func() }", own := "var g@ = make(chan P#, 1)", put := "g@ <- P#{1, %}", take := "c@ := <-g@", value := "c@.f" },
  { name := "map of lists", own := "var g@ = map[string][]func(){}", put := "g@[\"a\"] = append(g@[\"a\"], %)", value := "g@[\"a\"][0]" },
  { name := "pointer to a function", param := "p *func()", arg := "func() *func() { v := %; return &v }()", value := "(*p)" },
  { name := "array", param := "p [2]func()", arg := "[2]func(){1: %}", value := "p[1]" },
  { name := "fmt.Stringer in a list", imports := ["fmt"], top := "type P# struct{ f func() }\nfunc (p P#) String() string { p.f(); return \"\" }", param := "p []P#", arg := "[]P#{{%}}", value := "func() { _ = fmt.Sprint(p) }" },
  { name := "any with a field for reflection", imports := ["reflect"], top := "type P# struct{ F func() }", param := "p any", arg := "P#{%}", value := "reflect.ValueOf(p).Field(0).Interface().(func())" },
  { name := "atomic pointer of the package", imports := ["sync/atomic"], top := "type P# struct{ f func() }", own := "var g@ atomic.Pointer[P#]", put := "g@.Store(&P#{%})", value := "g@.Load().f" }]

private def moreLasts : Array Last := #[
  { name := "range over int", body := "for range 1 { %() }" }, { name := "switch", body := "switch f := %; { case f != nil: f() }" },
  { name := "variadic helper", body := "all#(nil, %)", top := "func all#(fs ...func()) { for _, f := range fs { if f != nil { f() } } }" },
  { name := "recursive helper", body := "deep#(3, %)", top := "func deep#(n int, f func()) { if n == 0 { f(); return }; deep#(n-1, f) }" },
  { name := "helper with a receiver", body := "R#{}.Run(%)", top := "type R# struct{}\nfunc (R#) Run(f func()) { f() }" },
  { name := "generic helper", body := "gen#(%)", top := "func gen#[F ~func()](f F) { f() }" }]

/-- Go with all of them. -/
def goMore : Vocabulary := { go with
  places := go.places ++ morePlaces
  -- In the head of a `switch` a literal of a struct needs brackets.
  steps := (go.steps ++ moreSteps).map fun s => { s with value := s!"({s.value})" }
  lasts := go.lasts ++ moreLasts }

end Coverage.Random
