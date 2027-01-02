module

public import CliTest.Suite.Grpc
public import Ir.Facts

public section

/-! Go functions that are kept somewhere and called there. Each case is asked from the code that calls, and from the
function that is called. What cannot be followed is a hole. -/

namespace CliTest.Suite

private structure Kept where
  says : String
  /-- The code that calls. It does not name the function. -/
  caller : String
  /-- The functions that it reaches. -/
  called : List String
  /-- The functions that it must not be said to reach. -/
  never : List String := []
  /-- What the answers are not sure of, since code outside of the project decides it. -/
  opens : String := ""
  code : String

private def cases : List Kept := [
  { says := "a field", caller := "B.Run", called := ["field"], never := ["param"], code := "
type B struct{ f func() }
func NewB() *B { return &B{f: field} }
func (b *B) Run() { b.f() }
func field() {}" },
  { says := "a struct literal without names of fields", caller := "Bare.Run", called := ["bare"], code := "
type Bare struct { n int; f func() }
func NewBare() Bare { return Bare{1, bare} }
func (b Bare) Run() { b.f() }
func bare() {}" },
  { says := "an assignment of a whole struct", caller := "Whole.Run", called := ["whole"], code := "
type Part struct{ f func() }
type Whole struct{ p Part }
func (w *Whole) set() { p := Part{f: whole}; w.p = p }
func (w Whole) Run() { w.p.f() }
func whole() {}" },
  { says := "a struct that becomes another type", caller := "To.Run", called := ["converted"], code := "
type From struct{ f func() }
type To struct{ f func() }
func convert() To { return To(From{f: converted}) }
func (t To) Run() { t.f() }
func converted() {}" },
  { says := "a field of an embedded struct", caller := "Outer.Run", called := ["embedded"], code := "
type Inner struct{ f func() }
type Outer struct{ *Inner }
func NewOuter() Outer { return Outer{&Inner{f: embedded}} }
func (o Outer) Run() { o.f() }
func embedded() {}" },
  { says := "a parameter", caller := "RunParam", called := ["param"], never := ["field"], code := "
func RunParam(f func()) { f() }
func giveParam() { RunParam(param) }
func param() {}" },
  { says := "a variadic parameter", caller := "RunAll", called := ["first", "second"], code := "
func RunAll(fs ...func()) { for _, f := range fs { f() } }
func giveAll() { RunAll(first, second) }
func first() {}
func second() {}" },
  { says := "the results of a call as arguments", caller := "RunBoth", called := ["left", "right"], code := "
func RunBoth(f, g func()) { f(); g() }
func both() (func(), func()) { return left, right }
func giveBoth() { RunBoth(both()) }
func left() {}
func right() {}" },
  { says := "a variable of the package", caller := "RunHook", called := ["hook"], code := "
var hooked func()
func setHook() { hooked = hook }
func RunHook() { hooked() }
func hook() {}" },
  { says := "a local variable that another function fills", caller := "RunLocal", called := ["filled"], code := "
func fill(p *func()) { *p = filled }
func RunLocal() { var f func(); fill(&f); f() }
func filled() {}" },
  { says := "a field whose address is taken", caller := "Addr.Run", called := ["address"], code := "
type Addr struct{ f func() }
func put(p *func()) { *p = address }
func (a *Addr) init() { put(&a.f) }
func (a *Addr) Run() { a.f() }
func address() {}" },
  { says := "a result, a named result and a pair", caller := "Results.Run", called := ["result", "namedResult"], code := "
type Results struct{ f, g func() }
func one() func() { return result }
func two() (f func(), err error) { f = namedResult; return }
func (r *Results) set() { r.f = one(); r.g, _ = two() }
func (r Results) Run() { r.f(); r.g() }
func result() {}
func namedResult() {}" },
  { says := "a slice, a map and a channel", caller := "Many.Run", called := ["inSlice", "copied", "inMap", "inChan"], code := "
type Many struct { s []func(); m map[string]func(); c chan func() }
func NewMany() *Many { return &Many{m: map[string]func(){}, c: make(chan func(), 1)} }
func newMany() *Many { return &Many{m: map[string]func(){}, c: make(chan func(), 1)} }
func (m *Many) add() {
	m.s = append(m.s, inSlice); m.m[\"a\"] = inMap; m.c <- inChan
	s := make([]func(), 1); m.s = s; copy(s, []func(){copied})
}
func (m *Many) Run() {
	m.s[0]()
	if f, ok := m.m[\"a\"]; ok { f() }
	select { case f := <-m.c: f(); default: }
}
func inSlice() {}
func copied() {}
func inMap() {}
func inChan() {}" },
  { says := "a method value and a method expression", caller := "Methods.Run", called := ["T.Value", "T.Expr"], code := "
type T struct{}
func (T) Value() {}
func (T) Expr() {}
type Methods struct { f func(); g func(T) }
func NewMethods() Methods { return Methods{f: T{}.Value, g: T.Expr} }
func (m Methods) Run() { m.f(); m.g(T{}) }" },
  { says := "a method value of an interface", caller := "Later.Run", called := ["Impl.Act"], code := "
type Actor interface{ Act() }
type Impl struct{}
func (Impl) Act() {}
type Later struct{ f func() }
func NewLater(a Actor) Later { return Later{a.Act} }
func (l Later) Run() { l.f() }" },
  { says := "the arguments and results of a call through an interface", caller := "Do.With", called := ["argument"], code := "
type Doer interface{ With(f func()) func() }
type Do struct{}
func (Do) With(f func()) func() { f(); return returned }
func AskDoer(d Doer) { d.With(argument)() }
func askDo() { AskDoer(Do{}) }
func argument() {}
func returned() {}" },
  { says := "a function that is given a function through a value", caller := "Chain.Run", called := ["next"], code := "
type Chain struct{ wrap func(func()) func() }
func NewChain() Chain { return Chain{func(f func()) func() { return func() { f() } }} }
func (c Chain) Run(g Given) { c.wrap(g.f)() }
type Given struct{ f func() }
func NewGiven() Given { return Given{next} }
func next() {}" },
  { says := "a method of a function type", caller := "serve", called := ["handled"], code := "
type Handler func()
func (h Handler) Serve() { h() }
func serve(s interface{ Serve() }) { s.Serve() }
func giveHandler() { serve(Handler(handled)) }
func handled() {}" },
  { says := "http.HandlerFunc", caller := "Listen", called := ["served"], code := "
func Listen(h http.Handler) { h.ServeHTTP(nil, nil) }
func giveListen() { Listen(http.HandlerFunc(served)) }
func served(http.ResponseWriter, *http.Request) {}" },
  { says := "an option", caller := "Build", called := ["optioned"], code := "
type Option func(*T)
func WithIt() Option { return func(*T) { optioned() } }
func Build(opts ...Option) { for _, o := range opts { o(nil) } }
func useBuild() { Build(WithIt()) }
func optioned() {}" },
  { says := "a function without a name, and not the function around it", caller := "Lit.Run", called := ["inside"], never := ["around"], code := "
type Lit struct{ f func() }
func NewLit() Lit { around(); return Lit{func() { inside() }} }
func (l Lit) Run() { l.f() }
func inside() {}
func around() {}" },
  { says := "defer and go", caller := "Async.Run", called := ["deferred", "started"], code := "
type Async struct{ f, g func() }
func NewAsync() Async { return Async{deferred, started} }
func (a Async) Run() { defer a.f(); go a.g() }
func deferred() {}
func started() {}" },
  { says := "an interface value", caller := "Any.Run", called := ["asserted", "switched"], never := ["field"], code := "
type Any struct{ x, y any }
type Special func(int)
func NewAny() Any { return Any{asserted, Special(switched)} }
func (a Any) Run() {
	a.x.(func())()
	switch f := a.y.(type) { case Special: f(1) }
}
func asserted() {}
func switched(int) {}" },
  { says := "generic code", caller := "Box.Run", called := ["boxed"], code := "
type Holder[X any] struct{ x X }
func (h *Holder[X]) Get() X { return h.x }
type Box struct{ h *Holder[func()] }
func NewBox() Box { return Box{&Holder[func()]{boxed}} }
func (b Box) Run() { b.h.Get()() }
func boxed() {}" },
  { says := "a function with a type parameter", caller := "Apply", called := ["applied"], code := "
func Apply[X any](x X, f func(X)) { f(x) }
func giveApply() { Apply(1, applied) }
func applied(int) {}" },
  { says := "a loop over a function", caller := "Seq.Run", called := ["yielding"], code := "
type Seq struct{ s func(func(int) bool) }
func NewSeq() Seq { return Seq{func(yield func(int) bool) { yielding(); yield(1) }} }
func (s Seq) Run() { for range s.s {} }
func yielding() {}" },
  { says := "callbacks of the standard library", caller := "Std.Run", called := ["less", "onceDone", "connected"], code := "
type Std struct { less func(i, j int) bool; done func(); once sync.Once; server http.Server }
func NewStd() *Std { return &Std{less: less, done: onceDone, server: http.Server{ConnState: connected}} }
func (s *Std) Run() { sort.Slice([]int{}, s.less); s.once.Do(s.done); s.server.ConnState(nil, 0) }
func less(i, j int) bool { return true }
func onceDone() {}
func connected(net.Conn, http.ConnState) {}" },
  { says := "what comes back from the standard library", caller := "Back.Run", called := ["loaded", "wrapped", "collected"], code := "
type Back struct { p atomic.Pointer[func()]; f func(); s []func() }
func NewBack() *Back {
	f := loaded
	b := &Back{f: sync.OnceFunc(wrapped), s: slices.Collect(maps.Values(map[int]func(){1: collected}))}
	b.p.Store(&f)
	return b
}
func (b *Back) Run() { (*b.p.Load())(); b.f(); b.s[0]() }
func loaded() {}
func wrapped() {}
func collected() {}" },
  { says := "a method that code outside of the repository can call", caller := "Raw.Control", called := ["controlled"], code := "
type Raw struct{ syscall.RawConn }
func (Raw) Control(f func(uintptr)) error { f(0); return nil }
func useRaw(c syscall.RawConn) { c.Control(controlled) }
func rawly() { useRaw(Raw{}) }
func controlled(uintptr) {}" },
  { says := "a method that a struct has from an interface inside of it", caller := "actOn", called := ["Impl.Act"], code := "
type Acting interface{ Act() }
type Wrapping struct{ Actor }
func actOn(a Acting) { a.Act() }" },
  { says := "a method of a function that a struct embeds", caller := "Coat.Go", called := ["Hand.Serve", "greeted"], code := "
type Hand func()
func (h Hand) Serve() { h() }
type Coat struct{ *Middle }
type Middle struct{ Hand }
func NewCoat() Coat { return Coat{&Middle{Hand(greeted)}} }
func (i Coat) Go() { i.Serve() }
func greeted() {}" },
  { says := "the same through an interface", caller := "hands", called := ["Fist.Knock", "knocked"], code := "
type Fist func()
func (f Fist) Knock() { f() }
type Glove struct{ Fist }
type Knocker interface{ Knock() }
func giveGlove() { hands(Glove{knocked}) }
func hands(k Knocker) { k.Knock() }
func knocked() {}" },
  { says := "the same as a method with its receiver as an argument", caller := "express", called := ["Paw.Wave", "waved"], code := "
type Paw func()
func (p Paw) Wave() { p() }
type Cat struct{ Paw }
func NewCat() Cat { return Cat{waved} }
func express(c Cat) { f := Cat.Wave; f(c) }
func waved() {}" },
  { says := "the same in the standard library", caller := "listens", called := ["paged"], code := "
type Page struct{ http.HandlerFunc }
func NewPage() Page { return Page{paged} }
func listens(p Page) { http.ListenAndServe(\"\", p) }
func listening() { listens(NewPage()) }
func paged(http.ResponseWriter, *http.Request) {}" },
  { says := "new of a value", caller := "Ptr.Run", called := ["pointed"], code := "
type Ptr struct{ p *func() }
func NewPtr() Ptr { return Ptr{new(pointed)} }
func (p Ptr) Run() { (*p.p)() }
func pointed() {}" },
  { says := "a function in a panic", caller := "catches", called := ["thrown"],
    -- A library can panic with what the project gave it, as `template.Must(t, err)` does with an error. So `recover` can give back that, and a library here gives functions.
    opens := "calls a function that code outside of the project gives", code := "
func throws() { defer catches(); panic(thrown) }
func catches() { recover().(func())() }
func thrown() {}" },
  { says := "a struct type without a name in an interface", caller := "unpacks", called := ["packed"], code := "
func packs() any { return []*struct{ pack func() }{{packed}} }
func unpacks(x any) { x.([]*struct{ pack func() })[0].pack() }
func packed() {}" },
  { says := "the same in a type switch", caller := "switches", called := ["inSwitch"], code := "
func switchable() any { return struct{ in struct{ sw func() } }{struct{ sw func() }{inSwitch}} }
func switches(x any) { switch y := x.(type) { case struct{ in struct{ sw func() } }: y.in.sw() } }
func inSwitch() {}" },
  { says := "a kept function that starts the one around it again", caller := "Again.Run", called := ["again"], code := "
type Again struct{ f func() }
var theAgain Again
func again() { theAgain.f = func() { again() } }
func (a Again) Run() { a.f() }" },
  { says := "a struct type without a name that has the methods of what it embeds", caller := "stores", called := ["getter.Get", "putter.Put"], code := "
type Store interface { Get(); Put() }
type getter struct{}
func (getter) Get() {}
type putter struct{}
func (*putter) Put() {}
func giveStore() { stores(&struct { getter; *putter }{}) }
func stores(s Store) { s.Get(); s.Put() }" },
  { says := "a method of a constraint that names types", caller := "measure", called := ["Meters.Size", "Feet.Size"], never := ["Text.Size"], code := "
type Meters int
func (Meters) Size() {}
type Feet int
func (Feet) Size() {}
type Text string
func (Text) Size() {}
func measures() { measure(Meters(1)); measure(Feet(1)) }
func measure[T interface { ~int; Size() }](n T) { n.Size() }" },
  { says := "a method of a constraint for a pointer to another parameter", caller := "loads", called := ["Conf.Set"], code := "
type Conf struct{}
func (*Conf) Set() {}
func loadConf() { loads[Conf]() }
func loads[T any, P interface { *T; Set() }]() { P(new(T)).Set() }" }]

private def imports := ["maps", "net", "net/http", "slices", "sort", "sync", "sync/atomic", "syscall"]

private def goFile (imports : List String) (code : List String) : String :=
  "package v\n\nimport (\n" ++ String.join (imports.map fun i => s!"\t\"{i}\"\n") ++ ")\n" ++ "\n".intercalate code ++ "\n"

private def ask (name : String) (back : Bool := false) : List String :=
  ["ask", s!"code:v.{name}", "--use", "grpc"] ++ if back then ["--back"] else []

def values : Suite where
  name := "Values"
  run c := do
    let p ← c.project "values" [("go.mod", "module example.test/v\n\ngo 1.26.0\n"), ("v.go", goFile imports (cases.map (·.code)))]
    for k in cases do
      p.case k.says do
        let opens (j : Lean.Json) : CheckM Unit := unless k.opens == "" do openFor j k.opens
        let j ← p.answer 0 (ask k.caller)
        opens j
        for f in k.called do reaches j s!"code:v.{f}"
        for f in k.never do noReach j s!"code:v.{f}"
        for f in k.called do
          let j ← p.answer 0 (ask f true)
          reaches j s!"code:v.{k.caller}"; opens j
    p.case "a function fits a call with its own type" do
      let sizes : Std.HashMap String (List Ir.Program.Shape) := .ofList [("f", ["1", "(string)()"]), ("g", ["1"]), ("h", ["1", "(?)()"])]
      -- `g` is one whose type nobody says, and of the last one nothing is known.
      for (call, want) in [("(string)()", [true, true, true, true]), ("(int)()", [false, true, true, true]), ("1", [true, true, true, true]), ("2", [false, false, false, true])] do
        expectEq call (["f", "g", "h", "nobody says"].map (Ir.Program.fitting sizes call)) want
    p.case "a rule" do
      p.write "mitos.toml" "use = [\"grpc\"]\n\n[[rule]]\nsays = \"it never runs that\"\nfrom = \"B.Run\"\nnever = [\"v.field\"]\n"
      let r ← p.run ["rules"]; r.code? 1; r.says ["[BROKEN] it never runs that", "v.B.Run", "v.field"]
    -- Such a hole is about functions that are kept somewhere. `onlyCalled` is not, so nothing can lead to it unseen.
    p.case "what cannot be followed" do
      p.write "hole.go" (goFile ["reflect", "unsafe"] ["
func Reflected(x any) { reflect.ValueOf(x).Call(nil) }
func Pointed(p unsafe.Pointer) { (*(*func())(p))() }
type Cast struct{ f func() }
func cast(p unsafe.Pointer) *Cast { return (*Cast)(p) }
func (c *Cast) Run() { c.f() }
func onlyCalled() {}
func calls() { onlyCalled() }
func keepsItself(chan bool) { Reflected(keepsItself) }"])
      openFor (← p.answer 3 (ask "Reflected")) "hole.go:8 calls (reflect.Value).Call"
      openFor (← p.answer 3 (ask "Pointed")) "hole.go:9 calls a function that"
      openFor (← p.answer 3 (ask "Cast.Run")) "hole.go:12 calls a function that"
      openFor (← p.answer 3 (ask "field" true)) "calls (reflect.Value).Call"
      openFor (← p.answer 3 (ask "T.Value" true)) "calls (reflect.Value).Call"
      openFor (← p.answer 3 (ask "keepsItself" true)) "calls (reflect.Value).Call"
      reaches (← p.answer 0 (ask "onlyCalled" true)) "code:v.calls"
      -- Reflection can change what each field has.
      let j ← p.answer 3 (ask "B.Run"); reaches j "code:v.field"; openFor j "calls (reflect.Value).Call"

end CliTest.Suite
