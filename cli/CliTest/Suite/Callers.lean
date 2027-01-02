module

public import CliTest.Suite.Grpc

public section

/-! A function that is handed to another one, which only calls it. Each caller leads to what it hands over itself, and not
to what the others do. Where the function is kept, or that is not sure, each one still leads to all of them. -/

namespace CliTest.Suite

private structure Handed where
  says : String
  code : String
  /-- Ways that are there. -/
  yes : List (String × String)
  no : List (String × String) := []
  /-- Ways that are in the answer and only can be there (`cli/README.md`, "Two callers of one interface"). -/
  maybe : List (String × String) := []

/-- `A` and `B` hand `x` and `y` to `Run`, all with this in front. -/
private def pair (n : String) : String :=
  s!"\nfunc {n}A() \{ {n}Run({n}x) }\nfunc {n}B() \{ {n}Run({n}y) }\nfunc {n}x() \{}\nfunc {n}y() \{}\n"

/-- `Run` only calls what it gets. -/
private def called (n says code : String) (yes : List (String × String) := []) (no : List (String × String) := []) : Handed :=
  { says, code := code ++ pair n
    yes := [("A", "x"), ("B", "y"), ("Run", "x"), ("Run", "y")].map (fun (a, b) => (n ++ a, n ++ b)) ++ yes
    no := [("A", "y"), ("B", "x")].map (fun (a, b) => (n ++ a, n ++ b)) ++ no }

/-- `Run` calls what it gets, and keeps it too. What `B` gave can run later, but not because of `A`. What is said here was compared with what Go really runs. -/
private def kept (n says code : String) (yes : List (String × String) := []) : Handed := called n says code yes

/-- The same, but the answer is wider than what runs: `A` can also have `y`. -/
private def wide (n says code : String) (yes : List (String × String) := []) : Handed := { called n says code yes with no := [] }

/-- `Run` gives it to a library that can keep it. So `A` can also have `y`, and the answer says that it only can be. -/
private def loosely (n says code : String) : Handed := { called n says code with no := [], maybe := [(n ++ "A", n ++ "y"), (n ++ "B", n ++ "x")] }

/-- `Run` only keeps what it gets, so neither `A` nor `B` runs anything. -/
private def keeps (n says code : String) (yes : List (String × String) := []) : Handed :=
  { says, code := code ++ pair n, yes
    no := [("A", "x"), ("A", "y"), ("B", "x"), ("B", "y")].map fun (a, b) => (n ++ a, n ++ b) }

private def cases : List Handed := [
  called "one" "a call" "func oneRun(f func()) { if f != nil { f() } }",
  called "two" "two parameters" "
func twoRun(f func()) { twoBoth(f, twoz) }
func twoBoth(f, g func()) { f(); g() }
func twoz() {}" [("twoA", "twoz"), ("twoBoth", "twoy"), ("twoBoth", "twoz")],
  called "far" "handed on through two functions" "
func farRun(f func()) { farther(f) }
func farther(f func()) { farthest(f) }
func farthest(f func()) { f() }" [("farther", "farx"), ("farthest", "farx"), ("farthest", "fary")],
  called "again" "recursion" "func againRun(f func()) { f(); againRun(f) }",
  called "later" "defer and go, also in a function that runs at once" "
func laterRun(f func()) { defer f(); go f(); defer func() { f() }(); go func() { f() }() }",
  called "local" "a local variable" "func localRun(f func()) { g := f; g() }",
  called "all" "a variadic parameter" "func allRun(fs ...func()) { for _, f := range fs { f() } }",
  called "method" "a method" "
type methodT struct{}
func (methodT) Do(f func()) { f() }
func methodRun(f func()) { methodT{}.Do(f) }
type methodF struct{ g, f func() }
func methodC(t methodF) { methodT.Do(methodT{}, t.f) }
func methodSet() methodF { return methodF{f: methodz} }
func methodz() {}" [("methodC", "methodz"), ("methodT.Do", "methodx"), ("methodT.Do", "methody")] [("methodA", "methodz"), ("methodC", "methodx")],
  { says := "generic code", code := "
func eachRun[X any](xs []X, f func(X)) { for _, x := range xs { f(x) } }
func eachA() { eachRun([]int{1}, eachx) }
func eachB() { eachRun([]string{\"\"}, eachy) }
func eachx(int) {}
func eachy(string) {}"
    yes := [("eachA", "eachx"), ("eachB", "eachy"), ("eachRun", "eachx"), ("eachRun", "eachy")], no := [("eachA", "eachy"), ("eachB", "eachx")] },
  { says := "an interface", code := "
type Actor interface{ Act(f func()) }
type Player struct{}
func (Player) Act(f func()) { f() }
func actA(a Actor) { a.Act(actx) }
func actB(a Actor) { a.Act(acty) }
func actx() {}
func acty() {}"
    yes := [("actA", "actx"), ("actB", "acty"), ("Actor.Act", "actx"), ("Actor.Act", "acty"), ("Player.Act", "actx"), ("Player.Act", "acty")]
    maybe := [("actA", "acty"), ("actB", "actx")] },
  { says := "functions without a name", code := "
func litRun(f func()) { f() }
func litA() { litRun(func() { litx() }) }
func litB() { go func() { litRun(func() { lity() }) }() }
func litx() {}
func lity() {}"
    yes := [("litA", "litx"), ("litB", "lity"), ("litRun", "litx"), ("litRun", "lity")], no := [("litA", "lity"), ("litB", "litx")] },
  -- These callers do not write the name of what they hand over.
  called "from" "what is handed over comes from a field, a variable, a result, a slice and an interface value" "
func fromRun(f func()) { f() }
type fromT struct{ f func() }
var fromV func()
func fromSet(t *fromT) []any { t.f = fromField; fromV = fromVar; return []any{fromAny} }
func fromMake() func() { return fromResult }
func fromTwo() (func(), error) { return fromPair, nil }
func fromC(t fromT) { fromRun(t.f) }
func fromD() { fromRun(fromV) }
func fromE() { fromRun(fromMake()) }
func fromF() { f, _ := fromTwo(); fs := []func(){f}; fromRun(fs[0]) }
func fromG(x any) { fromRun(x.(func())) }
func fromH(g func()) { func() { fromRun(g) }() }
func fromI() { fromH(fromParam) }
func fromField() {}
func fromVar() {}
func fromResult() {}
func fromPair() {}
func fromAny() {}
func fromParam() {}" [("fromC", "fromField"), ("fromD", "fromVar"), ("fromE", "fromResult"), ("fromF", "fromPair"),
    ("fromI", "fromParam"), ("fromH", "fromParam"), ("fromRun", "fromField"), ("fromRun", "fromResult"), ("fromRun", "fromParam")]
    [("fromA", "fromField"), ("fromC", "fromVar"), ("fromD", "fromResult"), ("fromE", "fromPair"), ("fromF", "fromParam"), ("fromI", "fromx")],
  kept "field" "kept in a field" "
type fieldT struct{ f func() }
func (t *fieldT) Later() { t.f() }
var fieldV fieldT
func fieldRun(f func()) { f(); fieldV.f = f }" [("fieldT.Later", "fieldx"), ("fieldT.Later", "fieldy")],
  kept "hook" "kept in a variable" "
var hookV func()
func hookRun(f func()) { f(); hookV = f }
func hookLater() { hookV() }" [("hookLater", "hookx"), ("hookLater", "hooky")],
  kept "back" "given back" "
func backRun(f func()) func() { f(); return f }
func backLater() { backRun(backx)() }" [("backLater", "backx")],
  keeps "wrap" "kept by a function that is given back" "
func wrapRun(f func()) func() { return func() { f() } }
func wrapLater() { wrapRun(wrapx)() }
func wrapOther(g func()) { g() }
func wrapGive() { wrapOther(wrapRun(wrapy)) }" [("wrapLater", "wrapx"), ("wrapGive", "wrapy"), ("wrapOther", "wrapy")],
  kept "chan" "sent" "
var chanC = make(chan func())
func chanRun(f func()) { f(); chanC <- f }
func chanLater() { (<-chanC)() }" [("chanLater", "chanx"), ("chanLater", "chany")],
  kept "lib" "given to a library" "func libRun(f func()) { f(); time.AfterFunc(1, f) }",
  kept "any" "kept as an interface value" "
var anyV any
func anyRun(f func()) { f(); anyV = f }
func anyLater() { anyV.(func())() }" [("anyLater", "anyx"), ("anyLater", "anyy")],
  kept "pass" "handed on to a function that keeps it" "
var passV func()
func passKeep(f func()) { passV = f }
func passRun(f func()) { f(); passKeep(f) }
func passLater() { passV() }" [("passLater", "passx"), ("passLater", "passy")],
  called "in" "handed on inside of another function" "
func inDo(f func()) { f() }
func inRun(f func()) { inDo(func() { f() }) }" [("inDo", "inx"), ("inDo", "iny"), ("inRun.func1", "inx")],
  called "far2" "handed on inside of two other functions, and one of them has a method" "
type far2T struct{}
func (far2T) Do(f func()) { func() { f() }() }
func far2In(f func()) { far2T{}.Do(func() { f() }) }
func far2Run(f func()) { far2In(func() { f() }) }" [("far2In", "far2x"), ("far2T.Do", "far2x"), ("far2T.Do", "far2y"), ("far2Run.func1", "far2y")],
  keeps "slip" "handed on inside of another function that keeps it" "
var slipV func()
func slipDo(f func()) { slipV = f }
func slipRun(f func()) { slipDo(func() { f() }) }
func slipLater() { slipV() }" [("slipLater", "slipx"), ("slipLater", "slipy")],
  called "inner" "in a function without a name, that stays in a variable" "func innerRun(f func()) { g := func() { f() }; g(); defer g(); go g() }"
    [("innerRun.func1", "innerx"), ("innerRun.func1", "innery")],
  loosely "group" "in one for errgroup" "
func groupRun(f func()) { var g errgroup.Group; for range 2 { g.Go(func() error { f(); return nil }) }; g.Wait() }",
  called "once" "in one for sync" "
var onceV sync.Once
func onceRun(f func()) { onceV.Do(func() { f() }) }",
  called "deep" "in one inside of another one" "func deepRun(f func()) { func() { g := func() { go func() { f() }() }; g() }() }"
    [("deepRun.func2", "deepx"), ("deepRun.func3", "deepy")],
  called "walk" "in one that calls itself" "
func walkRun(f func()) { var g func(int); g = func(n int) { if n > 0 { f(); g(n - 1) } }; g(3) }",
  called "swap" "in one, and two parameters that change places" "
func swapRun(f func()) { swapTwo(f, swapz, 1) }
func swapTwo(f, g func(), n int) { h := func() { f(); g(); if n > 0 { swapTwo(g, f, n-1) } }; h() }
func swapz() {}" [("swapA", "swapz"), ("swapTwo", "swapy"), ("swapTwo.func1", "swapy"), ("swapTwo", "swapz")],
  called "many" "in one, a variadic parameter" "func manyRun(fs ...func()) { for _, f := range fs { go func() { f() }(); g := func() { f() }; g() } }",
  called "gen" "in one, generic code" "
func genRun(f func()) { genOf(f, 1) }
func genOf[X any](f func(), x X) { g := func() { f(); _ = x }; g() }
func genC() { genOf(genz, \"\") }
func genz() {}" [("genC", "genz"), ("genOf", "genz"), ("genOf", "genx")] [("genA", "genz"), ("genC", "genx")],
  kept "beside" "called in a function without a name, by another one" "func besideRun(f func()) { g := func() { f() }; h := func() { g() }; h() }"
    [("besideRun.func2", "besidex"), ("besideRun.func2", "besidey")],
  -- The loop gives its body to `Items`, and that calls it.
  called "loop" "called in the body of a loop over a function" "
func loopItems(yield func(int) bool) { yield(1) }
func loopRun(f func()) { for range loopItems { f() } }" [("loopItems", "loopx"), ("loopItems", "loopy")],
  -- The body of a loop over a function is a function that the holder hands over, as `x` and `y` are above.
  { says := "loops over one function", code := "
func lapAll(yield func(int) bool) { yield(1) }
func lapBig() { for range lapAll { lapBody() }; lapAfter() }
func lapSmall() { for range lapAll {} }
func lapEnd() int { for range lapAll { defer lapDefer(); if lapIf() { return lapReturn() }; for range lapAll { lapInner(); break } }; return 0 }
func lapOne() { for range lapAll { lapLit := func() { lapInLit() }; lapLit(); continue } }
func lapBody() {}
func lapAfter() {}
func lapDefer() {}
func lapIf() bool { return true }
func lapReturn() int { return 1 }
func lapInner() {}
func lapInLit() {}"
    yes := [("lapBig", "lapBody"), ("lapBig", "lapAfter"), ("lapAll", "lapBody"), ("lapEnd", "lapDefer"), ("lapEnd", "lapIf"), ("lapEnd", "lapReturn"),
      ("lapEnd", "lapInner"), ("lapEnd.func1", "lapInner"), ("lapEnd.func2", "lapInner"), ("lapAll", "lapReturn"), ("lapAll", "lapInner"), ("lapAll", "lapInLit"),
      ("lapOne", "lapInLit"), ("lapBig.func1", "lapBody")]
    no := [("lapSmall", "lapBody"), ("lapSmall", "lapAfter"), ("lapSmall", "lapInner"), ("lapAll", "lapAfter"), ("lapBig", "lapInner"), ("lapBig.func1", "lapAfter"), ("lapEnd", "lapBody")] },
  { says := "loops over a method, over generic code and through an interface", code := "
type gotT struct{}
func (gotT) Each(yield func(int) bool) { yield(1) }
func gotA() { for range (gotT{}).Each { gotx() } }
func gotB() { for range (gotT{}).Each { got2() } }
func gotOf[X any](yield func(X) bool) { var x X; yield(x) }
func gotC() { for range gotOf[int] { gotx() } }
func gotD() { for range gotOf[string] { got2() } }
type gotI interface{ Each(yield func(int) bool) }
func gotE(i gotI) { for range i.Each { got3() } }
func gotx() {}
func got2() {}
func got3() {}"
    yes := [("gotA", "gotx"), ("gotB", "got2"), ("gotC", "gotx"), ("gotD", "got2"), ("gotT.Each", "gotx"), ("gotT.Each", "got2"),
      ("gotOf", "gotx"), ("gotOf", "got2"), ("gotE", "got3")]
    no := [("gotA", "got2"), ("gotB", "gotx"), ("gotC", "got2"), ("gotD", "gotx"), ("gotE", "gotx")] },
  { says := "an iterator that is made of another one, and one that a field keeps", code := "
type sieveT struct{ all iter.Seq[int] }
func sieveMake() iter.Seq[int] { return func(yield func(int) bool) { yield(1) } }
func sieve(s iter.Seq[int]) iter.Seq[int] { return func(yield func(int) bool) { for n := range s { if !yield(n) { return } } } }
func sieveSet() sieveT { return sieveT{sieve(sieveMake())} }
func sieveA(t sieveT) { for range t.all { sievex() } }
func sieveB(t sieveT) { for range t.all { sievey() } }
func sieveC() { for range sieveMake() { sievez() } }
func sievex() {}
func sievey() {}
func sievez() {}"
    yes := [("sieveA", "sievex"), ("sieveB", "sievey"), ("sieveC", "sievez"),
      -- To make an iterator runs none of its bodies.
      ("sieve.func1", "sievey"), ("sieveMake.func1", "sievex")]
    no := [("sieveA", "sievey"), ("sieveB", "sievex"), ("sieveA", "sievez"), ("sieveC", "sievex"), ("sieveSet", "sievex")] },
  -- `heldAll` is a value too, so a loop over it leads to the bodies of all, and not to what comes after a loop. `heldMake` gives one back, and its loops stay apart.
  { says := "loops over a function that is kept, given back or pulled", code := "
func heldAll(yield func(int) bool) { yield(1) }
type heldT struct{ all iter.Seq[int] }
func heldSet() heldT { return heldT{heldAll} }
func (t heldT) Run() { for range t.all { heldx() }; heldz() }
func heldPull() { next, stop := iter.Pull(iter.Seq[int](heldAll)); defer stop(); next(); heldz() }
func heldMake() iter.Seq[int] { return func(yield func(int) bool) { heldMade(); yield(1) } }
func heldA() { for range heldMake() { heldx() }; heldz() }
func heldB() { for range heldMake() { held2() } }
func heldLib() { for range maps.Keys(map[int]int{}) { heldx() }; for range slices.Values([]int{1}) { held2() } }
func heldMade() {}
func heldx() {}
func held2() {}
func heldz() {}"
    yes := [("heldAll", "heldx"), ("heldT.Run", "heldx"), ("heldT.Run", "heldAll"), ("heldPull", "heldAll"), ("heldA", "heldMade"), ("heldA", "heldx"), ("heldB", "held2"), ("heldB", "heldMade"),
      ("heldMake.func1", "held2"), ("heldLib", "heldx"), ("heldLib", "held2")]
    no := [("heldA", "held2"), ("heldB", "heldx"), ("heldAll", "heldz"), ("heldB", "heldz"), ("heldMake", "heldz"), ("heldLib", "heldz")] },
  kept "inset" "changed in a function without a name" "
func insetRun(f func()) { g := func() { f = insetOwn }; g(); f() }
func insetOwn() {}" [("insetA", "insetOwn"), ("insetRun", "insetOwn")],
  kept "addr" "changed by its address" "
func addrRun(f func()) { p := &f; g := func() { f() }; *p = addrOwn; g() }
func addrOwn() {}" [("addrA", "addrOwn"), ("addrRun", "addrOwn")],
  wide "infield" "called in a function without a name that is kept in a field" "
type infieldT struct{ f func() }
func (t *infieldT) Later() { t.f() }
var infieldV infieldT
func infieldRun(f func()) { g := func() { f() }; g(); infieldV.f = g }" [("infieldT.Later", "infieldx"), ("infieldT.Later", "infieldy")],
  keeps "inpass" "called in one that another function keeps" "
var inpassV func()
func inpassKeep(f func()) { inpassV = f }
func inpassRun(f func()) { inpassKeep(func() { f() }) }
func inpassLater() { inpassV() }" [("inpassLater", "inpassx"), ("inpassLater", "inpassy")],
  keeps "inchan" "called in one that is sent" "
var inchanC = make(chan func())
func inchanRun(f func()) { inchanC <- func() { f() } }
func inchanLater() { (<-inchanC)() }" [("inchanLater", "inchanx"), ("inchanLater", "inchany")],
  keeps "inlist" "called in one that is given back in a slice" "
func inlistRun(f func()) []func() { fs := []func(){func() { f() }}; return fs }
func inlistLater() { inlistRun(inlistx)[0]() }" [("inlistLater", "inlistx")],
  keeps "inmethod" "called in one whose method is kept" "
type inmethodF func()
func (f inmethodF) Serve() { f() }
var inmethodV func()
func inmethodRun(f func()) { inmethodV = inmethodF(func() { f() }).Serve }
func inmethodLater() { inmethodV() }" [("inmethodLater", "inmethodx"), ("inmethodF.Serve", "inmethody")],
  kept "inlib" "called in one that is given to another library" "func inlibRun(f func()) { time.AfterFunc(1, func() { f() }) }",
  kept "set" "changed before it is called" "
func setRun(f func()) { if f == nil { f = setOwn }; f() }
func setOwn() {}" [("setA", "setOwn"), ("setRun", "setOwn")],
  kept "value" "the function that calls it is a value itself" "
var valueV = valueRun
func valueRun(f func()) { f() }
func valueLater() { valueV(valuez) }
func valueStore() { valueV = valueRun }
func valuez() {}" [("valueLater", "valuez")],
  kept "impl" "an interface with a method that keeps it" "
type Keeper interface{ Keep(f func()) }
type implT struct{ f func() }
func (t *implT) Keep(f func()) { f(); t.f = f }
func (t *implT) Later() { t.f() }
func implRun(f func()) { f(); var k Keeper = &implT{}; k.Keep(f) }" [("implT.Later", "implx"), ("implT.Later", "imply")]]

private def v (name : String) := "code:v." ++ name
private def one := "package v\n\nfunc Run(f func()) { f() }\nfunc A() { Run(x) }\nfunc B() { Run(y) }\nfunc x() {}\nfunc y() {}\n"
private def mod := ("go.mod", "module example.test/v\n\ngo 1.24\n")
private def withSync := [("go.mod", "module example.test/v\n\ngo 1.26.0\n\nrequire golang.org/x/sync v0.25.0\n"),
  ("go.sum", "golang.org/x/sync v0.25.0 h1:dJnifr0nMV8/SBnBvdo4eSGGnrc3O4FFx6IqvtLcmRs=\ngolang.org/x/sync v0.25.0/go.mod h1:sUUOizhqBxiL6pEWpqNLUiaJn1ShEbZ6BBqskPbjZm0=\n")]
/-- How sure the answer is of this name, if it has it. -/
private def graded (j : Lean.Json) (name : String) : IO (Option String) := do
  for x in ← allItems j "reached" do if s!"{← text x "kind"}:{← text x "name"}" == name then return some (← text x "grade")
  return none
private def ask (args : List String) := ["ask", "--use", "grpc"] ++ args

/-- All that a person or a program is shown. The second point of `Run` is in none of it. -/
private def shown (p : Project) (args : List String) (code : UInt32 := 0) : CheckM Ran := do
  let r ← p.run args; r.code? code; r.silent "at the start"; return r

def callers : Suite where
  name := "Callers"
  run c := do
    let p ← c.project "callers" (withSync ++ [("v.go", "package v\n\nimport (\n\t\"golang.org/x/sync/errgroup\"\n\t\"iter\"\n\t\"maps\"\n\t\"slices\"\n\t\"sync\"\n\t\"time\"\n)\n" ++ "\n".intercalate (cases.map (·.code)))])
    for k in cases do
      p.case k.says do
        for a in ((k.yes ++ k.no ++ k.maybe).map (·.1)).eraseDups do
          let j ← p.answer 0 (ask [v a])
          for (_, b) in k.yes.filter (·.1 == a) do reaches j (v b)
          let all ← reached j
          for (_, b) in k.no.filter (·.1 == a) do expect s!"{a} does not reach {b}" (!all.contains (v b)) s!"{all}"
          for (_, b) in k.maybe.filter (·.1 == a) do expect s!"{a} can reach {b}, and no line says it" (["fits", "only by a library"].contains ((← graded j (v b)).getD "")) s!"{all}"
        for b in ((k.yes ++ k.no ++ k.maybe).map (·.2)).eraseDups do
          let j ← p.answer 0 (ask [v b, "--back"])
          let all ← reached j
          for (a, _) in k.yes.filter (·.2 == b) do expect s!"{b} is reached by {a}" (all.contains (v a)) s!"{all}"
          for (a, _) in k.no.filter (·.2 == b) do expect s!"{b} is not reached by {a}" (!all.contains (v a)) s!"{all}"
          for (a, _) in k.maybe.filter (·.2 == b) do expect s!"{b} can be reached by {a}, and no line says it" (["fits", "only by a library"].contains ((← graded j (v a)).getD "")) s!"{all}"
    let q ← c.project "one" [mod, ("v.go", one), ("mitos.toml", "use = [\"grpc\"]\n")]
    q.case "the function has one name in each answer" do
      (← shown q ["ask", "A", "--to", "y"]).says ["Does code v.A lead to code v.y? no, unless the code hands it on as data", "basis: Go's type checker"]
      (← shown q ["ask", "Run", "--to", "y"]).says ["Does code v.Run lead to code v.y? yes, in 1 step\n", "v.y  v.go:3"]
      (← shown q ["ask", "y", "--to", "Run", "--back"]).says ["Does code v.y come from code v.Run? yes, in 1 step, backwards\n"]
      (← shown q ["ask", "Run"]).says ["code v.Run (v.go:3), what does it reach: 2 names\n", "v.x  v.go:3", "v.y  v.go:3"]
      (← shown q ["ask", "code:Run", "--back"]).says ["code v.Run (v.go:3), what reaches it: 2 names\n"]
      (← shown q ["ask", "y", "--back"]).says ["code v.y (v.go:7), what reaches it: 2 names\n", "v.Run  v.go:3"]
      expectEq "what leads to y" (← reached (← q.answer 0 ["ask", "y", "--back"])) ["code:v.B", "code:v.Run"]
      discard <| shown q ["ask", "y", "--back", "--json"]; discard <| shown q ["ask", "Run", "--json"]
      q.append "v.go" "type T struct{}\nfunc (T) Run() {}\n"
      (← shown q ["ask", "Run"]).says ["2 things are named Run. Here is each.\n", "code v.Run (v.go:3), what does it reach: 2 names\n", "code v.T.Run (v.go:"]
    q.case "one step" do
      (← shown q ["ask", "v.Run", "--direct"]).says ["missing: none by name; what is called as a value at v.go:3 is not looked at, and --signature asks it\n", "v.Run (v.go:3), what does it use: 1 name\n"]
      -- It calls its parameter, and the line has no name of what that can be.
      (← shown q ["ask", "v.Run", "--direct", "--signature"]).says ["what does it use: 3 names", "  v.x  v.go:3", "  v.y  v.go:3", "missing: none\n"]
      -- No value is called in it, so the line has nothing to add.
      (← shown q ["ask", "v.A", "--direct"]).says ["missing: none\n"]
      let users (more : List String) := do (← items (← q.answer 0 (["uses", v "y", "--json"] ++ more)) "uses").mapM (text · "name")
      expectEq "who names y, and who calls the parameter that it is given to" (← users []) ["v.Run", "v.B"]
      expectEq "and who has to change with its signature: A gives x to the same parameter" (← users ["--signature"]) ["v.Run", "v.A", "v.B"]
      discard <| shown q ["uses", v "y"]
    q.case "rules, and what a project adds" do
      let rule (says from_ : String) := s!"[[rule]]\nsays = \"{says}\"\nfrom = \"{from_}\"\nnever = [\"v.y\"]\n"
      q.append "mitos.toml" (rule "first" "v.Run" ++ rule "second" "v.A")
      (← shown q ["rules"] 1).says ["[BROKEN] first\n    v.Run\n      -> v.y  v.go:3", "[holds] second"]
      -- A wire of the project starts where a question starts. Nobody knows what comes with a link that a person wrote.
      q.write "mitos.toml" ("use = [\"grpc\"]\ncomplete = [\"tells\", \"wakes\"]\n[[wire]]\nfrom = \"code\"\nfollow = \"tells\"\nto = \"topic\"\n[[wire]]\nfrom = \"topic\"\nfollow = \"wakes\"\nto = \"code\"\n" ++
        "[[link]]\nrel = \"tells\"\nfrom = \"v.Run\"\nto = \"sold\"\n[[link]]\nrel = \"wakes\"\nfrom = \"bought\"\nto = \"v.Run\"\n")
      reaches (← q.answer 0 ["ask", "v.Run"]) "topic:sold"
      reaches (← q.answer 0 ["ask", "v.A"]) "topic:sold"
      reaches (← q.answer 0 ["ask", "bought"]) (v "y")
      reaches (← q.answer 0 ["ask", v "y", "--back"]) "topic:bought"
      noReach (← q.answer 0 ["ask", v "y", "--back"]) (v "A")
    q.case "a module that cannot be loaded" do
      -- Code there can use this module, and this one imports nothing of it.
      q.write "more/go.mod" "this is no go.mod\n"
      q.write "more/z.go" "package more\n\nimport \"example.test/v\"\n\nfunc Z() { v.A() }\n"
      openFor (← q.answer 3 ["ask", "v.y", "--back"]) "more/go.mod could not be loaded"

end CliTest.Suite
