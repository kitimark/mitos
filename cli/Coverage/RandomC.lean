module

public import Coverage.Random

public section

/-!
# Programs in C and C++ that nobody chose

The parts for `Random.lean`. In C a value is a pointer to a function, `F`. In C++ it is a `std::function`, which has any of them in it.
-/

namespace Coverage.Random
open Cli.Case (File)

private def cFunction (name param body : String) : String := s!"void {name}({param}) \{\n{body}\n}"
private def cCall (f arg : String) : String := s!"{f}({arg});"

/-- The sign `#` is the number of a step, so a `#` of C is written as `¤`. -/
private def sharp (l : String) : String := l.replace "¤" "#"

/-- `give` stands before `start`, so what it calls is declared above it. -/
private def declared (ls : List String) : List String :=
  let heads := ls.filterMap fun l => if l.startsWith "void start(" || l.startsWith "void rest(" then some ((l.dropEnd 2).copy ++ ";") else none
  let (front, back) := ls.span fun l => !l.startsWith "void give("
  front ++ heads ++ back

#guard declared ["int a;", "void give() {", "}", "void start(F p) {"] == ["int a;", "void start(F p);", "void give() {", "}", "void start(F p) {"]

private def cFile (path type hit : String) (imports : List String) (top : String) : File :=
  ⟨path, imports.map (s!"#include <{·}>") ++ [type, "void other(void) {}", s!"void target(void) \{ {hit}; fflush(stdout); }"] ++ declared ((sharp top).splitOn "\n")⟩

/-! ### C -/

private def cStep (name value : String) (body top : String := "") (imports : List String := []) : Step := { name, value, body, top, imports }

def c : Vocabulary where
  language := "c"
  function := cFunction
  call := cCall
  file := cFile "a.c" "typedef void (*F)(void); int n_ = 1;" "puts(\"HIT\")"
  places := #[
    { name := "parameter", param := "F p", arg := "%", value := "p" },
    { name := "global", own := "F g@;", put := "g@ = %;", value := "g@" },
    { name := "static global", own := "static F g@;", put := "g@ = %;", value := "g@" },
    { name := "struct", top := "struct P# { int n; F f; };", param := "struct P# p", arg := "(struct P#){ 1, % }", value := "p.f" },
    { name := "large struct", top := "struct P# { long n[5]; F f; };", param := "struct P# p", arg := "(struct P#){ .f = % }", value := "p.f" },
    { name := "pointer to a struct", top := "struct P# { int n; F f; };", param := "struct P# *p", arg := "&(struct P#){ 1, % }", value := "p->f" },
    { name := "pointer to const", top := "struct P# { int n; F f; };", param := "const struct P# *p", arg := "&(struct P#){ 1, % }", value := "p->f" },
    { name := "field of a global", top := "struct P# { int n; F f; };", own := "struct P# g@;", put := "g@.f = %;", value := "g@.f" },
    { name := "global pointer to a struct", top := "struct P# { int n; F f; };", own := "struct P# *g@;", put := "g@ = malloc(sizeof *g@); g@->f = %;", value := "g@->f" },
    { name := "global list", own := "F g@[3];", put := "g@[1] = %;", value := "g@[1]" },
    { name := "global list with a count", own := "F g@[8]; int n@;", put := "g@[n@++] = %;", value := "g@[n@ - 1]" },
    { name := "list as a parameter", param := "F *p", arg := "(F[]){ other, % }", value := "p[1]" },
    { name := "void pointer", param := "void *p", arg := "(void *)%", value := "((F)p)" },
    { name := "struct behind a void pointer", top := "struct P# { int n; F f; };", param := "void *p", arg := "&(struct P#){ 1, % }", value := "((struct P# *)p)->f" },
    { name := "number", param := "uintptr_t p", arg := "(uintptr_t)%", value := "((F)p)" },
    { name := "pointer to a pointer", param := "F *p", arg := "&(F){ % }", value := "(*p)" },
    { name := "union", top := "union P# { long n; F f; };", param := "union P# p", arg := "(union P#){ .f = % }", value := "p.f" },
    { name := "variable arguments", param := "int n, ...", arg := "1, %", take := "va_list l; va_start(l, n); F v@ = va_arg(l, F); va_end(l);", value := "v@" },
    { name := "table of operations", top := "struct P# { void (*init)(void); F run; };", param := "const struct P# *p", arg := "&(const struct P#){ .init = other, .run = % }", value := "p->run" },
    { name := "list of nodes", top := "struct P# { struct P# *next; F f; };", own := "struct P# *g@;", put := "{ struct P# *n = malloc(sizeof *n); n->f = %; n->next = g@; g@ = n; }", value := "g@->f" },
    { name := "variable of a thread", own := "_Thread_local F g@;", put := "g@ = %;", value := "g@" },
    { name := "atomic", own := "_Atomic(F) g@;", put := "atomic_store(&g@, %);", value := "atomic_load(&g@)", imports := ["stdatomic.h"] },
    { name := "copied bytes", param := "const char *p", arg := "(const char *)&(F){ % }", take := "F v@; memcpy(&v@, p, sizeof v@);", value := "v@" }]
  steps := #[
    cStep "variable" "v@" "F v@ = %;",
    cStep "variable set later" "v@" "F v@ = other; v@ = %;",
    cStep "conditional" "v@" "F v@ = n_ ? % : other;",
    cStep "if" "v@" "F v@; if (n_) v@ = %; else v@ = other;",
    cStep "switch" "v@" "F v@ = other; switch (n_) { case 1: v@ = %; break; default: break; }",
    cStep "volatile" "v@" "volatile F v@ = %;",
    cStep "field" "s@.f" "struct S# s@ = { 1, % };" "struct S# { int n; F f; };",
    cStep "named field" "s@.f" "struct S# s@ = { .f = % };" "struct S# { int n; F f; };",
    cStep "field set later" "s@.f" "struct S# s@ = { 0 }; s@.f = %;" "struct S# { int n; F f; };",
    cStep "field two levels down" "s@.in.f" "struct S# s@ = { .in = { .f = % } };" "struct I# { int n; F f; }; struct S# { int n; struct I# in; };",
    cStep "field without a name around it" "s@.f" "struct S# s@ = { .f = % };" "struct S# { int n; union { F f; long l; }; };",
    cStep "struct copied" "t@.f" "struct S# s@ = { 1, % }, t@ = s@;" "struct S# { int n; F f; };",
    cStep "struct copied by memcpy" "t@.f" "struct S# s@ = { 1, % }, t@; memcpy(&t@, &s@, sizeof t@);" "struct S# { int n; F f; };",
    cStep "pointer copied by memcpy" "v@" "F u@ = %, v@; memcpy(&v@, &u@, sizeof v@);",
    cStep "through a list of bytes" "v@" "F u@ = %, v@; char b@[sizeof(F)]; memcpy(b@, &u@, sizeof b@); memcpy(&v@, b@, sizeof v@);",
    cStep "byte by byte" "v@" "F u@ = %, v@; for (size_t i = 0; i < sizeof v@; i++) ((char *)&v@)[i] = ((char *)&u@)[i];",
    cStep "list" "l@[1]" "F l@[2] = { other, % };",
    cStep "list with a place" "l@[n_]" "F l@[3] = { [1] = % };",
    cStep "list walked" "v@" "F l@[2] = { other, % }, v@ = 0; for (int i = 0; i < 2; i++) v@ = l@[i];",
    cStep "list walked by a pointer" "v@" "F l@[3] = { other, %, 0 }, v@ = 0; for (F *p = l@; *p; p++) v@ = *p;",
    cStep "list of structs" "l@[1].f" "struct S# l@[2] = { { 1, other }, { 2, % } };" "struct S# { int n; F f; };",
    cStep "end of a list" "(*(l@ + 1))" "F l@[2] = { other, % };",
    cStep "heap" "p@->f" "struct S# *p@ = malloc(sizeof *p@); p@->f = %;" "struct S# { int n; F f; };",
    cStep "heap in a list" "p@[1]" "F *p@ = calloc(2, sizeof *p@); p@[1] = %;",
    cStep "realloc" "p@[0]" "F *p@ = malloc(sizeof *p@); p@[0] = %; p@ = realloc(p@, 64 * sizeof *p@);",
    cStep "list at the end of a struct" "p@->l[0]" "struct S# *p@ = malloc(sizeof *p@ + 2 * sizeof(F)); p@->l[0] = %;" "struct S# { int n; F l[]; };",
    cStep "void pointer" "((F)p@)" "void *p@ = (void *)%;",
    cStep "struct as a void pointer" "((struct S# *)p@)->f" "struct S# s@ = { 1, % }; void *p@ = &s@;" "struct S# { int n; F f; };",
    cStep "list of void pointers" "((F)l@[1])" "void *l@[2] = { 0, (void *)% };",
    cStep "number" "((F)n@)" "uintptr_t n@ = (uintptr_t)%;",
    cStep "number that is changed and set back" "((F)(n@ - 1))" "uintptr_t n@ = (uintptr_t)% + 1;",
    cStep "number in a field" "((F)s@.v)" "struct S# s@ = { 1, (uintptr_t)% };" "struct S# { int n; uintptr_t v; };",
    cStep "mark in the low bits" "((F)(n@ & ~(uintptr_t)1))" "uintptr_t n@ = (uintptr_t)% | 1;",
    cStep "another type of function" "((F)v@)" "int (*v@)(int) = (int (*)(int))%;",
    cStep "union" "u@.f" "union U# u@ = { .f = % };" "union U# { long l; F f; };",
    cStep "union read as the other member" "((F)u@.l)" "union U# u@ = { .f = % };" "union U# { uintptr_t l; F f; };",
    cStep "tagged union" "t@.u.f" "struct T# t@ = { 1 }; t@.u.f = %;" "struct T# { int tag; union { int i; F f; double d; } u; };",
    cStep "given back" "id#(%)" "" "F id#(F f) { return f; }",
    cStep "given back from a branch" "id#(%, n_)" "" "static F id#(F f, int n) { if (n) return f; return other; }",
    cStep "struct given back" "made#(%).f" "" "struct S# { int n; F f; }; static struct S# made#(F f) { struct S# s = { 1, f }; return s; }",
    cStep "large struct given back" "made#(%).f" "" "struct S# { long n[6]; F f; }; static struct S# made#(F f) { struct S# s = { .f = f }; return s; }",
    cStep "pointer to a struct given back" "made#(%)->f" "" "struct S# { int n; F f; }; static struct S# *made#(F f) { struct S# *s = malloc(sizeof *s); s->f = f; return s; }",
    cStep "place to write" "v@" "F v@; out#(%, &v@);" "static void out#(F f, F *to) { *to = f; }",
    cStep "struct to write" "s@.f" "struct S# s@; out#(&s@, %);" "struct S# { int n; F f; }; static void out#(struct S# *s, F f) { s->f = f; }",
    cStep "macro" "ID#(%)" "" "¤define ID#(x) id#(x)\nstatic F id#(F f) { return f; }",
    cStep "macro that makes a function" "made_#(%)" "" "¤define MAKE#(name) static F made_¤¤name(F f) { return f; }\nMAKE#(#)",
    cStep "function behind a pointer" "via#(%)" "" "static F id#(F f) { return f; } static F (*const via#)(F) = id#;",
    cStep "function in a table" "ops#.get(%)" "" "static F id#(F f) { return f; } static const struct { F (*get)(F); } ops# = { id# };",
    cStep "function as an argument" "apply#(id#, %)" "" "static F id#(F f) { return f; } static F apply#(F (*g)(F), F f) { return g(f); }",
    cStep "data of a callback" "v@" "F v@ = other; struct C# c@ = { %, &v@ }; each#(put#, &c@);" "struct C# { F f; F *to; }; static void put#(void *d) { struct C# *c = d; *c->to = c->f; } static void each#(void (*cb)(void *), void *d) { cb(d); }",
    cStep "global" "g#" "set#(%);" "static F g#; static void set#(F f) { g# = f; }",
    cStep "global struct" "g#.f" "set#(%);" "static struct { int n; F f; } g#; static void set#(F f) { g#.f = f; }",
    cStep "variable that stays" "keep#(%)" "" "static F keep#(F f) { static F kept; if (f) kept = f; return kept; }",
    cStep "variable arguments" "va#(1, %)" "" "static F va#(int n, ...) { va_list l; va_start(l, n); F f = va_arg(l, F); va_end(l); return f; }",
    cStep "list of arguments handed on" "va#(1, %)" "" "static F in#(va_list l) { return va_arg(l, F); } static F va#(int n, ...) { va_list l; va_start(l, n); F f = in#(l); va_end(l); return f; }",
    cStep "struct at the start of another one" "((struct S# *)b@)->f" "struct S# s@ = { { 1 }, % }; struct B# *b@ = &s@.base;" "struct B# { int n; }; struct S# { struct B# base; F f; };",
    cStep "struct around a part" "((struct S# *)((char *)b@ - offsetof(struct S#, in)))->f" "struct S# s@ = { %, { 1 } }; struct B# *b@ = &s@.in;" "struct B# { int n; }; struct S# { F f; struct B# in; };" ["stddef.h"],
    cStep "place by its offset" "(*(F *)((char *)&s@ + offsetof(struct S#, f)))" "struct S# s@ = { 1, % };" "struct S# { int n; F f; };" ["stddef.h"],
    cStep "struct that nobody sees" "open#(%)->f" "" "struct H#; static struct H# *open#(F f); struct H# { int n; F f; }; static struct H# *open#(F f) { struct H# *h = calloc(1, sizeof *h); h->f = f; return h; }",
    cStep "list of nodes" "h@->next->f" "struct N# b@ = { 0, % }, a@ = { &b@, other }, *h@ = &a@;" "struct N# { struct N# *next; F f; };",
    cStep "list of nodes, walked" "last#(&a@)->f" "struct N# b@ = { 0, % }, a@ = { &b@, other };" "struct N# { struct N# *next; F f; }; static struct N# *last#(struct N# *n) { while (n->next) n = n->next; return n; }",
    cStep "statement as a value" "({ F v = %; v; })",
    cStep "struct without a name" "((struct S#){ 1, % }).f" "" "struct S# { int n; F f; };",
    cStep "the type of a value" "v@" "__typeof__(&other) v@ = %;",
    cStep "sorted" "l@[1].f" "struct S# l@[2] = { { 2, % }, { 1, other } }; qsort(l@, 2, sizeof *l@, by#);" "struct S# { int n; F f; }; static int by#(const void *a, const void *b) { return ((const struct S# *)a)->n - ((const struct S# *)b)->n; }",
    cStep "found by bsearch" "((struct S# *)bsearch(&(int){ 2 }, l@, 2, sizeof *l@, by#))->f" "struct S# l@[2] = { { 1, other }, { 2, % } };" "struct S# { int n; F f; }; static int by#(const void *a, const void *b) { return *(const int *)a - ((const struct S# *)b)->n; }",
    cStep "data of a thread" "s@.to" "struct S# s@ = { %, 0 }; { pthread_t t; pthread_create(&t, 0, work#, &s@); pthread_join(t, 0); }" "struct S# { F f, to; }; static void *work#(void *d) { struct S# *s = d; s->to = s->f; return 0; }" ["pthread.h"],
    cStep "result of a thread" "((F)r@)" "void *r@; { pthread_t t; pthread_create(&t, 0, work#, (void *)%); pthread_join(t, &r@); }" "static void *work#(void *d) { return d; }" ["pthread.h"],
    cStep "data of a library" "((F)pthread_getspecific(k@))" "pthread_key_t k@; pthread_key_create(&k@, 0); pthread_setspecific(k@, (void *)%);" "" ["pthread.h"],
    cStep "pointers swapped" "b@" "F a@ = %, b@ = other; swap#(&a@, &b@);" "static void swap#(F *a, F *b) { F t = *a; *a = *b; *b = t; }",
    cStep "pointers swapped as bytes" "b@" "F a@ = %, b@ = other; swap#(&a@, &b@, sizeof a@);" "static void swap#(void *a, void *b, size_t n) { char t[16]; memcpy(t, a, n); memcpy(a, b, n); memcpy(b, t, n); }",
    cStep "pointers moved together" "l@[0]" "F l@[3] = { other, %, other }; memmove(l@, l@ + 1, 2 * sizeof *l@);",
    cStep "list with two sides" "m@[1][1]" "F m@[2][2] = { { other, other }, { other, % } };",
    cStep "pointer to a list" "(*p@)[1]" "F l@[2] = { other, % }; F (*p@)[2] = &l@;",
    cStep "weak type of a pointer" "(*(F *)p@)" "F v@ = %; char *p@ = (char *)&v@;",
    cStep "jump out" "v@" "F v@ = other; { jmp_buf j; static F s; s = %; if (!setjmp(j)) longjmp(j, 1); else v@ = s; }" "" ["setjmp.h"],
    cStep "chosen by type" "_Generic(%, F: %, default: other)",
    cStep "after a goto" "v@" "F v@ = %; if (n_) goto on@; v@ = other; on@:;"]
  lasts := #[
    { name := "call", body := "%();" }, { name := "call with a star", body := "(*%)();" }, { name := "helper", body := "call#(%);", top := "static void call#(F f) { f(); }" },
    { name := "if it is set", body := "F f@ = %; if (f@) f@();" }, { name := "tail of two helpers", body := "call#(%);", top := "static void last#(F f) { f(); } static void call#(F f) { last#(f); }" },
    { name := "helper with a struct", body := "struct L# l@ = { % }; call#(&l@);", top := "struct L# { F f; }; static void call#(struct L# *l) { l->f(); }" },
    { name := "thread", body := "pthread_t t@; pthread_create(&t@, 0, run#, (void *)%); pthread_join(t@, 0);", top := "static void *run#(void *f) { ((F)f)(); return 0; }", imports := ["pthread.h"] },
    { name := "at the end of the program", body := "atexit(%);" },
    { name := "once", body := "static pthread_once_t o@ = PTHREAD_ONCE_INIT; pthread_once(&o@, %);", imports := ["pthread.h"] },
    { name := "recursion", body := "deep#(%, 2);", top := "static void deep#(F f, int n) { if (n) deep#(f, n - 1); else f(); }" }]

/-! ### C++ -/

def cpp : Vocabulary where
  language := "cpp"
  function := cFunction
  call := cCall
  file := cFile "a.cpp" "typedef std::function<void()> F; typedef void (*P)(); int n_ = 1;" "std::puts(\"HIT\")"
  places := #[
    { name := "parameter", param := "F p", arg := "%", value := "p" },
    { name := "reference", param := "const F &p", arg := "%", value := "p" },
    { name := "moved", param := "F &&p", arg := "F(%)", value := "p" },
    { name := "template", param := "auto p", arg := "%", value := "p" },
    { name := "global", own := "static F g@;", put := "g@ = %;", value := "g@" },
    { name := "struct", top := "struct P# { int n; F f; };", param := "P# p", arg := "P#{1, %}", value := "p.f" },
    { name := "class", top := "class P# { F f; public: explicit P#(F f) : f(std::move(f)) {} void go() const { f(); } };", param := "const P# &p", arg := "P#(%)", take := "F v@ = [&p] { p.go(); };", value := "v@" },
    { name := "interface", top := "struct I# { virtual void go() = 0; virtual ~I#() = default; }; struct P# : I# { F f; explicit P#(F f) : f(f) {} void go() override { f(); } };", param := "I# &p", arg := "*new P#(%)", take := "F v@ = [&p] { p.go(); };", value := "v@" },
    { name := "unique_ptr to an interface", top := "struct I# { virtual void go() = 0; virtual ~I#() = default; }; struct P# : I# { F f; explicit P#(F f) : f(f) {} void go() override { f(); } };", param := "std::unique_ptr<I#> p", arg := "std::make_unique<P#>(%)", take := "F v@ = [&p] { p->go(); };", value := "v@", imports := ["memory"] },
    { name := "shared_ptr of the program", top := "struct P# { F f; };", own := "static std::shared_ptr<P#> g@;", put := "g@ = std::make_shared<P#>(P#{%});", value := "g@->f", imports := ["memory"] },
    { name := "vector of the program", own := "static std::vector<F> g@;", put := "g@.push_back(%);", value := "g@.back()", imports := ["vector"] },
    { name := "map of the program", own := "static std::map<std::string, F> g@;", put := "g@[\"a\"] = %;", value := "g@.at(\"a\")", imports := ["map", "string"] },
    { name := "static member", top := "template <int N> struct P# { static inline F f; };", own := "static P#<__COUNTER__> g@;", put := "g@.f = %;", value := "g@.f" },
    { name := "optional", param := "std::optional<F> p", arg := "F(%)", value := "*p", imports := ["optional"] },
    { name := "any", param := "std::any p", arg := "F(%)", value := "std::any_cast<F>(p)", imports := ["any"] },
    { name := "variant", param := "std::variant<int, F> p", arg := "F(%)", take := "F v@ = std::get<F>(p);", value := "v@", imports := ["variant"] },
    { name := "tuple", param := "std::tuple<int, F> p", arg := "std::make_tuple(1, F(%))", value := "std::get<1>(p)", imports := ["tuple"] },
    { name := "instance of a class", top := "class P# { F f; P#() = default; public: static P# &get() { static P# p; return p; } void set(F g) { f = std::move(g); } void go() { f(); } };", own := "", param := "P# *p", arg := "[&] { auto *q = &P#::get(); q->set(%); return q; }()", value := "[p] { p->go(); }" },
    { name := "list of initial values", param := "std::initializer_list<F> p", arg := "{other, %}", value := "*(p.begin() + 1)", imports := ["initializer_list"] }]
  steps := #[
    cStep "variable" "v@" "F v@ = %;",
    cStep "auto" "v@" "auto v@ = %;",
    cStep "set later" "v@" "F v@; v@ = %;",
    cStep "conditional" "v@" "F v@ = n_ ? F(%) : F(other);",
    cStep "lambda" "[=] { %(); }",
    cStep "lambda in a variable" "v@" "auto v@ = [=] { %(); };",
    cStep "lambda by reference" "v@" "F u@ = %; auto v@ = [&u@] { u@(); };",
    cStep "lambda with its own variable" "v@" "auto v@ = [f = F(%)] { f(); };",
    cStep "lambda that changes" "v@" "F v@ = [f = F(%), n = 0]() mutable { n++; f(); };",
    cStep "lambda that gives a lambda" "[=] { return [=] { %(); }; }()",
    cStep "generic lambda" "[=] { [](auto f) { f(); }(%); }",
    cStep "lambda with a this" "K#(%).get()" "" "struct K# { F f; explicit K#(F f) : f(f) {} F get() { return [*this] { f(); }; } };",
    cStep "bind" "std::bind(call#, F(%))" "" "static void call#(F f) { f(); }",
    cStep "bind of a method" "std::bind(&K#::go, K#{%})" "" "struct K# { F f; void go() const { f(); } };",
    cStep "mem_fn" "[=] { std::mem_fn(&K#::go)(K#{%}); }" "" "struct K# { F f; void go() const { f(); } };",
    cStep "reference_wrapper" "std::ref(v@)" "static F v@; v@ = %;",
    cStep "object with ()" "K#{%}" "" "struct K# { F f; void operator()() const { f(); } };",
    cStep "method" "[=] { K#(%).go(); }" "" "class K# { F f; public: explicit K#(F f) : f(std::move(f)) {} void go() const { f(); } };",
    cStep "virtual method" "[=] { K# k(%); I# &i = k; i.go(); }" "" "struct I# { virtual void go() = 0; virtual ~I#() {} }; struct K# : I# { F f; explicit K#(F f) : f(f) {} void go() override { f(); } };",
    cStep "virtual method of an object on the heap" "[=] { std::unique_ptr<I#> i = std::make_unique<K#>(%); i->go(); }" "" "struct I# { virtual void go() = 0; virtual ~I#() {} }; struct K# : I# { F f; explicit K#(F f) : f(f) {} void go() override { f(); } };" ["memory"],
    cStep "method of the class above" "[=] { K#(%).go(); }" "" "struct B# { F f; explicit B#(F f) : f(f) {} void go() { f(); } }; struct K# : B# { using B#::B#; };",
    cStep "method of the class below" "[=] { K#(%).run(); }" "" "struct B# { void run() { go(); } virtual ~B#() {} private: virtual void go() = 0; }; struct K# : B# { F f; explicit K#(F f) : f(f) {} void go() override { f(); } };",
    cStep "second class above" "[=] { K# k(%); J# &j = k; j.go(); }" "" "struct A# { int a = 1; virtual ~A#() {} virtual void no() {} }; struct J# { virtual void go() = 0; virtual ~J#() {} }; struct K# : A#, J# { F f; explicit K#(F f) : f(f) {} void go() override { f(); } };",
    cStep "virtual class above" "[=] { K# k(%); A# &a = k; a.go(); }" "" "struct A# { virtual void go() = 0; virtual ~A#() {} }; struct L# : virtual A# { int l = 0; }; struct R# : virtual A# { int r = 0; }; struct K# : L#, R# { F f; explicit K#(F f) : f(f) {} void go() override { f(); } };",
    cStep "class that knows who is below" "[=] { K#(%).run(); }" "" "template <class D> struct B# { void run() { static_cast<D *>(this)->go(); } }; struct K# : B#<K#> { F f; explicit K#(F f) : f(f) {} void go() { f(); } };",
    cStep "dynamic_cast" "[=] { K# k(%); B# *b = &k; if (auto *d = dynamic_cast<K# *>(b)) d->f(); }" "" "struct B# { virtual ~B#() {} }; struct K# : B# { F f; explicit K#(F f) : f(f) {} };",
    cStep "pointer to a field" "s@.*m@" "S# s@{1, %}; F S#::*m@ = &S#::f;" "struct S# { int n; F f; };",
    cStep "pointer to a method" "[=] { K# k{%}; void (K#::*m)() = &K#::go; (k.*m)(); }" "" "struct K# { F f; void go() { f(); } };",
    cStep "pointer to a virtual method" "[=] { K# k(%); void (I#::*m)() = &I#::go; I# *i = &k; (i->*m)(); }" "" "struct I# { virtual void no() {} virtual void go() = 0; virtual ~I#() {} }; struct K# : I# { F f; explicit K#(F f) : f(f) {} void go() override { f(); } };",
    cStep "constructor" "[=] { K# k(%); }" "" "struct K# { explicit K#(F f) { f(); } };",
    cStep "constructor that calls another one" "K#(%).f" "" "struct K# { int n; F f; K#(int n, F f) : n(n), f(f) {} explicit K#(F f) : K#(1, f) {} };",
    cStep "destructor" "[=] { K# k{%}; }" "" "struct K# { F f; ~K#() { f(); } };",
    cStep "destructor at an exception" "[=] { try { K# k{%}; throw 1; } catch (int) {} }" "" "struct K# { F f; ~K#() { f(); } };",
    cStep "copy" "b@.f" "S# a@{1, %}, b@ = a@;" "struct S# { int n; F f; };",
    cStep "move" "b@.f" "S# a@{1, %}, b@ = std::move(a@);" "struct S# { int n; F f; };" ["utility"],
    cStep "copy with code of its own" "b@.f" "S# a@(%), b@(a@);" "struct S# { F f; explicit S#(F f) : f(f) {} S#(const S# &o) : f(o.f) {} };",
    cStep "operator =" "b@.f" "S# a@(%), b@(other); b@ = a@;" "struct S# { F f; explicit S#(F f) : f(f) {} S# &operator=(const S# &o) { f = o.f; return *this; } };",
    cStep "operator *" "*S#{%}" "" "struct S# { F f; const F &operator*() const { return f; } };",
    cStep "operator ->" "S#{{%}}->f" "" "struct I# { F f; }; struct S# { I# i; const I# *operator->() const { return &i; } };",
    cStep "operator []" "S#{%}[1]" "" "struct S# { F f; const F &operator[](int) const { return f; } };",
    cStep "operator +" "(S#{other} + S#{%}).f" "" "struct S# { F f; }; static S# operator+(const S# &, const S# &b) { return b; }",
    cStep "conversion" "static_cast<F>(S#{%})" "" "struct S# { F f; operator F() const { return f; } };",
    cStep "template function" "id#(%)" "" "template <class T> static T id#(T x) { return x; }",
    cStep "template class" "Box#<F>{%}.get()" "" "template <class T> struct Box# { T t; T get() const { return t; } };",
    cStep "template for one type" "Box#<F>::get(%)" "" "template <class T> struct Box# { static T get(T) { return T(); } }; template <> struct Box#<F> { static F get(F f) { return f; } };",
    cStep "function as an argument of a template" "[=] { run#<call#>(%); }" "" "static void call#(const F &f) { f(); } template <void (*G)(const F &)> static void run#(const F &f) { G(f); }",
    cStep "many arguments" "last#(1, 2.5, F(%))" "" "template <class T> static T last#(T t) { return t; } template <class T, class... R> static auto last#(T, R... r) { return last#(r...); }",
    cStep "fold" "[=] { all#(other, %); }" "" "template <class... G> static void all#(G... g) { (g(), ...); }",
    cStep "if constexpr" "[=] { run#(%); }" "" "template <class T> static void run#(T t) { if constexpr (std::is_invocable_v<T>) t(); }" ["type_traits"],
    cStep "concept" "[=] { run#(%); }" "" "template <class T> concept Runs# = requires(T t) { t(); }; static void run#(Runs# auto t) { t(); }",
    cStep "forwarded" "fwd#(F(%))" "" "template <class T> static F fwd#(T &&t) { return F(std::forward<T>(t)); }" ["utility"],
    cStep "pair" "p@.second" "auto p@ = std::make_pair(1, F(%));" "" ["utility"],
    cStep "tuple" "std::get<1>(t@)" "auto t@ = std::make_tuple(1, F(%));" "" ["tuple"],
    cStep "parts of a struct" "f@" "S# s@{1, %}; auto &[n@, f@] = s@; (void)n@;" "struct S# { int n; F f; };",
    cStep "apply" "[=] { std::apply([](int, F f) { f(); }, std::make_tuple(1, F(%))); }" "" "" ["tuple"],
    cStep "invoke" "[=] { std::invoke(%); }",
    cStep "vector" "l@[1]" "std::vector<F> l@{other, %};" "" ["vector"],
    cStep "push_back" "l@.back()" "std::vector<F> l@; l@.push_back(%);" "" ["vector"],
    cStep "emplace_back" "l@[0].f" "std::vector<S#> l@; l@.emplace_back(%);" "struct S# { F f; explicit S#(F f) : f(f) {} };" ["vector"],
    cStep "walk over a vector" "v@" "F v@; for (auto &f : std::vector<F>{other, %}) v@ = f;" "" ["vector"],
    cStep "array" "l@[1]" "std::array<F, 2> l@{other, %};" "" ["array"],
    cStep "deque" "l@.front()" "std::deque<F> l@; l@.push_front(%);" "" ["deque"],
    cStep "list" "l@.back()" "std::list<F> l@; l@.push_back(%);" "" ["list"],
    cStep "queue" "q@.front()" "std::queue<F> q@; q@.push(%);" "" ["queue"],
    cStep "map" "m@.at(1)" "std::map<int, F> m@{{1, %}};" "" ["map"],
    cStep "walk over a map" "v@" "F v@; std::map<int, F> m@; m@[1] = %; for (auto &[k, f] : m@) v@ = f;" "" ["map"],
    cStep "unordered_map" "m@.at(\"a\")" "std::unordered_map<std::string, F> m@; m@.emplace(\"a\", %);" "" ["unordered_map", "string"],
    cStep "find in a map" "m@.find(1)->second" "std::map<int, F> m@; m@.insert({1, %});" "" ["map"],
    cStep "pointers in a set" "v@" "F u@ = %, v@; std::set<F *> s@{&u@}; for (F *p : s@) v@ = *p;" "" ["set"],
    cStep "optional" "o@.value()" "std::optional<F> o@; o@ = %;" "" ["optional"],
    cStep "any" "std::any_cast<F>(a@)" "std::any a@ = F(%);" "" ["any"],
    cStep "variant" "std::get<F>(a@)" "std::variant<int, F> a@ = F(%);" "" ["variant"],
    cStep "visit" "[=] { std::visit([](auto &&x) { if constexpr (!std::is_same_v<std::decay_t<decltype(x)>, int>) x(); }, std::variant<int, F>(F(%))); }" "" "" ["variant"],
    cStep "unique_ptr" "v@" "auto p@ = std::make_unique<F>(%); F v@ = *p@;" "" ["memory"],
    cStep "shared_ptr" "p@->f" "auto p@ = std::make_shared<S#>(S#{%});" "struct S# { F f; };" ["memory"],
    cStep "weak_ptr" "p@.lock()->f" "auto q@ = std::make_shared<S#>(S#{%}); std::weak_ptr<S#> p@ = q@;" "struct S# { F f; };" ["memory"],
    cStep "deleter" "[=] { std::shared_ptr<int> own(new int, [=](int *i) { delete i; %(); }); }" "" "" ["memory"],
    cStep "new" "*p@" "F *p@ = new F(%);",
    cStep "new in a buffer" "*p@" "alignas(F) static char b@[sizeof(F)]; F *p@ = new (b@) F(%);" "" ["new"],
    cStep "for_each" "[=] { int l[] = {1}; std::for_each(l, l + 1, [&](int) { %(); }); }" "" "" ["algorithm"],
    cStep "transform" "l@[0]" "std::vector<F> l@; { int a[] = {1}; std::transform(a, a + 1, std::back_inserter(l@), [&](int) -> F { return %; }); }" "" ["algorithm", "vector", "iterator"],
    cStep "find_if" "std::find_if(l@.begin(), l@.end(), [](const S# &s) { return s.n == 2; })->f" "std::vector<S#> l@{{1, other}, {2, %}};" "struct S# { int n; F f; };" ["algorithm", "vector"],
    cStep "sort" "l@[0].f" "std::vector<S#> l@{{2, other}, {1, %}}; std::sort(l@.begin(), l@.end(), [](const S# &a, const S# &b) { return a.n < b.n; });" "struct S# { int n; F f; };" ["algorithm", "vector"],
    cStep "comparison that runs" "[=] { int l[] = {2, 1}; std::sort(l, l + 2, [&](int a, int b) { %(); return a < b; }); }" "" "" ["algorithm"],
    cStep "view" "v@" "F v@; { std::vector<F> l{other, %}; for (auto &f : l | std::views::drop(1)) v@ = f; }" "" ["ranges", "vector"],
    cStep "iterator of a class" "v@" "F v@; for (const F &f : S#{{other, %}}) v@ = f;" "struct S# { F l[2]; const F *begin() const { return l; } const F *end() const { return l + 2; } };",
    cStep "thrown" "caught#(%)" "" "static F caught#(F f) { try { throw f; } catch (const F &e) { return e; } }",
    cStep "exception with a method" "[=] { try { throw E#(%); } catch (const B# &e) { e.go(); } }" "" "struct B# { virtual void go() const = 0; virtual ~B#() {} }; struct E# : B# { F f; explicit E#(F f) : f(f) {} void go() const override { f(); } };",
    cStep "async" "std::async(std::launch::async, [=]() -> F { return %; }).get()" "" "" ["future"],
    cStep "promise" "v@" "std::promise<F> p@; p@.set_value(%); F v@ = p@.get_future().get();" "" ["future"],
    cStep "packaged_task" "[=] { std::packaged_task<void()> t([=] { %(); }); t(); }" "" "" ["future"],
    cStep "call_once" "[=] { std::once_flag o; std::call_once(o, [=] { %(); }); }" "" "" ["mutex"],
    cStep "static variable" "keep#(%)" "" "static F &keep#(F f) { static F kept = f; return kept; }",
    cStep "default value of a field" "S#{.g = %}.f" "" "struct S# { F g; F f = g; };",
    cStep "namespace" "a#::b::id(%)" "" "namespace a#::b { static F id(F f) { return f; } }",
    cStep "friend" "peek#(S#(%))" "" "class S# { F f; public: explicit S#(F f) : f(f) {} friend F peek#(const S# &s) { return s.f; } };",
    cStep "class that hides its parts" "[=] { S#(%).go(); }" "" "class S# { struct Impl; std::unique_ptr<Impl> i; public: explicit S#(F f); ~S#(); void go(); }; struct S#::Impl { F f; }; S#::S#(F f) : i(new Impl{f}) {} S#::~S#() = default; void S#::go() { i->f(); }" ["memory"],
    cStep "any type behind an interface" "[=] { Any# a(%); a.go(); }" "" "class Any# { struct I { virtual void go() = 0; virtual ~I() {} }; template <class T> struct M : I { T t; explicit M(T t) : t(t) {} void go() override { t(); } }; std::unique_ptr<I> i; public: template <class T> explicit Any#(T t) : i(new M<T>(t)) {} void go() { i->go(); } };" ["memory"],
    cStep "visitor" "[=] { V# v; v.f = %; A# a; N# &n = a; n.take(v); }" "" "struct V#; struct N# { virtual void take(V# &) = 0; virtual ~N#() {} }; struct A#; struct V# { F f; void see(A# &) { f(); } }; struct A# : N# { void take(V# &v) override { v.see(*this); } };",
    cStep "listeners" "[=] { S# s; s.on(%); s.fire(); }" "" "class S# { std::vector<F> l; public: void on(F f) { l.push_back(std::move(f)); } void fire() { for (auto &f : l) f(); } };" ["vector"],
    cStep "table of makers" "[=] { made#.at(\"k\")(%)->go(); }" "" "struct I# { virtual void go() = 0; virtual ~I#() {} }; struct K# : I# { F f; explicit K#(F f) : f(f) {} void go() override { f(); } }; static const std::map<std::string, std::function<std::unique_ptr<I#>(F)>> made# = {{\"k\", [](F f) { return std::make_unique<K#>(f); }}};" ["map", "memory", "string"],
    cStep "exchange" "v@" "F u@ = %, v@ = std::exchange(u@, other);" "" ["utility"],
    cStep "swap" "b@" "F a@ = %, b@ = other; std::swap(a@, b@);" "" ["utility"],
    cStep "pointer to a function" "p@" "static F s@; s@ = %; P p@ = [] { s@(); };",
    cStep "recursive lambda" "[=] { auto r = [&](auto &self, int n) -> void { if (n) self(self, n - 1); else %(); }; r(r, 2); }",
    cStep "operator ()" "[=] { call#(K#(%)); }" "" "struct K# { F f; explicit K#(F f) : f(f) {} void operator()() const { f(); } }; template <class G> static void call#(G g) { g(); }",
    cStep "union with a class" "v@" "S# s@(%); F v@ = s@.u.f;" "struct S# { union U { int n; F f; U() {} ~U() {} } u; explicit S#(F f) { new (&u.f) F(f); } ~S#() { } };" ["new"],
    cStep "coroutine" "[=] { run#(%); }" "" "struct T# { struct promise_type { T# get_return_object() { return {}; } std::suspend_never initial_suspend() { return {}; } std::suspend_never final_suspend() noexcept { return {}; } void return_void() {} void unhandled_exception() {} }; }; static T# run#(F f) { co_await std::suspend_never{}; f(); }" ["coroutine"]]
  lasts := #[
    { name := "call", body := "%();" }, { name := "helper", body := "call#(%);", top := "static void call#(const F &f) { f(); }" },
    { name := "template helper", body := "call#(%);", top := "template <class G> static void call#(G &&g) { g(); }" },
    { name := "if it is set", body := "F f@ = %; if (f@) f@();" },
    { name := "thread", body := "std::thread t@([=] { %(); }); t@.join();", imports := ["thread"] },
    { name := "for_each", body := "std::vector<F> l@{%}; std::for_each(l@.begin(), l@.end(), [](const F &f) { f(); });", imports := ["algorithm", "vector"] },
    { name := "object that goes away", body := "struct G@ { F f; ~G@() { f(); } } x@{%};" }]

/-- What each part needs: the headers, and brackets around a value, since any step can come behind it. -/
private def whole (base : List String) (v : Vocabulary) : Vocabulary := { v with
  places := v.places.map fun p => { p with value := s!"({p.value})", imports := p.imports ++ base }
  steps := v.steps.map fun s => { s with value := s!"({s.value})", imports := s.imports ++ base }
  lasts := v.lasts.map fun l => { l with imports := l.imports ++ base } }

def cVocabularies : List Vocabulary := [whole ["stdio.h", "stdlib.h", "string.h", "stdint.h", "stdarg.h"] c, whole ["cstdio", "functional"] cpp]

/-- The program stands in a file of its own, and `main` in another one. -/
private def maker (v : Vocabulary) (path main : String) : Maker :=
  ⟨v.language, fun seed => let made := program v seed; { made with files := made.files ++ [⟨path, [main]⟩] }⟩

def cMakers : List Maker := cVocabularies.zipWith (fun v (path, main) => maker v path main)
  [("main.c", "void give(void); int main(void) { give(); return 0; }"), ("main.cpp", "void give(); int main() { give(); }")]

end Coverage.Random
