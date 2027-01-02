#!/usr/bin/env python3
"""Go programs of random statements over a few variables that everything shares.

    chance.py <mitos-ir> <reader for Go> [first seed] [programs] [packages in each] [folder for what is wrong]

`mitos-coverage random go` takes one function through a few steps, one after the other. Here ten functions go through variables of 16 types, in any order, with copies, addresses,
helpers and closures. Each function that runs prints its name. Each one has to be in the answer for `start` of its package, or something is open on the way. What runs decides.

What it can see: with one line taken out of the reader, 1,200 packages showed a lost link for a phi (44), a send (79), a value of a map (7), a slice of a list (56) and a type
assertion (5). They did not show it for a panic, since `recover` is open by itself, nor the old fault of `errors.As` into a struct, which `mitos-coverage random go` finds.
"""
import collections, os, random, re, shutil, subprocess, sys, tempfile

TOP = '''package %s

import ("errors"; "fmt"; "os"; "reflect"; "slices"; "sync")

var _ = errors.New
var _ = reflect.ValueOf
var _ = slices.Clone[[]F]
var _ sync.Mutex
var steps int

type F = func()
type N func()
func (n N) Do() { if n != nil { n() } }
type I interface{ Do() }
type J interface { I; Get() F }
type S struct { f, g F; n *S; a any; l []F; in T }
type T struct { f F; i I }
type E struct { *S; T; k int }
type W struct{ J }
type B[X any] struct { x X; more []X }
func (b *B[X]) Put(x X) { b.more = append(b.more, b.x); b.x = x }
func (b B[X]) Top() X { return b.x }
func same[X any](x X) X { var y = x; return y }
func each[X any](xs []X, do func(X)) { for _, x := range xs { do(x) } }
func (s *S) Do() { if s != nil { run(s.f) } }
func (s *S) Get() F { if s == nil { return nil }; return s.g }
func (s *S) Set(f F) { if s != nil { s.g = s.f; s.f = f } }
func (t T) Do() { run(t.f) }
func (t T) Get() F { return t.f }
func (e E) Error() string { if e.S != nil { run(e.S.g) }; return "" }
func run(f F) { if steps++; f != nil && steps < 400 { f() } }
func say(n string) { fmt.Fprintln(os.Stderr, n) }
'''
FS = 10
# The types, the number of variables of each, and the value that each starts with.
POOL = {'F': 4, 'S': 2, '*S': 3, 'T': 2, '*T': 2, '[]F': 3, 'map[string]F': 2, 'any': 3, 'I': 3, '[2]F': 2, '*F': 2, '[]*S': 2, 'map[int]T': 1, 'B[F]': 1, 'func(F) F': 2, 'chan F': 1, 'E': 1, '[2]T': 1, '*[2]F': 1, 'map[string][]F': 1, 'N': 1, 'J': 2}
START = {'map[string]F': '{}', 'map[int]T': '{}', 'chan F': None, 'map[string][]F': '{}'}


why = collections.Counter()  # of the answers that are open


class Maker:
    def __init__(self, seed, pkg):
        self.r = random.Random(seed); self.pkg = pkg; self.out = []; self.local = collections.defaultdict(list); self.deep = 0; self.helpers = []; self.new = 0
        self.thin = self.r.random() < .6  # little goes through each variable, so that one link that is lost is seen
        self.odd = self.r.random() < .15  # what stays open by itself: a library can panic too, and reflection hides a type

    def var(self, t):
        xs = [f'g{k}_{i}' for k, i in [(self.short(t), i) for i in range(min(POOL.get(t, 0), 1) if self.thin else POOL.get(t, 0))]] + self.local[t] * 2
        return self.r.choice(xs)

    def short(self, t): return re.sub(r'\W', '', t.replace('*', 'p').replace('[]', 'l').replace('[2]', 'a').replace('map', 'm').replace('func', 'fn'))

    def val(self, t, d=0):
        """An expression of this type."""
        r, v = self.r, self.val
        if t == 'F' and r.random() < (.25 if d < 9 else 0): return f'f{r.randrange(FS)}'
        if d > 2 or r.random() < (.1 if d == 0 else .35): return self.var(t)
        d += 1
        def lit(): return f'func() {{ run({v("F", d)}) }}'
        pick = {
            'F': [lambda: f'f{r.randrange(FS)}', lambda: f'f{r.randrange(FS)}', lambda: f'({v("S", 9)}).{r.choice("fg")}', lambda: f'get({v("*S", d)}).{r.choice("fg")}', lambda: f'at({v("[]F", d)}, {r.randrange(3)})',
                  lambda: f'{v("map[string]F", 9)}["{r.choice("ab")}"]', lambda: f'{v("[2]F", 9)}[{r.randrange(2)}]', lambda: f'deref({v("*F", d)})', lambda: f'{v("B[F]", 9)}.Top()', lambda: f'same({v("F", d)})', lit,
                  lambda: f'{v("func(F) F", 9)}({v("F", d)})', lambda: f'asF({v("any", d)})', lambda: f'({v("T", d)}).f', lambda: f'{v("map[int]T", 9)}[{r.randrange(2)}].f', lambda: f'take({v("chan F", 9)})', lambda: f'F({v("N", 9)})',
                  lambda: f'{v("E", 9)}.T.f', lambda: f'{v("[2]T", 9)}[{r.randrange(2)}].f', lambda: f'{v("S", 9)}.in.f', lambda: f'get(get({v("*S", 9)}).n).f', lambda: f'do({v("I", d)})', lambda: f'getJ({v("J", d)})', lambda: f'at({v("map[string][]F", 9)}["a"], 0)'],
            'S': [lambda: f'S{{f: {v("F", d)}, a: {v("any", d)}}}', lambda: f'S{{g: {v("F", d)}, n: {v("*S", d)}, l: {v("[]F", d)}}}', lambda: f'*get({v("*S", d)})', lambda: f'same({v("S", 9)})'],
            '*S': [lambda: f'&S{{f: {v("F", d)}, in: {v("T", d)}}}', lambda: '&' + self.var('S'), lambda: f'get({v("*S", 9)}).n', lambda: f'pick({v("[]*S", d)}, {r.randrange(2)})', lambda: f'asS({v("any", d)})', lambda: f'{v("E", 9)}.S'],
            'T': [lambda: f'T{{f: {v("F", d)}}}', lambda: f'T{{{v("F", d)}, {v("I", d)}}}', lambda: f'{v("S", 9)}.in', lambda: f'{v("map[int]T", 9)}[{r.randrange(2)}]', lambda: f'*getT({v("*T", d)})', lambda: f'{v("[2]T", 9)}[1]', lambda: f'{v("E", 9)}.T'],
            '*T': [lambda: '&' + self.var('T'), lambda: f'&get({v("*S", 9)}).in', lambda: f'&{self.var("[2]T")}[{r.randrange(2)}]', lambda: f'&T{{i: {v("I", d)}, f: {v("F", d)}}}', lambda: f'&{self.var("E")}.T'],
            '[]F': [lambda: f'[]F{{{v("F", d)}, {v("F", d)}}}', lambda: f'append({v("[]F", 9)}, {v("F", d)})', lambda: f'cut({v("[]F", d)})', lambda: f'get({v("*S", 9)}).l', lambda: f'{self.var("[2]F")}[:]', lambda: f'slices.Clone({v("[]F", 9)})', lambda: f'append([]F(nil), {v("[]F", 9)}...)', lambda: f'{v("B[F]", 9)}.more', lambda: f'{v("map[string][]F", 9)}["{r.choice("ab")}"]'],
            'map[string]F': [lambda: f'map[string]F{{"a": {v("F", d)}}}'],
            'map[int]T': [lambda: f'map[int]T{{0: {v("T", d)}}}'],
            'map[string][]F': [lambda: f'map[string][]F{{"a": {v("[]F", d)}}}'],
            'any': [lambda: v('F', d), lambda: v('*S', d), lambda: v('S', d), lambda: v('T', d), lambda: v('[]F', d), lambda: v('I', d), lambda: v('*F', d), lambda: v('E', d), lambda: f'reflect.ValueOf({v("F", d)}).Interface()' if self.odd else v('F', d), lambda: f'same[any]({v("any", d)})', lambda: v('N', d), lambda: f'get({v("*S", 9)}).a'],
            'I': [lambda: v('*S', d), lambda: v('T', d), lambda: v('*T', d) if r.random() < .5 else v('T', d), lambda: f'N({v("F", d)})', lambda: f'{v("T", 9)}.i', lambda: v('J', d), lambda: f'asI({v("any", d)})', lambda: f'W{{{v("J", 9)}}}'],
            'J': [lambda: v('*S', d), lambda: v('T', d), lambda: f'&{self.var("T")}', lambda: f'asJ({v("I", d)})', lambda: f'W{{{v("J", 9)}}}'],
            '[2]F': [lambda: f'[2]F{{{v("F", d)}, {v("F", d)}}}', lambda: f'*getA({v("*[2]F", 9)})'],
            '[2]T': [lambda: f'[2]T{{1: {v("T", d)}}}'],
            '*[2]F': [lambda: '&' + self.var('[2]F'), lambda: f'&[2]F{{1: {v("F", d)}}}'],
            '*F': [lambda: '&' + self.var('F'), lambda: f'&get({v("*S", 9)}).{r.choice("fg")}', lambda: f'&{self.var("[2]F")}[{r.randrange(2)}]', lambda: f'&{self.var("T")}.f', lambda: f'new({v("F", d)})', lambda: f'elem({v("[]F", 9)})'],
            '[]*S': [lambda: f'[]*S{{{v("*S", d)}, {v("*S", d)}}}', lambda: f'append({v("[]*S", 9)}, {v("*S", d)})'],
            'B[F]': [lambda: f'B[F]{{x: {v("F", d)}}}'],
            'E': [lambda: f'E{{S: {v("*S", d)}}}', lambda: f'E{{T: {v("T", d)}, k: 1}}'],
            'N': [lambda: f'N({v("F", d)})'],
            'func(F) F': [lambda: f'func(x F) F {{ return func() {{ run({v("F", d)}); run(x) }} }}', lambda: 'same[F]', lambda: f'func(x F) F {{ y := {v("F", d)}; if y == nil {{ return x }}; return y }}', lambda: f'swap({v("F", d)})', lambda: 'func(x F) F { return (&S{f: x}).Do }'],
            'chan F': [lambda: 'make(chan F, 2)'],
        }
        return r.choice(pick[t])()

    def name(self): self.new += 1; return f'v{self.new}'

    def stmt(self, d=0):
        r, v, var = self.r, self.val, self.var
        t = r.choice(list(POOL))
        calls = [lambda: f'run({var("F")})', lambda: f'call({var("I")})', lambda: f'get({var("*S")}).Do()', lambda: f'each({var("[]F")}, run)', lambda: f'run({v("F")})', lambda: f'do({v("I")})()' if 0 else f'call({v("I")})', lambda: f'{var("S")}.Do()', lambda: f'call({v("J")})', lambda: f'each({v("[]F")}, run)', lambda: f'each({v("[]*S")}, (*S).Do)', lambda: f'_ = fmt.Sprint({v("E", 9)})']
        sets = [lambda: f'{var(t)} = {v(t)}', lambda: f'{var(t)} = {v(t)}', lambda: f'{var(t)} = {v(t)}', lambda: f'{var("S")}.{r.choice("fg")} = {v("F")}', lambda: f'get({v("*S", 9)}).{r.choice("fg")} = {v("F")}', lambda: f'{var("S")}.a = {v("any")}', lambda: f'get({v("*S", 9)}).n = {v("*S")}',
                lambda: f'get({v("*S", 9)}).in = {v("T")}', lambda: f'getT({v("*T", 9)}).f = {v("F")}', lambda: f'{var("map[string]F")}["{r.choice("ab")}"] = {v("F")}', lambda: f'{var("[2]F")}[{r.randrange(2)}] = {v("F")}', lambda: f'*ptr({v("*F", 9)}) = {v("F")}', lambda: f'put({v("[]F", 9)}, {v("F")})',
                lambda: f'{var("B[F]")}.Put({v("F")})', lambda: f'get({v("*S", 9)}).Set({v("F")})', lambda: f'{var("map[int]T")}[{r.randrange(2)}] = {v("T")}', lambda: f'give({var("chan F")}, {v("F")})', lambda: f'getA({v("*[2]F", 9)})[1] = {v("F")}', lambda: f'{var("E")}.S = {v("*S")}', lambda: f'{var("E")}.f = {v("F")}' if 0 else f'{var("E")}.T.f = {v("F")}',
                lambda: f'{var("[2]T")}[{r.randrange(2)}].f = {v("F")}', lambda: f'{var("map[string][]F")}["a"] = append({var("map[string][]F")}["a"], {v("F")})', lambda: f'copy({v("[]F", 9)}, {v("[]F")})', lambda: f'reflect.ValueOf({v("*F", 9)}).Elem().Set(reflect.ValueOf(nz({v("F")})))' if 0 else f'get({v("*S", 9)}).l = {v("[]F")}',
                lambda: (lambda a, b: f'{a}, {b} = {b}, {a}')(var('F'), var('F')), lambda: (lambda a, b: f'{a}, {b} = {b}, {a}')(var('T'), var('T'))]
        def block():
            keep = {k: list(x) for k, x in self.local.items()}
            b = '\n'.join(self.stmt(d + 1) for _ in range(r.randint(1, 3)))
            self.local = collections.defaultdict(list, keep); return b
        def declare():
            n, t = self.name(), r.choice(['F', 'S', '*S', 'T', '[]F', 'any', 'I', '[2]F', '*F', 'J', 'E'])
            s = f'var {n} {t} = {v(t)}; _ = {n}'; self.local[t].append(n); return s
        def loop():
            keep = {k: list(x) for k, x in self.local.items()}; n = self.name(); e = v('[]F')
            self.local['F'].append(n); b = '\n'.join(self.stmt(d + 1) for _ in range(2)); self.local = collections.defaultdict(list, keep)
            return f'for i, {n} := range {e} {{ if i > 2 {{ break }}; _ = {n}\n{b}\n}}'
        def switch():
            keep = {k: list(x) for k, x in self.local.items()}; n = self.name(); out = f'switch {n} := any({v("any")}).(type) {{\n'
            for t in r.sample(['F', '*S', 'S', 'T', 'I', '[]F', 'E', '*F'], 3):
                self.local = collections.defaultdict(list, {k: list(x) for k, x in keep.items()}); self.local[t].append(n)
                out += f'case {t}:\n_ = {n}\n{self.stmt(d + 1)}\n'
            self.local = collections.defaultdict(list, keep); return out + 'default: _ = ' + n + '\n}'
        def closure():
            return f'func() {{\n{block()}\n}}()'
        def late(): return f'defer func() {{\n{block()}\n}}()'
        def caught():
            if not self.odd: return closure()
            return f'func() {{ defer func() {{ {var("any")} = recover() }}(); panic({v("any")}) }}()'
        def found(): n = self.name(); return f'{{ var {n} E; if errors.As(error({v("E", 9)}), &{n}) {{ {var("F")} = {n}.T.f; {var("*S")} = {n}.S }} }}' if r.random() < .5 else f'{{ var {n} E; if errors.As(fmt.Errorf("%w", E{{T: {v("T")}, S: {v("*S")}}}), &{n}) {{ run({n}.T.f); {n}.S.Do() }} }}'
        def helper():
            if not self.helpers: return self.stmt(d)
            n, ps, res = r.choice(self.helpers); c = f'{n}({", ".join(v(p) for p in ps)})'
            return f'{var(res)} = {c}' if res else c
        def chosen():  # a variable that no address is taken of, with another value on each way
            n = self.name(); a, b = v('F'), v('F'); self.local['F'].append(n)
            return f'var {n} F; if steps % 2 == 0 {{ {n} = {a} }} else {{ {n} = {b} }}; run({n})'
        def sent():
            c = self.name(); n = self.name(); a = v('F'); self.local['F'].append(n)
            return f'{c} := make(chan F, 1); {c} <- {a}; {n} := <-{c}; run({n})'
        def sentBySelect():
            c = self.name(); return f'{{ {c} := make(chan I, 1); select {{ case {c} <- {v("I")}: default: }}; select {{ case x := <-{c}: call(x); default: }} }}'
        def thrown():
            return f'func() {{ defer func() {{ if f, ok := recover().(F); ok {{ run(f) }} }}(); panic({v("F")}) }}()' if self.odd else sent()
        def spread():
            return f'{var("[]F")} = slices.Concat({v("[]F", 9)}, {v("[]F")}[:])'
        big = [chosen, chosen, sent, sentBySelect, thrown, spread, declare, declare, loop, switch, closure, late, caught, found, helper, helper, helper] if d < 2 else [declare, helper, found]
        x = r.random()
        return r.choice(calls)() if x < .28 else r.choice(big)() if x < .55 else r.choice(sets)()

    def package(self):
        o = [TOP % self.pkg]
        o += [f'func f{i}() {{ say("{self.pkg} f{i}") }}' for i in range(FS)]
        for t, n in POOL.items():
            for i in range(n):
                init = {'map[string]F': ' = map[string]F{}', 'map[int]T': ' = map[int]T{}', 'map[string][]F': ' = map[string][]F{}', 'chan F': ' = make(chan F, 2)', 'func(F) F': ' = same[F]', 'J': ' = T{}' if i else ' = &S{}', 'I': ' = T{}'}.get(t, '')
                o.append(f'var g{self.short(t)}_{i} {t}{init}')
        o.append('''func get(s *S) *S { if s == nil { return &S{} }; return s }
func getT(t *T) *T { if t == nil { return &T{} }; return t }
func getA(a *[2]F) *[2]F { if a == nil { return &[2]F{} }; return a }
func ptr(p *F) *F { if p == nil { p = new(F) }; return p }
func deref(p *F) F { if p == nil { return nil }; return *p }
func at(l []F, i int) F { if i < len(l) { return l[i] }; return nil }
func pick(l []*S, i int) *S { if i < len(l) { return l[i] }; return nil }
func cut(l []F) []F { if len(l) > 1 { return l[1:] }; return l }
func elem(l []F) *F { if len(l) == 0 { return nil }; return &l[0] }
func put(l []F, f F) { if len(l) > 0 { l[len(l)-1] = f } }
func give(c chan F, f F) { select { case c <- f: default: } }
func take(c chan F) F { select { case f := <-c: return f; default: return nil } }
func asF(x any) F { switch x := x.(type) { case F: return x; case N: return F(x); case *F: return deref(x) }; return nil }
func asS(x any) *S { if s, ok := x.(*S); ok { return s }; if e, ok := x.(E); ok { return e.S }; return nil }
func asI(x any) I { if i, ok := x.(I); ok { return i }; return T{} }
func asJ(x I) J { if j, ok := x.(J); ok { return j }; return T{} }
func do(i I) F { if i == nil { return nil }; return i.Do }
func getJ(j J) F { if steps++; steps > 400 || j == nil { return nil }; return j.Get() }
func call(i I) { if steps++; steps < 400 && i != nil { i.Do() } }
func swap(f F) func(F) F { return func(x F) F { x, f = f, x; return x } }''')
        types = [t for t in POOL if t not in ('chan F',)]
        for i in range(5):
            self.local = collections.defaultdict(list)
            ps = [self.r.choice(types) for _ in range(self.r.randint(0, 3))]; res = self.r.choice(types + [None] * 4)
            for k, p in enumerate(ps): self.local[p].append(f'p{k}')
            early = 'return ' + self.var(res) if res else 'return'
            b = '\n'.join(self.stmt() for _ in range(self.r.randint(1, 5)))
            o.append(f'func h{i}({", ".join(f"p{k} {p}" for k, p in enumerate(ps))}) {res or ""} {{\nif steps++; steps > 400 {{ {early} }}\n{b}\n{"return " + self.val(res) if res else ""}\n}}')
            self.helpers.append((f'h{i}', ps, res))
        self.local = collections.defaultdict(list)
        # A part that panics does not end the others.
        parts = [[f'{x} = {self.val(t)}' for x, t in self.r.sample([(f'g{self.short(t)}_{i}', t) for t, n in POOL.items() for i in range(1 if self.thin else n) if t != 'chan F'], self.r.randint(2, 6) if self.thin else self.r.randint(20, 34))]]
        for _ in range(self.r.randint(1, 3) if self.thin else self.r.randint(2, 7)):
            self.local = collections.defaultdict(list); parts.append([self.stmt() for _ in range(self.r.randint(2, 6))])
        for i, p in enumerate(parts): o.append(f'func part{i}() {{\ndefer func() {{ recover() }}()\n' + '\n'.join(p) + '\n}')
        o.append('func Start() { start() }\nfunc start() {\n' + '\n'.join(f'part{i}()' for i in range(len(parts))) + '\n}')
        # What a function puts somewhere that nobody calls is in no run, and a linter finds it. So few packages have one.
        while self.r.random() < .9:
            gone = [x for x in o if (m := re.match(r'func (h\d)\(', x)) and not any(re.search(rf'\b{m[1]}\(', y) for y in o if y is not x)]
            if not gone: break
            o = [x for x in o if x not in gone]
        return '\n'.join(o) + '\n'


def one(ir, reader, seed, n, keep):
    d = tempfile.mkdtemp(prefix='chance-')
    try:
        open(d + '/go.mod', 'w').write('module a\n\ngo 1.26\n'); ps = [f'p{i}' for i in range(n)]
        for i, p in enumerate(ps): os.mkdir(f'{d}/{p}'); open(f'{d}/{p}/a.go', 'w').write(Maker(seed * 1000 + i, p).package())
        open(d + '/main.go', 'w').write('package main\n\nimport (\n' + '\n'.join(f'"a/{p}"' for p in ps) + '\n)\n\nfunc main() {\n' + '\n'.join(p + '.Start()' for p in ps) + '\n}\n')
        r = subprocess.run(['go', 'build', '-o', 'x', '.'], cwd=d, capture_output=True, text=True)
        if r.returncode: return None, r.stderr[:1500]
        r = subprocess.run(['./x'], cwd=d, capture_output=True, text=True, timeout=60)
        if r.returncode: return None, r.stderr[-1500:]
        ran = {tuple(l.split()) for l in r.stderr.split('\n') if re.fullmatch(r'p\d+ f\d', l)}
        r = subprocess.run([ir, 'reach', reader, '.', '--links', 'x'], cwd=d, capture_output=True, text=True)
        if 'check' not in r.stderr or ': true' not in r.stderr: return None, r.stderr[-800:]
        to, hole = collections.defaultdict(list), collections.defaultdict(list)
        for l in r.stdout.split('\n'):
            x = l.split('\t')
            if len(x) >= 3: (hole if x[1] == '?' else to)[x[0]].append(x[2] if x[1] == '?' else x[1])
        c = collections.Counter(); bad = []
        for p in ps:
            seen = {f'a/{p}.start'}; todo = list(seen)
            while todo:
                for y in to[todo.pop()]:
                    if y not in seen: seen.add(y); todo.append(y)
            opened = [w for s in seen for w in hole[s]]; c['answers'] += 1; c['open answers'] += bool(opened); why.update({re.sub(r'.*?: ', '', w)[:90] for w in opened})
            for k in range(FS):
                has, does = f'a/{p}.f{k}' in seen, (p, f'f{k}') in ran
                c['right yes' if has and does else 'right no' if not has and not does and not opened else 'too wide' if has else 'open' if opened else 'WRONG NO'] += 1
                if does and not has and not opened: bad.append((p, f'f{k}'))
        if bad and keep:
            for p, f in bad: os.makedirs(keep, exist_ok=True); shutil.copy(f'{d}/{p}/a.go', f'{keep}/{seed}-{p}-{f}.go')
        return c, bad
    finally: shutil.rmtree(d, ignore_errors=True)


if __name__ == '__main__':
    ir, reader = sys.argv[1:3]; first, count, n = (int(x) for x in (sys.argv[3:6] + ['1', '5', '20'][len(sys.argv[3:6]):])); keep = sys.argv[6] if len(sys.argv) > 6 else None
    all_ = collections.Counter()
    for s in range(first, first + count):
        c, bad = one(ir, reader, s, n, keep)
        if c is None: print('PROGRAM', s, bad); continue
        all_ += c
        if bad: print('seed', s, 'WRONG NO', bad)
    print(dict(all_)); print(*why.most_common(12), sep='\n')
