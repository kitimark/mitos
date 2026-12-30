package main

import (
	"cmp"
	"fmt"
	"slices"
	"strings"
)

// The second step: all facts of all packages, as one graph. Nothing here knows Go. A type is a number, two types are the same if
// the numbers are, and a type has a method if a pair of numbers is in its list.

type jspot struct {
	name, unknown, given    S
	fn                      *jfn
	expr, lit, lib, outside bool
	written                 bool
	in                      []jfrom
	out                     []*jspot
	has                     map[*jspot]bool
	calls                   []*jcall
	about                   []S
}
type jfrom struct {
	s  *jspot
	at P
}
type jfn struct {
	*RFunc
	spots []*jspot // of its package, for a function without a name
	hubs  []RHub
	iface *jiface
	spot  *jspot
}
type jcall struct {
	args, results []*jspot
	by            []S
	vals          [][]*jspot
	at            P
	done          map[*jspot]bool
}
type juse struct {
	by []S
	s  *jspot
	at P
}
type jiface struct {
	*RIface
	impl map[*jcand]bool
}
type jcand struct {
	key, who S
	generic  bool
	m        map[S]jmeth
}
type jmeth struct {
	sig      S
	fn       *jfn
	hub, fld *jspot
}
type jdoor struct {
	h    RHub
	take bool
	s    *jspot
}
type hubKey struct {
	of, key S
	dir     byte
}
type lkey struct{ rel, from, to, hole, name S }

type join struct {
	strs    []string
	num     map[string]S
	keys    map[S]*jspot
	fns     map[S]*jfn
	exprs   map[*jfn]*jspot
	hubs    map[hubKey]*jspot
	doors   map[S][]jdoor
	edges   map[[2]*jspot]int
	todo    [][2]*jspot
	uses    []juse
	given   []*jcall
	params  map[*jspot]*jspot
	lits    map[S]*RLit
	litSp   []*jspot
	kept    map[S]bool
	stored  map[S]bool
	dynamic map[*jfn]bool
	led     map[*jfn]bool
	having  map[S][]*jcand
	cands   map[S]*jcand
	out     map[lkey]P
	files   map[S]bool
	lsp     map[*jfn]*jspot
	fromf   map[S]bool
	any     S
	fmt     S
	fx      []*Facts
	types   []*jtype
	ifaces  map[S]*jiface
	outI    map[S][]outIface
	outD    []outIface
	outT    []*jcand
}
type outIface struct {
	who S
	it  *jiface
}
type jtype struct {
	*RType
	m     map[S]jmeth
	iface *jiface
	parts []*jtype
	fit   []fitting
	fitOK bool
	any   map[S][]*jfn
}
type fitting struct {
	who S
	m   *jfn
}

func (j *join) s(x string) S {
	if i, ok := j.num[x]; ok {
		return i
	}
	i := S(len(j.strs))
	j.num[x] = i
	j.strs = append(j.strs, x)
	return i
}

func newJoin() *join {
	j := &join{num: map[string]S{}, keys: map[S]*jspot{}, fns: map[S]*jfn{}, exprs: map[*jfn]*jspot{}, hubs: map[hubKey]*jspot{}, doors: map[S][]jdoor{},
		edges: map[[2]*jspot]int{}, params: map[*jspot]*jspot{}, lits: map[S]*RLit{}, kept: map[S]bool{}, stored: map[S]bool{}, dynamic: map[*jfn]bool{}, led: map[*jfn]bool{},
		having: map[S][]*jcand{}, cands: map[S]*jcand{}, out: map[lkey]P{}, files: map[S]bool{}, lsp: map[*jfn]*jspot{}, fromf: map[S]bool{}, ifaces: map[S]*jiface{}, outI: map[S][]outIface{}}
	j.s("")
	j.any, j.fmt = j.s("any"), j.s("fmt")
	for _, f := range formats {
		j.fromf[j.s(f)] = true
	}
	return j
}

func (j *join) emit(rel, from, to, hole, name S, at P) {
	k := lkey{rel, from, to, hole, name}
	old, ok := j.out[k]
	if !ok || at.F >= 0 && j.place(at, old) < 0 {
		j.out[k] = at
	}
}

// place compares two places by file and line, and one that is not known comes last.
func (j *join) place(a, b P) int {
	if a.F < 0 || b.F < 0 {
		return cmp.Compare(b.F, a.F)
	}
	if a.F != b.F {
		return strings.Compare(j.strs[a.F], j.strs[b.F])
	}
	return cmp.Or(cmp.Compare(a.L, b.L), cmp.Compare(a.C, b.C))
}
func (j *join) before(a, b P) bool { return a.F >= 0 && (b.F < 0 || j.place(a, b) < 0) }

func (j *join) add(to, s *jspot, at P) {
	if to == nil || s == nil || to == s || to.has[to] {
		return
	}
	k := [2]*jspot{to, s}
	if i, ok := j.edges[k]; ok {
		if j.before(at, to.in[i].at) {
			to.in[i].at = at
		}
		return
	}
	j.edges[k] = len(to.in)
	to.in = append(to.in, jfrom{s, at})
	s.out = append(s.out, to)
	for f := range s.has {
		j.todo = append(j.todo, [2]*jspot{to, f})
	}
}
func (j *join) pass(to, s *jspot, holder bool, at P) {
	j.add(to, s, at)
	if holder {
		j.add(s, to, at)
	}
}

func fitTerms(a, b Term) bool {
	if a.K == 'p' || b.K == 'p' {
		return true
	}
	if a.K != b.K {
		return false
	}
	if a.K == 's' || a.K == 'i' || a.K == 'u' {
		var x, y strings.Builder
		a.write(&x)
		b.write(&y)
		return x.String() == y.String() || a.open() || b.open()
	}
	if a.K != 'c' && a.N != b.N || len(a.A) != len(b.A) {
		return false
	}
	for i := range a.A {
		if !fitTerms(a.A[i], b.A[i]) {
			return false
		}
	}
	return true
}
func (t Term) open() bool { return t.K == 'p' || slices.ContainsFunc(t.A, Term.open) }

func (j *join) hub(of S, h RHub, take bool) *jspot {
	k := hubKey{of, h.Key, 0}
	if h.Open && take {
		k.dir = 2
	} else if h.Open {
		k.dir = 1
	}
	if s := j.hubs[k]; s != nil {
		return s
	}
	name := j.strs[of]
	if of != j.any {
		name = "given/" + name
	}
	s := &jspot{name: j.s(name + ".(" + j.strs[h.Name] + ")"), has: map[*jspot]bool{}}
	if of != j.any {
		s.given = of
	}
	j.hubs[k] = s
	none := P{-1, 0, 0}
	for _, o := range j.doors[of] {
		if (h.Open || o.h.Open) && fitTerms(h.T, o.h.T) {
			if (!o.h.Open || !o.take) && (!h.Open || take) {
				j.add(s, o.s, none)
			}
			if (!h.Open || !take) && (!o.h.Open || o.take) {
				j.add(o.s, s, none)
			}
		}
	}
	j.doors[of] = append(j.doors[of], jdoor{h, take, s})
	return s
}

func (j *join) function(f *jfn) *jspot {
	if f.spot == nil {
		f.spot = &jspot{name: f.Name, fn: f}
		f.spot.has = map[*jspot]bool{f.spot: true}
		if f.Outer {
			j.foreign(f.Who, f, true)
		}
	}
	return f.spot
}

// at gives the place of a parameter or a result.
func (j *join) at(f *jfn, p *RParam) *jspot {
	if p.Spot >= 0 {
		return f.spots[p.Spot]
	}
	s := j.keys[p.Key]
	if s == nil {
		s = &jspot{name: p.Name, has: map[*jspot]bool{}}
		j.keys[p.Key] = s
	}
	return s
}
func (j *join) param(f *jfn, p *RParam) *jspot {
	s := j.at(f, p)
	if p.Spot < 0 && j.params[s] == nil {
		s.name = p.Name
		j.params[s] = j.function(f)
	}
	return s
}
func find(ps []RParam, i int32) *RParam {
	for k := range ps {
		if ps[k].I == i {
			return &ps[k]
		}
	}
	return nil
}

func (j *join) foreign(who S, f *jfn, callee bool) {
	for i := range f.Ps {
		p := &f.Ps[i]
		s, h := j.param(f, p), f.hubs[p.Core]
		if callee {
			j.add(j.hub(who, h, false), s, p.At)
		}
		if !callee || p.Holder {
			j.add(s, j.hub(who, h, true), p.At)
		}
	}
	for i := range f.Rs {
		p := &f.Rs[i]
		s, h := j.at(f, p), f.hubs[p.Core]
		if !callee || p.Holder {
			j.add(j.hub(who, h, false), s, p.At)
		}
		if callee {
			j.add(s, j.hub(who, h, true), p.At)
		}
	}
}

func (j *join) call(c *jcall, f *jspot) {
	if c.done[f] || f.fn == nil || f.fn.NP < 0 {
		return
	}
	c.done[f] = true
	args := c.args
	if f.expr {
		if len(args) == 0 {
			return
		}
		if len(f.fn.Recv) > 0 && args[0] != nil {
			j.pass(j.at(f.fn, &f.fn.Recv[0]), args[0], f.fn.Recv[0].Holder, c.at)
		}
		args = args[1:]
	}
	for i := range f.fn.Ps {
		if p := &f.fn.Ps[i]; int(p.I) < len(args) && args[p.I] != nil {
			j.pass(j.param(f.fn, p), args[p.I], p.Holder, c.at)
		}
	}
	for i := range f.fn.Rs {
		if p := &f.fn.Rs[i]; int(p.I) < len(c.results) && c.results[p.I] != nil {
			j.pass(c.results[p.I], j.at(f.fn, p), p.Holder, c.at)
		}
	}
}

func (j *join) solve() {
	for len(j.todo) > 0 {
		to, f := j.todo[len(j.todo)-1][0], j.todo[len(j.todo)-1][1]
		j.todo = j.todo[:len(j.todo)-1]
		if to.has[f] {
			continue
		}
		to.has[f] = true
		for _, o := range to.out {
			j.todo = append(j.todo, [2]*jspot{o, f})
		}
		for _, c := range to.calls {
			j.call(c, f)
		}
		if to.given != 0 && f.fn != nil && f.fn.NP >= 0 && !f.fn.Outer {
			j.foreign(to.given, f.fn, false)
		}
	}
}

// has says that a type has the methods of an interface. If a type parameter is involved, their names have to do.
func has(m map[S]jmeth, it *jiface, names bool) bool {
	for _, x := range it.M {
		if y, ok := m[x.ID]; !ok || !names && y.sig != x.Sig {
			return false
		}
	}
	return true
}
func (j *join) method(c *jcand, it *jiface, m *jfn) *jmeth {
	x, ok := c.m[m.ID]
	if !ok || !has(c.m, it, c.generic || m.Generic || it.Vague) {
		return nil
	}
	return &x
}

func (j *join) implementations() {
	j.late()
	var todo []*jfn
	for m := range j.dynamic {
		todo = append(todo, m)
	}
	can := j.s("can-be")
	for len(todo) > 0 {
		m := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if m.iface == nil {
			continue
		}
		for _, c := range j.having[m.ID] {
			x := j.method(c, m.iface, m)
			if x == nil || x.fn == m {
				continue
			}
			j.emit(can, m.Name, x.fn.Name, 0, 0, x.fn.At)
			a, b := j.function(m), j.function(x.fn)
			if a.fn.NP == b.fn.NP && a.fn.NR == b.fn.NR {
				for i := range m.Ps {
					q := find(x.fn.Ps, m.Ps[i].I)
					if k := int(m.Ps[i].I); q == nil && k < len(x.fn.PN) { // it holds no function there, but its place has a name
						q = &RParam{I: int32(k), Key: j.s("N:" + j.strs[x.fn.PN[k]]), Name: x.fn.PN[k], Spot: -1}
					}
					if q != nil {
						j.pass(j.param(x.fn, q), j.param(m, &m.Ps[i]), m.Ps[i].Holder, x.fn.At)
					}
				}
				for i := range m.Rs {
					if q := find(x.fn.Rs, m.Rs[i].I); q != nil {
						j.pass(j.at(m, &m.Rs[i]), j.at(x.fn, q), m.Rs[i].Holder, x.fn.At)
					}
				}
			}
			if x.hub != nil {
				j.add(x.hub, x.fld, P{-1, 0, 0})
			}
			j.led[m] = j.led[m] || j.here(x.fn)
			if x.fn.iface != nil && !j.dynamic[x.fn] {
				j.dynamic[x.fn] = true
				todo = append(todo, x.fn)
			}
		}
	}
}

func (j *join) here(f *jfn) bool { return !f.Outer || f.iface != nil }

func (j *join) fits(t *jtype) []fitting {
	if t.fitOK {
		return t.fit
	}
	t.fitOK = true
	if t.None {
		return nil
	}
	for id := range t.m {
		for _, x := range j.outI[id] {
			if x.it.Constraint || !has(t.m, x.it, false) {
				continue
			}
			for _, m := range x.it.M {
				if f := t.m[m.ID].fn; j.here(f) {
					t.fit = append(t.fit, fitting{x.who, f})
				}
			}
		}
	}
	return t.fit
}
func (j *join) asAny(t *jtype, who S) []*jfn {
	if ms, ok := t.any[who]; ok {
		return ms
	}
	out := map[*jfn]bool{}
	ps := t.parts
	if t.iface != nil {
		ps = append(slices.Clone(ps), t)
	}
	for _, p := range ps {
		for _, f := range j.fits(p) {
			if f.who == who || j.fromf[f.who] {
				out[f.m] = true
			}
		}
	}
	var ms []*jfn
	for m := range out {
		ms = append(ms, m)
	}
	if t.any == nil {
		t.any = map[S][]*jfn{}
	}
	t.any[who] = ms
	return ms
}

type handed struct {
	by  []S
	it  *jiface
	m   *jfn
	at  P
	own bool
}

func (j *join) libLink(by []S, m *jfn, at P) {
	if j.files[m.File] {
		return
	}
	s := j.lsp[m]
	if s == nil {
		s = &jspot{name: m.Name, fn: m, lib: true}
		s.has = map[*jspot]bool{s: true}
		j.lsp[m] = s
	}
	j.uses = append(j.uses, juse{by, s, at})
}

// late is about what became an interface for code that is not read.
func (j *join) late() {
	var hs []handed
	use := func(by []S, m *jfn, t *jtype, at P) {
		if !j.here(m) {
			return
		}
		if m.iface != nil {
			it := m.iface
			if t.iface != nil {
				it = t.iface
			}
			hs = append(hs, handed{by, it, m, at, m.RecvKey == t.NamedKey})
			return
		}
		j.libLink(by, m, at)
	}
	loose := map[*jtype]bool{}
	n := 0
	type ask struct {
		by  []S
		who S
		at  P
	}
	var unknown []ask
	for _, f := range j.fx {
		ts := j.types[n : n+len(f.Types)]
		n += len(f.Types)
		for i := range f.Anys {
			a := &f.Anys[i]
			if a.Unknown {
				unknown = append(unknown, ask{a.By, a.Who, a.At})
			}
			if a.Loose {
				loose[ts[a.T]] = true
				for _, m := range j.asAny(ts[a.T], a.Who) {
					use(a.By, m, ts[a.T], a.At)
				}
			}
		}
		for _, a := range f.Gives {
			for _, x := range j.fits(ts[a.T]) {
				if x.who == a.Who {
					use(a.By, x.m, ts[a.T], a.At)
				}
			}
		}
		for _, a := range f.LibUse {
			use(a.By, j.fns[f.Funcs[a.Fn].Name], ts[a.T], a.At)
		}
	}
	link := func(by []S, m *jfn, at P) {
		if m.iface != nil {
			j.dynamic[m] = true
		}
		j.libLink(by, m, at)
	}
	fit := func(it *jiface, m *jfn) (all []*jfn) {
		for _, c := range j.having[m.ID] {
			if x := j.method(c, it, m); x != nil {
				all = append(all, x.fn)
			}
		}
		return
	}
	var callable func(it *jiface, m *jfn, own bool, seen map[*jfn]bool) []*jfn
	callable = func(it *jiface, m *jfn, own bool, seen map[*jfn]bool) (all []*jfn) {
		ms := fit(it, m)
		if own && !slices.ContainsFunc(ms, func(f *jfn) bool { return j.files[f.File] }) {
			return []*jfn{m}
		}
		for _, f := range ms {
			if f.iface == nil {
				all = append(all, f)
			} else if !seen[f] {
				seen[f] = true
				all = append(all, callable(f.iface, f, true, seen)...)
			}
		}
		return
	}
	type question struct {
		it  *jiface
		m   *jfn
		own bool
	}
	asked := map[question][]*jfn{}
	for _, h := range hs {
		q := question{h.it, h.m, h.own}
		ms, ok := asked[q]
		if !ok {
			ms = callable(h.it, h.m, h.own, map[*jfn]bool{})
			asked[q] = ms
		}
		for _, m := range ms {
			link(h.by, m, h.at)
		}
	}
	of := map[S]map[*jfn]bool{}
	for _, g := range unknown {
		if of[g.who] == nil {
			of[g.who] = map[*jfn]bool{}
			if !j.fromf[g.who] {
				for t := range loose {
					for _, f := range j.fits(t) {
						if f.who == g.who {
							of[g.who][f.m] = true
						}
					}
				}
			}
		}
		for m := range of[g.who] {
			link(g.by, m, g.at)
		}
	}
}

func (j *join) strangers() {
	mine, asked := map[S][]*jfn{}, map[S][]*jfn{}
	for _, f := range j.fns {
		if f.Own && f.RecvKey != 0 && len(f.Ps)+len(f.Rs) > 0 {
			mine[f.ID] = append(mine[f.ID], f)
		}
	}
	for m := range j.dynamic {
		if !m.Outer && len(m.Ps)+len(m.Rs) > 0 {
			asked[m.ID] = append(asked[m.ID], m)
		}
	}
	for _, o := range j.outD {
		for _, x := range o.it.M {
			for _, f := range mine[x.ID] {
				if c := j.cands[f.RecvKey]; c != nil && has(c.m, o.it, c.generic || o.it.Vague) {
					j.function(f)
					j.foreign(o.who, f, false)
				}
			}
		}
	}
	for _, c := range j.outT {
		for id, fs := range asked {
			if _, ok := c.m[id]; ok {
				for _, m := range fs {
					if m.iface != nil && has(c.m, m.iface, c.generic || m.Generic || m.iface.Vague) {
						j.function(m)
						j.foreign(c.who, m, true)
					}
				}
			}
		}
	}
}

func (j *join) empty(s *jspot) bool { return len(s.has) == 0 }

func (j *join) onlyCalled() map[*jspot]bool {
	is, uses := map[*jspot]bool{}, map[*jspot][]juse{}
	for _, u := range j.uses {
		uses[u.s] = append(uses[u.s], u)
	}
	for _, c := range j.given {
		for _, vals := range c.vals {
			for _, s := range vals {
				uses[s] = append(uses[s], juse{c.by, s, c.at})
			}
		}
	}
	stays := func(s *jspot, by []S) bool {
		seen, todo := map[*jspot]bool{s: true}, []*jspot{s}
		for len(todo) > 0 {
			s := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			for _, u := range uses[s] {
				for _, b := range u.by {
					if !slices.Contains(by, b) {
						return false
					}
				}
			}
			for _, o := range s.out {
				if o.name != 0 || o.unknown != 0 {
					return false
				}
				if !seen[o] {
					seen[o] = true
					todo = append(todo, o)
				}
			}
		}
		return true
	}
	inside := map[S]bool{}
	for _, l := range j.litSp {
		inside[l.name] = stays(l, l.about)
	}
	for p, f := range j.params {
		if !j.stored[f.name] {
			is[p] = true
		}
	}
	ok := func(p *jspot) bool {
		for _, i := range p.in {
			if !i.s.written && !is[i.s] {
				return false
			}
		}
		owner := j.params[p].name
		seen, todo := map[*jspot]bool{p: true}, []*jspot{p}
		for len(todo) > 0 {
			s := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			for _, u := range uses[s] {
				if u.by[0] != owner || slices.ContainsFunc(u.by[1:], func(l S) bool { return !inside[l] }) {
					return false
				}
			}
			for _, o := range s.out {
				if o.name != 0 || o.unknown != 0 {
					if !is[o] {
						return false
					}
				} else if !seen[o] {
					seen[o] = true
					todo = append(todo, o)
				}
			}
		}
		return true
	}
	for news := true; news; {
		news = false
		for p := range is {
			if !ok(p) {
				delete(is, p)
				news = true
			}
		}
	}
	for _, c := range j.given {
		for f := range c.done {
			if f.lit {
				continue
			}
			vals := c.vals
			if f.expr && len(vals) > 0 {
				vals = vals[1:]
			}
			for i := range f.fn.Ps {
				if p := &f.fn.Ps[i]; int(p.I) < len(vals) && is[j.param(f.fn, p)] {
					for _, s := range vals[p.I] {
						j.uses = append(j.uses, juse{c.by, s, c.at})
					}
				}
			}
		}
	}
	takes := j.s("takes")
	for p := range is {
		if j.empty(p) {
			continue
		}
		seen := map[*jspot]bool{p: true}
		var up func(*jspot)
		up = func(s *jspot) {
			for _, i := range s.in {
				if m := j.params[i.s]; m != nil && !seen[i.s] {
					seen[i.s] = true
					j.emit(takes, m.name, p.name, 0, 0, i.at)
					up(i.s)
				}
			}
		}
		up(p)
	}
	return is
}

func (j *join) links() {
	takes := j.onlyCalled()
	uses, can, take := j.s("uses"), j.s("can-be"), j.s("takes")
	seen := map[*jspot]bool{}
	var todo []*jspot
	none := P{-1, 0, 0}
	through := func(s *jspot, each func(*jspot, P)) {
		old := map[*jspot]bool{s: true}
		var walk func(*jspot, P)
		walk = func(s *jspot, at P) {
			slices.SortFunc(s.in, func(a, b jfrom) int {
				if j.before(a.at, b.at) {
					return -1
				} else if j.before(b.at, a.at) {
					return 1
				}
				return strings.Compare(j.strs[a.s.name], j.strs[b.s.name])
			})
			for _, f := range s.in {
				if old[f.s] || j.empty(f.s) {
					continue
				}
				old[f.s] = true
				p := at
				if p.F < 0 {
					p = f.at
				}
				if f.s.name != 0 || f.s.unknown != 0 {
					each(f.s, p)
				} else {
					walk(f.s, p)
				}
			}
		}
		walk(s, none)
	}
	var parts []S
	print := func(rel, by S, to *jspot, at P) {
		if takes[to] && rel == uses {
			rel = take
		}
		if to.unknown != 0 {
			j.emit(rel, by, 0, to.unknown, 0, none)
			return
		}
		if by != to.name {
			j.emit(rel, by, to.name, 0, 0, at)
		}
		if to.lit && !j.kept[to.name] {
			j.kept[to.name] = true
			if l := j.lits[to.name]; l != nil {
				for _, l := range l.Lines {
					j.emit(l.Rel, l.From, l.To, l.Hole, l.Name, l.At)
				}
			}
			parts = append(parts, to.name)
		}
		if to.fn == nil && !to.lit && !seen[to] {
			seen[to] = true
			todo = append(todo, to)
		}
	}
	for _, s := range j.hubs {
		if s.outside {
			seen[s] = true
			todo = append(todo, s)
		}
	}
	runs := map[S][]juse{}
	for _, u := range j.uses {
		if u.s.lib && u.s.fn.iface != nil && !j.led[u.s.fn] {
			continue
		}
		if !j.empty(u.s) {
			for i, by := range u.by {
				if i == 0 && runs[by] == nil {
					parts = append(parts, by)
				}
				runs[by] = append(runs[by], u)
			}
		}
	}
	for len(parts)+len(todo) > 0 {
		if n := len(parts); n > 0 {
			by := parts[n-1]
			parts = parts[:n-1]
			for _, u := range runs[by] {
				if u.s.name != 0 || u.s.unknown != 0 {
					print(uses, by, u.s, u.at)
				} else {
					through(u.s, func(s *jspot, _ P) { print(uses, by, s, u.at) })
				}
			}
			continue
		}
		s := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		through(s, func(f *jspot, at P) { print(can, s.name, f, at) })
	}
}

func (j *join) lines() []string {
	var out []string
	for k, at := range j.out {
		w := ""
		if at.F >= 0 {
			w = fmt.Sprintf("%s:%d", j.strs[at.F], at.L)
		}
		out = append(out, strings.Join([]string{j.strs[k.rel], j.strs[k.from], j.strs[k.to], w, j.strs[k.hole], j.strs[k.name]}, "\t"))
	}
	slices.Sort(out)
	return out
}
