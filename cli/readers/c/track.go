package main

import (
	"fmt"
	"slices"
	"strings"
)

// Memory by object, where the reader can follow a pointer back to all places where it is made: through variables that only hold it, plain calls and what
// functions give back. Then the code behind it reads and writes places of these objects. Any other pointer leads to all objects of its type, as without
// this. The places of an object are joined with those of its type (`leak`), so who reads or writes by the type misses nothing.

const (
	steps_ = 300 // so far back. Then it goes by the type
	many_  = 12  // so many objects
)

type thing_ struct { // an object, and a place in it
	root *root
	off  int
	step int // with steps of this size from there, in a list. Less than 0 is any place
}

type site_ struct {
	in *writer
	at *instr
}

type trail struct {
	r     *reader
	seen  map[string]bool
	first map[string]int
	found []thing_
}

// within gives a writer that only looks, for a function of any file.
func (r *reader) within(m *module, f *fun) *writer {
	if r.lookers == nil {
		r.lookers = map[*fun]*writer{}
	}
	w := r.lookers[f]
	if w == nil {
		w = &writer{r: r, m: m, f: f, regs: map[string]*instr{}, vals: map[string]Name{}, made: map[string]*root{}, did: map[string]bool{}, unit: &Unit{}}
		for _, n := range w.symbol(f.name) {
			if n.Unit == m.name {
				w.name = n
			}
		}
		for i := range f.code {
			if x := &f.code[i]; x.out != "" {
				w.regs[x.out] = x
			}
		}
		r.lookers[f] = w
	}
	return w
}

// callers gives each plain call of a function.
func (r *reader) callers(n Name) []site_ {
	if r.sites == nil {
		r.sites = map[Name][]site_{}
		for _, u := range sorted(r.mods) {
			m := r.mods[u]
			for _, k := range sorted(m.funcs) {
				f := m.funcs[k]
				if !f.body {
					continue
				}
				w := r.within(m, f)
				if w.name.Unit == "" && f.odr {
					continue // another file has the same code, and that one counts
				}
				for i := range f.code {
					if x := &f.code[i]; x.op == "call" && x.fn.kind == 'g' && w.isFun(x.fn.name) {
						for _, s := range w.symbol(x.fn.name) {
							r.sites[s] = append(r.sites[s], site_{w, x})
						}
					}
				}
			}
		}
	}
	return r.sites[n]
}

// only says that nobody takes the address of this variable: it is only read and written.
func (f *fun) only(slot string) bool {
	if f.alone == nil {
		f.alone = map[string]bool{}
		for i := range f.code {
			if x := &f.code[i]; x.op == "alloca" {
				f.alone[x.out] = true
			}
		}
		var not func(v value)
		not = func(v value) {
			if v.kind == 'r' {
				f.alone[v.name] = false
			}
			for _, s := range v.sub {
				not(s)
			}
		}
		for i := range f.code {
			x := &f.code[i]
			for j, a := range x.args {
				if !(a.kind == 'r' && (x.op == "load" && j == 0 || x.op == "store" && j == 1)) {
					not(a)
				}
			}
			not(x.fn)
		}
	}
	return f.alone[slot]
}

type value_ struct {
	in *writer
	v  value
}

// held gives all that a global pointer gets, if nobody takes its address.
func (r *reader) held(w *writer, n string) ([]value_, bool) {
	if r.holds == nil {
		r.holds, r.exposed = map[Name][]value_{}, map[Name]bool{}
		for _, u := range sorted(r.mods) {
			m := r.mods[u]
			var not func(w *writer, v value)
			not = func(w *writer, v value) {
				if v.kind == 'g' && m.globals[v.name] != nil {
					for _, s := range w.symbol(v.name) {
						r.exposed[s] = true
					}
				}
				for _, s := range v.sub {
					not(w, s)
				}
			}
			outer := &writer{r: r, m: m}
			for _, k := range sorted(m.globals) {
				if g := m.globals[k]; g.init != nil {
					not(outer, *g.init)
				}
			}
			for _, k := range sorted(m.alias) {
				r.exposed[Name{u, m.alias[k].to, m.alias[k].to}] = true
			}
			for _, k := range sorted(m.funcs) {
				f := m.funcs[k]
				if !f.body {
					continue
				}
				w := r.within(m, f)
				for i := range f.code {
					x := &f.code[i]
					for j, a := range x.args {
						if a.kind != 'g' || !(x.op == "load" && j == 0 || x.op == "store" && j == 1) {
							not(w, a)
						} else if x.op == "store" && m.globals[a.name] != nil {
							for _, s := range w.symbol(a.name) {
								r.holds[s] = append(r.holds[s], value_{w, x.args[0]})
							}
						}
					}
				}
			}
		}
	}
	s := w.symbol(n)
	if len(s) != 1 || s[0].Unit == "" || r.exposed[s[0]] {
		return nil, false
	}
	m := r.mods[s[0].Unit]
	g := m.globals[n]
	if g == nil || g.typ.kind != 'p' || g.init == nil || g.init.kind != 'c' { // it has something from the start
		return nil, false
	}
	return r.holds[s[0]], true
}

// stride is the size of the steps that the code counts in, 0 if it names one place, and less than 0 if that is not known.
func (a addr) stride() int {
	if a.whole || a.some && a.step == 0 {
		return -1
	}
	return a.step
}

func both(a, b int) int {
	if a == 0 || a == b {
		return b
	} else if b == 0 {
		return a
	}
	return -1
}

// back follows a pointer. It says no if it does not know all that it can be.
func (t *trail) back(w *writer, v value, off int, step int) bool {
	if v.kind == 'c' {
		return true // nobody reads there
	}
	if v.kind != 'r' && v.kind != 'g' && v.kind != 'e' || w.name.Unit == "" {
		return false
	}
	a := w.addr(v)
	off += a.off
	step = both(step, a.stride())
	if a.root != nil {
		return t.add(a.root, off, step)
	}
	v = a.base
	if v.kind != 'r' {
		return false
	}
	// A pointer that walks comes by with another place each time.
	here := w.m.name + " " + w.f.name + " " + v.name
	if f, ok := t.first[here]; !ok {
		t.first[here] = off
	} else if f != off {
		step = both(step, max(f-off, off-f))
		off = f
	}
	k := fmt.Sprintf("%s %s %s %d %v", w.m.name, w.f.name, v.name, off, step)
	if t.seen[k] {
		return true
	}
	t.seen[k] = true
	if len(t.seen) > steps_ {
		return false
	}
	x := w.regs[v.name]
	if x == nil {
		if w.r.taken[w.f.name] || w.anyone(w.f) {
			return false
		}
		for i, p := range w.f.params {
			if p != v.name {
				continue
			}
			for _, c := range t.r.callers(w.name) {
				if i >= len(c.at.args) || c.at.args[i].typ == nil || c.at.args[i].typ.kind != 'p' || !t.back(c.in, c.at.args[i], off, step) {
					return false
				}
			}
			return true
		}
		return false
	}
	switch x.op {
	case "phi", "select":
		for _, a := range x.args {
			if a.typ.kind == 'p' && !t.back(w, a, off, step) {
				return false
			}
		}
		return true
	case "load":
		if s := x.args[0]; x.typ.kind == 'p' && s.kind == 'r' && w.f.only(s.name) {
			for _, v := range w.stores()[s.name] {
				if !t.back(w, v, off, step) {
					return false
				}
			}
			return true
		} else if x.typ.kind == 'p' && s.kind == 'g' {
			vs, ok := t.r.held(w, s.name)
			for _, v := range vs {
				ok = ok && t.back(v.in, v.v, off, step)
			}
			return ok
		}
	case "call":
		if x.fn.kind != 'g' || !w.isFun(x.fn.name) {
			return false
		}
		s := w.symbol(x.fn.name)
		if len(s) != 1 {
			return false
		}
		if s[0].Unit == "" {
			ty := w.uses()[x.out]
			if !w.fresh_(x) || x.fn.name == "realloc" || x.fn.name == "reallocarray" || ty == nil || ty.kind != 's' {
				return false
			}
			r := w.made["made "+x.out]
			if r == nil {
				r = &root{at: w.local("%" + x.out + " made"), typ: ty}
				w.made["made "+x.out] = r
			}
			return t.add(r, off, step)
		}
		m := w.r.mods[s[0].Unit]
		if m == nil || m.funcs[x.fn.name] == nil || !m.funcs[x.fn.name].body {
			return false
		}
		o := w.r.within(m, m.funcs[x.fn.name])
		for i := range o.f.code {
			if y := &o.f.code[i]; y.op == "ret" && (len(y.args) == 0 || !t.back(o, y.args[0], off, step)) {
				return false
			}
		}
		return true
	}
	return false
}

func (t *trail) add(r *root, off int, step int) bool {
	if r.out {
		return false
	}
	for _, p := range r.all() {
		if step != 0 || p.off == off || r.big() && off >= 0 && off < r.typ.size && p.fold == fold(r.typ, off) {
			for _, f := range t.found {
				if f.root.at == r.at && f.off == off && f.step == step {
					return true
				}
			}
			t.found = append(t.found, thing_{r, off, step})
			return len(t.found) <= many_
		}
	}
	return false // it is no place for a pointer, as far as its type says
}

// through gives the places behind a pointer that was followed.
func (w *writer) through(a addr) (in, out Name, ok bool) {
	if w.r.first || a.root != nil || a.base.kind != 'r' || w.f == nil {
		return
	}
	step := a.stride()
	at := fmt.Sprintf("%%%s@%d+%d", a.base.name, a.off, step)
	in, out = w.local(at+" has"), w.local(at+" gets")
	if w.followed == nil {
		w.followed = map[string]bool{}
	}
	if ok, done := w.followed[in.Text]; done {
		return in, out, ok
	}
	t := trail{r: w.r, seen: map[string]bool{}, first: map[string]int{}}
	ok = t.back(w.r.within(w.m, w.f), a.base, a.off, step) && len(t.found) > 0
	w.followed[in.Text] = ok
	said := in.Text
	for _, f := range t.found {
		said += fmt.Sprintf(" %s@%d+%d", f.root.at.Text, f.off, f.step)
	}
	w.trails = append(w.trails, fmt.Sprint(said, ok))
	if ok {
		for _, f := range t.found {
			w.leak(f.root)
			i, o := w.exact(f.root, f.off), w.exact(f.root, f.off)
			if n := f.root.typ.size; f.step > 0 && f.off >= 0 && n > 0 && f.root.strides(f.step) {
				i, o = w.each(f.root, fold(f.root.typ, f.off%n), false)
			} else if f.step != 0 {
				i, o = w.each(f.root, 0, true)
			}
			w.copy(in, i)
			w.copy(o, out)
		}
	}
	return
}

// unset says that only code of this project can set the variable that this value comes from: it is a local one or a static one, and no other code gets its
// address. So if nobody here sets it, it is null. Without this, code outside could have put something there.
func (w *writer) unset(v value) bool {
	x := w.regs[v.name]
	if v.kind != 'r' || x == nil || x.op != "load" {
		return false
	}
	return w.mine(x.args[0], 0)
}

// mine says this of each variable that an address can be.
func (w *writer) mine(p value, deep int) bool {
	if p.kind == 'g' {
		g := w.m.globals[p.name]
		if g == nil || !g.local {
			return false
		}
		_, ok := w.r.held(w, p.name)
		return ok
	}
	x := w.regs[p.name]
	if p.kind != 'r' || x == nil || deep > 5 {
		return false
	}
	switch x.op {
	case "alloca":
		return w.stays(p.name, 0)
	case "load": // a local pointer. All that it gets has to be such an address, or nothing
		q := x.args[0]
		if y := w.regs[q.name]; q.kind != 'r' || y == nil || y.op != "alloca" || !w.stays(q.name, 0) {
			return false
		}
		for _, v := range w.stores()[q.name] {
			if v.kind != 'c' && !w.mine(v, deep+1) {
				return false
			}
		}
		return true
	}
	return false
}

// stays says that an address is only read and written at, and kept in local variables of which the same holds.
func (w *writer) stays(reg string, deep int) bool {
	if deep > 5 {
		return false
	}
	var in func(v value) bool
	in = func(v value) bool { return v.kind == 'r' && v.name == reg || slices.ContainsFunc(v.sub, in) }
	for i := range w.f.code {
		x := &w.f.code[i]
		if in(x.fn) {
			return false
		}
		for j, a := range x.args {
			switch {
			case !in(a):
			case a.kind != 'r':
				return false
			case x.op == "load" && j == 0 || x.op == "store" && j == 1 || x.op == "icmp":
			case x.op == "call" && x.fn.kind == 'g' && (strings.HasPrefix(x.fn.name, "llvm.dbg") || strings.HasPrefix(x.fn.name, "llvm.lifetime")):
			case x.op == "store" && j == 0 && x.args[1].kind == 'r' && w.regs[x.args[1].name] != nil && w.regs[x.args[1].name].op == "alloca":
				q := x.args[1].name
				if !w.stays(q, deep+1) {
					return false
				}
				for k := range w.f.code { // who reads the address from there
					if y := &w.f.code[k]; y.op == "load" && y.args[0].kind == 'r' && y.args[0].name == q && !w.stays(y.out, deep+1) {
						return false
					}
				}
			default:
				return false
			}
		}
	}
	return true
}
