package main

import (
	"fmt"
	"slices"
	"strings"
)

// Virtual calls. Clang itself says which class stands at a call (`llvm.type.test`), and for which classes an address in a table of virtual
// functions can stand (`!type`). So nobody has to guess from the layout of a class:
//   - who builds an object of a class writes the address of its table. Then a value of this class is at `vptr C` for each class C that it fits;
//   - a call is one of `C+16` on what is at `vptr C`.

// virtual is a function that was read out of such a table.
type virtual struct{ class, slot string }

func vptr(class string) Name { return Name{"", "vptr " + class, "vptr " + class} }

// virtuals finds these functions. The registers with the address of a table stand there too, without a slot.
func (m *module) virtuals(f *fun) map[string]virtual {
	if f.slot != nil {
		return f.slot
	}
	f.slot = map[string]virtual{}
	defs, class := map[string]*instr{}, map[string]string{}
	for i := range f.code {
		x := &f.code[i]
		if x.out != "" {
			defs[x.out] = x
		}
		if x.op == "call" && (x.fn.name == "llvm.type.test" || x.fn.name == "llvm.public.type.test") && x.args[0].kind == 'r' {
			class[x.args[0].name] = m.class(x.args[1].name)
		}
	}
	if len(class) == 0 {
		return f.slot
	}
	// The address of a pointer to a virtual method is tested with the place in the table, which only a run knows.
	from := map[string]string{}
	for r, c := range class {
		if x := defs[r]; x != nil && x.op == "getelementptr" {
			from[x.args[0].name] = c
			f.slot[x.args[0].name] = virtual{class: c}
		} else {
			f.slot[r] = virtual{class: c}
		}
	}
	for i := range f.code {
		x := &f.code[i]
		if x.op != "load" || x.args[0].kind != 'r' {
			continue
		}
		a := x.args[0].name
		if c, ok := class[a]; ok && from[a] == "" {
			if y := defs[a]; y == nil || y.op != "getelementptr" {
				f.slot[x.out] = virtual{c, c + "+0"}
				continue
			}
		}
		if g := defs[a]; g != nil && g.op == "getelementptr" && len(g.args) == 2 {
			b := g.args[0].name
			if c := from[b]; c != "" {
				f.slot[x.out] = virtual{c, c}
			} else if c := class[b]; c != "" && g.args[1].kind == 'c' {
				f.slot[x.out] = virtual{c, fmt.Sprintf("%s+%d", c, g.args[1].num*g.src.lay().size)}
			}
		}
	}
	return f.slot
}

// class gives the name of a class. One without a name for the linker is a note of this file.
func (m *module) class(s string) string {
	if strings.HasPrefix(s, "!") {
		return m.name + " " + s
	}
	return s
}

type fit struct {
	at    int
	class string
}

func (m *module) fitsOf(g *global) []fit {
	var out []fit
	for _, k := range g.fits {
		if l := m.info[k].list; len(l) == 2 {
			n := 0
			fmt.Sscanf(l[0], "i64 %d", &n)
			c := l[1]
			if strings.HasPrefix(c, `!"`) {
				c = strings.Trim(c[1:], `"`)
			}
			out = append(out, fit{n, m.class(c)})
		}
	}
	return out
}

// built says that the program can have an object with this table, if the value is an address in one.
func (w *writer) built(v value) bool {
	if v.kind != 'e' || v.sub[0].kind != 'g' {
		return false
	}
	name := v.sub[0].name
	g := w.m.globals[name]
	if g == nil {
		return false
	}
	a := w.gep(addr{root: &root{at: Name{Text: name}, typ: g.typ.lay()}, elem: g.typ}, v.src, v.sub[1:])
	s := w.symbol(name)[0]
	m := w.m
	if s.Unit == "" && g.init == nil && strings.HasPrefix(name, "_ZTV") { // the class of a library
		t := fmt.Sprintf("%s+%d", name, a.off)
		if w.once("built " + t) {
			w.foreign(t, name)
		}
		return true
	}
	if s.Unit != "" && s.Unit != m.name {
		m = w.r.mods[s.Unit]
		if o := m.globals[name]; o != nil {
			g = o
		}
	}
	fits := m.fitsOf(g)
	if len(fits) == 0 {
		return false
	}
	t := fmt.Sprintf("%s+%d", s.Text, a.off)
	if !w.once("built " + t) {
		return true
	}
	// One table has a part for each base, and each part is a list.
	end := 0
	for i, f := range g.typ.lay().fields {
		if g.typ.offs[i] <= a.off {
			end = g.typ.offs[i] + f.size
		}
	}
	slots := map[int]string{}
	x := &writer{r: w.r, m: m}
	var flat func(v value, t *typ, off int)
	flat = func(v value, t *typ, off int) {
		t.lay()
		switch {
		case v.kind == 'l' && t.kind == 's':
			for i, e := range v.sub {
				flat(e, t.fields[i], off+t.offs[i])
			}
		case v.kind == 'l':
			for i, e := range v.sub {
				flat(e, t.elem, off+i*t.elem.size)
			}
		case v.kind == 'g' && m.funcs[v.name] != nil:
			slots[off] = v.name
		case v.kind == 'g' && m.alias[v.name].isFun:
			slots[off] = v.name
		}
	}
	flat(*g.init, g.typ, 0)
	row := func(word string, off int) {
		if n := slots[off]; n != "" && n != "__cxa_pure_virtual" && n != "__cxa_deleted_virtual" {
			for _, f := range x.symbol(n) {
				w.unit.Impls = append(w.unit.Impls, Impl{t, word, f})
			}
		}
	}
	for _, s := range numbers(slots) { // for a library that gets such an object: it can call each of them
		if s >= a.off && s < end {
			row(fmt.Sprintf("slot %d", s-a.off), s)
		}
	}
	for _, f := range fits {
		if strings.HasSuffix(f.class, ".virtual") {
			if f.at >= a.off && f.at < end && w.r.slots[f.class] != nil {
				w.is(vptr(f.class), Val{IsVal: ValInst, Inst: t})
				row(f.class, f.at)
			}
			continue
		}
		if f.at != a.off {
			continue
		}
		w.is(vptr(f.class), Val{IsVal: ValInst, Inst: t})
		for _, s := range numbers(w.r.slots[f.class]) {
			row(fmt.Sprintf("%s+%d", f.class, s), a.off+s)
		}
		if !w.r.local[f.class] { // a library can call each of them, and a row says when
			for _, at := range numbers(slots) {
				if s := at - a.off; s >= 0 && at < end && !w.r.slots[f.class][s] {
					row(fmt.Sprintf("%s+%d", f.class, s), at)
				}
			}
		}
	}
	return true
}

func numbers[V any](m map[int]V) []int {
	out := make([]int, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	slices.Sort(out)
	return out
}

// foreign is an object of a class of a library. Its methods are there, and nobody here has their code.
func (w *writer) foreign(t, name string) {
	f := Name{"", name, "a virtual method of " + name}
	for _, c := range sorted(w.r.slots) {
		if w.r.local[c] {
			continue // all classes that it can be are here
		}
		w.is(vptr(c), Val{IsVal: ValInst, Inst: t})
		for _, s := range numbers(w.r.slots[c]) {
			word := c
			if s >= 0 {
				word = fmt.Sprintf("%s+%d", c, s)
			}
			w.unit.Impls = append(w.unit.Impls, Impl{t, word, f})
		}
	}
}

// What the compiler calls by itself, for exceptions and casts. The language makes these, and no person writes them.
var thrown = Name{"", "thrown", "thrown"}

func (w *writer) made_(x *instr, to Name) bool {
	n := x.fn.name
	for _, p := range []string{"_Znw", "_Zna", "_Zdl", "_Zda"} { // new and delete, if the program has no own ones
		if strings.HasPrefix(n, p) {
			return true
		}
	}
	if !strings.HasPrefix(n, "__cxa_") && !strings.HasPrefix(n, "_Unwind_") && n != "__dynamic_cast" && n != "__gxx_personality_v0" {
		return false
	}
	switch n {
	case "__cxa_throw":
		w.copy(thrown, w.val(x.args[0]))
		if f := x.args[2]; f.kind == 'g' { // the end of the handler runs the destructor
			for _, s := range w.symbol(f.name) {
				w.call(Call{Site: w.site(x), Callee: Callee{Known: s}, Args: []Name{w.val(x.args[0])}, Outs: []Name{w.nowhere()}})
			}
		}
	case "__cxa_begin_catch", "__cxa_get_exception_ptr":
		w.copy(to, thrown)
	case "__dynamic_cast":
		w.copy(to, w.val(x.args[0]))
	case "__cxa_atexit", "__cxa_thread_atexit", "__cxa_vec_new", "__cxa_vec_new2", "__cxa_vec_new3", "__cxa_vec_ctor", "__cxa_vec_dtor", "__cxa_vec_delete",
		"__cxa_vec_delete2", "__cxa_vec_delete3", "__cxa_vec_cctor", "__cxa_vec_cleanup", "__cxa_init_primary_exception":
		return false // these get a function
	}
	return true
}
