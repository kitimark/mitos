package main

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
)

// writer says what one file does. What is in memory has three kinds of places:
//   - a part of a variable whose name is in the code: `name@8`;
//   - a field of some object of a type, when nobody knows which object: `any T@8` is what is read, and `far T@8` what is written so;
//   - a value behind an address of which nothing is known: `any *` and `far *`.
type writer struct {
	followed map[string]bool
	trails   []string // what came of it
	r        *reader
	m        *module
	unit     *Unit
	f        *fun
	name     Name
	regs     map[string]*instr
	vals     map[string]Name
	n        int
	from     string // the file of the function
	list     bool   // the function reads arguments that have no name
	did      map[string]bool
	made     map[string]*root
	names    *namer
	busy     map[string]bool // registers that are being followed
}

// root is a variable.
type root struct {
	at     Name
	typ    *typ
	parts  []part // where a pointer can be
	parted bool
	folds  bool   // a list of numbers is one place
	note   string // what the source says of it
	list   string // the kind of address that leads to a part with no struct around it
	out    bool   // its code is not here
}
type part struct {
	off, fold int
	key       string // the type around it, and where in it
	num       bool   // a number that can hold one
}

// addr is what the code says of an address.
type addr struct {
	root  *root
	off   int
	step  int    // the size of these, if there is one
	some  bool   // a part that the code does not name: each element
	whole bool   // any part
	key   string // of an object that is not known: the type and the place in it
	elem  *typ
	num   bool // what goes there or comes from there is a number
	bytes bool // counted in bytes from an address that is not known
	base  value
}

var anyVal = Val{IsVal: ValAny}

const most = 2000 // more elements than this are one

func (r *reader) write(m *module) *Unit {
	w := &writer{r: r, m: m, unit: &Unit{Name: m.name}, did: map[string]bool{}, made: map[string]*root{}}
	w.names = &namer{w, map[Ref]bool{}, map[string]bool{}}
	for _, n := range m.order {
		if g := m.globals[n]; strings.HasPrefix(n, "llvm.") {
			if n == "llvm.global_ctors" || n == "llvm.global_dtors" {
				w.around(g, n)
			}
		} else if !g.odr || w.owns(n) {
			w.start(g)
		}
	}
	for _, n := range sorted(m.funcs) {
		if f := m.funcs[n]; f.body && (!f.odr || w.owns(n)) {
			w.function(f)
		}
	}
	for _, n := range sorted(m.alias) {
		if a := m.alias[n]; a.lazy { // the function that a program gets when it starts
			d := w.symbol(n)[0]
			o := Name{m.name, "", d.Text + " chosen"}
			w.unit.Fns = append(w.unit.Fns, Fn{Name: d, Outs: []Name{o}})
			for _, t := range w.symbol(a.to) {
				w.call(Call{Site: Name{m.name, d.Text, m.name}, Callee: Callee{Known: t}, Outs: []Name{o}})
			}
			w.call(Call{Site: Name{m.name, d.Text, m.name}, Callee: Callee{IsCallee: CalleeValue, Value: o}})
		}
	}
	if !r.first {
		w.join(m)
		w.gaps()
		w.declare()
		w.words()
	}
	return w.unit
}

// owns says if this file has the one that counts, of a function or a variable that each file has in the same form.
func (w *writer) owns(n string) bool {
	ds := w.r.defs[n]
	return len(ds) == 0 || slices.ContainsFunc(ds, func(d def) bool { return d.unit == w.m.name })
}

func (w *writer) step(s Step) { w.unit.Steps = append(w.unit.Steps, s) }
func (w *writer) is(d Name, v Val) {
	w.step(Step{IsStep: StepIs, Is: Is{d, v}})
}
func (w *writer) copy(d, s Name) {
	if s.Text != "" && d.Text != "" && d != s {
		w.step(Step{IsStep: StepCopy, Copy: Copy{d, s}})
	}
}
func (w *writer) call(c Call)         { w.step(Step{IsStep: StepCall, Call: c}) }
func (w *writer) local(s string) Name { return Name{w.m.name, "", w.name.Text + s} }
func (w *writer) fresh() Name         { w.n++; return w.local(fmt.Sprintf(" ~%d", w.n)) }
func (w *writer) once(k string) bool {
	if w.did[k] {
		return false
	}
	w.did[k] = true
	return true
}

// initOf is a function that nobody wrote: it calls what a file has for the start of the program.
func initOf(m *module) Name { return Name{m.name, m.name + ".init", m.name + ".init"} }

// around says what the program runs before and after main.
func (w *writer) around(g *global, n string) {
	d := initOf(w.m)
	if w.once("init") {
		w.unit.Fns = append(w.unit.Fns, Fn{Name: d, Line: w.m.name})
	}
	for _, e := range g.init.sub {
		if len(e.sub) > 1 && e.sub[1].kind == 'g' {
			for _, t := range w.symbol(e.sub[1].name) {
				w.call(Call{Site: Name{w.m.name, d.Text, w.m.name}, Callee: Callee{Known: t}})
			}
		}
	}
}

// symbol gives the names that a symbol can stand for. This is what the linker does.
func (w *writer) symbol(n string) []Name {
	if a, ok := w.m.alias[n]; ok && !a.lazy && (a.local || !a.weak) {
		return w.symbol(a.to)
	}
	if f := w.m.funcs[n]; f != nil && f.local && f.body {
		return []Name{{w.m.name, "", w.m.name + "/" + n}}
	}
	if g := w.m.globals[n]; g != nil && g.local { // the word says that it outlives a call
		return []Name{{w.m.name, n, w.m.name + "/" + n}}
	}
	ds := w.r.defs[n]
	if len(ds) == 0 {
		return []Name{{"", n, n}}
	}
	var out []Name
	for _, d := range ds {
		t := n
		if len(ds) > 1 {
			t = d.unit + "/" + n
		}
		if m := w.r.mods[d.unit]; d.to != "" && !m.alias[n].lazy {
			x := &writer{r: w.r, m: m}
			out = append(out, x.symbol(m.alias[n].to)...)
			continue
		}
		out = append(out, Name{d.unit, n, t})
	}
	return out
}
func (w *writer) isFun(n string) bool {
	if a, ok := w.m.alias[n]; ok {
		return a.isFun
	}
	return w.m.funcs[n] != nil
}

// start says what is in a variable before the program runs.
func (w *writer) start(g *global) {
	if g.init == nil {
		return
	}
	r := w.global(g.name)[0]
	w.makes(g.typ)
	w.fill(r, *g.init, g.typ, 0)
}

func (w *writer) fill(r *root, v value, t *typ, off int) {
	t.lay()
	switch v.kind {
	case 'c':
	case 'l':
		for i, e := range v.sub {
			switch t.kind {
			case 'a':
				w.fill(r, e, t.elem, off+i*t.elem.size)
			case 's':
				if i < len(t.fields) {
					w.fill(r, e, t.fields[i], off+t.offs[i])
				}
			}
		}
	case 's':
	default:
		if t.kind == 'p' || t.kind == 'i' && t.size == 8 && v.kind != 'a' || v.kind == 'x' {
			w.put(w.exact(r, off), v)
		} else if w.pointerAt(r, off) {
			w.is(w.exact(r, off), anyVal)
		}
	}
}

// global gives the variables that a symbol can stand for.
func (w *writer) global(n string) []*root {
	g := w.m.globals[n]
	if a, ok := w.m.alias[n]; ok {
		return w.global(a.to)
	}
	if g == nil {
		return []*root{{at: Name{"", n, n}, typ: dark, out: true}}
	}
	var out []*root
	for _, s := range w.symbol(n) {
		r := w.made[s.Unit+"\x00"+s.Text]
		if r == nil {
			r = &root{at: s, typ: w.m.called(g.typ, g.dbg, 0), out: s.Unit == "", list: w.m.leads(g.dbg), note: g.dbg}
			if r.typ.size == 0 && s.Unit != w.m.name && s.Unit != "" { // `extern T x[]`: who defines it knows the size
				if o := w.r.mods[s.Unit].globals[n]; o != nil {
					m := w.r.mods[s.Unit]
					r.typ = m.called(o.typ, o.dbg, 0)
				}
			}
			if r.out && r.typ.kind == 'a' && r.typ.n == 0 { // the linker puts something there
				r.typ = (&typ{kind: 'a', n: 1, elem: r.typ.elem}).lay()
			}
			w.made[s.Unit+"\x00"+s.Text] = r
			if r.out && !w.gathered(r, n) {
				for _, p := range r.all() {
					if !p.num {
						w.is(w.exact(r, p.off), outer(n))
					}
				}
			}
		}
		out = append(out, r)
	}
	return out
}

// outer is what is in a variable without code here. What the library of C or C++ has in its own is its own, and any other can have all that a file has
// which was not read.
func outer(n string) Val {
	if strings.HasPrefix(n, "_ZSt") || strings.HasPrefix(n, "_ZNSt") || slices.Contains([]string{"stdin", "stdout", "stderr", "environ", "__environ", "optarg"}, n) {
		return Val{IsVal: ValObj, Obj: Obj{Name{"", "", "outside"}, 0}}
	}
	return anyVal
}

// gathered says for `__start_x` that it is the list of all variables in the section `x`. The linker puts it together.
func (w *writer) gathered(r *root, n string) bool {
	sec, ok := strings.CutPrefix(n, "__start_")
	if !ok || r.typ.kind != 'a' {
		return false
	}
	some := false
	for _, u := range sorted(w.r.mods) {
		m := w.r.mods[u]
		for _, k := range sorted(m.globals) {
			if g := m.globals[k]; g.section == sec && g.init != nil {
				x := &writer{r: w.r, m: m, made: map[string]*root{}, did: map[string]bool{}, unit: &Unit{}}
				from := x.global(k)[0]
				in, _ := w.each(from, 0, true)
				for _, p := range r.all() {
					w.copy(w.exact(r, p.off), in)
				}
				some = true
			}
		}
	}
	return some
}

// text gives a text that stands in the code.
func (w *writer) text(v value) string {
	for len(v.sub) > 0 {
		v = v.sub[0]
	}
	if g := w.m.globals[v.name]; v.kind == 'g' && g != nil && g.local && g.init != nil && g.init.kind == 's' {
		return strings.TrimSuffix(g.init.text, "\x00")
	}
	return ""
}

// isOwn says that the program has a function with this symbol.
func (w *writer) isOwn(n string) bool {
	return slices.ContainsFunc(w.r.defs[n], func(d def) bool { return d.isFun })
}

func (t *typ) key() string {
	n := t.name
	if n == "" {
		return t.shape()
	}
	if t.home != "" {
		return t.home + n // each lambda has a type of its own, also if two keep the same
	}
	if anon(n) {
		return t.shape() // its number is another one in each file
	}
	if i := strings.LastIndexByte(n, '.'); i > 6 && strings.Trim(n[i+1:], "0123456789") == "" {
		n = n[:i]
	}
	return strings.TrimSuffix(n, ".base") // without the room that a class below can use
}

// inner says that a struct has no name, so that the source reaches it only by the struct around it. What a lambda keeps has a type of its own.
func (t *typ) inner() bool { return t.name == "" || strings.HasPrefix(t.name, "struct.anon") }

func onward(key string, off int) string {
	i := strings.LastIndexByte(key, '@')
	n, _ := strconv.Atoi(key[i+1:])
	return fmt.Sprintf("%s@%d", key[:i], n+off)
}

func anon(n string) bool {
	return strings.HasPrefix(n, "struct.anon") || strings.HasPrefix(n, "class.anon") || strings.HasPrefix(n, "union.anon")
}
func (t *typ) shape() string {
	switch t.kind {
	case 'p':
		return "ptr"
	case 'i':
		return fmt.Sprintf("i%d", t.bits)
	case 'f':
		return fmt.Sprintf("f%d", t.size)
	case 'a':
		return fmt.Sprintf("[%d %s]", t.n, t.elem.shape())
	case 's':
		if t.name != "" && !anon(t.name) {
			return t.key()
		}
		var b strings.Builder
		b.WriteByte('{')
		for _, f := range t.fields {
			b.WriteString(f.shape() + " ")
		}
		return b.String() + "}"
	}
	return "?"
}
func (t *typ) union() bool { return strings.HasPrefix(t.name, "union.") }

// all gives each place in a variable where a pointer can be.
func (r *root) all() []part {
	if r.parted {
		return r.parts
	}
	r.parted = true
	var go_ func(t *typ, off, fold int, in string, at int)
	go_ = func(t *typ, off, fold int, in string, at int) {
		t.lay()
		switch t.kind {
		case 'p', 'i':
			if !t.pointers() {
				return
			}
			k := r.list
			if k == "" {
				k = blank
			}
			if in != "" {
				k = fmt.Sprintf("%s@%d", in, at)
			}
			r.parts = append(r.parts, part{off, fold, k, t.kind == 'i'})
		case 'a':
			for i := 0; i < t.n; i++ {
				if i > 0 && !t.elem.real() {
					r.folds = true
					break
				}
				if i > 0 && (!t.elem.pointers() || len(r.parts) > most) {
					break
				}
				go_(t.elem, off+i*t.elem.size, fold, in, at)
			}
		case 's':
			if t.union() && in == "" && !anon(t.name) && t.name != "" {
				in, at = t.key(), 0
			}
			for i, f := range t.fields {
				if t.union() || in != "" && t.inner() {
					go_(f, off+t.offs[i], fold+t.offs[i], in, at+t.offs[i])
				} else {
					go_(f, off+t.offs[i], fold+t.offs[i], t.key(), t.offs[i])
				}
			}
		}
	}
	go_(r.typ, 0, 0, "", 0)
	return r.parts
}
func (t *typ) pointers() bool {
	switch t.kind {
	case 'p':
		return true
	case 'i':
		return t.bits == 64
	case 'a':
		return t.elem.pointers()
	case 's':
		for _, f := range t.fields {
			if f.pointers() {
				return true
			}
		}
	}
	return false
}

// real says that the type itself has a pointer, and not only a number that can hold one.
func (t *typ) real() bool {
	switch t.kind {
	case 'p':
		return true
	case 'a':
		return t.elem.real()
	case 's':
		for _, f := range t.fields {
			if f.real() {
				return true
			}
		}
	}
	return false
}

// fold gives the same place in the first element of each list.
func fold(t *typ, off int) int {
	t.lay()
	switch t.kind {
	case 'a':
		if t.elem.lay().size > 0 {
			return fold(t.elem, off%t.elem.size)
		}
	case 's':
		for i := len(t.offs) - 1; i >= 0; i-- {
			if off >= t.offs[i] {
				return t.offs[i] + fold(t.fields[i], off-t.offs[i])
			}
		}
	}
	return off
}

// object is what the address of a variable leads to. All structs of a type are one: what is read through an address goes by the type too.
func (r *root) object() Name {
	if t := r.struct_(); t != nil {
		return object(t)
	}
	return r.at
}

func (r *root) big() bool { return len(r.all()) > most || r.folds }
func (w *writer) exact(r *root, off int) Name {
	if r.big() {
		off = fold(r.typ, off)
	}
	n := r.at
	n.Text += fmt.Sprintf("@%d", off)
	return n
}
func (w *writer) pointerAt(r *root, off int) bool {
	for _, p := range r.all() {
		if !p.num && (p.off == off || r.big() && p.fold == fold(r.typ, off)) {
			return true
		}
	}
	return false
}

// Places behind an address with no struct around them go by the type that is there: `*fn`, `*char*`.
const (
	blank = "*?" // the source does not say which type is there: each of them can be
	wild  = "*"  // somebody reads or writes there, and does not say as which type: it can be each of them
)

// note gives what the source says of the type of a pointer.
func (w *writer) note(v value, deep int) string {
	x := w.regs[v.name]
	if v.kind == 'r' && x == nil {
		for i, p := range w.f.params {
			if p == v.name {
				return w.m.sign(w.f, i+1)
			}
		}
	}
	if v.kind != 'r' || x == nil || deep > 20 {
		return ""
	}
	switch x.op {
	case "load":
		a := x.args[0]
		if n, ok := w.f.slots[a.name]; ok && a.kind == 'r' {
			return n
		}
		if y := w.regs[a.name]; a.kind == 'r' && y != nil && y.op == "alloca" && y.typ.kind == 'p' { // the compiler made this variable
			for i := len(w.f.code) - 1; i >= 0; i-- {
				if z := &w.f.code[i]; z.op == "ret" && len(z.args) > 0 {
					if l := w.regs[z.args[0].name]; l != nil && l.op == "load" && l.args[0].name == a.name {
						return w.m.sign(w.f, 0)
					}
				}
			}
			for _, v := range w.stores()[a.name] {
				if n := w.note(v, deep+1); n != "" {
					return n
				}
			}
			return ""
		}
		if d := w.addr(a); d.key != "" || d.root != nil {
			if n := w.notes(a); len(n) == 1 {
				return n[0]
			}
		} else if _, n := w.m.strip(w.note(d.base, deep+1)); n.kind == "pointer_type" {
			return n.base
		}
	case "call":
		if f := w.m.funcs[x.fn.name]; x.fn.kind == 'g' && f != nil {
			if l := w.m.info[w.m.info[w.m.info[f.dbg].base].base].list; len(l) > 0 {
				return l[0]
			}
		}
	case "getelementptr":
		if len(x.args) == 2 && x.src.kind == 'p' {
			return w.note(x.args[0], deep+1)
		}
	case "phi", "select":
		for _, a := range x.args {
			if n := w.note(a, deep+1); n != "" {
				return n
			}
		}
	}
	return ""
}

// each gives the places for "some element": what is read there, and what is written there.
func (w *writer) each(r *root, f int, whole bool) (in, out Name) {
	s := fmt.Sprintf("@[*]%d", f)
	if whole {
		s = "@*"
	}
	in, out = r.at, r.at
	in.Text, out.Text = in.Text+s, out.Text+s+" written"
	if w.once("each " + r.at.Text + s) {
		w.copy(in, out)
		for _, p := range r.all() {
			if whole || p.fold == f {
				w.copy(in, w.exact(r, p.off))
				w.copy(w.exact(r, p.off), out)
			}
		}
	}
	return
}

// somewhere is written when nobody knows which part of an object is meant. Then each part can have it.
var somewhere = Name{"", "far ?", "far ?"}

func field(how, key string) Name { return Name{"", key, how + key} }

func (w *writer) tie(key string) {
	if w.once("tie " + key) {
		w.copy(field("far ", key), somewhere)
		if key[0] == '*' && key != wild {
			w.tie(wild)
			w.copy(field("any ", wild), field("any ", key))
			w.copy(field("far ", key), field("far ", wild))
			// Who has a place without a type joins these two. In a program without one, what goes in as one type does not come out as another.
			if key != blank {
				w.copy(field("any ", key), field("out of ", blank))
				w.copy(field("into ", blank), field("far ", key))
			} else {
				w.copy(field("out of ", blank), field("any ", blank))
				w.copy(field("far ", blank), field("into ", blank))
			}
		}
		w.copy(field("any ", key), field("far ", key))
	}
}

// same says that two names of a place are one.
func (w *writer) same(a, b string) {
	if a == b || !w.once("same "+a+" "+b) {
		return
	}
	w.tie(a)
	w.tie(b)
	w.copy(field("any ", a), field("any ", b))
	w.copy(field("any ", b), field("any ", a))
	w.copy(field("far ", a), field("far ", b))
	w.copy(field("far ", b), field("far ", a))
}

// leak says that others get the address of a variable.
func (w *writer) leak(r *root) {
	if !w.once("leak " + r.at.Unit + " " + r.at.Text) {
		return
	}
	for _, p := range r.all() {
		e := w.exact(r, p.off)
		w.copy(e, field("far ", p.key))
		if w.r.moves { // bytes go between objects of a type that nobody knows
			w.copy(e, field("any ", p.key))
		}
		w.copy(field("any ", p.key), e)
		w.tie(p.key)
	}
	if t := r.struct_(); t != nil {
		w.shape(t)
		return
	}
	in, _ := w.each(r, 0, true)
	o := r.at
	o.Text += "[*]"
	w.copy(o, in) // who gets the object gets what is in it
}

func (r *root) struct_() *typ {
	t := r.typ
	for t.kind == 'a' {
		t = t.elem
	}
	if t.kind != 's' {
		return nil
	}
	return t
}

func object(t *typ) Name { return Name{"", t.key(), "object " + t.key()} }

// shape says what is in an object of this type, for a library that gets one. All objects of a type are one.
func (w *writer) shape(t *typ) Name {
	o := object(t)
	if !w.once("shape " + o.Text) {
		return o
	}
	for _, p := range (&root{typ: t}).all() {
		w.tie(p.key)
		w.copy(o.sub("[*]"), field("any ", p.key))
		for _, f := range w.m.members(p.key) {
			if u := w.m.object(f); u != nil && u.kind == 's' {
				w.is(o.sub("[*]"), Val{IsVal: ValObj, Obj: Obj{w.shape(u), 0}})
			}
		}
	}
	w.m.index()
	if c := w.m.said[strings.ReplaceAll(t.key(), "> >", ">>")]; c != "" && w.r.classes[c] {
		w.copy(o.sub("[*]"), vptr(c))
	}
	return o
}
func (n Name) sub(s string) Name { n.Text += s; return n }

// given says that a pointer to this struct goes where nothing says its type any more.
func (w *writer) given(t *typ) {
	if w.r.first && t.kind == 's' {
		w.r.view(w.m, t).given = true
	}
}

// taken says that a pointer without a type is used as one to this struct.
func (w *writer) taken(t *typ) {
	if w.r.first && t.kind == 's' {
		w.r.view(w.m, t).used = true
	}
}

// outside gives the argument for code that is not known here, or not before the program runs. That one can look at what is in the object.
func (w *writer) outside(v value, n Name) Name {
	t := w.object(v)
	if r := w.addr(v).root; t == nil && r != nil {
		t = r.struct_() // a list of them
	}
	if v.typ.kind != 'p' || t == nil || t.kind != 's' {
		return n
	}
	w.given(t)
	d := w.fresh()
	w.copy(d, n)
	w.is(d, Val{IsVal: ValObj, Obj: Obj{w.shape(t), 0}})
	return d
}

// moved says that a library which gets a list can put one element in the place of another one, as qsort does.
func (w *writer) moved(v value) {
	r := w.addr(v).root
	if r == nil || r.typ == nil || r.typ.kind != 'a' {
		return
	}
	done := map[int]bool{}
	for _, p := range r.all() {
		if f := p.fold; !done[f] {
			done[f] = true
			if in, out := w.each(r, f, false); w.once("moved " + out.Text) {
				w.copy(out, in)
			}
		}
	}
}

// anyone says that code which is not here can call this function. In a program with a start that is so for what C++ gives the name of C: it is there for
// other languages.
func (w *writer) anyone(f *fun) bool {
	return f.name == "main" || !f.local && !f.hidden && (!w.r.main || w.m.cpp && !f.weak && !strings.HasPrefix(f.name, "_Z"))
}

func (w *writer) function(f *fun) {
	w.f, w.regs, w.vals, w.n, w.list = f, map[string]*instr{}, map[string]Name{}, 0, false
	for _, n := range w.symbol(f.name) {
		if n.Unit == w.m.name {
			w.name = n
		}
	}
	if w.name.Unit == "" || w.name.Text != w.m.name+"/"+f.name && w.name.Word != f.name {
		w.name = Name{w.m.name, f.name, w.m.name + "/" + f.name + " (not taken)"} // the linker takes another one
	}
	file, line, _ := strings.Cut(w.m.lines[f.dbg], ":")
	w.from = w.r.path(w.m, file)
	d := Fn{Name: w.name, Line: w.from + ":" + line, Method: w.anyone(f)}
	for i, p := range f.params {
		q := w.nowhere()
		if f.ptypes[i].lay().pointers() {
			q = Name{w.name.Unit, w.name.Word, fmt.Sprintf("%s(%d)", w.name.Text, i)}
			w.copy(w.local("%"+p), q)
			if d.Method && f.name != "main" {
				w.step(Step{IsStep: StepDark, Dark: Dark{q, "code outside can call this function"}})
			}
		}
		d.Params = append(d.Params, q)
	}
	if f.ret.lay().pointers() {
		d.Outs = []Name{w.local(" result")}
	}
	w.unit.Fns = append(w.unit.Fns, d)
	defer func() {
		w.decl(f)
	}()
	if (!f.local || w.m.inGo) && w.name.Text[len(w.name.Text)-1] != ')' && !strings.HasPrefix(f.name, "_Z") { // no other language writes a name that C++ made
		w.unit.Symbols = append(w.unit.Symbols, Symbol{f.name, w.name})
	}
	for i := range f.code {
		if x := &f.code[i]; x.out != "" {
			w.regs[x.out] = x
		}
	}
	if w.r.first {
		w.constructs(f)
	}
	for i := range f.code {
		if x := &f.code[i]; x.op == "getelementptr" && x.src.name == "struct.__va_list_tag" {
			w.list = true
		}
	}
	for i := range f.code {
		w.instr(&f.code[i], d)
	}
	if f.name == "main" && !f.local { // what runs before the program starts and after it ends
		for _, u := range sorted(w.r.mods) {
			if m := w.r.mods[u]; m.globals["llvm.global_ctors"] != nil || m.globals["llvm.global_dtors"] != nil {
				n := initOf(m)
				w.call(Call{Site: Name{w.m.name, w.name.Text, d.Line}, Callee: Callee{Known: n}})
			}
		}
	}
}

// constructs says that the program makes objects of a class, if the code of a constructor is here. Such an object can be in memory that came from a `void *`.
func (w *writer) constructs(f *fun) {
	n := w.m.info[f.dbg]
	if c := w.m.info[n.scope]; w.m.cpp && c.kind == "structure_type" && c.name != "" && plainName(c.name) == plainName(n.name) {
		if t := w.m.signature(f, 1); t != nil && t.kind == 's' {
			w.makes(t)
		}
	}
}

// addr follows the code from an address back to what it is a part of.
func (w *writer) addr(v value) addr {
	for depth := 0; depth < 200; depth++ {
		if v.kind == 'r' {
			x := w.regs[v.name]
			if x == nil {
				break
			}
			switch x.op {
			case "alloca":
				r := w.made[w.name.Text+"%"+v.name]
				if r == nil {
					t := x.typ.lay()
					if len(x.args) > 0 && (x.args[0].kind != 'c' || x.args[0].num != 1) {
						t = (&typ{kind: 'a', n: 1, elem: t}).lay()
					}
					r = &root{at: w.local("%" + v.name), typ: t, list: w.m.leads(w.f.slots[v.name]), note: w.f.slots[v.name]}
					w.made[w.name.Text+"%"+v.name] = r
				}
				return addr{root: r, elem: r.typ}
			case "getelementptr":
				return w.gep(w.addr(x.args[0]), x.src, x.args[1:])
			case "bitcast", "addrspacecast", "freeze":
				v = x.args[0]
				continue
			case "call":
				if strings.HasPrefix(x.fn.name, "llvm.threadlocal.address") {
					v = x.args[0]
					continue
				}
			}
			break
		}
		if v.kind == 'g' && !w.isFun(v.name) {
			r := w.global(v.name)
			if len(r) != 1 {
				break
			}
			return addr{root: r[0], elem: r[0].typ}
		}
		if v.kind == 'e' {
			return w.gep(w.addr(v.sub[0]), v.src, v.sub[1:])
		}
		if v.kind == 'x' && v.op != "inttoptr" {
			v = v.sub[0]
			continue
		}
		break
	}
	return addr{base: v}
}

func (w *writer) gep(a addr, t *typ, idx []value) addr {
	t.lay()
	if t.kind == 's' && !t.union() && !t.inner() && a.elem != nil && a.elem.kind != 'o' && a.elem.key() != t.key() && !(a.elem.kind == 'a' && a.elem.elem.key() == t.key()) {
		w.recast(a, t)
	}
	if t.kind == 's' && t.name == "" && a.root == nil && a.key == "" && len(idx) == 2 && idx[0].kind == 'c' && idx[0].num == 0 && idx[1].kind == 'c' {
		// A small struct goes to a function in parts, as `{ ptr, i64 }`. The place is still one of the struct that the source names.
		if o := w.object(a.base); o != nil && o.kind == 's' && o.name != "" && o.lay().size >= t.size {
			for _, p := range (&root{typ: o}).all() {
				if p.off == t.offs[idx[1].num] {
					a.key, a.elem = p.key, t.fields[idx[1].num]
					return a
				}
			}
		}
	}
	if t.kind == 's' && t.name != "" && t.inner() && a.root == nil && a.key == "" {
		a = w.start_(a) // it is in the struct that the source names there
	}
	move := func(v value, size int) {
		if v.kind == 'c' {
			a.off += v.num * size
		} else if size > 0 {
			if !a.some {
				a.step = size
			} else if a.step != size {
				a.step = 0
			}
			a.some = true
			if a.root != nil && !a.root.strides(size) {
				a.whole = true
			}
		}
	}
	e := t
	for i, v := range idx {
		if i == 0 {
			move(v, t.size)
			if t.kind == 'i' && a.root == nil && (v.kind != 'c' || v.num != 0) {
				a.bytes, a.key = t.size == 1, ""
			}
			continue
		}
		switch e.kind {
		case 'a':
			move(v, e.elem.lay().size)
			e = e.elem
		case 's':
			a.off += e.offs[v.num]
			if a.root == nil && a.key != "" && !a.bytes && (e.union() || e.inner()) {
				a.key = onward(a.key, e.offs[v.num])
			} else if a.root == nil && !e.union() {
				a.key, a.bytes = fmt.Sprintf("%s@%d", e.key(), e.offs[v.num]), false
			}
			e = e.fields[v.num]
		}
	}
	if t.kind == 'i' && len(idx) == 1 {
		e = nil // it says nothing of what is there
	}
	a.elem = e
	return a
}

// strides says if some list in the variable has elements of this size.
func (r *root) strides(size int) bool {
	var go_ func(t *typ) bool
	go_ = func(t *typ) bool {
		if t.kind == 'a' {
			return t.elem.lay().size == size || go_(t.elem)
		}
		for _, f := range t.fields {
			if go_(f) {
				return true
			}
		}
		return false
	}
	return go_(r.typ)
}

// recast says that an object of one type is used as one of another type.
func (w *writer) recast(a addr, t *typ) {
	x := &root{typ: t}
	for _, p := range x.all() {
		if a.root != nil {
			if a.some || a.whole {
				w.same(p.key, blank)
				continue
			}
			for _, q := range a.root.all() {
				if q.off == a.off+p.off {
					w.same(p.key, q.key)
				}
			}
		} else if a.key != "" && a.elem != nil {
			y := &root{typ: a.elem}
			for _, q := range y.all() {
				if q.off == p.off && q.key != blank {
					w.same(p.key, q.key)
				} else if q.off == p.off {
					w.same(p.key, a.key)
				}
			}
			if a.elem.union() {
				k := a.key
				if k == blank {
					k = fmt.Sprintf("%s@%d", a.elem.key(), p.off)
				}
				w.same(p.key, k)
			}
		}
	}
}

// start gives the first field, for the address of a struct that is read as it is.
func (w *writer) start_(a addr) addr {
	if a.root == nil && a.key == "" && !a.bytes && !a.some && a.off == 0 {
		if t := w.object(a.base); t != nil {
			for _, p := range (&root{typ: t}).all() {
				if p.off == 0 {
					a.key = p.key
				}
			}
		}
	}
	return a
}

// at gives the places that an address can name: to read there, and to write there.
func (w *writer) at(a addr) (in, out Name) {
	a = w.start_(a)
	switch {
	case a.root != nil && (a.whole || a.off < 0 || a.off >= max(a.root.typ.size, 1) && !a.some):
		return w.each(a.root, 0, true)
	case a.root != nil && a.some:
		return w.each(a.root, fold(a.root.typ, a.off%max(a.root.typ.size, 1)), false)
	case a.root != nil:
		e := w.exact(a.root, a.off)
		return e, e
	}
	if in, out, ok := w.through(a); ok {
		return in, out
	}
	if a.key != "" {
		w.tie(a.key)
		return field("any ", a.key), field("far ", a.key)
	}
	// A union says more than one thing of what it leads to.
	var ks []string
	if x := w.regs[a.base.name]; a.base.kind == 'r' && x != nil && x.op == "load" {
		for _, n := range w.notes(x.args[0]) {
			if k := w.m.behind(n); !slices.Contains(ks, k) {
				ks = append(ks, k)
			}
		}
	}
	if len(ks) < 2 || slices.Contains(ks, wild) {
		k := w.m.behind(w.note(a.base, 0))
		if k == wild && a.num {
			k = "*long" // a number with 64 bits is read and written as one, unless it was made from an address right there
		}
		w.tie(k)
		return field("any ", k), field("far ", k)
	}
	in, out = w.local("%"+a.base.name+" has"), w.local("%"+a.base.name+" gets")
	if w.once("union " + in.Text) {
		for _, k := range ks {
			w.tie(k)
			w.copy(in, field("any ", k))
			w.copy(field("far ", k), out)
		}
	}
	return in, out
}

// val gives a place with this value.
func (w *writer) val(v value) Name {
	switch v.kind {
	case 'c', 's':
		return w.fresh()
	case 'r':
		x := w.regs[v.name]
		if x == nil || x.op != "alloca" && x.op != "getelementptr" {
			return w.local("%" + v.name)
		}
		if d, ok := w.vals[v.name]; ok {
			return d
		}
		d := w.local("%" + v.name)
		w.vals[v.name] = d
		w.address(d, w.addr(v))
		return d
	}
	d := w.fresh()
	w.put(d, v)
	return d
}

func (w *writer) address(d Name, a addr) {
	if a.root == nil {
		if a.key != "" && a.elem != nil && a.elem.kind == 's' && a.elem.name != "" && (a.elem.inner() || a.elem.union()) {
			for _, p := range (&root{typ: a.elem}).all() { // a union, or a struct without a name, on its own
				w.same(onward(a.key, p.off), p.key)
			}
		}
		if a.key != "" && a.elem != nil && (a.elem.kind != 's' || a.elem.name == "" || a.elem.union()) {
			for _, k := range w.kinds(a.key, "", 0) {
				w.same(a.key, k) // the address of a field
			}
		}
		w.copy(d, w.val(a.base))
		return
	}
	w.leak(a.root)
	e := a.elem
	for e != nil && e.kind == 'a' {
		e = e.elem
	}
	if e != nil && e.kind == 's' && e.name != "" && (e.inner() || e.union()) && a.root.typ != e {
		for _, p := range (&root{typ: e}).all() {
			for _, q := range a.root.all() {
				if q.off == a.off+p.off {
					w.same(q.key, p.key)
				}
			}
		}
	}
	if e == nil || e.kind != 's' || e.union() || e.name == "" {
		for _, p := range a.root.all() {
			if a.some || a.whole || p.off >= a.off && (a.elem == nil || p.off < a.off+max(a.elem.size, 8)) {
				if p.key[0] == '*' {
					continue // it has the key of its type
				}
				for _, k := range w.kinds(p.key, a.root.note, p.off) {
					w.same(p.key, k)
				}
			}
		}
	}
	if len(a.root.all()) > 0 && a.root.struct_() == nil { // the type of a pointer to a struct says it
		w.is(d, Val{IsVal: ValObj, Obj: Obj{a.root.object(), 0}})
	}
}

// kinds gives the keys of what an address of this place in a struct leads to. `note` is the one of the variable around it.
func (w *writer) kinds(key, note string, off int) []string {
	m := w.m
	fs := m.members(key)
	if fs[0] == "" && note != "" {
		fs = m.at(note, off, 0, nil)
	} else if fs[0] == "" { // Clang says nothing of the type of a variable that is only declared here. Another file says it
		if o := w.r.whoSays(key); o != nil {
			m = o
			fs = m.members(key)
		}
	}
	var out []string
	for _, f := range fs {
		out = append(out, m.leads(f))
	}
	return out
}

// whoSays gives a file with the notes of the struct that this place is in.
func (r *reader) whoSays(key string) *module {
	if r.says_ == nil {
		r.says_ = map[string]*module{}
		for _, u := range sorted(r.mods) {
			m := r.mods[u]
			m.index()
			for s, ids := range m.structs {
				if r.says_[s] == nil && slices.ContainsFunc(ids, func(id string) bool { return len(m.info[m.info[id].base].list) > 0 }) {
					r.says_[s] = m
				}
			}
		}
	}
	key = strings.ReplaceAll(key, "> >", ">>")
	return r.says_[key[:max(0, strings.LastIndexByte(key, '@'))]]
}

// put says what is at d.
func (w *writer) put(d Name, v value) {
	switch v.kind {
	case 'c', 's':
	case 'g':
		if w.isFun(v.name) {
			for _, n := range w.symbol(v.name) {
				w.is(d, Val{IsVal: ValFunc, Func: n})
			}
			return
		}
		if g := w.m.globals[v.name]; g != nil && g.local && g.init != nil && g.init.kind == 's' {
			w.is(d, Val{IsVal: ValText, Text: strings.ToValidUTF8(strings.TrimSuffix(g.init.text, "\x00"), "\uFFFD")})
			return
		}
		for _, r := range w.global(v.name) {
			w.address(d, addr{root: r, elem: r.typ})
		}
	case 'e':
		if !w.built(v) {
			w.address(d, w.addr(v))
		}
	case 'x':
		if v.op == "inttoptr" {
			w.is(d, anyVal)
		}
		w.put(d, v.sub[0])
	case 'l':
		for _, e := range v.sub {
			w.put(d, e)
		}
	case 'r':
		w.copy(d, w.val(v))
	default:
		w.is(d, anyVal)
	}
}

// inMemory gives the struct that the pointer at this address leads to.
func (w *writer) inMemory(v value) *typ {
	if v.kind == 'r' {
		if n, ok := w.f.slots[v.name]; ok {
			return w.m.object(n)
		}
	}
	if n := w.notes(v); len(n) == 1 {
		return w.m.object(n[0])
	}
	return nil
}

// object gives the struct that this pointer leads to.
func (w *writer) object(v value) *typ {
	if x := w.regs[v.name]; v.kind == 'r' && x != nil {
		switch x.op {
		case "load":
			return w.inMemory(x.args[0])
		case "phi", "select", "freeze", "bitcast":
			for _, a := range x.args {
				if a.kind == 'r' && a.name != v.name {
					if y := w.regs[a.name]; y != nil && y.op != "phi" {
						return w.object(a)
					}
				}
			}
		case "call":
			if x.fn.kind == 'g' && w.m.funcs[x.fn.name] != nil {
				if t := w.m.signature(w.m.funcs[x.fn.name], 0); t != nil {
					return t
				}
			}
			return w.uses()[v.name]
		}
	}
	if a := w.addr(v); a.elem != nil && a.elem.kind == 's' {
		return a.elem
	}
	if w.regs[v.name] == nil {
		return w.m.object(w.note(v, 0))
	}
	return nil
}

// said gives the struct if the type of a pointer says all about what is behind it, so that nothing has to go along.
func (w *writer) said(v value) *typ {
	if t := w.object(v); t != nil && !w.m.foreign(t) {
		return t
	}
	return nil
}
func (m *module) signature(f *fun, i int) *typ {
	l := m.info[m.info[m.info[f.dbg].base].base].list
	if i < len(l) && len(l) >= len(f.params)+1 {
		return m.object(l[i])
	}
	return nil
}

// turn says that an address of one kind of pointer is used as one of another kind.
func (w *writer) turn(from value, to string) {
	a, b := w.m.behind(w.note(from, 0)), w.m.behind(to)
	if d := w.addr(from); d.root != nil && d.root.list != "" && !d.some && !d.whole {
		a = d.root.list
	} else if d.key != "" {
		a = w.m.leads(w.m.member(d.key))
	}
	if a != b && a != wild && b != wild && a != blank {
		w.same(a, b)
	}
}

// cast says that a pointer goes from one type to another one.
func (w *writer) cast(from, to *typ) {
	if from != nil && to != nil && from.key() != to.key() && w.once("cast "+from.key()+" "+to.key()) {
		w.recast(addr{key: blank, elem: from}, to)
	}
}

// uses gives the type of each new object: what the first code that has it takes it for.
func (w *writer) uses() map[string]*typ {
	if w.f.types != nil {
		return w.f.types
	}
	w.f.types = map[string]*typ{}
	set := func(v value, t *typ) {
		if x := w.regs[v.name]; v.kind == 'r' && x != nil && x.op == "call" && t != nil && w.f.types[v.name] == nil {
			w.f.types[v.name] = t
		}
	}
	for i := range w.f.code {
		switch x := &w.f.code[i]; x.op {
		case "store":
			set(x.args[0], w.inMemory(x.args[1]))
		case "getelementptr":
			if x.src.kind == 's' {
				set(x.args[0], x.src)
			}
		case "call":
			if f := w.m.funcs[x.fn.name]; x.fn.kind == 'g' && f != nil {
				for i, a := range x.args {
					set(a, w.m.signature(f, i+1))
				}
			}
		}
	}
	return w.f.types
}

// notes gives what the source says of the place at this address. A union says more than one.
func (w *writer) notes(v value) []string {
	a := w.addr(v)
	if a.key != "" {
		return w.m.members(a.key)
	}
	if a.root == nil || a.whole {
		return nil
	}
	off := a.off
	if a.root.note != "" {
		if out := w.m.at(a.root.note, off, 0, nil); out != nil {
			return out
		}
	}
	if a.root.big() || a.some {
		off = fold(a.root.typ, off)
	}
	for _, p := range a.root.all() {
		if (p.off == off || p.fold == off) && p.key[0] != '*' {
			return w.m.members(p.key)
		}
	}
	return nil
}

// typed says that the source gives a struct for the pointer at this address.
func (w *writer) typed(v value) bool {
	if n, ok := w.f.slots[v.name]; ok && v.kind == 'r' {
		return w.m.object(n) != nil
	}
	ns := w.notes(v)
	for _, n := range ns {
		if w.m.object(n) == nil {
			return false
		}
	}
	return len(ns) > 0
}

// says says that a pointer to this struct can stand at this address, as the source has it. A union says more than one.
func (w *writer) says(v value, t *typ) bool {
	for _, f := range w.notes(v) {
		if o := w.m.object(f); o != nil && o.key() == t.key() {
			return true
		}
	}
	return false
}

// pass says that a pointer goes to a place whose note is `to`.
// A pointer to a struct that the source names carries nothing: its type says which object is there. It gets its object where it goes to a place
// without such a type.
func (w *writer) pass(v value, to string) {
	a, b := w.object(v), w.m.object(to)
	if to != "" {
		w.cast(a, b)
		w.turn(v, to)
	}
	if a != nil && b == nil {
		w.given(a)
	} else if a == nil && b != nil && w.unsaid(v, b) {
		w.taken(b)
	}
	if b != nil && v.kind == 'r' && !w.kept(v, 0) {
		w.makes(b)
	}
}

// kept says that this pointer can lead to an object that somebody put away: it comes from a parameter, from memory, or from a function that only hands
// out such ones. An allocator gives old memory for a new object, and what was in the old one is not read there. So it is no reason to join two types.
func (w *writer) kept(v value, deep int) bool {
	x := w.regs[v.name]
	if v.kind != 'r' || x == nil || deep > 30 {
		return true
	}
	if w.busy[v.name] {
		return false // it is made from itself, such as `p += n`: the others say what it is
	}
	if w.busy == nil {
		w.busy = map[string]bool{}
	}
	w.busy[v.name] = true
	defer delete(w.busy, v.name)
	switch x.op {
	case "load":
		y := w.regs[x.args[0].name]
		if x.args[0].kind != 'r' || y == nil || y.op != "alloca" {
			return true
		}
		some := false
		for _, v := range w.stores()[x.args[0].name] {
			some = true
			if (v.kind != 'c' || v.num != 0) && v.name != x.args[0].name && w.kept(v, deep+5) {
				return true
			}
		}
		return !some
	case "phi", "select":
		for _, a := range x.args {
			if a.kind != 'c' && w.kept(a, deep+5) {
				return true
			}
		}
		return false
	case "getelementptr", "freeze", "bitcast", "inttoptr", "ptrtoint":
		return w.kept(x.args[0], deep+1)
	case "call":
		if x.fn.kind != 'g' {
			return false
		}
		for _, n := range w.symbol(x.fn.name) {
			m := w.r.mods[n.Unit]
			if m == nil || m.funcs[x.fn.name] != nil && !w.r.hands(m, x.fn.name) {
				return false // what a library gives is no object of which something is known here
			}
		}
		return true
	}
	return true
}

// new gives the calls that made this pointer, without what was kept.
func (w *writer) new(v value, deep int) []value {
	x := w.regs[v.name]
	if v.kind == 'g' || v.kind == 'e' || v.kind == 'x' {
		return []value{v}
	}
	if v.kind != 'r' || x == nil || deep > 10 {
		return nil
	}
	var from []value
	switch x.op {
	case "load":
		if y := w.regs[x.args[0].name]; x.args[0].kind == 'r' && y != nil && y.op == "alloca" {
			from = w.stores()[x.args[0].name]
		}
	case "phi", "select":
		from = x.args
	case "getelementptr", "freeze", "bitcast":
		from = x.args[:1]
	case "call":
		if !w.kept(v, 0) {
			return []value{v}
		}
	}
	var out []value
	for _, v := range from {
		if x.op != "load" || v.name != x.args[0].name {
			out = append(out, w.new(v, deep+1)...)
		}
	}
	return out
}

func (w *writer) stores() map[string][]value {
	if w.f.stores == nil {
		w.f.stores = map[string][]value{}
		for _, x := range w.f.code {
			if x.op == "store" && x.args[1].kind == 'r' {
				w.f.stores[x.args[1].name] = append(w.f.stores[x.args[1].name], x.args[0])
			}
		}
	}
	return w.f.stores
}

// hands says that all a function gives back was kept somewhere.
func (r *reader) hands(m *module, n string) bool {
	f := m.funcs[n]
	if a, ok := r.hand[f]; ok {
		return a
	}
	if !f.body {
		return true
	}
	if r.hand == nil {
		r.hand = map[*fun]bool{}
	}
	r.hand[f] = true // for one that calls itself
	w := &writer{r: r, m: m, f: f, regs: map[string]*instr{}}
	for i := range f.code {
		w.regs[f.code[i].out] = &f.code[i]
	}
	delete(w.regs, "")
	for _, x := range f.code {
		if x.op == "ret" && len(x.args) > 0 && !w.all(x.args[0], 0) {
			r.hand[f] = false
		}
	}
	return r.hand[f]
}

// all says the same of each value that can be there, for a function that has one way out.
func (w *writer) all(v value, deep int) bool {
	if x := w.regs[v.name]; v.kind == 'r' && x != nil && x.op == "load" && deep < 30 {
		if y := w.regs[x.args[0].name]; x.args[0].kind == 'r' && y != nil && y.op == "alloca" {
			for _, v := range w.stores()[x.args[0].name] {
				if (v.kind != 'c' || v.num != 0) && !w.all(v, deep+5) {
					return false
				}
			}
			return true
		}
	}
	return w.kept(v, deep)
}

// unsaid says that the source gives no type of what this pointer leads to.
func (w *writer) unsaid(v value, t *typ) bool {
	if x := w.regs[v.name]; v.kind == 'r' && x != nil && x.op == "load" && w.says(x.args[0], t) {
		return false
	}
	if x := w.regs[v.name]; v.kind == 'r' && x != nil && x.op == "call" && x.fn.kind == 'g' && w.fresh_(x) {
		return false
	}
	n := w.note(v, 0)
	return v.kind == 'r' && (n == "" || w.m.vague(n)) && w.kept(v, 0)
}

// fresh_ says that this call gives a new object.
func (w *writer) fresh_(x *instr) bool {
	f := w.m.funcs[x.fn.name]
	return f != nil && (f.fresh || w.m.makes[f.attrs])
}

// sign gives the note of a parameter.
func (m *module) sign(f *fun, i int) string {
	if l := m.info[m.info[m.info[f.dbg].base].base].list; i < len(l) && len(l) >= len(f.params)+1 {
		return l[i]
	}
	return ""
}

func (w *writer) instr(x *instr, d Fn) {
	switch x.op {
	case "store":
		if x.args[0].typ.kind == 'p' {
			w.putIn(x.args[1], x.args[0])
			if n, ok := w.f.slots[x.args[1].name]; ok && x.args[1].kind == 'r' {
				w.pass(x.args[0], n)
			} else if d := w.addr(x.args[1]); d.key != "" {
				if a := w.object(x.args[0]); a == nil || !w.says(x.args[1], a) {
					w.pass(x.args[0], w.m.member(d.key))
				}
			} else if x.args[1].kind == 'g' && w.m.globals[x.args[1].name] != nil {
				w.pass(x.args[0], w.m.globals[x.args[1].name].dbg)
			} else if a := w.object(x.args[0]); a == nil || !w.says(x.args[1], a) {
				w.cast(a, w.inMemory(x.args[1]))
				n := ""
				if _, p := w.m.strip(w.note(x.args[1], 0)); p.kind == "pointer_type" {
					n = p.base
				}
				w.pass(x.args[0], n)
			}
		}
	case "getelementptr":
		if x.src.kind == 's' && !x.src.union() && !x.src.inner() {
			if a := w.object(x.args[0]); a != nil {
				w.cast(a, x.src)
			} else if w.unsaid(x.args[0], x.src) {
				w.taken(x.src)
			}
			if x.args[0].kind == 'r' && !w.kept(x.args[0], 0) {
				w.makes(x.src)
			}
		}
	case "ptrtoint":
		if a := w.object(x.args[0]); a != nil {
			w.given(a)
		}
	case "call":
		if f := w.m.funcs[x.fn.name]; x.fn.kind == 'g' && f != nil && f.body {
			for i, a := range x.args {
				w.pass(a, w.m.sign(f, i+1))
			}
		}
	case "ret":
		if len(x.args) > 0 {
			w.pass(x.args[0], w.m.sign(w.f, 0))
		}
	}
	to := w.local("%" + x.out)
	has := x.out != "" && x.typ != nil && x.typ.lay().pointers()
	switch x.op {
	case "alloca":
		w.makes(x.typ)
	case "getelementptr", "landingpad":
	case "add", "sub", "and", "or", "xor", "ptrtoint":
		if has {
			as := x.args
			if x.op == "sub" { // an address less a number is one, and what is between two addresses is not
				as = as[:1]
				if w.address_(x.args[0]) && w.address_(x.args[1]) {
					as = nil
				}
			}
			for _, a := range as {
				if a.kind != 'c' {
					w.put(to, a)
				}
			}
		}
	case "load":
		if v, ok := w.m.virtuals(w.f)[x.out]; ok {
			if v.slot != "" {
				w.is(to, anyVal) // for who does not call it at once
			}
		} else if has && (x.typ.kind != 'p' || w.said(value{kind: 'r', name: x.out}) == nil) {
			w.load(to, w.addr(x.args[0]), x.typ)
		}
	case "store":
		a := w.addr(x.args[1])
		if t := w.said(x.args[0]); x.args[0].typ.kind == 'p' && t != nil && x.args[0].kind == 'r' && w.typed(x.args[1]) {
			w.val(x.args[0])
			return // both say their type, so nothing has to go along
		}
		w.store(a, x.args[0])
		if a.root != nil && a.root.out && x.args[0].kind != 'c' && x.args[0].typ.lay().real() { // a library has this variable, so it gets what is put there
			w.call(Call{Site: w.site(x), Callee: Callee{Known: a.root.at}, Args: []Name{w.val(x.args[0])}})
		}
	case "ret":
		if len(x.args) > 0 && len(d.Outs) > 0 {
			if n := w.m.sign(w.f, 0); n != "" && w.m.vague(n) && x.args[0].typ.kind == 'p' && !w.r.hands(w.m, w.f.name) {
				for _, v := range w.new(x.args[0], 0) { // an allocator that can also give back what it got, as realloc does
					w.put(d.Outs[0], v)
				}
			} else {
				w.put(d.Outs[0], x.args[0])
			}
		}
	case "phi", "select", "bitcast", "addrspacecast", "freeze", "extractvalue", "insertvalue":
		if has {
			for _, a := range x.args {
				if a.kind == 'r' || a.typ == nil || a.typ.lay().pointers() {
					w.put(to, a)
				}
			}
		} else if x.op == "extractvalue" {
			w.copy(to, w.val(x.args[0]))
		}
	case "inttoptr":
		w.put(to, x.args[0])
		// The first half of a pointer to a method is the function. Any other number can be anything.
		if y := w.regs[x.args[0].name]; x.args[0].kind != 'r' || y == nil || y.op != "extractvalue" || y.args[0].typ == nil || y.args[0].typ.key() != "{i64 i64 }" {
			w.is(to, anyVal)
		}
	case "atomicrmw", "cmpxchg":
		a := w.addr(x.args[0])
		if has {
			w.load(to, a, x.typ)
		}
		w.store(a, x.args[len(x.args)-1])
	case "call":
		w.calls(x, to, has)
	default:
		if x.out != "" {
			w.is(to, anyVal)
		}
	}
}

// parts goes through a value of more than one part, such as a small struct that a function gives back.
func (a addr) parts(t *typ, act func(a addr, t *typ)) {
	t.lay()
	var go_ func(t *typ, off int)
	go_ = func(t *typ, off int) {
		t.lay()
		switch {
		case t.kind == 's':
			for i, f := range t.fields {
				go_(f, off+t.offs[i])
			}
		case t.kind == 'a' && t.n <= most:
			for i := range t.n {
				go_(t.elem, off+i*t.elem.size)
			}
		case t.pointers():
			b := a
			b.off += off
			if a.key != "" {
				b.key = onward(a.key, off)
			}
			act(b, t)
		}
	}
	go_(t, 0)
}

func (w *writer) load(to Name, a addr, t *typ) {
	if t.kind == 's' || t.kind == 'a' {
		a.parts(t, func(a addr, t *typ) {
			w.load(to, a, t)
			key := a.key
			if a.root != nil && !a.whole {
				for _, p := range a.root.all() {
					if p.off == a.off {
						key = p.key
					}
				}
			}
			if o := w.m.object(w.m.member(key)); o != nil && o.kind == 's' {
				w.is(to, Val{IsVal: ValObj, Obj: Obj{w.shape(o), 0}})
			}
		})
		return
	}
	if t.real() && a.root != nil && !a.some && !a.whole && !w.pointerAt(a.root, a.off) {
		w.is(to, anyVal) // no pointer is there, as far as the type says
	}
	if t.real() && (a.bytes || a.root != nil && a.root.out) {
		w.is(to, anyVal)
	}
	if w.list && a.root == nil && a.key == "" && w.passed(a.base, 0) { // it is one of these arguments, and nothing else in memory
		w.copy(to, w.more(w.name, kindWord(t)))
		return
	}
	a.num = t.kind == 'i'
	in, _ := w.at(a)
	w.copy(to, in)
	if w.list && a.root == nil && a.key == "" {
		w.copy(to, w.more(w.name, kindWord(t)))
	}
}

func (w *writer) store(a addr, v value) {
	if (v.typ.kind == 's' || v.typ.kind == 'a') && v.kind != 'c' {
		a.parts(v.typ, func(a addr, t *typ) { v := v; v.typ = t; w.store(a, v) })
		return
	}
	if a.bytes && v.typ.lay().real() {
		w.put(somewhere, v)
	}
	a.num = v.typ.kind == 'i' && !w.address_(v)
	_, out := w.at(a)
	if v.typ.lay().pointers() {
		w.put(out, v)
		// A number that no rule follows, where a pointer is.
		if v.kind != 'r' || v.typ.kind != 'i' || w.regs[v.name] != nil || a.root == nil || a.some || a.whole || !w.pointerAt(a.root, a.off) {
			return
		}
	}
	if a.root != nil && v.kind != 'c' && (a.whole || a.some && !a.root.strides(v.typ.size) || !a.some && w.pointerAt(a.root, a.off)) {
		w.is(out, anyVal) // a number where a pointer is
	}
}

func kindOf(p part) *typ {
	if p.num {
		return &typ{kind: 'i', bits: 64, size: 8, align: 8, done: true}
	}
	return pointer
}

// move copies bytes from one object to another.
func (w *writer) move(to, from addr, size int) {
	switch {
	case to.root != nil && !to.some && !to.whole:
		for _, p := range to.root.all() {
			if size >= 0 && (p.off < to.off || p.off >= to.off+size) {
				continue
			}
			e := w.exact(to.root, p.off)
			switch {
			case from.root != nil && !from.some && !from.whole:
				w.load(e, addr{root: from.root, off: p.off - to.off + from.off}, kindOf(p))
			case from.root != nil:
				in, _ := w.each(from.root, 0, true)
				w.copy(e, in)
			default:
				a := from
				a.off += p.off - to.off
				if in, _, ok := w.through(a); ok {
					w.copy(e, in)
					continue
				}
				w.tie(p.key)
				w.copy(e, field("any ", p.key))
			}
		}
	case from.root != nil:
		for _, p := range from.root.all() {
			w.tie(p.key)
			if to.root != nil {
				_, out := w.each(to.root, 0, true)
				w.copy(out, w.exact(from.root, p.off))
			} else {
				a := to
				a.off += p.off - from.off
				if _, out, ok := w.through(a); ok && !from.some && !from.whole && p.off >= from.off && (size < 0 || p.off < from.off+size) {
					w.copy(out, w.exact(from.root, p.off))
					continue
				}
				w.copy(field("far ", p.key), w.exact(from.root, p.off))
			}
		}
	case to.root != nil:
		_, out := w.each(to.root, 0, true)
		for _, p := range to.root.all() {
			w.tie(p.key)
			w.copy(out, field("any ", p.key))
		}
	}
}

func (w *writer) calls(x *instr, to Name, has bool) {
	if x.fn.kind == 'g' && strings.HasPrefix(x.fn.name, "llvm.") {
		for _, a := range x.args { // what LLVM does with a function is to call it, as where a coroutine waits
			if a.kind == 'g' && w.isFun(a.name) {
				for _, f := range w.symbol(a.name) {
					w.call(Call{Site: w.site(x), Callee: Callee{Known: f}})
				}
			}
		}
		switch {
		case strings.HasPrefix(x.fn.name, "llvm.mem") && !strings.HasPrefix(x.fn.name, "llvm.memset"):
			n := -1
			if x.args[2].kind == 'c' {
				n = x.args[2].num
			}
			w.move(w.addr(x.args[0]), w.addr(x.args[1]), n)
		case has:
			w.is(to, anyVal)
		}
		return
	}
	fn := x.fn
	for fn.kind == 'x' {
		fn = fn.sub[0]
	}
	known := fn.kind == 'g' && w.isFun(fn.name)
	lib := known && w.symbol(fn.name)[0].Unit == ""
	if lib && w.made_(x, to) {
		return
	}
	c := Call{Site: w.site(x)}
	outs := []Name{w.nowhere()}
	if has && (x.typ.kind != 'p' || w.said(value{kind: 'r', name: x.out}) == nil) {
		outs[0] = to
	}
	for i, a := range x.args {
		n := Name{}
		if f := w.m.funcs[x.fn.name]; x.fn.kind == 'g' && f != nil && f.body && a.kind == 'r' && w.said(a) != nil && w.m.object(w.m.sign(f, i+1)) != nil {
			w.val(a) // both say their type, so nothing goes along. But others have the address now
		} else if a.typ.lay().pointers() && a.kind != 'c' {
			n = w.val(a)
			if x.fn.kind != 'g' || lib {
				n = w.outside(a, n)
			}
			if lib {
				w.moved(a)
			}
		}
		c.Args = append(c.Args, n)
	}
	if x.fn.kind == 'm' {
		if x.fn.text == "" {
			return // it only keeps the compiler from moving code
		}
		for _, t := range tokens(x.fn.text) { // the names in the text are clear. What else it does is not
			if t.word() && (w.isFun(t.text) || w.isOwn(t.text)) {
				for _, s := range w.symbol(t.text) {
					w.call(Call{Site: w.site(x), Callee: Callee{Known: s}})
				}
			}
		}
		p := w.fresh()
		w.is(p, anyVal)
		c.Callee, c.Outs = Callee{IsCallee: CalleeValue, Value: p}, outs
		w.call(c)
		return
	}
	if x.vari && !lib {
		to := []Name{field("any ", "..."), field("any ", "... by address")}
		if known {
			to = to[:1]
			for _, s := range w.symbol(fn.name) {
				to = append(to, field("any ", "... of "+s.Text))
			}
		}
		for i, a := range c.Args {
			if f := w.m.funcs[fn.name]; known && f != nil && i < len(f.params) {
				continue // it has a name
			}
			for _, t := range to {
				t.Word += kindWord(x.args[i].typ)
				t.Text += kindWord(x.args[i].typ)
				w.copy(t, a)
			}
		}
	}
	if !known {
		for _, t := range w.callees(fn, 0) {
			c.Callee, c.Outs = t, outs
			w.call(c)
			if t.IsCallee == CalleeMethod && !w.r.local[t.Method.On.Text[len("vptr "):]] { // a library can have made the object
				c.Callee = Callee{Known: Name{"", "a library's " + t.Method.M.Word, "a library's " + t.Method.M.Word}}
				w.call(c)
			}
		}
		return
	}
	named := ""
	if lib && has && (x.fn.name == "dlsym" || x.fn.name == "dlvsym") && len(x.args) > 1 {
		if s := w.text(x.args[1]); s != "" && !slices.ContainsFunc(w.r.failed, func(o *module) bool { return o.words[s] }) {
			named = fmt.Sprintf("%s(%q)", x.fn.name, s) // no other name, so it is a function of its own, and the row of dlsym is not for it
		}
		if s := w.text(x.args[1]); s != "" && w.isOwn(s) {
			for _, n := range w.symbol(s) { // it can be one of another library too, and the call says that
				w.is(to, Val{IsVal: ValFunc, Func: n})
			}
		}
	}
	if lib {
		if has && w.fresh_(x) {
			outs = []Name{w.nowhere()} // nothing is in it that anybody here does not know
		} else if has && !x.typ.real() {
			outs = []Name{w.nowhere()}
		}
	}
	for _, f := range w.symbol(fn.name) {
		c := c
		if lib && f.Text == "syscall" && len(x.args) > 0 && x.args[0].kind == 'c' { // each number is a function of its own
			f.Text = fmt.Sprintf("syscall(%d)", x.args[0].num)
		}
		if named != "" {
			f.Text = named
		}
		c.Callee, c.Outs = Callee{Known: f}, outs
		if f.Unit == "" { // a library can write what it gets the address of
			for _, a := range x.args {
				if a.typ.kind == 'p' && a.kind != 'c' {
					if r := w.addr(a).root; r != nil {
						for _, p := range r.all() {
							if !p.num {
								c.Outs = append(c.Outs, w.exact(r, p.off))
							}
						}
					}
				}
			}
		}
		w.call(c)
	}
}

// address_ says that this number was made from an address just before.
func (w *writer) address_(v value) bool {
	x := w.regs[v.name]
	return v.kind == 'x' && v.op == "ptrtoint" || v.kind == 'r' && x != nil && x.op == "ptrtoint"
}

// nowhere is for what nobody wants. It is not the empty name: that one is also what a call has for a plain number, and then the two would meet.
func (w *writer) nowhere() Name { return Name{w.m.name, "", "nowhere"} }

// more gives the place of the arguments without a name that this function reads: its own ones, or those of everybody if it got the list from another one.
func (w *writer) more(f Name, kind string) Name {
	for _, x := range w.f.code {
		if x.op == "call" && strings.HasPrefix(x.fn.name, "llvm.va_start") {
			own := field("any ", "... of "+f.Text+kind)
			if w.r.taken[w.f.name] && w.once("more "+own.Text) { // somebody can call it through a pointer
				w.copy(own, field("any ", "... by address"+kind))
			}
			return own
		}
	}
	return field("any ", "..."+kind)
}

// passed says that an address is the place of the next argument without a name: in the registers that were kept, or behind them on the stack.
func (w *writer) passed(v value, deep int) bool {
	x := w.regs[v.name]
	if v.kind != 'r' || x == nil || deep > 5 {
		return false
	}
	switch {
	case x.op == "phi":
		for _, a := range x.args {
			if !w.passed(a, deep+1) {
				return false
			}
		}
		return len(x.args) > 0
	case x.op == "getelementptr" && x.src.kind == 'i', x.op == "call" && strings.HasPrefix(x.fn.name, "llvm.ptrmask"):
		return w.passed(x.args[0], deep+1)
	case x.op == "load" && x.args[0].kind == 'r':
		y := w.regs[x.args[0].name]
		if y == nil || y.op != "getelementptr" || y.src.name != "struct.__va_list_tag" {
			return false
		}
		n := y.args[len(y.args)-1]
		return n.kind == 'c' && (n.num == 2 || n.num == 3)
	}
	return false
}

func kindWord(t *typ) string {
	if t.kind == 'i' {
		return " number"
	}
	return ""
}

func (w *writer) site(x *instr) Name {
	return Name{w.m.name, w.name.Text, w.r.fileAt(w.m, x.dbg, w.from) + ":" + w.m.spots[x.dbg].line}
}

// callees says what this value calls. A table of virtual functions is asked by the class.
func (w *writer) callees(v value, deep int) []Callee {
	if v.kind == 'r' {
		if s := w.m.virtuals(w.f)[v.name]; s.slot != "" {
			return []Callee{{IsCallee: CalleeMethod, Method: Method{vptr(s.class), Name{"", s.slot, s.slot}}}}
		}
		if x := w.regs[v.name]; x != nil && x.op == "phi" && deep < 5 {
			for _, a := range x.args {
				if w.m.virtuals(w.f)[a.name].slot != "" {
					var out []Callee
					for _, a := range x.args {
						out = append(out, w.callees(a, deep+1)...)
					}
					return out
				}
			}
		}
	}
	n := w.val(v)
	if w.unset(v) { // a call through nothing does not happen
		d := w.fresh()
		w.copy(d, n)
		w.is(d, Val{IsVal: ValInst, Inst: "null"})
		n = d
	}
	return []Callee{{IsCallee: CalleeValue, Value: n}}
}

// moves says if the program copies bytes between two objects of which the code says no type.
func (m *module) moves() bool {
	for _, f := range m.funcs {
		w := &writer{m: m, r: &reader{}, f: f, name: Name{Text: f.name}, unit: &Unit{}, regs: map[string]*instr{}, did: map[string]bool{}, made: map[string]*root{}}
		for i := range f.code {
			w.regs[f.code[i].out] = &f.code[i]
		}
		blank := func(v value) bool { a := w.addr(v); return a.root == nil && a.key == "" }
		for i := range f.code {
			switch x := &f.code[i]; {
			case x.op == "call" && x.fn.kind == 'g' && (strings.HasPrefix(x.fn.name, "llvm.memcpy") || strings.HasPrefix(x.fn.name, "llvm.memmove")):
				if x.args[2].kind != 'c' && blank(x.args[0]) && blank(x.args[1]) {
					return true
				}
			case x.op == "store" && x.typ.kind == 'i' && blank(x.args[1]):
				if l := w.regs[x.args[0].name]; x.args[0].kind == 'r' && l != nil && l.op == "load" && blank(l.args[0]) {
					return true
				}
			}
		}
	}
	return false
}
