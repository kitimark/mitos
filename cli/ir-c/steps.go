package main

import (
	"fmt"
	"strings"
)

// writer says what one file does. What is in memory has three kinds of places:
//   - a part of a variable whose name is in the code: `name@8`;
//   - a field of some object of a type, when nobody knows which object: `any T@8` is what is read, and `far T@8` what is written so;
//   - a value behind an address of which nothing is known: `any *` and `far *`.
type writer struct {
	r    *reader
	m    *module
	unit *Unit
	f    *fun
	name Name
	regs map[string]*instr
	vals map[string]Name
	n    int
	from string // the file of the function
	list bool   // the function reads arguments that have no name
	did  map[string]bool
	made map[string]*root
}

// root is a variable.
type root struct {
	at     Name
	typ    *typ
	parts  []part // where a pointer can be
	parted bool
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
	some  bool   // a part that the code does not name: each element
	whole bool   // any part
	key   string // of an object that is not known: the type and the place in it
	elem  *typ
	bytes bool // counted in bytes from an address that is not known
	base  value
}

var anyVal = Val{IsVal: ValAny}

const most = 2000 // more elements than this are one

func (r *reader) write(m *module) *Unit {
	w := &writer{r: r, m: m, unit: &Unit{Name: m.name}, did: map[string]bool{}, made: map[string]*root{}}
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
	return w.unit
}

// owns says if this file has the one that counts, of a function or a variable that each file has in the same form.
func (w *writer) owns(n string) bool {
	ds := w.r.defs[n]
	return len(ds) == 0 || ds[0].unit == w.m.name || len(ds) > 1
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

// around says what the program runs before and after main.
func (w *writer) around(g *global, n string) {
	d := Name{w.m.name, "", w.m.name + ".init"}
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
	if g := w.m.globals[n]; g != nil && g.local {
		return []Name{{w.m.name, "", w.m.name + "/" + n}}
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
			r = &root{at: s, typ: g.typ.lay(), out: s.Unit == "", list: w.m.leads(g.dbg)}
			if r.typ.size == 0 && s.Unit != w.m.name && s.Unit != "" { // `extern T x[]`: who defines it knows the size
				if o := w.r.mods[s.Unit].globals[n]; o != nil {
					r.typ = o.typ.lay()
				}
			}
			if r.out && r.typ.kind == 'a' && r.typ.n == 0 { // the linker puts something there
				r.typ = (&typ{kind: 'a', n: 1, elem: r.typ.elem}).lay()
			}
			w.made[s.Unit+"\x00"+s.Text] = r
			if r.out {
				for _, p := range r.all() {
					if !p.num {
						w.is(w.exact(r, p.off), anyVal)
					}
				}
			}
		}
		out = append(out, r)
	}
	return out
}

func (t *typ) key() string {
	n := t.name
	if n == "" {
		return t.shape()
	}
	if anon(n) {
		return t.shape() // its number is another one in each file
	}
	if i := strings.LastIndexByte(n, '.'); i > 6 && strings.Trim(n[i+1:], "0123456789") == "" {
		n = n[:i]
	}
	return strings.TrimSuffix(n, ".base") // without the room that a class below can use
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
				if i > 0 && (!t.elem.pointers() || len(r.parts) > most) {
					break
				}
				go_(t.elem, off+i*t.elem.size, fold, in, at)
			}
		case 's':
			for i, f := range t.fields {
				if t.union() || in != "" && t.name == "" {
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

func (r *root) big() bool { return len(r.all()) > most }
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
	if v.kind != 'r' || x == nil || deep > 20 {
		return ""
	}
	switch x.op {
	case "load":
		a := x.args[0]
		if n, ok := w.f.slots[a.name]; ok && a.kind == 'r' {
			return n
		}
		if d := w.addr(a); d.key != "" {
			return w.m.member(d.key)
		} else if d.root != nil {
			if a.kind == 'g' && w.m.globals[a.name] != nil {
				return w.m.globals[a.name].dbg
			}
			for _, p := range d.root.all() {
				if p.off == d.off {
					return w.m.member(p.key)
				}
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
			if key != blank {
				w.tie(blank)
				w.copy(field("any ", key), field("any ", blank))
				w.copy(field("far ", blank), field("far ", key))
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

// shape says what is in an object of this type. All objects of a type are one. Code can also read it as another type, behind a pointer that says
// no type. Then that type stands at `@peer`, and the two have the same at the same places.
func (w *writer) shape(t *typ) Name {
	o := object(t)
	if !w.once("shape " + o.Text) {
		return o
	}
	w.is(o.sub(" self"), Val{IsVal: ValObj, Obj: Obj{o, 0}})
	peer := o.sub("@peer")
	for _, p := range (&root{typ: t}).all() {
		at := fmt.Sprintf("@%d", p.off)
		w.tie(p.key)
		w.copy(o.sub(at), field("any ", p.key))
		w.copy(field("far ", p.key), o.sub(at))
		w.copy(o.sub("[*]"), field("any ", p.key))
		if len(t.key()) > 0 && p.key != blank {
			w.step(Step{IsStep: StepLoad, Load: Load{field("any ", p.key), peer, at}})
			w.step(Step{IsStep: StepStore, Store: Store{peer, at, field("far ", p.key)}})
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
func (w *writer) given(v value, t *typ) {
	if v.kind == 'r' && t.kind == 's' {
		w.is(w.val(v), Val{IsVal: ValObj, Obj: Obj{w.shape(t), 0}})
	}
}

// taken says that a pointer without a type is used as one to this struct.
func (w *writer) taken(v value, t *typ) {
	if v.kind == 'r' && t.kind == 's' && w.once("taken "+w.name.Text+"%"+v.name+" "+t.key()) {
		w.step(Step{IsStep: StepStore, Store: Store{w.val(v), "@peer", w.shape(t).sub(" self")}})
	}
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
	w.from = w.m.lines[file]
	d := Fn{Name: w.name, Line: w.from + ":" + line, Method: f.name == "main" || !w.r.main && !f.local}
	for i, p := range f.params {
		q := Name{}
		if f.ptypes[i].lay().pointers() {
			q = Name{w.name.Unit, w.name.Word, fmt.Sprintf("%s(%d)", w.name.Text, i)}
			w.copy(w.local("%"+p), q)
			if n := w.m.sign(f, i+1); w.r.taken[f.name] && f.ptypes[i].kind == 'p' && (n == "" || w.m.vague(n)) {
				w.copy(w.local("%"+p), handed(i, len(f.params)))
				w.copy(w.local("%"+p), handed(-1, 0))
			}
		}
		d.Params = append(d.Params, q)
	}
	if f.ret.lay().pointers() {
		d.Outs = []Name{w.local(" result")}
	}
	w.unit.Fns = append(w.unit.Fns, d)
	w.decl(f)
	if !f.local && w.name.Text[len(w.name.Text)-1] != ')' {
		w.unit.Symbols = append(w.unit.Symbols, Symbol{f.name, w.name})
	}
	for i := range f.code {
		if x := &f.code[i]; x.out != "" {
			w.regs[x.out] = x
		}
	}
	for i := range f.code {
		if x := &f.code[i]; x.op == "getelementptr" && x.src.name == "struct.__va_list_tag" {
			w.list = true
		}
	}
	for i := range f.code {
		w.instr(&f.code[i], d)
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
					r = &root{at: w.local("%" + v.name), typ: t, list: w.m.leads(w.f.slots[v.name])}
					w.made[w.name.Text+"%"+v.name] = r
				}
				return addr{root: r, elem: r.typ}
			case "getelementptr":
				return w.gep(w.addr(x.args[0]), x.src, x.args[1:])
			case "bitcast", "addrspacecast", "freeze":
				v = x.args[0]
				continue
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
	if t.kind == 's' && !t.union() && a.elem != nil && a.elem.kind != 'o' && a.elem.key() != t.key() && !(a.elem.kind == 'a' && a.elem.elem.key() == t.key()) {
		w.recast(a, t)
	}
	move := func(v value, size int) {
		if v.kind == 'c' {
			a.off += v.num * size
		} else if size > 0 {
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
			if a.root == nil && !e.union() {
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
				w.same(p.key, a.key)
			}
		}
	}
}

// at gives the places that an address can name: to read there, and to write there.
func (w *writer) at(a addr) (in, out Name) {
	switch {
	case a.root != nil && (a.whole || a.off < 0 || a.off >= max(a.root.typ.size, 1) && !a.some):
		return w.each(a.root, 0, true)
	case a.root != nil && a.some:
		return w.each(a.root, fold(a.root.typ, a.off%max(a.root.typ.size, 1)), false)
	case a.root != nil:
		e := w.exact(a.root, a.off)
		return e, e
	case a.key != "":
		w.tie(a.key)
		return field("any ", a.key), field("far ", a.key)
	}
	k := w.m.behind(w.note(a.base, 0))
	w.tie(k)
	return field("any ", k), field("far ", k)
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
		if a.key != "" && a.elem != nil && a.elem.kind != 's' {
			w.same(a.key, w.m.leads(w.m.member(a.key))) // the address of a field
		}
		w.copy(d, w.val(a.base))
		return
	}
	w.leak(a.root)
	e := a.elem
	for e != nil && e.kind == 'a' {
		e = e.elem
	}
	if e == nil || e.kind != 's' || e.union() {
		for _, p := range a.root.all() {
			if a.some || a.whole || p.off >= a.off && (a.elem == nil || p.off < a.off+max(a.elem.size, 8)) {
				w.same(p.key, w.m.leads(w.m.member(p.key)))
			}
		}
	}
	if len(a.root.all()) > 0 {
		w.is(d, Val{IsVal: ValObj, Obj: Obj{a.root.object(), 0}})
	}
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
	a := w.addr(v)
	if a.key != "" {
		return w.m.object(w.m.member(a.key))
	}
	if a.root != nil && !a.whole {
		for _, p := range a.root.all() {
			if p.off == a.off {
				return w.m.object(w.m.member(p.key))
			}
		}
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

// pass says that a pointer goes to a place whose note is `to`.
func (w *writer) pass(v value, to string) {
	if to == "" {
		return
	}
	a, b := w.object(v), w.m.object(to)
	w.cast(a, b)
	w.turn(v, to)
	if a != nil && b == nil && w.m.vague(to) {
		w.given(v, a)
	} else if a == nil && b != nil && w.unsaid(v) {
		w.taken(v, b)
	}
}

// unsaid says that the source gives no type of what this pointer leads to.
func (w *writer) unsaid(v value) bool {
	if x := w.regs[v.name]; v.kind == 'r' && x != nil && x.op == "call" && x.fn.kind == 'g' && w.fresh_(x) {
		return false
	}
	n := w.note(v, 0)
	return v.kind == 'r' && (n == "" || w.m.vague(n))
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
			if n, ok := w.f.slots[x.args[1].name]; ok && x.args[1].kind == 'r' {
				w.pass(x.args[0], n)
			} else if d := w.addr(x.args[1]); d.key != "" {
				w.pass(x.args[0], w.m.member(d.key))
			} else if x.args[1].kind == 'g' && w.m.globals[x.args[1].name] != nil {
				w.pass(x.args[0], w.m.globals[x.args[1].name].dbg)
			} else {
				w.cast(w.object(x.args[0]), w.inMemory(x.args[1]))
				if n := w.note(x.args[1], 0); n != "" && w.m.object(n) == nil {
					if _, p := w.m.strip(n); p.kind == "pointer_type" {
						w.pass(x.args[0], p.base)
					}
				}
			}
		}
	case "getelementptr":
		if x.src.kind == 's' && !x.src.union() {
			if a := w.object(x.args[0]); a != nil {
				w.cast(a, x.src)
			} else if w.unsaid(x.args[0]) {
				w.taken(x.args[0], x.src)
			}
		}
	case "ptrtoint":
		if a := w.object(x.args[0]); a != nil {
			w.given(x.args[0], a)
		}
	case "call":
		if f := w.m.funcs[x.fn.name]; x.fn.kind == 'g' && f != nil && f.body {
			for i, a := range x.args {
				w.pass(a, w.m.sign(f, i+1))
			}
		} else {
			for _, a := range x.args {
				if t := w.object(a); a.typ.kind == 'p' && t != nil && !strings.HasPrefix(x.fn.name, "llvm.") {
					w.given(a, t)
				}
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
	case "alloca", "getelementptr", "landingpad":
	case "add", "sub", "and", "or", "xor", "ptrtoint":
		if has {
			for _, a := range x.args {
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
		} else if has {
			w.load(to, w.addr(x.args[0]), x.typ)
		}
	case "store":
		w.store(w.addr(x.args[1]), x.args[0])
	case "ret":
		if len(x.args) > 0 && len(d.Outs) > 0 {
			w.put(d.Outs[0], x.args[0])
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

func (w *writer) load(to Name, a addr, t *typ) {
	if t.real() && a.root != nil && !a.some && !a.whole && !w.pointerAt(a.root, a.off) {
		w.is(to, anyVal) // no pointer is there, as far as the type says
	}
	if t.real() && (a.bytes || a.root != nil && a.root.out) {
		w.is(to, anyVal)
	}
	in, _ := w.at(a)
	w.copy(to, in)
	if w.list && a.root == nil && a.key == "" {
		w.copy(to, field("any ", "..."))
	}
}

func (w *writer) store(a addr, v value) {
	if a.bytes && v.typ.lay().real() {
		w.put(somewhere, v)
	}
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
	outs := []Name{{}}
	if has {
		outs[0] = to
	}
	for _, a := range x.args {
		n := Name{}
		if a.typ.lay().pointers() && a.kind != 'c' {
			n = w.val(a)
		}
		c.Args = append(c.Args, n)
	}
	if x.fn.kind == 'm' {
		if x.fn.text == "" {
			return // it only keeps the compiler from moving code
		}
		p := w.fresh()
		w.is(p, anyVal)
		c.Callee, c.Outs = Callee{IsCallee: CalleeValue, Value: p}, outs
		w.call(c)
		return
	}
	if x.vari && !lib {
		for _, a := range c.Args {
			w.copy(field("any ", "..."), a)
		}
	}
	if !known {
		for i, a := range c.Args {
			w.copy(handed(i, len(x.args)), a)
		}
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
	if lib {
		if has && w.fresh_(x) {
			outs = []Name{{}}
			o := to.sub(" made")
			if t := w.uses()[x.out]; t != nil && t.kind == 's' {
				o = w.shape(t)
			}
			w.is(to, Val{IsVal: ValObj, Obj: Obj{o, 0}})
		} else if has && !x.typ.real() {
			outs = []Name{{}}
		}
		if func_ := false; true {
			for _, a := range x.args {
				func_ = func_ || a.kind == 'g' && w.isFun(a.name) || a.kind == 'r' && w.m.canon(w.note(a, 0), 0) == "fn*"
			}
			if func_ { // the library can call it with one of the others
				for _, a := range c.Args {
					w.copy(handed(-1, 0), a)
				}
			}
		}
	}
	for _, f := range w.symbol(fn.name) {
		c := c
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

func (w *writer) site(x *instr) Name {
	return Name{w.m.name, w.name.Text, w.from + ":" + w.m.lines[x.dbg]}
}

// handed is what a function gets that somebody calls by its address: argument i of n, or -1 for what a library got together with a function.
func handed(i, n int) Name {
	s := fmt.Sprintf("handed %d of %d", i, n)
	if i < 0 {
		s = "handed to a library"
	}
	return Name{"", s, s}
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
	return []Callee{{IsCallee: CalleeValue, Value: w.val(v)}}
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
