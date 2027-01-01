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
		} else {
			w.start(g)
		}
	}
	for _, n := range sorted(m.funcs) {
		if f := m.funcs[n]; f.body {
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
					w.is(w.exact(r, p.off), anyVal)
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
	if strings.HasPrefix(n, "struct.anon") {
		return t.shape() // its number is another one in each file
	}
	if i := strings.LastIndexByte(n, '.'); i > 6 && strings.Trim(n[i+1:], "0123456789") == "" {
		n = n[:i]
	}
	return n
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
		if t.name != "" && !strings.HasPrefix(t.name, "struct.anon") && !strings.HasPrefix(t.name, "union.anon") {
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
		case 'p':
			k := r.list
			if k == "" {
				k = blank
			}
			if in != "" {
				k = fmt.Sprintf("%s@%d", in, at)
			}
			r.parts = append(r.parts, part{off, fold, k})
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
	t := r.typ
	for t.kind == 'a' {
		t = t.elem
	}
	if t.kind != 's' {
		return r.at
	}
	return Name{"", t.key(), "object " + t.key()}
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
		if p.off == off || r.big() && p.fold == fold(r.typ, off) {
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

// strip goes through names and const.
func (m *module) strip(id string) (string, note) {
	for range 50 {
		n := m.info[id]
		switch n.kind {
		case "variable", "member", "typedef", "const_type", "volatile_type", "restrict_type", "atomic_type":
			id = n.base
			continue
		}
		return id, n
	}
	return "", note{}
}

func (m *module) canon(id string, deep int) string {
	id, n := m.strip(id)
	switch n.kind {
	case "function":
		return "fn"
	case "pointer_type":
		if deep > 5 {
			return "?"
		}
		return m.canon(n.base, deep+1) + "*"
	case "structure_type", "union_type":
		if n.name == "" {
			return "struct"
		}
		return n.name
	case "number", "enumeration_type":
		return "number"
	case "array_type":
		return m.canon(n.base, deep+1)
	}
	if id == "" {
		return "void"
	}
	return "?"
}

// leads gives the key of a place that holds a pointer, from the note of the place.
func (m *module) leads(id string) string {
	_, n := m.strip(id)
	for n.kind == "array_type" {
		_, n = m.strip(n.base)
	}
	if n.kind != "pointer_type" {
		return blank
	}
	return "*" + m.canon(n.base, 0)
}

// behind gives the key of what an address of this type leads to.
func (m *module) behind(id string) string {
	if _, n := m.strip(id); n.kind == "pointer_type" {
		if k := m.leads(n.base); k != blank {
			return k
		}
	}
	return wild
}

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
	o, in := r.object(), Name{}
	if o == r.at {
		in, _ = w.each(r, 0, true)
	}
	o.Text += "[*]"
	w.copy(o, in) // who gets the object gets what is in it
	if in.Text == "" {
		for _, p := range r.all() {
			w.copy(o, field("any ", p.key))
		}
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
		}
		d.Params = append(d.Params, q)
	}
	if f.ret.lay().pointers() {
		d.Outs = []Name{w.local(" result")}
	}
	w.unit.Fns = append(w.unit.Fns, d)
	if !f.local && w.name.Text[len(w.name.Text)-1] != ')' {
		w.unit.Impls = append(w.unit.Impls, Impl{"symbol", f.name, w.name})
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
		w.address(d, w.addr(v))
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

// number follows a whole number back to an address that it was made from.
func (w *writer) number(v value, deep int) (Name, bool) {
	if v.kind == 'x' && v.op == "ptrtoint" {
		return w.val(v.sub[0]), true
	}
	x := w.regs[v.name]
	if v.kind != 'r' || x == nil || deep > 20 {
		return Name{}, false
	}
	switch x.op {
	case "ptrtoint":
		return w.val(x.args[0]), true
	case "load":
		in, _ := w.at(w.addr(x.args[0]))
		return in, true
	case "add", "sub", "and", "or", "xor":
		for _, a := range x.args {
			if n, ok := w.number(a, deep+1); ok {
				return n, true
			}
		}
	}
	return Name{}, false
}

// object gives the struct that a pointer of this type leads to, as the source says it.
func (m *module) object(id string) *typ {
	p := ""
	for range 20 {
		n := m.info[id]
		switch n.kind {
		case "variable", "member", "const_type", "volatile_type", "restrict_type":
		case "typedef":
			p = n.name
		case "pointer_type":
			p = "*"
			for {
				n = m.info[n.base]
				if n.kind == "typedef" {
					p = n.name
				} else if n.kind != "const_type" && n.kind != "volatile_type" {
					break
				}
			}
			if n.kind == "union_type" && n.name != "" {
				return m.types["union."+n.name]
			} else if n.kind == "union_type" {
				return m.types["union."+p]
			} else if n.kind != "structure_type" {
				return nil
			}
			if n.name != "" {
				p = n.name
			}
			return m.types["struct."+p]
		default:
			return nil
		}
		id = n.base
	}
	return nil
}

// member gives the note of a field.
func (m *module) member(key string) string {
	if m.fields == nil {
		m.fields = map[string]string{}
		named := map[string]string{}
		for _, n := range m.info {
			if n.kind == "typedef" && m.info[n.base].kind == "structure_type" && m.info[n.base].name == "" {
				named[n.base] = n.name
			}
		}
		for id, n := range m.info {
			if n.kind == "structure_type" {
				s := n.name
				if s == "" {
					s = named[id]
				}
				for _, f := range m.info[n.base].list {
					m.fields[fmt.Sprintf("struct.%s@%d", s, m.info[f].off)] = f
				}
			}
		}
	}
	return m.fields[key]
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
		case "call":
			if x.fn.kind == 'g' && w.m.funcs[x.fn.name] != nil {
				return w.m.signature(w.m.funcs[x.fn.name], 0)
			}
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

func (w *writer) instr(x *instr, d Fn) {
	switch x.op {
	case "store":
		if x.args[0].typ.kind == 'p' {
			w.cast(w.object(x.args[0]), w.inMemory(x.args[1]))
			if n, ok := w.f.slots[x.args[1].name]; ok && x.args[1].kind == 'r' {
				w.turn(x.args[0], n)
			} else if d := w.addr(x.args[1]); d.key != "" {
				w.turn(x.args[0], w.m.member(d.key))
			}
		}
	case "getelementptr":
		if x.src.kind == 's' && !x.src.union() {
			w.cast(w.object(x.args[0]), x.src)
		}
	case "call":
		if f := w.m.funcs[x.fn.name]; x.fn.kind == 'g' && f != nil && f.body {
			for i, a := range x.args {
				w.cast(w.object(a), w.m.signature(f, i+1))
				if l := w.m.info[w.m.info[w.m.info[f.dbg].base].base].list; i+1 < len(l) && len(l) >= len(f.params)+1 {
					w.turn(a, l[i+1])
				}
			}
		}
	case "ret":
		if len(x.args) > 0 {
			w.cast(w.object(x.args[0]), w.m.signature(w.f, 0))
		}
	}
	to := w.local("%" + x.out)
	has := x.out != "" && x.typ != nil && x.typ.lay().pointers()
	switch x.op {
	case "alloca", "getelementptr", "add", "sub", "and", "or", "xor", "ptrtoint":
	case "load":
		if has {
			w.load(to, w.addr(x.args[0]))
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
		w.is(to, anyVal)
		if n, ok := w.number(x.args[0], 0); ok {
			w.copy(to, n)
		}
	case "atomicrmw", "cmpxchg":
		a := w.addr(x.args[0])
		if has {
			w.load(to, a)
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

func (w *writer) load(to Name, a addr) {
	if a.root != nil && !a.some && !a.whole && !w.pointerAt(a.root, a.off) {
		w.is(to, anyVal) // no pointer is there, as far as the type says
	}
	if a.bytes || a.root != nil && a.root.out {
		w.is(to, anyVal)
	}
	in, _ := w.at(a)
	w.copy(to, in)
	if w.list && a.root == nil && a.key == "" {
		w.copy(to, field("any ", "..."))
	}
}

func (w *writer) store(a addr, v value) {
	if a.bytes && v.typ.lay().pointers() {
		w.put(somewhere, v)
	}
	_, out := w.at(a)
	if v.typ.lay().pointers() {
		w.put(out, v)
		return
	}
	if n, ok := w.number(v, 0); ok && v.typ.size == 8 {
		if x := w.regs[v.name]; x == nil || x.op != "load" {
			w.copy(out, n)
			return
		}
	}
	if a.root != nil && v.kind != 'c' && (a.whole || a.some && !a.root.strides(v.typ.size) || !a.some && w.pointerAt(a.root, a.off)) {
		w.is(out, anyVal) // a number where a pointer is
	}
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
				w.load(e, addr{root: from.root, off: p.off - to.off + from.off})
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
	c := Call{Site: Name{w.m.name, w.name.Text, w.from + ":" + w.m.lines[x.dbg]}}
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
	fn := x.fn
	for fn.kind == 'x' {
		fn = fn.sub[0]
	}
	known := fn.kind == 'g' && w.isFun(fn.name)
	if x.vari && (!known || w.symbol(fn.name)[0].Unit != "") {
		for _, a := range c.Args {
			w.copy(field("any ", "..."), a)
		}
	}
	if !known {
		c.Callee, c.Outs = Callee{IsCallee: CalleeValue, Value: w.val(fn)}, outs
		w.call(c)
		return
	}
	for _, f := range w.symbol(fn.name) {
		c := c
		c.Callee, c.Outs = Callee{Known: f}, outs
		if f.Unit == "" { // a library can write what it gets the address of
			for _, a := range x.args {
				if a.typ.kind == 'p' && a.kind != 'c' {
					if r := w.addr(a).root; r != nil {
						for _, p := range r.all() {
							c.Outs = append(c.Outs, w.exact(r, p.off))
						}
					}
				}
			}
		}
		w.call(c)
	}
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
