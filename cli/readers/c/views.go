package main

import "strings"

// Which struct can be read as which other one, behind a pointer that says no type. Each `void *` of a program leads to many types, and nearly always
// the code that reads there takes the right one. It can be another one if
//   - one of the two is the start of the other, as with a class in C;
//   - both start in the same way, and a function is in what they share;
//   - the program makes no object of the type that it reads. Then it is another one for sure.

type view struct {
	key   string
	at    []spot
	typ   *typ
	from  *module
	fn    map[int]bool // its type says that a function is there
	plain map[int]bool // what its type says leaves nothing open there
	made  bool         // the program makes an object of it
	given bool         // a pointer to one goes where nothing says its type
	used  bool         // somebody reads a pointer without a type as one
}
type spot struct {
	off  int
	kind byte
	size int
	fn   bool // a pointer to a function
	data bool // a pointer whose type leaves nothing open
}

func (r *reader) view(m *module, t *typ) *view {
	k := t.key()
	v := r.views[k]
	if v == nil {
		v = &view{key: k, typ: t, from: m, plain: map[int]bool{}, fn: map[int]bool{}}
		fn := v.fn
		for _, p := range (&root{typ: t}).all() {
			v.plain[p.off] = true
			for _, f := range m.members(p.key) {
				v.plain[p.off] = v.plain[p.off] && m.plain(f)
				fn[p.off] = fn[p.off] || strings.HasPrefix(m.leads(f), "*fn(")
			}
		}
		var go_ func(t *typ, off int)
		go_ = func(t *typ, off int) {
			t.lay()
			switch t.kind {
			case 's':
				for i, f := range t.fields {
					go_(f, off+t.offs[i])
				}
			case 'a':
				for i := 0; i < t.n && len(v.at) < 500; i++ {
					go_(t.elem, off+i*t.elem.size)
				}
			default:
				v.at = append(v.at, spot{off, t.kind, t.size, fn[off], t.kind == 'p' && v.plain[off]})
			}
		}
		go_(t, 0)
		if r.views == nil {
			r.views = map[string]*view{}
		}
		r.views[k] = v
	}
	return v
}

// makes notes each struct in this type.
func (w *writer) makes(t *typ) { w.makesOf(w.m, t) }

// makesOf is the same for a type of another file, which has its notes.
func (w *writer) makesOf(m *module, t *typ) {
	for t.kind == 'a' {
		t = t.elem
	}
	if !w.r.first || t.kind != 's' {
		return
	}
	if v := w.r.view(m, t); !v.made {
		v.made = true
		for _, f := range t.fields {
			w.makesOf(m, f)
		}
	}
}

// putIn notes what a new object is that goes into a struct of which Clang says nothing in this file.
func (w *writer) putIn(at, v value) {
	d := w.addr(at)
	if !w.r.first || v.kind != 'r' || d.root == nil || d.root.note != "" || d.some || d.whole || w.kept(v, 0) {
		return
	}
	for _, p := range d.root.all() {
		if p.off != d.off || p.key[0] == '*' || w.m.members(p.key)[0] != "" {
			continue
		}
		if o := w.r.whoSays(p.key); o != nil {
			for _, f := range o.members(p.key) {
				// That file can have only the name of this struct, and who makes one has all of it.
				k := "struct." + strings.TrimPrefix(o.leads(f), "*")
				if t := w.m.named[k]; len(t) > 0 {
					w.makes(t[0])
				} else if t := o.object(f); t != nil {
					w.makesOf(o, t)
				}
			}
		}
	}
}

func (a *view) fits(b *view) bool {
	if !b.made {
		return true
	}
	n, fn := 0, false
	for n < len(a.at) && n < len(b.at) && a.at[n] == b.at[n] {
		fn = fn || a.at[n].fn
		n++
	}
	return n > 0 && (fn || n == len(a.at) || n == len(b.at))
}

// join says for the types of this file what code sees that takes an object for one of another type, and what that code writes. An object of T that is
// read as U gives U what is in it, and gets what was written as U. Another object that is read as U too gets nothing of it.
func (w *writer) join(m *module) {
	for _, k := range sorted(w.r.views) {
		a := w.r.views[k]
		if !a.given || a.from != m {
			continue
		}
		parts := (&root{typ: a.typ}).all()
		for _, k := range sorted(w.r.views) {
			b := w.r.views[k]
			if a == b || !b.used || !a.fits(b) {
				continue
			}
			at := map[int]string{}
			for _, q := range (&root{typ: b.typ}).all() {
				if !q.num {
					at[q.off] = q.key
				}
			}
			for _, p := range parts {
				q := at[p.off]
				if q == "" || q == p.key || p.key == blank || q == blank || p.num || a.plain[p.off] || b.plain[p.off] || !a.fn[p.off] && !b.fn[p.off] {
					continue
				}
				w.tie(p.key)
				w.tie(q)
				w.copy(field("any ", q), field("any ", p.key))
				w.copy(field("any ", p.key), field("far ", q))
			}
		}
	}
}
