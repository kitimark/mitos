package main

import (
	"fmt"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// Where a value stands.
//
//   - A variable, a list, a map and a channel are objects, named by the place that makes them. What is in a variable is at the name of the object.
//     What is in a list is at `[*]`, or at `[2]` of an array that is known. So the address of an element is a copy of the list.
//   - An array stands for itself: who has it has the object. To put one somewhere copies what is in it.
//   - A field of a known struct is at `.T.f` of it. Fields of structs that are not known have two places for the whole program: what is written there, `far`,
//     and what can be read, `any`. Each known field reads `far` and adds to `any`.
//   - A struct is no value. Who reads a field of it asks for the field.
type cell struct {
	known bool
	at    Name
	size  int        // of an array
	field *types.Var // the last field on the way
	of    string     // the type with this field
	sub   string     // what comes after the field: nothing, or `[*]`
	star  *Name      // where a write to an element lands if its number is not known
	len   int        // of the array with this element
	flat  bool       // an array in an array: no number says which one
}

const indexed = 1000 // longer arrays have no numbers

func elemOf(v ssa.Value) types.Type { return under(v.Type()).(*types.Pointer).Elem() }

// arrayOf is the array that a value of this type is. A type parameter for arrays of more than one length is the longest of them.
func arrayOf(t types.Type) *types.Array {
	if p, ok := types.Unalias(t).(*types.TypeParam); ok {
		return longest(p.Constraint())
	}
	a, _ := t.Underlying().(*types.Array)
	return a
}

func longest(t types.Type) (long *types.Array) {
	switch u := t.Underlying().(type) {
	case *types.Array:
		return u
	case *types.Interface:
		for e := range u.EmbeddedTypes() { // all of them are true, so each one that says something says enough
			var ts []types.Type
			if x, ok := types.Unalias(e).(*types.Union); ok {
				for y := range x.Terms() {
					ts = append(ts, y.Type())
				}
			} else {
				ts = append(ts, e)
			}
			var of *types.Array
			for _, t := range ts {
				a := longest(t)
				if a == nil || of != nil && !types.Identical(a.Elem(), of.Elem()) {
					of = nil
					break
				}
				if of == nil || a.Len() > of.Len() {
					of = a
				}
			}
			if of != nil {
				return of
			}
		}
	}
	return nil
}

func structOf(t types.Type) *types.Struct { s, _ := t.Underlying().(*types.Struct); return s }

// cell is the place that an address names. If it is not known, it can have a field all the same.
func (w *writer) cell(v ssa.Value) cell {
	size := func(c cell) cell {
		if a := arrayOf(elemOf(v)); a != nil && !c.flat {
			c.size = int(min(a.Len(), indexed))
		}
		return c
	}
	switch v := v.(type) {
	case *ssa.Global:
		n := varName(v)
		if !w.own(v.Pkg.Pkg) {
			w.lib(n, elemOf(v))
		}
		return size(cell{known: true, at: n})
	case *ssa.Alloc:
		return size(cell{known: true, at: w.nameIn(v.Parent(), "."+v.Name())})
	case *ssa.FreeVar: // the variable of the function around it
		if x := captured(v); x != nil {
			if _, ok := under(x.Type()).(*types.Pointer); ok {
				return w.cell(x)
			}
		}
	case *ssa.ChangeType:
		if structOf(elemOf(v)) == nil {
			return w.cell(v.X)
		}
	case *ssa.FieldAddr:
		c := w.cell(v.X)
		s := elemOf(v.X)
		if structOf(s) == nil {
			panic("a field of a type parameter is not followed")
		}
		c.field, c.of, c.sub, c.star, c.size, c.flat = structOf(s).Field(v.Field), typeName(s), "", nil, 0, false
		c.at.Text += "." + c.of + "." + c.field.Name()
		return size(c)
	case *ssa.IndexAddr:
		if _, ok := under(v.X.Type()).(*types.Pointer); !ok {
			break
		}
		c := w.cell(v.X)
		k, isConst := v.Index.(*ssa.Const)
		long := arrayOf(elemOf(v.X)).Len() > indexed
		if structOf(elemOf(v)) != nil && (!c.known || !isConst || long || c.flat) {
			return cell{}
		}
		if c.field != nil {
			c.sub = "[*]"
		}
		star := c.at
		star.Text += "[*]"
		if arrayOf(elemOf(v)) != nil { // the elements of all of them are at one place
			c.flat, c.size, c.star = true, 0, nil
			return c
		}
		if !isConst || long || c.flat {
			c.at = star
		} else {
			c.at.Text += fmt.Sprintf("[%d]", k.Int64())
			c.star, c.len = &star, c.size
		}
		c.size, c.flat = 0, false
		return c
	}
	return cell{}
}

// captured is what the function around gives to a closure. It is made at one place.
func captured(v *ssa.FreeVar) ssa.Value {
	f := v.Parent()
	if f.Parent() == nil {
		return nil
	}
	for i, q := range f.FreeVars {
		if q != v {
			continue
		}
		for _, b := range f.Parent().Blocks {
			for _, in := range b.Instrs {
				if m, ok := in.(*ssa.MakeClosure); ok && m.Fn == f {
					return m.Bindings[i]
				}
			}
		}
	}
	return nil
}

func (w *writer) nameIn(f *ssa.Function, s string) Name {
	return Name{w.unit.Name, "", nameOf(f).Text + s}
}

func varName(v *ssa.Global) Name {
	u := v.Pkg.Pkg.Path()
	return Name{u, v.Name(), u + "." + v.Name()}
}

// whole is a field of all objects of a type: `any` is what can be read, `far` is what is written through an address that nobody knows.
func (w *writer) field(f *types.Var, of, how string) Name {
	u := w.unit.Name
	if f.Pkg() != nil {
		u = f.Pkg().Path()
	}
	n := ofType(Name{u, f.Name(), how + " " + of + "." + f.Name()}, f.Type())
	if how == "any" {
		if f.Pkg() != nil && !w.own(f.Pkg()) {
			if carries(f.Type()) { // the library writes its own fields: with what it made, or with what it got, which the object itself has
				w.is(n, ownVal)
			} else {
				w.lib(n, f.Type())
			}
		}
		w.copy(n, w.field(f, of, "far"))
		if arrayOf(f.Type()) != nil {
			w.copy(n.sub("[*]"), w.field(f, of, "far").sub("[*]"))
		}
		switch f.Type().Underlying().(type) {
		case *types.Map, *types.Chan: // somebody can make it who is not read, such as a test: then what is put there comes out all the same
			if carries(f.Type()) {
				o := w.field(f, of, "far")
				w.is(o, Val{IsVal: ValObj, Obj: Obj{o.sub(" made elsewhere"), 0}})
			}
		}
		if f.Exported() && carries(f.Type()) { // reflection gives the address of it
			w.copy(w.field(f, of, "far"), Name{"", "", "outside put " + someField(f.Type())})
		}
	}
	return n
}

// someField is the part of an object where a store goes too, for the case that the address is one of a field with this type. Only what code outside gives has it, as
// reflection does: `far` in Ir/Only.lean. To type each address like this, and not only those of fields, was tried: a third more facts, and no answer got narrower.
func someField(t types.Type) string {
	return " field " + types.TypeString(types.Unalias(t).Underlying(), nil)
}

// lib says that the library puts something there.
func (w *writer) lib(n Name, t types.Type) {
	switch {
	case isString(t):
		w.is(n, Val{IsVal: ValMix, Mix: []string{"", ""}})
	case matters(t) && !carries(t):
		w.texts(n)
	case matters(t):
		w.is(n, libVal)
	}
}

func (n Name) sub(s string) Name { n.Text += s; return n }

// meet says that others can write this known place, and read it, without its name.
func (w *writer) meet(c cell) {
	if c.star != nil {
		w.copy(c.at, *c.star)
	}
	if c.field == nil {
		return
	}
	a, far := w.field(c.field, c.of, "any").sub(c.sub), w.field(c.field, c.of, "far").sub(c.sub)
	w.copy(c.at, far)
	w.copy(a, c.at)
	if c.star != nil {
		w.copy(a, *c.star)
	} else if c.sub == "" && arrayOf(c.field.Type()) != nil {
		w.copy(c.at.sub("[*]"), far.sub("[*]"))
		w.copy(a.sub("[*]"), c.at.sub("[*]"))
	}
}

// read says what comes from an address.
func (w *writer) read(d Name, addr ssa.Value) {
	t := elemOf(addr)
	if c := w.cell(addr); foreign(t) && c.known {
		w.copy(d, c.at)
		if !sealed(t) { // where its fields are: the types of these say less
			w.is(d, Val{IsVal: ValObj, Obj: Obj{c.at, 0}})
			w.laid(c.at, t, true)
		}
	}
	if structOf(t) != nil || !matters(t) {
		return
	}
	if arrayOf(t) != nil {
		w.copy(d, w.val(addr))
		return
	}
	c := w.cell(addr)
	switch {
	case c.known:
		w.copy(d, c.at)
		w.meet(c)
	case c.field != nil:
		w.copy(d, w.field(c.field, c.of, "any").sub(c.sub))
		if a, ok := addr.(*ssa.FieldAddr); ok && carries(t) && c.field.Pkg() != nil && !w.own(c.field.Pkg()) {
			w.load(d, w.val(a.X), " its "+c.field.Name()) // what a library's object has in it came from who gave it to that library
		}
	default:
		w.each(d, w.val(addr), t)
	}
}

// each: what is behind an address that is not known. It can be one of a variable or one of an element.
func (w *writer) each(d, p Name, t types.Type) {
	if isString(t) {
		x := w.fresh(types.Typ[types.String])
		w.asText(d, x)
		d = x
	}
	w.load(d, p, "")
	w.load(d, p, "[*]")
}

// foreign is a struct of a library. It is a value too, so a row can say what the one is that a function gets.
func foreign(t types.Type) bool { return structOf(t) != nil && !ownStruct(t) && matters(t) }

// laid: a library can read each field of its own struct that others can write, as a server does with its `Handler`. Who wrote it can have had the address without
// its name, so what is in the fields of this object is also what is written there.
func (w *writer) laid(at Name, t types.Type, known bool) {
	if !foreign(t) || w.out[at] {
		return
	}
	w.out[at] = true
	of := typeName(t)
	for f := range structOf(t).Fields() {
		if !f.Exported() || !matters(f.Type()) || structOf(f.Type()) != nil {
			continue
		}
		if c := (cell{known: true, at: at.sub("." + of + "." + f.Name()), field: f, of: of}); known {
			w.meet(c)
		} else {
			w.copy(c.at, w.field(f, of, "any"))
		}
	}
}

// sealed is one without a field that others can name. Only the library knows what is in it.
func sealed(t types.Type) bool {
	if !foreign(t) {
		return false
	}
	for f := range structOf(t).Fields() {
		if f.Exported() {
			return false
		}
	}
	return true
}

func (w *writer) write(addr, v ssa.Value) {
	t := v.Type()
	c := w.cell(addr)
	known := func() *Name {
		if c.known {
			return &c.at
		}
		return nil
	}
	if s := structOf(t); s != nil {
		if foreign(t) && c.known {
			w.copy(c.at, w.val(v))
		}
		w.copyStruct(known(), s, typeName(t), w.source(v), 0)
		return
	}
	a := arrayOf(t)
	if a != nil && structOf(a.Elem()) != nil {
		if !c.flat {
			w.structs(known(), a, 0)
		}
		return
	}
	if !matters(t) {
		return
	}
	if a != nil {
		x := w.inside(v)
		switch {
		case c.known:
			w.copy(c.at.sub("[*]"), x)
			w.meet(c)
		case c.field != nil:
			w.copy(w.field(c.field, c.of, "far").sub("[*]"), x)
			w.field(c.field, c.of, "any")
		default:
			w.store(w.val(addr), "[*]", x)
		}
		return
	}
	switch {
	case c.known:
		w.put(c.at, v)
		w.meet(c)
	case c.field != nil:
		w.put(w.field(c.field, c.of, "far").sub(c.sub), v)
		w.field(c.field, c.of, "any")
	default:
		x := w.val(v)
		if _, ok := addr.(*ssa.IndexAddr); !ok {
			w.store(w.val(addr), "", x)
			if carries(t) {
				w.store(w.val(addr), someField(t), x)
			}
		}
		w.store(w.val(addr), "[*]", x)
	}
}

// inside is a new place with each element of an array.
func (w *writer) inside(v ssa.Value) Name {
	x := w.fresh(v.Type())
	w.load(x, w.val(v), "[*]")
	return x
}

// src is where a struct comes from, with the type that it had there. A conversion gives other names to the same fields.
type src struct {
	cell
	s  *types.Struct
	of string
}

func (w *writer) source(v ssa.Value) src {
	for {
		c, ok := v.(*ssa.ChangeType)
		if !ok {
			break
		}
		v = c.X
	}
	r := src{s: structOf(v.Type()), of: typeName(v.Type())}
	if u, ok := v.(*ssa.UnOp); ok && u.Op == token.MUL {
		r.cell = w.cell(u.X)
	}
	return r
}

// part is where the field i of it comes from.
func (r src) part(i int) (src, *types.Var) {
	f := r.s.Field(i)
	q := src{s: structOf(f.Type()), of: typeName(f.Type())}
	if r.known {
		q.cell = cell{known: true, at: r.at.sub("." + r.of + "." + f.Name()), field: f, of: r.of}
	}
	return q, f
}

// copyStruct puts a struct somewhere, field by field: at a known place, or in `far` if no place is given.
func (w *writer) copyStruct(at *Name, s *types.Struct, of string, from src, deep int) {
	for i := range s.NumFields() {
		f := s.Field(i)
		if deep > 8 || !matters(f.Type()) && structOf(f.Type()) == nil && (arrayOf(f.Type()) == nil || structOf(arrayOf(f.Type()).Elem()) == nil) {
			continue
		}
		q, g := from.part(i)
		var d *Name
		if at != nil {
			d = new(at.sub("." + of + "." + f.Name()))
		}
		if t := structOf(f.Type()); t != nil {
			if d != nil && q.known && foreign(f.Type()) {
				w.copy(*d, q.at)
			}
			w.copyStruct(d, t, typeName(f.Type()), q, deep+1)
			continue
		}
		a := arrayOf(f.Type())
		if a != nil && structOf(a.Elem()) != nil {
			w.structs(d, a, deep+1)
			continue
		}
		o := q.at
		if q.known {
			w.meet(q.cell)
		} else {
			o = w.field(g, from.of, "any")
		}
		if d == nil {
			d = new(w.field(f, of, "far"))
			w.field(f, of, "any")
		} else {
			w.meet(cell{known: true, at: *d, field: f, of: of})
		}
		if a != nil {
			w.load(d.sub("[*]"), w.object(o, int(min(a.Len(), indexed)), f.Type()), "[*]")
		} else {
			w.copy(*d, o)
		}
	}
}

// structs: each element of an array of structs can be any struct of its type.
func (w *writer) structs(at *Name, a *types.Array, deep int) {
	t := a.Elem()
	from := src{s: structOf(t), of: typeName(t)}
	if at == nil {
		w.copyStruct(nil, from.s, from.of, from, deep)
		return
	}
	for k := range min(a.Len(), indexed) {
		w.copyStruct(new(at.sub(fmt.Sprintf("[%d]", k))), from.s, from.of, from, deep)
	}
}

// object is a new place with the address of another one.
func (w *writer) object(o Name, size int, t types.Type) Name {
	x := w.fresh(t)
	w.is(x, Val{IsVal: ValObj, Obj: Obj{o, size}})
	return x
}

// alike: an address has another type now, so the fields of both types are the same ones.
func (w *writer) alike(a, b types.Type) {
	s, t := structOf(a), structOf(b)
	if s == nil || t == nil || typeName(a) == typeName(b) || s.NumFields() != t.NumFields() {
		return
	}
	for i := range s.NumFields() {
		if f, g := s.Field(i), t.Field(i); matters(f.Type()) && structOf(f.Type()) == nil {
			for _, how := range []string{"far", "any"} {
				x, y := w.field(f, typeName(a), how), w.field(g, typeName(b), how)
				w.copy(x, y)
				w.copy(y, x)
				if arrayOf(f.Type()) != nil {
					w.copy(x.sub("[*]"), y.sub("[*]"))
					w.copy(y.sub("[*]"), x.sub("[*]"))
				}
			}
		}
	}
}
