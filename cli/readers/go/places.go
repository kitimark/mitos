package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/types/typeutil"
)

// hub has one spot for each type.
type hub struct {
	closed, in, out typeutil.Map
	all             []door
}

type door struct {
	t          types.Type
	s          *spot
	open, take bool
}

// hub is the place for all functions of one type that go through `of`: `any` for values that are kept in an interface, or
// the name of code outside of the repository. If the type depends on a type parameter, it is one place to put functions into
// and another one to take them from, with those of every type that fits.
func (v *values) hub(of string, t types.Type, take bool) *spot {
	h := v.hubs[of]
	if h == nil {
		h = &hub{}
		v.hubs[of] = h
	}
	in := &h.closed
	isOpen := open(t)
	if isOpen && take {
		in = &h.out
	} else if isOpen {
		in = &h.in
	}
	if s, ok := in.At(t).(*spot); ok {
		return s
	}
	name := of
	if of != "any" {
		name = "given/" + of
	}
	s := place(name + ".(" + v.typeName(t) + ")")
	if v.lost != nil {
		v.lose(s)
	}
	if of != "any" {
		s.given = of
	}
	in.Set(t, s)
	for _, o := range h.all {
		if (isOpen || o.open) && fits(t, o.t) {
			if !o.open || !o.take {
				if !isOpen || take {
					v.add(s, o.s, token.NoPos)
				}
			}
			if !isOpen || !take {
				if !o.open || o.take {
					v.add(o.s, s, token.NoPos)
				}
			}
		}
	}
	h.all = append(h.all, door{t, s, isOpen, take})
	// A type of a function can have methods, and they call what they are methods of.
	if n := named(t); of == "any" && n != nil {
		for m := range n.Origin().Methods() {
			if recv := m.Signature().Recv(); v.holds(recv.Type()) {
				v.both(v.variable(recv), s, m.Pos())
				if v.outer(m) {
					v.others[n.Origin()] = true
					v.r.emit(line{Rel: "uses", From: v.r.name(m), To: s.name, At: v.r.at(m.Pos())})
					v.outside[s] = true
				}
			}
		}
	}
	return s
}

func (v *values) function(f *types.Func, expr bool) *spot {
	f = f.Origin()
	m := v.funcs
	if expr {
		m = v.exprs
	}
	s := m[f]
	if s == nil {
		s = single(&spot{name: v.r.name(f), fn: f, sig: f.Signature(), expr: expr})
		m[f] = s
		v.resultsOf(s)
		if v.outer(f) {
			v.foreign(v.who(f.Pkg()), s, s.sig, true)
		}
	}
	return s
}

func (v *values) literal(l *ast.FuncLit) *spot {
	s := v.lits[l]
	if s == nil {
		sig, _ := v.typeOf(l).(*types.Signature)
		s = single(&spot{name: v.r.lits[l].name, lit: l, sig: sig})
		v.lits[l] = s
		v.resultsOf(s)
		for p := range sig.Params().Variables() {
			if handlerOf(p.Type()) {
				v.rest[v.variable(p)] = s.name
			}
		}
	}
	return s
}

// param gives the place of a parameter. That of a named function has a name.
func (v *values) param(f *spot, i int) *spot {
	p := f.sig.Params().At(i)
	if f.fn != nil && v.names[p] == "" {
		n := p.Name()
		if n == "" || n == "_" {
			n = fmt.Sprintf("parameter %d", i+1)
		}
		v.names[p] = f.name + "(" + n + ")"
	}
	s := v.variable(p)
	if f.fn != nil {
		v.params[s] = v.function(f.fn, false)
	}
	return s
}

func (v *values) variable(o *types.Var) *spot {
	o = o.Origin()
	s := v.vars[o]
	if s != nil {
		return s
	}
	s = place(v.names[o])
	v.vars[o] = s
	isGlobal := o.Pkg() != nil && o.Parent() == o.Pkg().Scope()
	if isGlobal {
		s.name = v.r.name(o)
	} else if o.IsField() {
		s.name = v.field(o)
	}
	// Code outside of the repository reads and writes its own variables and fields.
	if (isGlobal || o.IsField()) && o.Pkg() != nil && !v.read[o.Pkg()] {
		s.given = v.who(o.Pkg())
		out, in := true, true
		if _, ok := o.Type().Underlying().(*types.Signature); ok && o.IsField() {
			out, in = v.givesBack(o)
		}
		if in {
			v.add(s, v.hub(s.given, core(o.Type()), true), o.Pos())
		}
		if !in || !out {
			v.outside[s] = true // it is printed all the same, with what is in it
		}
		if out {
			v.add(v.hub(s.given, core(o.Type()), false), s, o.Pos())
		}
	}
	return s
}

// field gives the name of a field: its type and its own name.
func (v *values) field(o *types.Var) string {
	if p := o.Pkg(); p != nil && !v.scanned[p] {
		v.scanned[p] = true
		for _, n := range p.Scope().Names() {
			if t, ok := p.Scope().Lookup(n).(*types.TypeName); ok && !t.IsAlias() {
				v.fields(t)
			}
		}
	}
	if n := v.names[o]; n != "" {
		return n
	}
	return v.r.name(types.NewVar(o.Pos(), o.Pkg(), "struct@"+v.r.at(o.Pos())+"."+o.Name(), nil))
}

func (v *values) fields(t *types.TypeName) {
	owner := v.r.owner(t)
	var in func(types.Type, string, int)
	in = func(t types.Type, name string, depth int) {
		switch t := t.(type) {
		case *types.Struct:
			for f := range t.Fields() {
				if v.names[f] == "" {
					v.names[f] = name + "." + f.Name()
					in(f.Type(), v.names[f], depth+1)
				}
			}
		case *types.Pointer:
			in(t.Elem(), name, depth+1)
		case *types.Slice:
			in(t.Elem(), name, depth+1)
		case *types.Array:
			in(t.Elem(), name, depth+1)
		case *types.Map:
			in(t.Elem(), name, depth+1)
		}
	}
	in(t.Type().Underlying(), owner, 0)
}

// client gives a method of a client of Connect that is kept. It has a name of its own, because only the value knows for
// which operation it is: `New.(CallUnary)`.
func (v *values) client(f *types.Func, e *ast.SelectorExpr) *spot {
	s := v.clients[e]
	if s == nil {
		s = single(&spot{name: v.around[0] + ".(" + f.Name() + ")", fn: f.Origin(), sig: f.Origin().Signature(), sent: v.r.sent[e]})
		v.clients[e] = s
	}
	return s
}

// places gives each place that has a name.
func (v *values) places() []*spot {
	var all []*spot
	for _, s := range v.vars {
		if s.name != "" {
			all = append(all, s)
		}
	}
	for _, h := range v.hubs {
		for _, d := range h.all {
			all = append(all, d.s)
		}
	}
	return all
}
