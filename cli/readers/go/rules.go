package main

import (
	"go/token"
	"go/types"
)

func (v *values) pass(to, s *spot, t types.Type, at token.Pos) {
	v.add(to, s, at)
	if holder(t) {
		v.add(s, to, at)
	}
}

// join passes the arguments of a call to one function that it can call, and the results back.
func (v *values) join(c *call, f *spot) {
	if c.done[f] {
		return
	}
	if f == v.lost { // nobody knows what it gives back, or what it does with its arguments
		c.done[f] = true
		for _, s := range c.results {
			v.add(s, v.lost, c.at)
		}
		for _, s := range c.args {
			if s != nil && !s.strange {
				s.strange = true
				for f := range s.has {
					v.loseParams(f)
				}
			}
		}
		return
	}
	if f.sig == nil {
		return
	}
	c.done[f] = true
	args := c.args
	if f.expr {
		if len(args) == 0 {
			return
		}
		if recv := f.sig.Recv(); recv != nil && args[0] != nil {
			v.pass(v.variable(recv), args[0], recv.Type(), c.at)
		}
		args = args[1:]
	}
	if c.site != nil && f.fn != nil && v.r.wanted(v.r.name(f.fn)) {
		// An extension gets this call with its arguments, as one that names the function. See `call`.
		for _, a := range args {
			if a != nil {
				v.uses = append(v.uses, use{c.site.by, a, c.at})
				v.told[a] = true
			}
		}
		args = nil
	}
	params, results := f.sig.Params(), f.sig.Results()
	for i := range min(params.Len(), len(args)) {
		if p := params.At(i); args[i] != nil && v.holds(p.Type()) {
			v.pass(v.param(f, i), args[i], p.Type(), c.at)
		}
	}
	for i := range min(results.Len(), len(c.results)) {
		if p := results.At(i); c.results[i] != nil && v.holds(p.Type()) {
			v.pass(c.results[i], v.variable(p), p.Type(), c.at)
		}
	}
}

// give says that code of `who` can call a function of the repository, with functions that it was given.
func (v *values) give(who string, f *spot) {
	if f.sig == nil || f.fn != nil && v.outer(f.fn) {
		return
	}
	v.foreign(who, f, f.sig, false)
}

// foreign joins the parameters and results of a function with what the code of `who` was given. `callee` says that the
// function is part of that code.
func (v *values) foreign(who string, f *spot, sig *types.Signature, callee bool) {
	for i := range sig.Params().Len() {
		if p := sig.Params().At(i); v.holds(p.Type()) {
			if callee {
				v.add(v.hub(who, core(p.Type()), false), v.param(f, i), p.Pos())
			}
			if !callee || holder(p.Type()) {
				v.add(v.param(f, i), v.hub(who, core(p.Type()), true), p.Pos())
			}
		}
	}
	for i := range sig.Results().Len() {
		if p := sig.Results().At(i); v.holds(p.Type()) {
			if !callee || holder(p.Type()) {
				v.add(v.hub(who, core(p.Type()), false), v.variable(p), p.Pos())
			}
			if callee {
				v.add(v.variable(p), v.hub(who, core(p.Type()), true), p.Pos())
			}
		}
	}
}

// align joins the fields of two struct types when a value of one becomes a value of the other.
func (v *values) align(a, b types.Type, at token.Pos) {
	if a == nil || b == nil || a == b || v.aligned[[2]types.Type{a, b}] {
		return
	}
	if x, y := named(a), named(b); x != nil && y != nil && x.Obj() == y.Obj() {
		return
	}
	v.aligned[[2]types.Type{a, b}] = true
	switch x := a.Underlying().(type) {
	case *types.Struct:
		if y, ok := b.Underlying().(*types.Struct); ok && x != y && x.NumFields() == y.NumFields() {
			for i := range x.NumFields() {
				f, g := x.Field(i), y.Field(i)
				if v.holds(f.Type()) && v.holds(g.Type()) {
					v.both(v.variable(f), v.variable(g), at)
				} else {
					v.align(f.Type(), g.Type(), at)
				}
			}
		}
	case interface{ Elem() types.Type }: // a pointer, a slice, an array, a map or a channel
		if y, ok := b.Underlying().(interface{ Elem() types.Type }); ok {
			v.align(x.Elem(), y.Elem(), at)
		}
	}
}

// methods joins what implements a method of an interface with it.
func (v *values) methods(m, impl *types.Func) {
	a, b := v.function(m, false), v.function(impl, false)
	if a.sig.Params().Len() != b.sig.Params().Len() || a.sig.Results().Len() != b.sig.Results().Len() {
		return
	}
	for i := range a.sig.Params().Len() {
		if p := a.sig.Params().At(i); v.holds(p.Type()) {
			v.pass(v.param(b, i), v.param(a, i), p.Type(), impl.Pos())
		}
	}
	for i := range a.sig.Results().Len() {
		if p := a.sig.Results().At(i); v.holds(p.Type()) {
			v.pass(v.variable(p), v.variable(b.sig.Results().At(i)), p.Type(), impl.Pos())
		}
	}
}

// strangers joins methods that take or give functions with code outside of the repository: that code can call them through
// an interface of its own, and can implement an interface of the repository.
func (v *values) strangers() {
	type name struct{ pkg, name string }
	mine, asked := map[name][]*types.Func{}, map[name][]*types.Func{} // methods with a body, and those of interfaces
	add := func(to map[name][]*types.Func, f *types.Func) {
		for _, l := range []*types.Tuple{f.Signature().Params(), f.Signature().Results()} {
			for p := range l.Variables() {
				if v.holds(p.Type()) {
					to[name{scope(f), f.Name()}] = append(to[name{scope(f), f.Name()}], f)
					return
				}
			}
		}
	}
	for f := range v.r.bodies {
		if f.Signature().Recv() != nil {
			add(mine, f)
		}
	}
	for m := range v.r.dynamic {
		if !v.outer(m) {
			add(asked, m)
		}
	}
	for _, p := range v.r.all {
		if p.Types == nil || v.read[p.Types] {
			continue
		}
		for _, n := range p.Types.Scope().Names() {
			t, ok := p.Types.Scope().Lookup(n).(*types.TypeName)
			if !ok || t.IsAlias() {
				continue
			}
			theirs, ok := t.Type().(*types.Named)
			if !ok {
				continue
			}
			if it, ok := theirs.Underlying().(*types.Interface); ok {
				for m := range it.Methods() {
					for _, f := range mine[name{scope(m), m.Name()}] {
						if n := named(f.Signature().Recv().Type()); n != nil && method(n, types.NewMethodSet(types.NewPointer(n)), it, m) != nil {
							s := v.function(f, false)
							v.foreign(v.who(p.Types), s, s.sig, false)
						}
					}
				}
				continue
			}
			for _, fs := range asked {
				if o, _, _ := types.LookupFieldOrMethod(types.NewPointer(theirs), false, fs[0].Pkg(), fs[0].Name()); o == nil {
					continue
				}
				for _, m := range fs {
					it, _ := m.Signature().Recv().Type().Underlying().(*types.Interface)
					if it != nil && method(theirs, types.NewMethodSet(types.NewPointer(theirs)), it, m) != nil {
						s := v.function(m, false)
						v.foreign(v.who(p.Types), s, s.sig, true)
					}
				}
			}
		}
	}
}
