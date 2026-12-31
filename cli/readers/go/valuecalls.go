package main

import (
	"go/ast"
	"go/types"
)

// call reads one call, and gives what its results can be.
func (v *values) call(c *ast.CallExpr) []*spot {
	if rs, ok := v.results[c]; ok {
		return rs
	}
	v.results[c] = nil
	fun := ast.Unparen(c.Fun)
	tv := v.info.Types[fun]
	if tv.IsType() {
		return v.convert(c, tv.Type)
	}
	if tv.IsBuiltin() {
		return v.builtin(c, fun)
	}
	sig := signature(v.typeOf(fun))
	if sig == nil {
		return nil
	}
	k := &call{at: c.Pos(), done: map[*spot]bool{}, by: v.around}
	put := func(i int, vals []*spot, src types.Type, whole bool) {
		n := sig.Params().Len()
		if n == 0 {
			return
		}
		t := sig.Params().At(min(i, n-1)).Type()
		if sig.Variadic() && i >= n-1 {
			i = n - 1
			if l, ok := t.Underlying().(*types.Slice); ok && !whole {
				t = l.Elem()
			}
		}
		for len(k.args) <= i {
			k.args = append(k.args, nil)
			k.vals = append(k.vals, nil)
		}
		if v.holds(t) && k.args[i] == nil {
			k.args[i] = place("")
			v.written[k.args[i]] = true
		}
		if v.holds(t) {
			k.vals[i] = append(k.vals[i], vals...)
		}
		v.flows(k.args[i], t, vals, src, c.Pos())
	}
	if tuple, ok := v.typeOf(first(c.Args)).(*types.Tuple); ok && len(c.Args) == 1 {
		rs := v.many(c.Args[0], tuple.Len())
		for i := range tuple.Len() {
			put(i, one(rs[i]), tuple.At(i).Type(), false)
		}
	} else {
		for i, a := range c.Args {
			put(i, v.of(a), v.typeOf(a), c.Ellipsis.IsValid())
		}
	}
	for p := range sig.Results().Variables() {
		var s *spot
		if v.holds(p.Type()) {
			s = place("")
		}
		k.results = append(k.results, s)
	}
	v.results[c] = k.results
	v.given = append(v.given, k)
	f := function(v.info, fun)
	if f == nil {
		v.run(fun)
	}
	if f == nil || types.IsInterface(receiverType(f)) {
		k.site = &site{info: v.info, by: v.around, fun: v.of(fun), call: c, sig: sig, at: c.Pos()}
		v.sites = append(v.sites, k.site)
	}
	if f != nil && v.outer(f) && !types.IsInterface(receiverType(f)) {
		v.hand(f, sig, k)
	} else {
		if f != nil && v.r.wanted(v.r.name(f)) {
			// An extension reads this call, with each function that is an argument. It knows more than the code shows, such as
			// which topic leads to which function. So the arguments go no further, and the caller runs what it hands over.
			for _, a := range k.args {
				v.told[a] = true
			}
			k = &call{results: k.results, at: k.at, done: k.done}
			for _, a := range c.Args {
				v.run(a)
			}
		}
		for _, s := range v.of(fun) {
			v.called(s, k)
		}
	}
	if f != nil && v.outer(f) {
		v.option(f, c)
		v.callOfKeeper(f, c.Pos())
		// What such code calls is not read. So the caller runs what it hands over, and so does what comes back.
		for i, a := range c.Args {
			if n := sig.Params().Len(); n > 0 {
				t := sig.Params().At(min(i, n-1)).Type()
				src := v.typeOf(a)
				if l, ok := t.Underlying().(*types.Slice); ok && sig.Variadic() && i >= n-1 {
					t = l.Elem()
					if l, ok := src.Underlying().(*types.Slice); ok && c.Ellipsis.IsValid() {
						src = l.Elem()
					}
				}
				v.lib.becomes(t, src, f.Pkg(), a.Pos())
			}
			v.run(a)
			// One that is named here is known already as a function that is named and not called.
			if g := function(v.info, a); signature(v.typeOf(a)) != nil && (g == nil || types.IsInterface(receiverType(g)) || g.Pkg() != nil && g.Pkg().Path() == grpc) {
				v.sites = append(v.sites, &site{info: v.info, by: v.around, fun: v.of(a), at: a.Pos()}) // called there, with arguments that nobody sees
			}
			for _, res := range k.results {
				if res != nil {
					for _, s := range v.of(a) {
						v.add(res, s, a.Pos())
					}
				}
			}
		}
		v.reflects(f, c)
		if s, ok := fun.(*ast.SelectorExpr); ok && f.Name() == "Get" && isType(v.typeOf(s.X), "sync", "Pool") {
			for x := range structOf(named(v.typeOf(s.X))).Fields() {
				if x.Name() == "New" {
					v.uses = append(v.uses, use{v.around, v.variable(x), c.Pos()})
				}
			}
		}
	}
	return k.results
}

// hand passes the arguments of a call to code outside of the repository, with the types that they have here. What that code
// was given in another call can come back from it.
func (v *values) hand(f *types.Func, sig *types.Signature, k *call) {
	who := v.who(f.Pkg())
	if who == "sync" || f.Pkg() != nil && f.Pkg().Path() == "golang.org/x/sync/errgroup" {
		return // it gives back only what the same call gave it, or an interface
	}
	for i, a := range k.args {
		if a != nil && i < sig.Params().Len() {
			t := sig.Params().At(i).Type()
			v.add(v.hub(who, core(t), false), a, k.at)
			if holder(t) {
				v.add(a, v.hub(who, core(t), true), k.at)
			}
		}
	}
	for i, s := range k.results {
		if s != nil {
			v.add(s, v.hub(who, core(sig.Results().At(i).Type()), true), k.at)
		}
	}
}
