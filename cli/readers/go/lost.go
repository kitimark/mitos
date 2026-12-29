package main

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
)

// A package that does not compile can put functions into places of whole packages, and can call what is there. So a link
// between two whole packages can be missing because of it: it fills a field of one with a function of the other.
//
// What it can touch is in the packages that it imports, maybe through others: each field, variable and result there, and
// each parameter. `lost` is put into all of these, and goes on from there like a function. Each place and each function
// where it arrives gets a hole. What it can lead to is what the broken package names, what is in it, and what is kept
// anywhere.

// lose says that code that does not compile can put something into a place, and can call what is in it.
func (v *values) lose(s *spot) {
	s.strange = true
	v.add(s, v.lost, token.NoPos)
}

// loseParams says that code that does not compile can call a function.
func (v *values) loseParams(f *spot) {
	if f.sig == nil || f.fn != nil && v.outer(f.fn) {
		return
	}
	for i := range f.sig.Params().Len() {
		if v.holds(f.sig.Params().At(i).Type()) {
			v.add(v.param(f, i), v.lost, token.NoPos)
		}
	}
}

// loseAll finds what the broken packages can touch.
func (v *values) loseAll() {
	seen := map[*types.Package]bool{}
	variable := func(o *types.Var) {
		if v.holds(o.Type()) {
			v.lose(v.variable(o))
		}
	}
	signature := func(f *types.Func) {
		if v.outer(f) && !types.IsInterface(receiverType(f)) {
			return // what it is given is in a place of its module
		}
		s := v.function(f, false)
		for i := range s.sig.Params().Len() {
			if v.holds(s.sig.Params().At(i).Type()) {
				v.lose(v.param(s, i))
			}
		}
		for r := range s.sig.Results().Variables() {
			variable(r)
		}
	}
	fits := false
	for _, b := range v.broken {
		fits = fits || v.r.broken[b].types
		all, _ := v.r.reach(b)
		for _, p := range all {
			if p.Types == nil || seen[p.Types] {
				continue
			}
			seen[p.Types] = true
			for _, n := range p.Types.Scope().Names() {
				switch o := p.Types.Scope().Lookup(n).(type) {
				case *types.Var:
					variable(o)
				case *types.Func:
					signature(o)
				case *types.TypeName:
					t, ok := o.Type().(*types.Named)
					if !ok || o.IsAlias() {
						continue
					}
					v.eachField(t.Underlying(), variable)
					for m := range t.Methods() {
						signature(m)
					}
					if it, ok := t.Underlying().(*types.Interface); ok {
						for m := range it.ExplicitMethods() {
							signature(m)
						}
					}
				}
			}
		}
	}
	for m := range v.r.dynamic {
		if fits { // a type of the package can have this method, with other results
			signature(m)
		}
	}
	for _, h := range v.hubs {
		for _, d := range h.all {
			v.lose(d.s)
		}
	}
}

// eachField visits the fields of a struct, and of those that are written inside of it.
func (v *values) eachField(t types.Type, visit func(*types.Var)) {
	switch t := t.(type) {
	case *types.Struct:
		for f := range t.Fields() {
			visit(f)
			v.eachField(f.Type(), visit)
		}
	case interface{ Elem() types.Type }:
		v.eachField(t.Elem(), visit)
	}
}

// lostHoles says where links of functions as values can be missing. `from` has the names where one can start.
func (v *values) lostHoles(from map[string]map[string]bool) {
	r := v.r
	why := r.broken[v.broken[0]].why
	if n := len(v.broken) - 1; n > 0 {
		why = fmt.Sprintf("%s (and %d packages more)", why, n)
	}
	v.lib.lostHoles(why)
	why += ". So a function that is kept somewhere can be missing"
	kept := set{}
	for _, s := range v.places() {
		kept[last(s.name)] = true
	}
	for f := range r.stored {
		kept[last(f)] = true
	}
	for _, l := range r.lits {
		kept[last(l.name)] = true
	}
	for _, s := range v.clients {
		kept[last(s.name)] = true
	}
	var own []string
	for _, p := range v.broken {
		own = append(own, r.folder(p)...)
	}
	mine := r.group("packages that do not compile in "+r.unit, slices.Clone(own), nil)
	outside := []string{"any", "given"}
	to := []string{mine, r.group("functions that are kept in "+r.unit, nil, kept), r.group("places for functions of any code in "+r.unit, outside, nil)}
	for _, p := range v.broken {
		all, known := r.reach(p)
		var under []string
		if known {
			for _, q := range all {
				under = append(under, r.folder(q)...)
			}
		}
		if g := r.group("what "+p.PkgPath+" in "+r.unit+" can keep", under, spelled(p)); g != "" {
			to = append(to, g)
		} else {
			to = []string{""} // it can be anything
			break
		}
	}
	for _, rel := range []string{"uses", "can-be"} {
		starts := []string{mine}
		if rel == "can-be" {
			starts = append(starts, r.group("places for functions of any code in "+r.unit, outside, nil))
		}
		if len(from[rel]) > 0 {
			words, under := set{}, []string{}
			for n := range from[rel] {
				words[last(n)] = true
				under = append(under, folderOf(n))
			}
			starts = append(starts, r.group("where a function can be missing for "+rel+" in "+r.unit, under, words))
		}
		for _, a := range starts {
			for _, b := range to {
				r.emit(line{Rel: rel, FromAmong: a, Among: b, Hole: why})
			}
		}
	}
}
