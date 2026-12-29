package main

import (
	"go/types"
	"maps"
	"slices"
)

// implementations links each interface method that the code uses to the methods that it can be.
func (r *reader) implementations(v *values) {
	// The types that have a method, by its name. A large repository has thousands of types and of methods, so each set
	// of methods is made once.
	type candidate struct {
		t   *types.Named
		set *types.MethodSet
	}
	having := map[string][]candidate{}
	for _, p := range r.pkgs {
		for _, o := range p.TypesInfo.Defs {
			if t, ok := o.(*types.TypeName); ok && !t.IsAlias() {
				if n, ok := t.Type().(*types.Named); ok && !types.IsInterface(n) {
					c := candidate{n, types.NewMethodSet(types.NewPointer(n))}
					for i := range c.set.Len() {
						f := c.set.At(i).Obj()
						having[types.Id(f.Pkg(), f.Name())] = append(having[types.Id(f.Pkg(), f.Name())], c)
					}
				}
			}
		}
	}
	for n := range v.others {
		c := candidate{n, types.NewMethodSet(types.NewPointer(n))}
		for i := range c.set.Len() {
			f := c.set.At(i).Obj()
			having[types.Id(f.Pkg(), f.Name())] = append(having[types.Id(f.Pkg(), f.Name())], c)
		}
	}
	v.lib.late(func(it *types.Interface, m *types.Func) (all []*types.Func) {
		for _, c := range having[types.Id(m.Pkg(), m.Name())] {
			if impl := method(c.t, c.set, it, m); impl != nil {
				all = append(all, impl.Origin())
			}
		}
		return all
	})
	todo := slices.Collect(maps.Keys(r.dynamic))
	for len(todo) > 0 {
		m := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		it, _ := m.Signature().Recv().Type().Underlying().(*types.Interface)
		if it == nil {
			continue
		}
		for _, c := range having[types.Id(m.Pkg(), m.Name())] {
			if impl := method(c.t, c.set, it, m); impl != nil && impl.Origin() != m {
				r.emit(line{Rel: "can-be", From: r.name(m), To: r.name(impl), At: r.at(impl.Pos())})
				v.methods(m, impl)
				v.embedded(c.set.Lookup(m.Pkg(), m.Name()))
				v.impls[m] = append(v.impls[m], impl.Origin())
				r.led[m] = r.led[m] || v.lib.here(impl.Origin())
				// A struct can have the method from an interface that is embedded in it.
				if impl = impl.Origin(); types.IsInterface(impl.Signature().Recv().Type()) && !r.dynamic[impl] {
					r.dynamic[impl] = true
					todo = append(todo, impl)
				}
			}
		}
	}
}
