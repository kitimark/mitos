package main

import (
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/types/typeutil"
)

// candidate is a type with all of its methods, and with those of a pointer to it.
type candidate struct {
	t   types.Type
	set *types.MethodSet
}

// having gives the types that have a method, by its name. A large repository has thousands of types and of methods, so each
// set of methods is made once.
func (r *reader) having() map[string][]candidate {
	if r.types != nil {
		return r.types
	}
	r.types = map[string][]candidate{}
	seen := typeutil.Map{}
	for _, p := range r.pkgs {
		for _, o := range p.TypesInfo.Defs {
			if t, ok := o.(*types.TypeName); ok && !t.IsAlias() {
				if n, ok := t.Type().(*types.Named); ok && !types.IsInterface(n) {
					r.hasMethods(n)
				}
			}
		}
		// A struct type without a name has the methods of what it embeds: `struct{ Reader; Writer }{r, w}`.
		for _, tv := range p.TypesInfo.Types {
			t := types.Unalias(tv.Type)
			if p, ok := t.(*types.Pointer); ok {
				t = types.Unalias(p.Elem())
			}
			if st, ok := t.(*types.Struct); ok && seen.Set(st, true) == nil {
				for f := range st.Fields() {
					if f.Embedded() {
						r.hasMethods(st)
						break
					}
				}
			}
		}
	}
	return r.types
}

func (r *reader) hasMethods(n types.Type) {
	c := candidate{n, types.NewMethodSet(types.NewPointer(n))}
	for m := range c.set.Methods() {
		id := types.Id(m.Obj().Pkg(), m.Obj().Name())
		r.types[id] = append(r.types[id], c)
	}
}

// implementations links each interface method that the code uses to the methods that it can be.
func (r *reader) implementations(v *values) {
	having := r.having()
	for n := range v.others {
		r.hasMethods(n)
	}
	v.lib.late(func(it *types.Interface, m *types.Func) (all []*types.Func) {
		for _, c := range having[types.Id(m.Pkg(), m.Name())] {
			if impl := method(c.t, c.set, it, m); impl != nil {
				all = append(all, impl.Origin())
			}
		}
		return all
	})
	// One that nobody calls has to change with its interface too.
	for _, p := range r.pkgs {
		if _, inside := r.dirs[p.Types]; !inside {
			continue
		}
		for _, o := range p.TypesInfo.Defs {
			if t, ok := o.(*types.TypeName); ok && !t.IsAlias() {
				if it, ok := t.Type().Underlying().(*types.Interface); ok {
					for m := range it.ExplicitMethods() {
						r.dynamic[m.Origin()] = true
					}
				}
			}
		}
	}
	for name, m := range r.instances {
		it := receiverType(m).Underlying().(*types.Interface)
		r.dynamic[m.Origin()] = true
		r.emit(line{Rel: "can-be", From: r.name(m), To: name, At: r.at(m.Pos())})
		for _, c := range having[types.Id(m.Pkg(), m.Name())] {
			if impl := method(c.t, c.set, it, m); impl != nil {
				r.emit(line{Rel: "can-be", From: name, To: r.name(impl), At: r.at(impl.Pos())})
				if types.IsInterface(receiverType(impl)) {
					r.dynamic[impl.Origin()] = true
				}
			}
		}
	}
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
