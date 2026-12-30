package main

import (
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// A value whose type is a type parameter, such as v in `func show[V any](v V) { fmt.Sprint(v) }`, can have methods that only the types show that
// stand for the parameter. So what becomes of such a value is looked at once for each use of the generic code, with the types
// of that use:
//
//   - A type parameter of a function: each place that names the function has its types there, and gets the links. The function `takes`
//     what all of its uses bring, so a question about it finds them, and nobody who comes to it gets those of another caller.
//   - A type parameter of a type: the place that made the value can be anywhere, so the method has the links for every use of the type.
//   - A function without a name can be kept and called by others. It has the links for every use too.

// later is a value that becomes an interface, with a type that is not known yet.
type later struct {
	by      []string
	t, src  types.Type
	giving  *types.Package
	at      token.Pos
	forEach bool // for every use, whoever comes there
}

// instance is a place that names generic code, with the types that stand for its parameters there.
type instance struct {
	of types.Object
	as []types.Type
	by []string // empty for one of a type
	at token.Pos
}

type generics struct {
	owner  map[*types.TypeParam]types.Object // the function or the type that declares it
	at     map[*types.TypeParam]int
	uses   []instance
	closed map[types.Object][][]types.Type // without type parameters
	waits  []later
	seen   map[string]bool
}

// declares notes the type parameters of a function, or of a type and its methods.
func (g *generics) declares(o types.Object) {
	note := func(l *types.TypeParamList) {
		for i := range l.Len() {
			g.owner[l.At(i)], g.at[l.At(i)] = o, i
		}
	}
	switch t := o.(type) {
	case *types.Func:
		note(t.Signature().TypeParams())
	case *types.TypeName:
		if n, ok := t.Type().(*types.Named); ok && n.TypeParams().Len() > 0 && !t.IsAlias() {
			note(n.TypeParams())
			for m := range n.Methods() {
				note(m.Signature().RecvTypeParams())
			}
		}
	}
}

func newGenerics(pkgs []*packages.Package) *generics {
	g := &generics{owner: map[*types.TypeParam]types.Object{}, at: map[*types.TypeParam]int{}, closed: map[types.Object][][]types.Type{}, seen: map[string]bool{}}
	for _, p := range pkgs {
		for _, o := range p.TypesInfo.Defs {
			if o != nil {
				g.declares(o)
			}
		}
	}
	for _, p := range pkgs {
		for id, i := range p.TypesInfo.Instances {
			if t, ok := p.TypesInfo.Uses[id].(*types.TypeName); ok {
				g.uses = append(g.uses, instance{of: t, as: slices.Collect(i.TypeArgs.Types()), at: id.Pos()})
			}
		}
	}
	return g
}

// free gives what declares the type parameters in these types. It is false if one of them is not known.
func (g *generics) free(ts ...types.Type) (all []types.Object, known bool) {
	known = true
	for _, t := range ts {
		substitute(t, func(p *types.TypeParam) types.Type {
			if o := g.owner[p]; o == nil {
				known = false
			} else if !slices.Contains(all, o) {
				all = append(all, o)
			}
			return nil
		})
	}
	return all, known
}

// with puts the types of one use in the place of the parameters of o.
func (g *generics) with(o types.Object, as []types.Type, t types.Type) types.Type {
	return substitute(t, func(p *types.TypeParam) types.Type {
		if g.owner[p] == o && g.at[p] < len(as) {
			return as[g.at[p]]
		}
		return nil
	})
}

// close finds each list of types without parameters that stands for those of a function or a type, also through other generic code.
func (g *generics) close() {
	seen := map[types.Object]map[string]bool{}
	for news := true; news; {
		news = false
		for _, u := range g.uses {
			all := [][]types.Type{u.as}
			owners, known := g.free(u.as...)
			if !known {
				continue
			}
			for _, o := range owners {
				var next [][]types.Type
				for _, as := range all {
					for _, c := range g.closed[o] {
						bs := make([]types.Type, len(as))
						for i, a := range as {
							bs[i] = g.with(o, c, a)
						}
						next = append(next, bs)
					}
				}
				all = next
			}
			for _, as := range all {
				key := typesKey(as...)
				if seen[u.of] == nil {
					seen[u.of] = map[string]bool{}
				}
				if !seen[u.of][key] {
					seen[u.of][key], news = true, true
					g.closed[u.of] = append(g.closed[u.of], as)
				}
			}
		}
	}
}

func typesKey(ts ...types.Type) string {
	var s strings.Builder
	for _, t := range ts {
		s.WriteString(types.TypeString(t, nil))
		s.WriteByte('\n')
	}
	return s.String()
}

// instance reads a place that names generic code with types for its parameters. Code outside of the repository calls the methods that a
// constraint has.
func (v *values) instance(o types.Object, as *types.TypeList, at token.Pos) {
	var params *types.TypeParamList
	switch o := o.(type) {
	case *types.Func:
		if !v.outer(o) {
			g := v.lib.generics
			g.uses = append(g.uses, instance{o.Origin(), slices.Collect(as.Types()), v.around, at})
			return
		}
		if isFunc(o, "reflect", "TypeFor") && as.Len() == 1 { // as with `reflect.TypeOf(x)`
			v.lib.becomes(types.Universe.Lookup("any").Type(), as.At(0), o.Pkg(), at)
		}
		params = o.Origin().Signature().TypeParams()
	case *types.TypeName:
		if n, ok := o.Type().(*types.Named); ok && v.lib.away(n) {
			params = n.TypeParams()
		}
	}
	for i := range min(params.Len(), as.Len()) {
		if c := params.At(i).Constraint(); c.Underlying().(*types.Interface).NumMethods() > 0 {
			v.lib.becomes(c, as.At(i), o.Pkg(), at)
		}
	}
}

// settle looks at each value that waits, once for each use.
func (l *library) settle() {
	g := l.generics
	g.close()
	named := map[types.Object][]instance{}
	for _, u := range g.uses {
		if len(u.by) > 0 {
			named[u.of] = append(named[u.of], u)
		}
	}
	for len(g.waits) > 0 {
		w := g.waits[len(g.waits)-1]
		g.waits = g.waits[:len(g.waits)-1]
		owners, known := g.free(w.src, w.t)
		if !known || len(owners) == 0 {
			continue
		}
		// Those of a type first, since then only those of the function are left.
		o := owners[0]
		for _, x := range owners {
			if _, ok := x.(*types.TypeName); ok {
				o = x
			}
		}
		again := func(as []types.Type, by []string, at token.Pos, forEach, takes bool) {
			l.v.around, l.forEach, l.takes = by, forEach, takes
			l.becomes(g.with(o, as, w.t), g.with(o, as, w.src), w.giving, at)
			l.forEach, l.takes = false, false
		}
		if _, ok := o.(*types.TypeName); ok || w.forEach {
			for _, as := range g.closed[o] {
				again(as, w.by, w.at, w.forEach, false)
			}
			continue
		}
		for _, as := range g.closed[o] {
			again(as, w.by[:1], w.at, true, true)
			if len(w.by) > 1 {
				again(as, w.by[1:], w.at, true, false)
			}
		}
		for _, u := range named[o] {
			again(u.as, u.by, u.at, false, false)
		}
	}
}

// wait says that the type of a value is not known yet.
func (l *library) wait(t, src types.Type, giving *types.Package, at token.Pos) {
	w := later{l.v.around, t, src, giving, at, l.forEach}
	who := ""
	if giving != nil {
		who = giving.Path()
	}
	key := strings.Join(w.by, " ") + "\n" + who + "\n" + typesKey(t, src)
	if l.forEach {
		key += "each"
	}
	if g := l.generics; !g.seen[key] {
		g.seen[key] = true
		g.waits = append(g.waits, w)
	}
}

// substitute gives a type with other types in the place of its type parameters. Where `by` gives nil, the parameter stays. A struct, a signature
// and an interface that are written out stay as they are.
func substitute(t types.Type, by func(*types.TypeParam) types.Type) types.Type {
	var in func(types.Type) types.Type
	in = func(t types.Type) types.Type {
		switch t := types.Unalias(t).(type) {
		case *types.TypeParam:
			if x := by(t); x != nil {
				return x
			}
		case *types.Pointer:
			if e := in(t.Elem()); e != t.Elem() {
				return types.NewPointer(e)
			}
		case *types.Slice:
			if e := in(t.Elem()); e != t.Elem() {
				return types.NewSlice(e)
			}
		case *types.Array:
			if e := in(t.Elem()); e != t.Elem() {
				return types.NewArray(e, t.Len())
			}
		case *types.Chan:
			if e := in(t.Elem()); e != t.Elem() {
				return types.NewChan(t.Dir(), e)
			}
		case *types.Map:
			if k, e := in(t.Key()), in(t.Elem()); k != t.Key() || e != t.Elem() {
				return types.NewMap(k, e)
			}
		case *types.Named:
			as, news := []types.Type{}, false
			for a := range t.TypeArgs().Types() {
				b := in(a)
				news = news || a != b
				as = append(as, b)
			}
			if news {
				if n, err := types.Instantiate(nil, t.Origin(), as, false); err == nil {
					return n
				}
			}
		}
		return t
	}
	return in(t)
}
