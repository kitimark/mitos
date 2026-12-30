package main

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"sync"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/types/typeutil"
)

type doorOf struct {
	of         string
	t          types.Type
	open, take bool
}

// tparams gives each type parameter a name that every package agrees on.
type tparams struct {
	mu   sync.Mutex
	name map[*types.TypeParam]string
	done map[*types.Package]bool
}

func (k *tparams) of(p *types.TypeParam) string {
	k.mu.Lock()
	defer k.mu.Unlock()
	if n := k.name[p]; n != "" {
		return n
	}
	pkg := p.Obj().Pkg()
	put := func(l *types.TypeParamList, n string) {
		for i := range l.Len() {
			k.name[l.At(i)] = fmt.Sprintf("%s.%s#%d", pathOf(pkg), n, i)
		}
	}
	if pkg != nil && !k.done[pkg] {
		k.done[pkg] = true
		for _, n := range pkg.Scope().Names() {
			switch o := pkg.Scope().Lookup(n).(type) {
			case *types.Func:
				put(o.Signature().TypeParams(), n)
			case *types.TypeName:
				if t, ok := o.Type().(*types.Named); ok && !o.IsAlias() && t.TypeParams().Len() > 0 {
					put(t.TypeParams(), n)
					for m := range t.Methods() {
						put(m.Signature().RecvTypeParams(), n+"."+m.Name())
					}
				}
			}
		}
	}
	if k.name[p] == "" {
		k.name[p] = "?" + pathOf(pkg) + "." + p.Obj().Name()
	}
	return k.name[p]
}

// rawOut makes the facts of one package.
type rawOut struct {
	f      *Facts
	r      *reader
	v      *values
	tkeys  *tparams
	str    map[string]S
	pos    map[token.Pos]P
	spots  map[*spot]int32
	todo   []*spot
	hubs   map[string]int32
	funcs  map[*types.Func]int32
	ifaces map[string]int32
	types  map[types.Type]int32
	vars   map[*types.Var]S
	keys   typeutil.Map
	ptrs   map[types.Type]types.Type
	hubbed []*types.Func
	asked  map[string]bool
	refs   map[string]bool // declarations of the repository that a term names
}

func (o *rawOut) s(x string) S {
	if i, ok := o.str[x]; ok {
		return i
	}
	i := S(len(o.f.Strs))
	o.str[x] = i
	o.f.Strs = append(o.f.Strs, x)
	return i
}
func (o *rawOut) ss(xs []string) (out []S) {
	for _, x := range xs {
		out = append(out, o.s(x))
	}
	return
}
func (o *rawOut) at(p token.Pos) P {
	if !p.IsValid() {
		return P{-1, 0, 0}
	}
	if q, ok := o.pos[p]; ok {
		return q
	}
	w := o.r.at(p)
	at := o.r.fset.PositionFor(p, false)
	q := P{o.s(w[:strings.LastIndexByte(w, ':')]), int32(at.Line), int32(at.Column)}
	o.pos[p] = q
	return q
}

// term is a type written down so that two are the same one if and only if Go says so.
func (o *rawOut) term(t types.Type) Term {
	many := func(l *types.Tuple) (out []Term) {
		for p := range l.Variables() {
			out = append(out, o.term(p.Type()))
		}
		return
	}
	switch t := types.Unalias(t).(type) {
	case *types.Basic:
		n := t.Name()
		if t.Kind() > 0 && t.Kind() <= types.UnsafePointer {
			n = types.Typ[t.Kind()].Name()
		}
		return Term{'b', n, nil}
	case *types.TypeParam:
		return Term{'p', o.tkeys.of(t), nil}
	case *types.Named:
		var as []Term
		for a := range t.TypeArgs().Types() {
			as = append(as, o.term(a))
		}
		return Term{'n', o.owner(t.Obj()), as}
	case *types.Pointer:
		return Term{'*', "", []Term{o.term(t.Elem())}}
	case *types.Slice:
		return Term{'l', "", []Term{o.term(t.Elem())}}
	case *types.Array:
		return Term{'a', fmt.Sprint(t.Len()), []Term{o.term(t.Elem())}}
	case *types.Chan:
		return Term{'c', fmt.Sprint(t.Dir()), []Term{o.term(t.Elem())}}
	case *types.Map:
		return Term{'m', "", []Term{o.term(t.Key()), o.term(t.Elem())}}
	case *types.Signature:
		return Term{'f', fmt.Sprint(t.Params().Len(), t.Variadic()), append(many(t.Params()), many(t.Results())...)}
	case *types.Struct:
		var n strings.Builder
		var as []Term
		for i := range t.NumFields() {
			f := t.Field(i)
			fmt.Fprintf(&n, "%s %v %q;", f.Id(), f.Embedded(), t.Tag(i))
			as = append(as, o.term(f.Type()))
		}
		return Term{'s', n.String(), as}
	case *types.Interface:
		var n strings.Builder
		var as []Term
		for m := range t.Methods() {
			n.WriteString(m.Id() + ";")
			as = append(as, o.term(m.Type()))
		}
		if !t.IsMethodSet() || t.IsComparable() {
			n.WriteString("+")
			for e := range t.EmbeddedTypes() {
				as = append(as, o.term(e))
			}
		}
		return Term{'i', n.String(), as}
	case *types.Union:
		var as []Term
		n := ""
		for x := range t.Terms() {
			n += fmt.Sprint(x.Tilde())
			as = append(as, o.term(x.Type()))
		}
		return Term{'u', n, as}
	case *types.Tuple:
		return Term{'t', "", many(t)}
	}
	return Term{'?', "", nil}
}

// owner is the import path and the name of a type, with its place if it is not at the top of a file.
func (o *rawOut) owner(t *types.TypeName) string {
	n := pathOf(t.Pkg()) + "." + t.Name()
	if o.refs != nil && t.Pkg() != nil && o.v.read[t.Pkg().Path()] {
		o.refs[n] = true
	}
	if t.Pkg() != nil && t.Parent() != nil && t.Parent() != t.Pkg().Scope() {
		n += "@" + o.r.at(t.Pos())
	}
	return n
}
func (t Term) write(b *strings.Builder) {
	b.WriteByte(t.K)
	b.WriteString(t.N)
	if len(t.A) > 0 {
		b.WriteByte('(')
		for _, a := range t.A {
			a.write(b)
			b.WriteByte(',')
		}
		b.WriteByte(')')
	}
}
func (o *rawOut) key(t types.Type) string {
	if k, ok := o.keys.At(t).(string); ok {
		return k
	}
	var b strings.Builder
	o.term(t).write(&b)
	o.keys.Set(t, b.String())
	return b.String()
}
func (o *rawOut) namedKey(t types.Type) S {
	if n := named(t); n != nil {
		return o.s(o.key(n))
	}
	return 0
}

func (o *rawOut) hub(of string, t types.Type, take bool) int32 {
	k := fmt.Sprint(of, take && open(t), o.key(t))
	if i, ok := o.hubs[k]; ok {
		return i
	}
	i := int32(len(o.f.Hubs))
	o.hubs[k] = i
	o.f.Hubs = append(o.f.Hubs, RHub{o.s(of), o.s(o.key(t)), o.s(o.v.typeName(t)), open(t), take, o.term(t)})
	return i
}

func (o *rawOut) iface(it *types.Interface) int32 {
	k := o.key(it)
	if i, ok := o.ifaces[k]; ok {
		return i
	}
	i := int32(len(o.f.Ifaces))
	o.ifaces[k] = i
	x := RIface{Key: o.s(k), Vague: vague(it), Constraint: !it.IsMethodSet()}
	for m := range it.Methods() {
		x.M = append(x.M, RMeth{o.s(m.Id()), o.s(o.key(m.Type()))})
	}
	o.f.Ifaces = append(o.f.Ifaces, x)
	return i
}

// fn writes down a function with a name, with the places that a call of it fills.
func (o *rawOut) fn(f *types.Func) int32 {
	f = f.Origin()
	if i, ok := o.funcs[f]; ok {
		return i
	}
	i := int32(len(o.f.Funcs))
	o.funcs[f] = i
	o.f.Funcs = append(o.f.Funcs, RFunc{})
	name := o.r.name(f)
	x := RFunc{Name: o.s(name), ID: o.s(f.Id()), Outer: o.v.outer(f), At: o.at(f.Pos()), Iface: -1, Who: o.s(o.v.who(f.Pkg()))}
	if x.At.F >= 0 {
		x.File = x.At.F
	}
	_, x.Own = o.r.bodies[f]
	sig := f.Signature()
	if recv := sig.Recv(); recv != nil {
		x.RecvKey = o.namedKey(recv.Type())
		if n := named(recv.Type()); n != nil {
			x.Generic = n.TypeParams().Len() > 0
		}
		if it, ok := recv.Type().Underlying().(*types.Interface); ok {
			x.Iface = o.iface(it)
		}
		x.Recv = o.param(nil, recv, 0, "V:"+name, "")
	}
	x.NP, x.NR = int32(sig.Params().Len()), int32(sig.Results().Len())
	for i := range sig.Params().Len() {
		p := sig.Params().At(i)
		n := p.Name()
		if n == "" || n == "_" {
			n = fmt.Sprintf("parameter %d", i+1)
		}
		n = name + "(" + n + ")"
		x.Ps = o.param(x.Ps, p, i, "N:"+n, n)
		if x.Generic {
			x.PN = append(x.PN, o.s(n))
		}
	}
	for i := range sig.Results().Len() {
		x.Rs = o.param(x.Rs, sig.Results().At(i), i, fmt.Sprintf("R:%s#%d", name, i), "")
	}
	o.f.Funcs[i] = x
	return i
}
func (o *rawOut) param(to []RParam, p *types.Var, i int, key, name string) []RParam {
	o.vars[p.Origin()] = o.s(key)
	if !o.v.holds(p.Type()) {
		return to
	}
	return append(to, RParam{I: int32(i), Key: o.s(key), Name: o.s(name), Spot: -1, Holder: holder(p.Type()), Core: o.hub("", core(p.Type()), false), At: o.at(p.Pos())})
}

// lit is the same for a function without a name. Its places are only here.
func (o *rawOut) lit(s *spot) int32 {
	x := RFunc{Name: o.s(s.name), Iface: -1, At: P{-1, 0, 0}}
	if s.sig != nil {
		local := func(to []RParam, p *types.Var, i int) []RParam {
			if !o.v.holds(p.Type()) {
				return to
			}
			return append(to, RParam{I: int32(i), Spot: o.spot(o.v.variable(p)), Holder: holder(p.Type()), Core: o.hub("", core(p.Type()), false), At: o.at(p.Pos())})
		}
		x.NP, x.NR = int32(s.sig.Params().Len()), int32(s.sig.Results().Len())
		for i := range s.sig.Params().Len() {
			x.Ps = local(x.Ps, s.sig.Params().At(i), i)
		}
		for i := range s.sig.Results().Len() {
			x.Rs = local(x.Rs, s.sig.Results().At(i), i)
		}
	} else {
		x.NP = -1
	}
	o.f.Funcs = append(o.f.Funcs, x)
	return int32(len(o.f.Funcs) - 1)
}

func (o *rawOut) spot(s *spot) int32 {
	if s == nil {
		return -1
	}
	if i, ok := o.spots[s]; ok {
		return i
	}
	i := int32(len(o.spots))
	o.spots[s] = i
	o.f.Spots = append(o.f.Spots, RSpot{})
	x := RSpot{Name: o.s(s.name), Unknown: o.s(s.unknown), Given: o.s(s.given), Fn: -1, Hub: -1, Written: o.v.written[s], Outside: o.v.outside[s], About: o.ss(o.v.about[s])}
	switch {
	case s.unknown != "":
		x.Kind = 4
	case s.fn != nil:
		x.Kind, x.Fn = 1, o.fn(s.fn)
		if s.expr {
			x.Kind = 2
		}
		x.Key = o.s(fmt.Sprint("F", s.expr, s.name))
	case s.lit != nil:
		x.Kind, x.Fn = 3, o.lit(s)
	case s.hub != nil:
		x.Hub = o.hub(s.hub.of, s.hub.t, s.hub.take)
	case s.v != nil && o.vars[s.v] != 0:
		x.Key = o.vars[s.v]
	case s.name != "":
		x.Key = o.s("N:" + s.name)
	}
	o.f.Spots[i] = x
	return i
}

func (o *rawOut) meths(t types.Type, emb bool) (out []RCandM) {
	set := types.NewMethodSet(t)
	for s := range set.Methods() {
		f := s.Obj().(*types.Func)
		m := RCandM{o.s(f.Id()), o.s(o.key(f.Type())), o.fn(f), -1, -1}
		if emb {
			if p := o.v.promoted(s); p != nil {
				m.Hub, m.Fld = o.spot(o.v.hub("any", p.Type(), false)), o.spot(o.v.variable(p))
			}
		}
		out = append(out, m)
	}
	return
}
func (o *rawOut) cand(t types.Type, who string) {
	n := named(t)
	o.f.Cands = append(o.f.Cands, RCand{o.s(o.key(t)), o.s(who), n != nil && n.TypeParams().Len() > 0, o.meths(types.NewPointer(t), true)})
}

// typ writes down a type whose values become an interface.
func (o *rawOut) typ(t types.Type) int32 {
	if i, ok := o.types[t]; ok {
		return i
	}
	i := int32(len(o.f.Types))
	o.types[t] = i
	o.f.Types = append(o.f.Types, RType{})
	x := RType{Key: o.s(o.key(t)), NamedKey: o.namedKey(t), Iface: -1}
	if it, ok := t.Underlying().(*types.Interface); ok {
		x.Iface = o.iface(it)
	}
	if n := named(t); n != nil && o.v.lib.away(n) && !types.IsInterface(n) {
		x.None = true
	} else {
		x.M = o.meths(t, false)
	}
	for _, p := range o.v.lib.parts(t) {
		x.Parts = append(x.Parts, o.typ(p))
	}
	o.f.Types[i] = x
	return i
}
func (o *rawOut) any(v *values, src types.Type, who string, at token.Pos, unknown, loose bool) {
	o.f.Anys = append(o.f.Anys, RAny{o.ss(v.around), o.typ(src), o.s(who), o.at(at), unknown, loose})
}
func (o *rawOut) give(v *values, src types.Type, who string, at token.Pos) {
	o.f.Gives = append(o.f.Gives, RAny{By: o.ss(v.around), T: o.typ(src), Who: o.s(who), At: o.at(at)})
}
func (o *rawOut) use(v *values, m *types.Func, src types.Type, at token.Pos) {
	o.f.LibUse = append(o.f.LibUse, RLibUse{o.ss(v.around), o.fn(m), o.typ(src), o.at(at)})
}

// instances says which type parameters stand for what. The join finds those that are a function somewhere.
func (o *rawOut) instances(p *packages.Package) {
	var holds func(t types.Type, seen map[types.Type]bool, x *RInst)
	holds = func(t types.Type, seen map[types.Type]bool, x *RInst) {
		if t == nil || seen[t] {
			return
		}
		seen[t] = true
		if p, ok := types.Unalias(t).(*types.TypeParam); ok {
			x.Via = append(x.Via, o.s(o.tkeys.of(p)))
			return
		}
		switch t := t.Underlying().(type) {
		case *types.Signature:
			x.Direct = true
		case *types.Map:
			holds(t.Key(), seen, x)
			holds(t.Elem(), seen, x)
		case interface{ Elem() types.Type }:
			holds(t.Elem(), seen, x)
		}
	}
	put := func(p *types.TypeParam, t types.Type) {
		x := RInst{P: o.s(o.tkeys.of(p))}
		holds(t, map[types.Type]bool{}, &x)
		if x.Direct || len(x.Via) > 0 {
			o.f.Inst = append(o.f.Inst, x)
		}
	}
	seen := map[*types.Named]bool{}
	for id, i := range p.TypesInfo.Instances {
		var params *types.TypeParamList
		if n, ok := types.Unalias(i.Type).(*types.Named); ok {
			n = n.Origin()
			params = n.TypeParams()
			if !seen[n] {
				seen[n] = true
				for m := range n.Methods() {
					for i, p := range slices.Collect(m.Signature().RecvTypeParams().TypeParams()) {
						put(p, params.At(i))
					}
				}
			}
		} else if f, ok := p.TypesInfo.Uses[id].(*types.Func); ok {
			params = f.Origin().Signature().TypeParams()
		}
		for j := range min(params.Len(), i.TypeArgs.Len()) {
			put(params.At(j), i.TypeArgs.At(j))
		}
	}
}
