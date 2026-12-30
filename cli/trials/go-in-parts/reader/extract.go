package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"strconv"
	"strings"

	"golang.org/x/tools/go/packages"
)

// world is what a package has to know of the others besides their types: which are read, where they are, and which type
// parameters are a function somewhere.
type world struct {
	root    string
	fset    *token.FileSet
	dirs    pkgDirs
	read    map[string]bool
	modules map[string]string
	full    map[string]bool
	tkeys   *tparams
}

func (w *world) out(name string, pkgs ...*packages.Package) *rawOut {
	o := &rawOut{asked: map[string]bool{}, f: &Facts{Pkg: name}, tkeys: w.tkeys, str: map[string]S{}, pos: map[token.Pos]P{}, spots: map[*spot]int32{}, hubs: map[string]int32{},
		funcs: map[*types.Func]int32{}, ifaces: map[string]int32{}, types: map[types.Type]int32{}, vars: map[*types.Var]S{}, ptrs: map[types.Type]types.Type{}}
	o.s("")
	r := &reader{root: w.root, fset: w.fset, dirs: w.dirs, out: map[link]int{}, dynamic: map[*types.Func]bool{}, bodies: map[*types.Func]body{},
		lits: map[ast.Node]literal{}, kept: map[ast.Node]bool{}, led: map[*types.Func]bool{}, count: map[string]int{}, stored: map[string]bool{}, sent: map[ast.Node][]line{}, pkgs: pkgs, raw: o}
	v := &values{r: r, raw: o, read: w.read, modules: w.modules, full: w.full, vars: map[*types.Var]*spot{},
		names: map[*types.Var]string{}, scanned: map[*types.Package]bool{}, funcs: map[*types.Func]*spot{}, exprs: map[*types.Func]*spot{},
		lits: map[ast.Node]*spot{}, results: map[*ast.CallExpr][]*spot{}, hubs: map[string]*hub{},
		aligned: map[[2]types.Type]bool{}, edges: map[[2]*spot]int{}, outside: map[*spot]bool{}, others: map[*types.Named]bool{},
		made: map[*ast.CompositeLit]*spot{}, params: map[*spot]*spot{}, written: map[*spot]bool{}, unknown: map[ast.Expr]*spot{},
		about: map[*spot][]string{}, told: map[*spot]bool{}, clients: map[ast.Expr]*spot{}, impls: map[*types.Func][]*types.Func{}}
	o.r, o.v = r, v
	return o
}

// instancesOf gives the facts that have to be there before a package can be read.
func (w *world) instancesOf(p *packages.Package) *Facts {
	o := w.out(p.PkgPath, p)
	o.instances(p)
	return o.f
}

func (o *rawOut) lines(ls []line) (out []RLine) {
	for _, l := range ls {
		x := RLine{Rel: o.s(l.Rel), From: o.s(l.From), To: o.s(l.To), Hole: o.s(l.Hole), Name: o.s(l.Name), At: P{-1, 0, 0}}
		if i := strings.LastIndexByte(l.At, ':'); i > 0 {
			n, _ := strconv.Atoi(l.At[i+1:])
			x.At = P{o.s(l.At[:i]), int32(n), 0}
		}
		out = append(out, x)
	}
	return
}

// extract reads one package. Of the others it needs only what they declare.
func (w *world) extract(p *packages.Package) *Facts {
	o := w.out(p.PkgPath, p)
	r, v := o.r, o.v
	r.each(func(p *packages.Package, node ast.Node, ob types.Object) {
		if d, ok := node.(*ast.FuncDecl); ok {
			r.bodies[ob.(*types.Func)] = body{p, d}
		}
	})
	r.each(r.code)
	r.each(r.loops)
	v.lib = newLibrary(v)
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		var sig *types.Signature
		if f, ok := owner.(*types.Func); ok {
			sig = f.Signature()
			for i := range sig.Params().Len() {
				v.param(v.function(f, false), i)
			}
		}
		v.declaration(p.TypesInfo, node, r.name(owner), sig)
	})
	for _, f := range p.Syntax {
		for _, d := range f.Decls {
			if d, ok := d.(*ast.GenDecl); ok && d.Tok == token.VAR {
				for _, s := range d.Specs {
					s := s.(*ast.ValueSpec)
					v.info = p.TypesInfo
					var lhs []ast.Expr
					for i, n := range s.Names {
						lhs = append(lhs, n)
						v.around = []string{r.name(types.NewVar(n.Pos(), p.Types, n.Name, nil))}
						if len(s.Values) == len(s.Names) {
							v.assignment(lhs[i:], s.Values[i:i+1])
						}
					}
					if len(s.Values) != len(s.Names) {
						v.assignment(lhs, s.Values)
					}
				}
			}
		}
	}
	o.candidates(p)
	o.f.Lines = o.lines(r.lines)
	for f := range r.bodies {
		if f.Signature().Recv() == nil {
			o.f.Own = append(o.f.Own, o.s(r.name(f)))
		}
	}
	for l, x := range r.lits {
		r.out, r.lines = map[link]int{}, nil
		r.names(x.pkg, l, x.owner, x.name)
		o.f.Lits = append(o.f.Lits, RLit{o.s(x.name), o.lines(r.lines)})
	}
	for n := range r.stored {
		o.f.Stored = append(o.f.Stored, o.s(n))
	}
	for m := range r.dynamic {
		o.f.Dyn = append(o.f.Dyn, o.fn(m))
	}
	for f := range r.bodies {
		o.fn(f)
	}
	for f := range v.funcs {
		o.fn(f)
	}
	for _, f := range v.raw.hubbed {
		o.fn(f)
	}
	for f := range v.exprs {
		o.fn(f)
	}
	for f := range v.lib.messages {
		o.f.Files = append(o.f.Files, o.s(r.short(f)))
	}
	for e, i := range maps.Clone(v.edges) {
		o.f.Edges = append(o.f.Edges, REdge{o.spot(e[0]), o.spot(e[1]), o.at(e[0].in[i].at)})
	}
	some := func(ss []*spot) (out []int32, any bool) {
		for _, s := range ss {
			out = append(out, o.spot(s))
			any = any || s != nil
		}
		return
	}
	for _, c := range v.given {
		as, a := some(c.args)
		rs, b := some(c.results)
		if !a && !b {
			continue
		}
		x := RCall{By: o.ss(c.by), At: o.at(c.at), Args: as, Results: rs}
		for _, vs := range c.vals {
			s, _ := some(vs)
			x.Vals = append(x.Vals, s)
		}
		x.On, _ = some(c.on)
		o.f.Calls = append(o.f.Calls, x)
	}
	for _, u := range v.uses {
		o.f.Uses = append(o.f.Uses, RUse{o.ss(u.by), o.spot(u.s), o.at(u.at)})
	}
	for _, l := range v.lits {
		o.spot(l)
	}
	for s := range v.outside {
		o.spot(s)
	}
	v.shapes.Iterate(func(t types.Type, _ any) {
		if x := (RShape{Key: o.s(o.key(t))}); o.leaves(t, &x.Fields, 0) {
			o.f.Shapes = append(o.f.Shapes, x)
		}
	})
	for n := range v.others {
		o.cand(n, "")
	}
	// What was written down last can have made more edges.
	for e, i := range v.edges {
		if len(o.f.Edges) < len(v.edges) {
			o.f.Edges = append(o.f.Edges, REdge{o.spot(e[0]), o.spot(e[1]), o.at(e[0].in[i].at)})
		}
	}
	o.instances(p)
	for n := range o.asked {
		o.f.Asked = append(o.f.Asked, o.s(n))
	}
	return o.f
}

func (r *reader) short(file string) string {
	if s, ok := strings.CutPrefix(file, r.root+"/"); ok {
		return s
	}
	if _, after, ok := strings.Cut(file, "/pkg/mod/"); ok {
		return after
	}
	return file
}

// leaves gives the places in a struct type that is written out, in an order that depends only on the type.
func (o *rawOut) leaves(t types.Type, to *[]int32, depth int) bool {
	if depth > 10 {
		return false
	}
	if _, ok := types.Unalias(t).(*types.Named); ok && depth > 0 {
		return false
	}
	switch t := t.Underlying().(type) {
	case *types.Struct:
		for f := range t.Fields() {
			if o.v.holds(f.Type()) {
				*to = append(*to, o.spot(o.v.variable(f)))
			} else {
				o.leaves(f.Type(), to, depth+1)
			}
		}
	case interface{ Elem() types.Type }:
		o.leaves(t.Elem(), to, depth+1)
	}
	return len(*to) > 0
}

func (o *rawOut) candidates(p *packages.Package) {
	for _, d := range p.TypesInfo.Defs {
		if t, ok := d.(*types.TypeName); ok && !t.IsAlias() {
			if n, ok := t.Type().(*types.Named); ok && !types.IsInterface(n) {
				o.cand(n, "")
			}
		}
	}
	seen := map[string]bool{}
	for _, tv := range p.TypesInfo.Types {
		t := types.Unalias(tv.Type)
		if p, ok := t.(*types.Pointer); ok {
			t = types.Unalias(p.Elem())
		}
		if st, ok := t.(*types.Struct); ok && st.NumFields() > 0 {
			for f := range st.Fields() {
				if f.Embedded() && !seen[o.key(st)] {
					seen[o.key(st)] = true
					o.cand(st, "")
					break
				}
			}
		}
	}
}

// outside writes down the interfaces of other code, and its types that take or give functions.
func (w *world) outside(all []*packages.Package) *Facts {
	o := w.out("outside")
	o.v.lib = newLibrary(o.v)
	add := func(who string, it *types.Interface, named, declare bool) {
		if it.NumMethods() > 0 {
			o.f.OutIfaces = append(o.f.OutIfaces, ROut{o.s(who), o.iface(it), named, declare})
		}
	}
	err := types.Universe.Lookup("error").Type()
	add("fmt", err.Underlying().(*types.Interface), true, false)
	unwrap := func(name string, params, results []types.Type) {
		tuple := func(ts []types.Type) *types.Tuple {
			var vs []*types.Var
			for _, t := range ts {
				vs = append(vs, types.NewParam(token.NoPos, nil, "", t))
			}
			return types.NewTuple(vs...)
		}
		m := types.NewFunc(token.NoPos, nil, name, types.NewSignatureType(nil, nil, nil, tuple(params), tuple(results), false))
		add("fmt", types.NewInterfaceType([]*types.Func{m}, []types.Type{err}).Complete(), true, false)
	}
	unwrap("Unwrap", nil, []types.Type{err})
	unwrap("Unwrap", nil, []types.Type{types.NewSlice(err)})
	unwrap("Is", []types.Type{err}, []types.Type{types.Typ[types.Bool]})
	unwrap("As", []types.Type{types.Universe.Lookup("any").Type()}, []types.Type{types.Typ[types.Bool]})
	for _, p := range all {
		if w.read[p.PkgPath] || p.Types == nil {
			continue
		}
		who := o.v.who(p.Types)
		for _, n := range p.Types.Scope().Names() {
			t, ok := p.Types.Scope().Lookup(n).(*types.TypeName)
			if !ok {
				continue
			}
			n, ok := types.Unalias(t.Type()).(*types.Named)
			if !ok {
				continue
			}
			if it, ok := n.Underlying().(*types.Interface); ok {
				add(who, it, n.TypeParams().Len() == 0, !t.IsAlias())
			} else if !t.IsAlias() {
				for m := range types.NewMethodSet(types.NewPointer(n)).Methods() {
					sig := m.Type().(*types.Signature)
					takes := false
					for _, l := range []*types.Tuple{sig.Params(), sig.Results()} {
						for q := range l.Variables() {
							takes = takes || o.v.holds(q.Type())
						}
					}
					if takes {
						c := RCand{o.s(o.key(n)), o.s(who), n.TypeParams().Len() > 0, nil}
						for s := range types.NewMethodSet(types.NewPointer(n)).Methods() {
							c.M = append(c.M, RCandM{o.s(s.Obj().Id()), o.s(o.key(s.Type())), -1, -1, -1})
						}
						o.f.OutTypes = append(o.f.OutTypes, c)
						break
					}
				}
			}
		}
	}
	return o.f
}
