package main

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// The accountant for one kind of place in Go: a value goes to code that is not read. It is apart from `library.go`. It asks what the
// value can hold, and each method in it that the links do not reach is owed. The rules may know better, and then nothing is owed.
//
//	library  methods that an interface of any loaded package outside can ask for
//	reflect  the other exported methods, which only reflect can call
//	any      nothing is known of the value but that it is an interface
//	later    a function or a type that code outside keeps, and another call into the same package can run
//	init     what Go runs before main
//	form     a function without a body
type owed struct {
	kind, from string
	to         []*types.Func
	names      []string
	at         token.Pos
	pkg        types.Object
	group      string
}

func (r *reader) account() {
	var all []owed
	outside := map[string][]*types.Interface{} // interfaces of code outside, also those without a name, by each of their methods
	seen := map[types.Type]bool{}
	add := func(t types.Type) {
		it, ok := t.Underlying().(*types.Interface)
		if !ok || seen[it] {
			return
		}
		seen[it] = true
		for m := range it.Methods() {
			outside[m.Name()] = append(outside[m.Name()], it)
		}
	}
	add(types.Universe.Lookup("error").Type())
	for _, p := range r.all {
		if _, ok := r.dirs[p.Types]; ok || p.Types == nil {
			continue
		}
		for _, n := range p.Types.Scope().Names() {
			if t, ok := p.Types.Scope().Lookup(n).(*types.TypeName); ok {
				if n, ok := types.Unalias(t.Type()).(*types.Named); !ok || n.TypeParams().Len() == 0 {
					add(t.Type())
				}
			}
		}
	}
	for _, t := range unnamed {
		add(t)
	}
	asks := func(t types.Type, name string) bool {
		return slices.ContainsFunc(outside[name], func(it *types.Interface) bool { return types.Implements(t, it) })
	}
	inside := func(p *types.Package) bool { _, ok := r.dirs[p]; return ok }
	// The types that each type parameter was made with, by its function.
	made := map[*types.TypeParam][]types.Type{}
	for _, p := range r.pkgs {
		for id, inst := range p.TypesInfo.Instances {
			f, ok := p.TypesInfo.Uses[id].(*types.Func)
			if !ok {
				continue
			}
			ps := f.Origin().Signature().TypeParams()
			for i := range ps.Len() {
				made[ps.At(i)] = append(made[ps.At(i)], inst.TypeArgs.At(i))
			}
		}
	}
	memo := map[types.Type][2][]*types.Func{}
	// holds gives the methods of the repository in a value, and whether it can be anything.
	holds := func(t types.Type) (ask, only []*types.Func, any bool) {
		seen := map[types.Type]bool{}
		out := [2]map[*types.Func]bool{{}, {}}
		var walk func(t types.Type, depth int)
		walk = func(t types.Type, depth int) {
			t = types.Unalias(t)
			if t == nil || depth == 0 || seen[t] {
				return
			}
			seen[t] = true
			if tp, ok := t.(*types.TypeParam); ok {
				for _, x := range made[tp] {
					walk(x, depth)
				}
				return
			}
			if it, ok := t.Underlying().(*types.Interface); ok {
				if depth == 4 && it.NumMethods() == 0 {
					any = true
				}
				return
			}
			if n := named(t); n != nil && n.Obj().Pkg() != nil && inside(n.Obj().Pkg()) {
				// What can be addressed has the methods of the pointer too, and a library can always make that.
				ptr := t
				if _, ok := t.(*types.Pointer); !ok {
					ptr = types.NewPointer(t)
				}
				if _, ok := memo[t]; !ok {
					var m [2][]*types.Func
					for s := range types.NewMethodSet(ptr).Methods() {
						if f, ok := s.Obj().(*types.Func); ok && inside(f.Pkg()) {
							if o := f.Origin(); asks(ptr, f.Name()) {
								m[0] = append(m[0], o)
							} else if f.Exported() {
								m[1] = append(m[1], o)
							}
						}
					}
					memo[t] = m
				}
				for i := range 2 {
					for _, f := range memo[t][i] {
						out[i][f] = true
					}
				}
			}
			switch u := t.Underlying().(type) {
			case *types.Struct:
				for f := range u.Fields() {
					if f.Exported() || f.Embedded() {
						walk(f.Type(), depth-1)
					}
				}
			case *types.Map:
				walk(u.Key(), depth-1)
				walk(u.Elem(), depth-1)
			case interface{ Elem() types.Type }:
				walk(u.Elem(), depth)
			}
		}
		walk(t, 4)
		for f := range out[0] {
			ask = append(ask, f)
		}
		for f := range out[1] {
			only = append(only, f)
		}
		return
	}
	// What the code of a type, or a function of a package, keeps can run in another call of it.
	kept := map[types.Object]*owed{}
	keeper := func(f *types.Func) types.Object {
		if recv := f.Signature().Recv(); recv != nil {
			if n := named(recv.Type()); n != nil {
				return n.Obj()
			}
		}
		return types.NewPkgName(0, nil, f.Pkg().Path(), f.Pkg())
	}
	pkgs := map[string]types.Object{}
	keep := func(f *types.Func) types.Object {
		k := keeper(f)
		if p, ok := k.(*types.PkgName); ok {
			if pkgs[p.Name()] == nil {
				pkgs[p.Name()] = p
			}
			return pkgs[p.Name()]
		}
		return k
	}
	type run struct {
		from string
		pkg  types.Object
		at   token.Pos
	}
	var runs []run
	inits := map[*types.Package][]string{}
	r.each(func(p *packages.Package, node ast.Node, o types.Object) {
		from := r.name(o)
		if d, ok := node.(*ast.FuncDecl); ok {
			if d.Name.Name == "init" && d.Recv == nil {
				inits[p.Types] = append(inits[p.Types], from)
			}
			if d.Body == nil {
				all = append(all, owed{kind: "form", from: from, names: []string{""}, at: d.Pos()})
				return
			}
		} else {
			inits[p.Types] = append(inits[p.Types], from)
		}
		if !inside(p.Types) {
			return
		}
		info := p.TypesInfo
		// A function without a name can have one of its own by now.
		var around []string
		froms := func() []string { return append(slices.Clone(around), from) }
		var visit func(n ast.Node)
		visit = func(n ast.Node) {
			ast.Inspect(n, func(x ast.Node) bool {
				if l, ok := x.(*ast.FuncLit); ok && x != n {
					if name := r.lits[l].name; name != "" && name != from {
						around = append(around, name)
						visit(l)
						around = around[:len(around)-1]
						return false
					}
				}
				// A value goes into a field of a type that is declared outside: its code can run it in each call of its methods.
				field := func(t types.Type, v ast.Expr) {
					n := named(t)
					if n == nil || n.Obj().Pkg() == nil || inside(n.Obj().Pkg()) {
						return
					}
					ask, _, _ := holds(info.TypeOf(v))
					k := kept[n.Origin().Obj()]
					if k == nil {
						k = &owed{kind: "later"}
						kept[n.Origin().Obj()] = k
					}
					k.to = append(k.to, ask...)
					if l, ok := ast.Unparen(v).(*ast.FuncLit); ok && r.lits[l].name != "" {
						k.names = append(k.names, r.lits[l].name)
					} else if g := function(info, v); g != nil && g.Pkg() != nil && inside(g.Pkg()) {
						k.to = append(k.to, g.Origin())
					}
				}
				switch x := x.(type) {
				case *ast.CompositeLit:
					for _, e := range x.Elts {
						if kv, ok := e.(*ast.KeyValueExpr); ok {
							field(info.TypeOf(x), kv.Value)
						}
					}
				case *ast.AssignStmt:
					for i, l := range x.Lhs {
						if s, ok := ast.Unparen(l).(*ast.SelectorExpr); ok && len(x.Rhs) == len(x.Lhs) && info.Selections[s] != nil {
							field(info.TypeOf(s.X), x.Rhs[i])
						}
					}
				}
				c, ok := x.(*ast.CallExpr)
				if !ok || info.Types[c.Fun].IsType() || info.Types[c.Fun].IsBuiltin() {
					return true
				}
				sig, _ := info.TypeOf(c.Fun).Underlying().(*types.Signature)
				f := function(info, c.Fun)
				if sig == nil || f == nil || f.Pkg() == nil || inside(f.Pkg()) {
					return true
				}
				for _, by := range froms() {
					runs = append(runs, run{by, keep(f), c.Pos()})
				}
				args := slices.Clone(c.Args)
				// The receiver is not given: a method that an embedded field brings never sees the value around that field.
				for _, a := range args {
					t := info.TypeOf(a)
					if t == nil {
						continue
					}
					ask, only, any := holds(t)
					for _, by := range froms() {
						all = append(all, owed{kind: "library", from: by, to: ask, at: a.Pos()}, owed{kind: "reflect", from: by, to: only, at: a.Pos()})
						if any && !info.Types[a].IsNil() {
							all = append(all, owed{kind: "any", from: by, at: a.Pos()})
						}
					}
					k := kept[keep(f)]
					if k == nil {
						k = &owed{kind: "later"}
						kept[keep(f)] = k
					}
					if n := named(t); n != nil { // a slog.Handler in slog.New, a driver in sql.Register
						k.to = append(k.to, ask...)
					}
					if l, ok := ast.Unparen(a).(*ast.FuncLit); ok && r.lits[l].name != "" {
						k.names = append(k.names, r.lits[l].name)
					} else if g := function(info, a); g != nil && g.Pkg() != nil && inside(g.Pkg()) {
						k.to = append(k.to, g.Origin())
					}
				}
				return true
			})
		}
		visit(node)
	})
	for _, c := range runs {
		if k := kept[c.pkg]; k != nil && len(k.to)+len(k.names) > 0 {
			all = append(all, owed{kind: "later", from: c.from, to: k.to, names: k.names, at: c.at, pkg: c.pkg})
		}
	}
	for _, p := range r.pkgs {
		if p.Name != "main" || !inside(p.Types) {
			continue
		}
		var names []string
		packages.Visit([]*packages.Package{p}, nil, func(q *packages.Package) { names = append(names, inits[q.Types]...) })
		if m, ok := p.Types.Scope().Lookup("main").(*types.Func); ok && len(names) > 0 {
			all = append(all, owed{kind: "init", from: r.name(m), names: names, at: m.Pos()})
		}
	}
	var askable []string
	for f := range r.bodies {
		if f.Signature().Recv() != nil && outside[f.Name()] != nil && inside(f.Pkg()) {
			askable = append(askable, r.name(f))
		}
	}
	slices.Sort(askable)
	r.settle(all, slices.Compact(askable))
}

// settle makes a hole of each way that is owed and that no link gives.
func (r *reader) settle(all []owed, askable []string) {
	asked := ""
	next, listed := map[string][]string{}, map[string]bool{}
	for _, l := range r.lines {
		if l.Name != "" {
			listed[l.Name] = true
		}
		if (l.Rel == "uses" || l.Rel == "can-be") && l.To != "" && l.Hole == "" && l.From != "" {
			next[l.From] = append(next[l.From], l.To)
		}
	}
	slices.SortStableFunc(all, func(a, b owed) int { return cmp.Compare(a.from, b.from) })
	var has map[string]bool
	shared := map[types.Object]string{}
	last, groups := "", map[string]string{}
	said := map[string]bool{}
	for _, o := range all {
		if !listed[o.from] || os.Getenv("KINDS") != "" && !slices.Contains(strings.Split(os.Getenv("KINDS"), ","), o.kind) {
			continue
		}
		if o.from != last {
			last, has, said = o.from, map[string]bool{o.from: true}, map[string]bool{}
			for todo := []string{o.from}; len(todo) > 0; {
				n := todo[len(todo)-1]
				todo = todo[:len(todo)-1]
				for _, m := range next[n] {
					if !has[m] {
						has[m] = true
						todo = append(todo, m)
					}
				}
			}
		}
		why := fmt.Sprintf("account %s: %s", o.kind, r.at(o.at))
		if o.kind == "any" { // only what some interface outside can ask for
			if !said[o.kind] {
				said[o.kind] = true
				if asked == "" {
					asked = "account " + r.unit + " methods that code outside can ask for"
					r.lines = append(r.lines, line{Group: asked, Names: askable})
				}
				r.emit(line{Rel: "uses", From: o.from, Among: asked, Hole: why})
			}
			continue
		}
		if o.kind == "form" {
			if !said[o.kind] {
				said[o.kind] = true
				r.emit(line{Rel: "uses", From: o.from, Among: "", Hole: why})
			}
			continue
		}
		var missing []string
		for _, f := range o.to {
			if n := r.name(f); !has[n] {
				missing = append(missing, n)
			}
		}
		for _, n := range o.names {
			for !listed[n] && strings.Contains(n, ".func") { // it is a part of the code around it
				n = n[:strings.LastIndex(n, ".func")]
			}
			if !has[n] && listed[n] {
				missing = append(missing, n)
			}
		}
		slices.Sort(missing)
		missing = slices.Compact(missing)
		if len(missing) == 0 {
			continue
		}
		key := strings.Join(missing, "\n")
		if said[o.kind+key] {
			continue
		}
		said[o.kind+key] = true
		if o.kind == "later" && len(missing) > 1 { // one group for all calls of it
			if o.group = shared[o.pkg]; o.group == "" {
				o.group = fmt.Sprintf("account %s later %d", r.unit, len(shared))
				shared[o.pkg] = o.group
				var every []string
				for _, f := range o.to {
					every = append(every, r.name(f))
				}
				for _, n := range o.names {
					if listed[n] {
						every = append(every, n)
					}
				}
				slices.Sort(every)
				r.lines = append(r.lines, line{Group: o.group, Names: slices.Compact(every)})
			}
			if !said[o.group] {
				said[o.group] = true
				r.emit(line{Rel: "uses", From: o.from, Among: o.group, Hole: why})
			}
			continue
		}
		if len(missing) == 1 {
			r.hole("uses", o.from, missing[0], why)
			continue
		}
		if groups[key] == "" {
			groups[key] = fmt.Sprintf("account %s %d", r.unit, len(groups))
			r.lines = append(r.lines, line{Group: groups[key], Names: missing})
		}
		r.emit(line{Rel: "uses", From: o.from, Among: groups[key], Hole: why})
	}
}

// unnamed are the interfaces without a name in code outside, such as `x.(interface{ Timeout() bool })`. They are read before the reader
// forgets that code.
var unnamed []types.Type

func (r *reader) unnamed() {
	unnamed = nil
	for _, p := range r.all {
		if _, ok := r.dirs[p.Types]; ok || p.TypesInfo == nil {
			continue
		}
		for e, tv := range p.TypesInfo.Types {
			if _, ok := e.(*ast.InterfaceType); ok {
				unnamed = append(unnamed, tv.Type)
			}
		}
	}
}
