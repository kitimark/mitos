package main

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/packages"
)

// A type and a field are names only for a question about direct uses. `uses` leads to them from each declaration that writes the type, builds a value of it or
// selects the field, since these are what an edit of the type is about. A walk has no use for them: nothing runs because of a type alone.
//
// A field stands inside the lines of its type, so who uses the field uses the type too (see `Wired.starts` in Direct.lean). A field that can hold a function
// has no lines here: it leads on to what is put there, and that is no use of the type. For such a one there is a link to the type as well.

type typeUses struct {
	*values
	info   *types.Info
	fields map[*types.Var]*types.TypeName    // the type that each field is declared in
	given  map[*types.TypeParam][]types.Type // what each type parameter is somewhere
}

// structs gives the structs that a type can be: a type parameter is each type that somebody gives it.
func (u typeUses) structs(t types.Type) (all []*types.Struct) {
	if t == nil {
		return nil
	}
	if p, ok := types.Unalias(t).(*types.TypeParam); ok {
		for _, a := range u.given[p] {
			if _, again := types.Unalias(a).(*types.TypeParam); !again {
				all = append(all, u.structs(a)...)
			}
		}
		return all
	}
	if st := structOf(t); st != nil {
		all = append(all, st)
	}
	return all
}

// meetings calls visit for each place where a value goes to where a type is asked for, or is compared with a value of another type.
func (u typeUses) meetings(node ast.Node, visit func(to, from types.Type, at token.Pos)) {
	put := func(to types.Type, e ast.Expr) { visit(to, u.info.TypeOf(e), e.Pos()) }
	// `a, b = f()` and `g(f())`: one expression has several values.
	several := func(e ast.Expr, to func(int) types.Type) {
		if all, ok := u.info.TypeOf(e).(*types.Tuple); ok {
			for i := range all.Len() {
				visit(to(i), all.At(i).Type(), e.Pos())
			}
		}
	}
	var walk func(n ast.Node, results *types.Tuple)
	walk = func(n ast.Node, results *types.Tuple) {
		ast.Inspect(n, func(x ast.Node) bool {
			switch x := x.(type) {
			case *ast.FuncDecl:
				if f, ok := u.info.Defs[x.Name].(*types.Func); ok && x.Body != nil {
					walk(x.Body, f.Signature().Results())
				}
				return false
			case *ast.FuncLit:
				if s, ok := u.info.TypeOf(x).(*types.Signature); ok {
					walk(x.Body, s.Results())
				}
				return false
			case *ast.ReturnStmt:
				if len(x.Results) == results.Len() {
					for i, e := range x.Results {
						put(results.At(i).Type(), e)
					}
				} else if len(x.Results) == 1 {
					several(x.Results[0], func(i int) types.Type { return results.At(i).Type() })
				}
			case *ast.AssignStmt:
				// In `a, b := f()` one of the two can be there already. A new one has the type of its value.
				if len(x.Lhs) == len(x.Rhs) {
					for i, e := range x.Rhs {
						put(u.info.TypeOf(x.Lhs[i]), e)
					}
				} else if len(x.Rhs) == 1 {
					several(x.Rhs[0], func(i int) types.Type { return u.info.TypeOf(x.Lhs[i]) })
				}
			case *ast.RangeStmt:
				if x.Tok == token.ASSIGN {
					key, value := ranged(u.info.TypeOf(x.X))
					for _, to := range []struct {
						to   ast.Expr
						from types.Type
					}{{x.Key, key}, {x.Value, value}} {
						if to.to != nil {
							visit(u.info.TypeOf(to.to), to.from, to.to.Pos())
						}
					}
				}
			case *ast.BinaryExpr:
				if x.Op == token.EQL || x.Op == token.NEQ {
					put(u.info.TypeOf(x.X), x.Y)
				}
			case *ast.SwitchStmt:
				if x.Tag != nil {
					for _, c := range x.Body.List {
						for _, e := range c.(*ast.CaseClause).List {
							put(u.info.TypeOf(x.Tag), e)
						}
					}
				}
			case *ast.ValueSpec:
				if x.Type != nil {
					for _, e := range x.Values {
						put(u.info.TypeOf(x.Type), e)
						several(e, func(int) types.Type { return u.info.TypeOf(x.Type) })
					}
				}
			case *ast.IndexExpr:
				if t := u.info.TypeOf(x.X); t != nil {
					if m, ok := t.Underlying().(*types.Map); ok {
						put(m.Key(), x.Index)
					}
				}
			case *ast.SendStmt:
				if c, ok := u.info.TypeOf(x.Chan).Underlying().(*types.Chan); ok {
					put(c.Elem(), x.Value)
				}
			case *ast.CompositeLit:
				u.elements(x, put)
			case *ast.CallExpr:
				if to, ok := u.info.Types[x.Fun]; ok && to.IsType() && len(x.Args) == 1 {
					put(to.Type, x.Args[0])
				} else if s := signature(u.info.TypeOf(x.Fun)); s != nil {
					asked := func(i int) types.Type {
						switch last := s.Params().Len() - 1; {
						case i < last || i == last && (!s.Variadic() || x.Ellipsis.IsValid()):
							return s.Params().At(i).Type()
						case s.Variadic():
							if l, ok := s.Params().At(last).Type().(*types.Slice); ok {
								return l.Elem()
							}
						}
						return nil
					}
					for i, e := range x.Args {
						put(asked(i), e)
					}
					if len(x.Args) == 1 {
						several(x.Args[0], asked)
					}
				}
			}
			return true
		})
	}
	walk(node, nil)
}

// ranged gives what `for k, v = range` gives, if it is there.
func ranged(t types.Type) (key, value types.Type) {
	if t == nil {
		return
	}
	u := t.Underlying()
	if p, ok := u.(*types.Pointer); ok {
		u = p.Elem().Underlying()
	}
	switch t := u.(type) {
	case *types.Slice:
		return nil, t.Elem()
	case *types.Array:
		return nil, t.Elem()
	case *types.Map:
		return t.Key(), t.Elem()
	case *types.Chan:
		return t.Elem(), nil
	case *types.Signature: // `func(yield func(K, V) bool)`
		if t.Params().Len() == 1 {
			if yield, ok := t.Params().At(0).Type().Underlying().(*types.Signature); ok {
				if n := yield.Params().Len(); n > 0 {
					key = yield.Params().At(0).Type()
					if n > 1 {
						value = yield.Params().At(1).Type()
					}
				}
			}
		}
	}
	return
}

// elements puts each value of a literal into its place.
func (u typeUses) elements(x *ast.CompositeLit, put func(types.Type, ast.Expr)) {
	t := u.info.TypeOf(x)
	if t == nil {
		return
	}
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	for i, e := range x.Elts {
		pair, keyed := e.(*ast.KeyValueExpr)
		value := e
		if keyed {
			value = pair.Value
		}
		switch t := t.Underlying().(type) {
		case *types.Struct:
			if keyed {
				if id, ok := pair.Key.(*ast.Ident); ok && u.info.Uses[id] != nil {
					put(u.info.Uses[id].Type(), value)
				}
			} else if i < t.NumFields() {
				put(t.Field(i).Type(), value)
			}
		case *types.Slice:
			put(t.Elem(), value)
		case *types.Array:
			put(t.Elem(), value)
		case *types.Map:
			put(t.Elem(), value)
			if keyed {
				put(t.Key(), pair.Key)
			}
		}
	}
}

func (v *values) typeUses() {
	if !v.r.withTests {
		return
	}
	u := typeUses{v, nil, map[*types.Var]*types.TypeName{}, map[*types.TypeParam][]types.Type{}}
	for _, p := range v.r.pkgs {
		for id, i := range p.TypesInfo.Instances {
			var params *types.TypeParamList
			switch o := p.TypesInfo.Uses[id].(type) {
			case *types.Func:
				params = o.Origin().Signature().TypeParams()
			case *types.TypeName:
				if n, ok := types.Unalias(o.Type()).(*types.Named); ok {
					params = n.Origin().TypeParams()
				}
			}
			for k := range min(params.Len(), i.TypeArgs.Len()) {
				u.given[params.At(k)] = append(u.given[params.At(k)], i.TypeArgs.At(k))
			}
		}
	}
	// A file is in the package with its tests and in the one without them, and other modules read it too. It says the same each time.
	news := map[*ast.File]bool{}
	inside := func(visit func(*packages.Package, *ast.File, ast.Decl)) {
		for _, p := range v.r.pkgs {
			if _, ok := v.r.dirs[p.Types]; ok {
				u.info = p.TypesInfo
				for _, f := range p.Syntax {
					for _, d := range f.Decls {
						visit(p, f, d)
					}
				}
			}
		}
	}
	for _, p := range v.r.pkgs {
		for _, f := range p.Syntax {
			name := v.r.fset.File(f.FileStart).Name()
			news[f] = !v.r.work.typed[name]
			if len(p.Errors) == 0 {
				v.r.work.typed[name] = true
			}
		}
	}
	inside(func(_ *packages.Package, f *ast.File, d ast.Decl) {
		// The types of each version are its own, so their fields are noted each time.
		if _, inFunction := d.(*ast.FuncDecl); news[f] || !inFunction {
			ast.Inspect(d, func(x ast.Node) bool { return u.declares(x, news[f]) })
		}
	})
	inside(func(p *packages.Package, f *ast.File, d ast.Decl) {
		if !news[f] {
			return
		}
		switch d := d.(type) {
		case *ast.FuncDecl:
			if o := u.info.Defs[d.Name]; o != nil {
				u.in(d, v.r.name(o))
			}
		case *ast.GenDecl:
			for _, s := range d.Specs {
				switch s := s.(type) {
				case *ast.TypeSpec:
					if o, ok := u.info.Defs[s.Name].(*types.TypeName); ok {
						u.in(s, v.r.owner(o))
					}
				case *ast.ValueSpec:
					for i, n := range s.Names {
						from := v.r.name(types.NewVar(n.Pos(), p.Types, n.Name, nil))
						if s.Type != nil {
							u.in(s.Type, from)
							u.meets(s, from)
						}
						if len(s.Values) == len(s.Names) {
							u.in(s.Values[i], from)
						} else if len(s.Values) == 1 {
							u.in(s.Values[0], from)
						}
					}
				}
			}
		}
	})
}

// declares notes a type and its fields, and prints them if they are news.
func (u typeUses) declares(x ast.Node, news bool) bool {
	s, ok := x.(*ast.TypeSpec)
	if !ok {
		return true
	}
	t, ok := u.info.Defs[s.Name].(*types.TypeName)
	if !ok {
		return true
	}
	name := u.r.owner(t)
	if news {
		u.r.standsAt(name, s)
		u.r.forTests(name, s.Pos())
	}
	st, ok := s.Type.(*ast.StructType)
	if !ok {
		return true
	}
	fields, _ := u.info.TypeOf(st).(*types.Struct)
	i := 0
	for _, f := range st.Fields.List {
		for range max(1, len(f.Names)) {
			if fields == nil || i >= fields.NumFields() {
				return true
			}
			o := fields.Field(i)
			i++
			if u.fields[o] = t; news && o.Name() != "_" && !u.holds(o.Type()) {
				u.r.standsAt(name+"."+o.Name(), f)
			}
		}
	}
	return true
}

// ofField says that a declaration uses a field.
func (u typeUses) ofField(from string, o *types.Var, at token.Pos) {
	if t := u.fields[o.Origin()]; t != nil {
		u.r.emit(line{Rel: "uses", From: from, To: u.r.owner(t) + "." + o.Name(), At: u.r.at(at)})
		if u.holds(o.Origin().Type()) {
			u.r.emit(line{Rel: "uses", From: from, To: u.r.owner(t), At: u.r.at(at)})
		}
	}
}

// meets says which fields a declaration uses because a struct goes where another type is asked for: both need the same ones.
func (u typeUses) meets(node ast.Node, by string) {
	u.meetings(node, func(to, from types.Type, at token.Pos) {
		if to == nil || from == nil || types.Identical(to, from) {
			return
		}
		if a, b := u.structs(to), u.structs(from); len(a) > 0 && len(b) > 0 {
			for _, st := range append(a, b...) {
				for f := range st.Fields() {
					u.ofField(by, f, at)
				}
			}
		}
	})
}

// in prints what one declaration uses.
func (u typeUses) in(node ast.Node, from string) {
	use := func(to string, at token.Pos) { u.r.emit(line{Rel: "uses", From: from, To: to, At: u.r.at(at)}) }
	ofType := func(t *types.TypeName, at token.Pos) {
		if t.Pkg() == nil {
			return
		}
		if _, variable := t.Type().(*types.TypeParam); variable {
			return
		}
		if _, inside := u.r.dirs[t.Pkg()]; inside {
			use(u.r.owner(t), at)
		}
	}
	ofField := func(o *types.Var, at token.Pos) { u.ofField(from, o, at) }
	u.meets(node, from)
	ast.Inspect(node, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.Ident:
			switch o := u.info.Uses[x].(type) {
			case *types.TypeName:
				ofType(o, x.Pos())
			case *types.Var:
				if o.IsField() {
					ofField(o, x.Pos())
				}
			}
		case *ast.CompositeLit: // in `[]T{{…}}` nothing names the type
			if t := u.info.TypeOf(x); t != nil && named(t) != nil {
				ofType(named(t).Origin().Obj(), x.Pos())
			}
			// `T{1, 2}` sets each field by its place.
			if len(x.Elts) > 0 {
				if _, keyed := x.Elts[0].(*ast.KeyValueExpr); !keyed {
					for _, st := range u.structs(u.info.TypeOf(x)) {
						for i, e := range x.Elts[:min(len(x.Elts), st.NumFields())] {
							ofField(st.Field(i), e.Pos())
						}
					}
				}
			}
		case *ast.SelectorExpr: // the fields on the way that are only there because a struct is embedded. The last step has its name in the code.
			if s := u.info.Selections[x]; s != nil {
				t := s.Recv()
				for _, i := range s.Index()[:len(s.Index())-1] {
					st := structOf(t)
					if st == nil || i >= st.NumFields() {
						break
					}
					ofField(st.Field(i), x.Sel.Pos())
					t = st.Field(i).Type()
				}
			}
		}
		return true
	})
}
