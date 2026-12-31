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
	fields map[*types.Var]*types.TypeName // the type that each field is declared in
}

func (v *values) typeUses() {
	if !v.r.withTests {
		return
	}
	u := typeUses{v, nil, map[*types.Var]*types.TypeName{}}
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
	ofField := func(o *types.Var, at token.Pos) {
		if t := u.fields[o.Origin()]; t != nil {
			use(u.r.owner(t)+"."+o.Name(), at)
			if u.holds(o.Origin().Type()) {
				use(u.r.owner(t), at)
			}
		}
	}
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
			if st := structOf(u.info.TypeOf(x)); st != nil && len(x.Elts) > 0 {
				if _, keyed := x.Elts[0].(*ast.KeyValueExpr); !keyed {
					for i, e := range x.Elts[:min(len(x.Elts), st.NumFields())] {
						ofField(st.Field(i), e.Pos())
					}
				}
			}
		case *ast.CallExpr: // `T(x)` of another struct needs the same fields in both
			if to, ok := u.info.Types[x.Fun]; ok && to.IsType() && len(x.Args) == 1 {
				from := u.info.TypeOf(x.Args[0])
				if a, b := structOf(from), structOf(to.Type); a != nil && b != nil && !types.Identical(from, to.Type) {
					for _, st := range []*types.Struct{a, b} {
						for f := range st.Fields() {
							ofField(f, x.Pos())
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
