package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"path"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// What the source declares, and which declaration names which other one. The names that a person types are in readers/README.md.

// testUnit is the name of the unit with the tests of a package, those inside of it and those of `p_test`.
const testUnit = " [test]"

type declarer struct {
	r    *reader
	p    *packages.Package
	unit *Unit
	test bool
	done map[Ref]bool
	out  map[Name]bool // of libraries
	// the struct that declares a field
	fields map[*types.Var]*types.TypeName
	seen   map[*types.Package]bool
}

// form is the signature of a method with the whole name of each type. `?` is a type parameter.
func form(f *types.Func) string {
	s := f.Signature()
	in := func(t *types.Tuple) string {
		var out []string
		for v := range t.Variables() {
			if open(v.Type()) {
				out = append(out, "?")
			} else {
				out = append(out, types.TypeString(v.Type(), nil))
			}
		}
		return "(" + strings.Join(out, ", ") + ")"
	}
	more := ""
	if s.Variadic() {
		more = "..."
	}
	return in(s.Params()) + more + in(s.Results())
}

// methods says what a type has, or what an interface asks for. Which types fit is decided in Ir/Fits.lean, since the two can be in packages that know nothing
// of each other. The place of the reference has the signature.
func (d *declarer) methods(of Name, t types.Type) {
	how, all := "has", t
	if types.IsInterface(t) {
		how = "asks"
	} else {
		all = types.NewPointer(t)
	}
	ms := types.NewMethodSet(all)
	for i := range ms.Len() {
		f := ms.At(i).Obj().(*types.Func)
		if how == "has" && types.IsInterface(f.Signature().Recv().Type()) {
			continue // the method of a field. The interface itself leads on
		}
		n, ok := d.r.instance(f)
		if !ok {
			n = d.name(f)
		}
		if r := (Ref{of, n, how, form(f)}); n.Text != "" && !d.done[r] {
			d.done[r] = true
			d.unit.Refs = append(d.unit.Refs, r)
		}
	}
}

// declare fills `decls` and `refs`. With tests it takes only what the files of the tests have: the package has the rest.
func (r *reader) declare(p *packages.Package, u *Unit, test bool) {
	d := &declarer{r: r, p: p, unit: u, test: test, done: map[Ref]bool{}, out: map[Name]bool{}, fields: map[*types.Var]*types.TypeName{}, seen: map[*types.Package]bool{}}
	for _, o := range p.TypesInfo.Defs {
		if t, ok := o.(*types.TypeName); ok {
			d.fieldsOf(t)
		}
	}
	for _, f := range p.Syntax {
		name := p.Fset.File(f.FileStart).Name()
		if strings.HasSuffix(name, "_test.go") != test {
			continue
		}
		inits := 0
		for _, x := range f.Decls {
			d.top(x, &inits)
		}
	}
}

func (d *declarer) fieldsOf(t *types.TypeName) {
	if t.IsAlias() {
		return
	}
	if s := structOf(t.Type()); s != nil {
		for f := range s.Fields() {
			// `type A B` gives A the fields of B. They belong to the type around them.
			if old := d.fields[f]; f.Pkg() == t.Pkg() && t.Pos() <= f.Pos() && (old == nil || old.Pos() < t.Pos()) {
				d.fields[f] = t
			}
		}
	}
}

// owner gives the type that declares a field. A struct without a name has none.
func (d *declarer) owner(f *types.Var) *types.TypeName {
	if p := f.Pkg(); p != nil && p != d.p.Types && !d.seen[p] {
		d.seen[p] = true
		for _, n := range p.Scope().Names() {
			if t, ok := p.Scope().Lookup(n).(*types.TypeName); ok {
				d.fieldsOf(t)
			}
		}
	}
	return d.fields[f.Origin()]
}

// name is the name of an object in the core, or none if it has no name for a person.
func (d *declarer) name(o types.Object) (n Name) {
	if f, ok := o.(*types.Func); ok && o.Pkg() == nil { // of `error`
		return funcName(f)
	}
	if o == nil || o.Pkg() == nil {
		return
	}
	p := o.Pkg().Path()
	switch o := o.(type) {
	case *types.Func:
		n = funcName(o)
	case *types.Var:
		if o.IsField() {
			if t := d.owner(o); t != nil {
				n = Name{p, o.Name(), typeName(t.Type()) + "." + o.Name()}
			}
		} else if o.Parent() == o.Pkg().Scope() {
			n = Name{p, o.Name(), p + "." + o.Name()}
		}
	case *types.Const:
		if o.Parent() == o.Pkg().Scope() {
			n = Name{p, o.Name(), p + "." + o.Name()}
		}
	case *types.TypeName:
		if _, variable := o.Type().(*types.TypeParam); !variable {
			n = Name{p, o.Name(), typeName(o.Type())}
			if o.IsAlias() {
				n.Text = p + "." + o.Name()
			}
		}
	}
	if strings.HasSuffix(d.p.Fset.Position(o.Pos()).Filename, "_test.go") {
		n.Unit = d.r.testOf(n.Unit)
	}
	return
}

func (r *reader) testOf(pkg string) string {
	if r.units[pkg+testUnit] == nil {
		pkg = strings.TrimSuffix(pkg, "_test")
	}
	return pkg + testUnit
}

// shown is what a person types: the folder of the package from the root, the type and the name.
func (d *declarer) shown(o types.Object) string {
	if o.Pkg() == nil {
		if f, ok := o.(*types.Func); ok {
			return "error." + f.Name()
		}
		return o.Name()
	}
	pkg := d.r.folder(o.Pkg().Path()) + "."
	if v, ok := o.(*types.Var); ok && v.IsField() {
		return d.shown(d.owner(v)) + "." + v.Name()
	}
	if f, ok := o.(*types.Func); ok && f.Signature().Recv() != nil {
		if n := named(f.Signature().Recv().Type()); n != nil {
			return d.shown(n.Obj()) + "." + f.Name()
		}
		return pkg + "interface@" + d.at(f.Pos()) + "." + f.Name()
	}
	if t, ok := o.(*types.TypeName); ok && t.Parent() != t.Pkg().Scope() {
		return pkg + o.Name() + "@" + d.at(o.Pos()) // two functions can declare types with one name
	}
	return pkg + o.Name()
}

// folder of a package from the root. Code from outside has its path.
func (r *reader) folder(pkg string) string {
	if f, ok := r.folders[pkg]; ok {
		return f
	}
	if p, ok := strings.CutSuffix(pkg, "_test"); ok && r.folders[p] != "" {
		return r.folders[p] + "_test"
	}
	return pkg
}

func (r *reader) folderOf(p *packages.Package) string {
	if len(p.CompiledGoFiles)+len(p.GoFiles) == 0 {
		return p.PkgPath
	}
	f := append(p.GoFiles, p.CompiledGoFiles...)[0]
	s, err := filepath.Rel(r.root, filepath.Dir(f))
	if s = filepath.ToSlash(s); err != nil || strings.HasPrefix(s, "..") || p.Module != nil && !p.Module.Main && p.Module.Replace == nil {
		return p.PkgPath
	}
	if s == "." {
		return path.Base(p.PkgPath)
	}
	return s
}

func (d *declarer) at(p token.Pos) string {
	q := d.p.Fset.Position(p)
	return fmt.Sprintf("%s:%d", d.r.rel(q.Filename), q.Line)
}

// outside says whether a package of somebody else can name it.
func (d *declarer) outside(o types.Object) bool {
	if !o.Exported() || o.Pkg() == nil || o.Pkg().Name() == "main" || slices.Contains(strings.Split(o.Pkg().Path(), "/"), "internal") {
		return false
	}
	if f, ok := o.(*types.Func); ok && f.Signature().Recv() != nil {
		n := named(f.Signature().Recv().Type())
		return n == nil || n.Obj().Exported()
	}
	return true
}

func (d *declarer) decl(o types.Object, node ast.Node, kind string) Name {
	n := d.name(o)
	if n.Text == "" || o.Name() == "_" {
		return n
	}
	a, b := d.p.Fset.Position(node.Pos()), d.p.Fset.Position(node.End())
	d.unit.Decls = append(d.unit.Decls, Decl{Name: n, Shown: d.shown(o), File: d.r.rel(a.Filename), First: a.Line, Last: b.Line, Kind: kind, Test: d.test, Outside: !d.test && d.outside(o)})
	return n
}

// top reads one declaration of a file.
func (d *declarer) top(x ast.Decl, inits *int) {
	info := d.p.TypesInfo
	switch x := x.(type) {
	case *ast.FuncDecl:
		f, ok := info.Defs[x.Name].(*types.Func)
		if !ok {
			return
		}
		kind := "func"
		if x.Recv != nil {
			kind = "method"
		}
		d.uses(d.decl(f, x, kind), x, f)
	case *ast.GenDecl:
		for _, s := range x.Specs {
			switch s := s.(type) {
			case *ast.TypeSpec:
				if t, ok := info.Defs[s.Name].(*types.TypeName); ok {
					d.types(t, s)
				}
			case *ast.ValueSpec:
				for i, n := range s.Names {
					o := info.Defs[n]
					if o == nil { // `_` of an interface check: who has no name uses nothing for anybody, but an edit breaks it
						o = types.NewVar(n.Pos(), d.p.Types, n.Name, nil)
					}
					kind := "var"
					if x.Tok == token.CONST {
						kind = "const"
					}
					from := d.decl(o, n, kind)
					if from.Text == "" {
						p := d.p.Types.Path()
						from = Name{p, n.Name, p + "." + n.Name}
						if d.test {
							from.Unit = d.r.testOf(p)
						}
					}
					if s.Type != nil {
						d.uses(from, s.Type, o)
					}
					if len(s.Values) == len(s.Names) {
						d.put(n, s.Values[i])
						d.uses(from, s.Values[i], o)
					} else if len(s.Values) == 1 {
						d.uses(from, s.Values[0], o)
					}
				}
			}
		}
	}
}

// types declares a type with its fields and the methods of an interface.
func (d *declarer) types(t *types.TypeName, s *ast.TypeSpec) {
	n := d.decl(t, s, "type")
	if !t.IsAlias() {
		d.methods(n, t.Type())
	}
	if t.Parent() == t.Pkg().Scope() {
		d.uses(n, s, t)
	}
	each := func(l *ast.FieldList, kind string) {
		for _, f := range l.List {
			for _, id := range f.Names {
				if o := d.p.TypesInfo.Defs[id]; o != nil {
					d.decl(o, f, kind)
				}
			}
			if len(f.Names) == 0 && kind == "field" {
				x := f.Type
				if s, ok := x.(*ast.StarExpr); ok {
					x = s.X
				}
				switch y := x.(type) {
				case *ast.IndexExpr:
					x = y.X
				case *ast.IndexListExpr:
					x = y.X
				}
				id, ok := x.(*ast.Ident)
				if s, sel := x.(*ast.SelectorExpr); sel {
					id, ok = s.Sel, true
				}
				if st := structOf(t.Type()); ok && st != nil {
					for v := range st.Fields() {
						if v.Embedded() && v.Name() == id.Name {
							d.decl(v, f, kind)
						}
					}
				}
			}
		}
	}
	switch x := s.Type.(type) {
	case *ast.StructType:
		each(x.Fields, "field")
	case *ast.InterfaceType:
		each(x.Methods, "method")
	}
}

func (d *declarer) ref(from, to Name, how string, at token.Pos) {
	if from.Text == "" || to.Text == "" {
		return
	}
	if r := (Ref{from, to, how, d.at(at)}); !d.done[r] {
		d.done[r] = true
		d.unit.Refs = append(d.unit.Refs, r)
	}
}

// uses says what one declaration names.
func (d *declarer) uses(from Name, node ast.Node, owner types.Object) {
	info := d.p.TypesInfo
	named := func(o types.Object, at token.Pos) {
		how := "uses"
		if _, ok := o.(*types.TypeName); ok {
			how = "type"
		}
		n := d.name(o)
		d.ref(from, n, how, at)
		if n.Text != "" && (o.Pkg() == nil || d.r.units[o.Pkg().Path()] == nil) && !d.out[n] { // one of a library has no place, and a name all the same
			d.out[n] = true
			d.unit.Decls = append(d.unit.Decls, Decl{Name: n, Shown: d.shown(o), Kind: how})
		}
		if f, ok := o.(*types.Func); ok {
			if n, ok := d.r.instance(f); ok {
				d.ref(from, n, how, at)
			}
		}
	}
	ast.Inspect(node, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.TypeSpec: // one inside of a function
			if t, ok := info.Defs[x.Name].(*types.TypeName); ok && t != owner {
				d.types(t, x)
			}
		case *ast.Ident:
			if o := info.Uses[x]; o != nil {
				named(o, x.Pos())
			}
		case *ast.AssignStmt:
			if len(x.Lhs) == len(x.Rhs) {
				for i, l := range x.Lhs {
					d.put(l, x.Rhs[i])
				}
			}
		case *ast.ValueSpec:
			for i, v := range x.Values {
				if len(x.Names) == len(x.Values) {
					d.put(x.Names[i], v)
				}
			}
		case *ast.KeyValueExpr:
			if id, ok := x.Key.(*ast.Ident); ok {
				d.put(id, x.Value)
			}
		case *ast.CompositeLit:
			t := info.TypeOf(x)
			if t == nil {
				return true
			}
			if n := namedType(t); n != nil { // in `[]T{{…}}` nothing names the type
				named(n, x.Pos())
			}
			// `T{1, 2}` sets each field by its place.
			if p, ok := t.Underlying().(*types.Pointer); ok {
				t = p.Elem()
			}
			if s := structOf(t); s != nil && len(x.Elts) > 0 {
				if _, keyed := x.Elts[0].(*ast.KeyValueExpr); !keyed {
					for i, e := range x.Elts[:min(len(x.Elts), s.NumFields())] {
						named(s.Field(i), e.Pos())
					}
				}
			}
		case *ast.SelectorExpr: // the fields on the way that are only there because a struct is embedded
			if s := info.Selections[x]; s != nil {
				t := s.Recv()
				if f, ok := s.Obj().(*types.Func); ok && types.IsInterface(f.Signature().Recv().Type()) {
					i := f.Signature().Recv().Type() // also one of a library, and one without a name
					d.methods(Name{"", "", types.TypeString(i, nil)}, i)
				}
				for _, i := range s.Index()[:len(s.Index())-1] {
					if p, ok := t.Underlying().(*types.Pointer); ok {
						t = p.Elem()
					}
					st := structOf(t)
					if st == nil {
						break
					}
					named(st.Field(i), x.Sel.Pos())
					t = st.Field(i).Type()
				}
			}
		}
		return true
	})
}

// put: a function goes into a variable of a package or a field under its name. Who calls that one can come to this function.
func (d *declarer) put(to, value ast.Expr) {
	o, _ := d.object(to).(*types.Var)
	f, ok := d.object(value).(*types.Func)
	if o != nil && ok {
		d.ref(d.name(o), d.name(f), "can-be", value.Pos())
	}
}

// object is what an expression names.
func (d *declarer) object(e ast.Expr) types.Object {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return d.p.TypesInfo.ObjectOf(e)
	case *ast.SelectorExpr:
		return d.p.TypesInfo.Uses[e.Sel]
	case *ast.IndexExpr:
		return d.object(e.X)
	}
	return nil
}

func namedType(t types.Type) *types.TypeName {
	if n := named(t); n != nil {
		return n.Origin().Obj()
	}
	return nil
}

// instance is the name of a method of a generic interface whose type arguments are known: `iter.It.Next(of int)`. Another type can have the method with
// other arguments, and who calls this one does not come there.
func (r *reader) instance(f *types.Func) (Name, bool) {
	recv := f.Signature().Recv()
	if recv == nil || !types.IsInterface(recv.Type()) {
		return Name{}, false
	}
	n := named(recv.Type())
	if n == nil || n.TypeArgs().Len() == 0 || open(n) {
		return Name{}, false
	}
	x := funcName(f)
	x.Text += "(of " + argsOf(n) + ")"
	return x, true
}

func argsOf(n *types.Named) string {
	var as []string
	for a := range n.TypeArgs().Types() {
		as = append(as, types.TypeString(a, func(*types.Package) string { return "" }))
	}
	return strings.Join(as, ", ")
}

// open says if a type parameter is in this type.
func open(t types.Type) bool {
	seen := map[types.Type]bool{}
	var in func(t types.Type) bool
	in = func(t types.Type) bool {
		t = types.Unalias(t)
		if seen[t] {
			return false
		}
		seen[t] = true
		switch t := t.(type) {
		case *types.TypeParam:
			return true
		case *types.Named:
			for a := range t.TypeArgs().Types() {
				if in(a) {
					return true
				}
			}
		case *types.Pointer:
			return in(t.Elem())
		case *types.Slice:
			return in(t.Elem())
		case *types.Array:
			return in(t.Elem())
		case *types.Chan:
			return in(t.Elem())
		case *types.Map:
			return in(t.Key()) || in(t.Elem())
		case *types.Signature:
			return in(t.Params()) || in(t.Results())
		case *types.Tuple:
			for v := range t.Variables() {
				if in(v.Type()) {
					return true
				}
			}
		case *types.Struct:
			for f := range t.Fields() {
				if in(f.Type()) {
					return true
				}
			}
		case *types.Interface:
			for m := range t.Methods() {
				if in(m.Type()) {
					return true
				}
			}
		}
		return false
	}
	return in(t)
}

// unnamed gives a name to each function without one: that of the function around it with a number, in the order of the source. The body of a loop over a
// function is one too, and comes after the others.
func (w *writer) unnamed() {
	for _, f := range w.src.Syntax {
		for _, x := range f.Decls {
			var of types.Object
			each := func(node ast.Node, of types.Object) {
				if of == nil {
					return
				}
				lits, loops := []ast.Node{}, []ast.Node{}
				ast.Inspect(node, func(y ast.Node) bool {
					switch y := y.(type) {
					case *ast.FuncLit:
						lits = append(lits, y)
					case *ast.RangeStmt:
						if t := w.info.TypeOf(y.X); t != nil {
							if _, ok := t.Underlying().(*types.Signature); ok {
								loops = append(loops, y)
							}
						}
					}
					return true
				})
				for _, y := range append(lits, loops...) {
					o := w.owners[of]
					w.owners[of]++
					w.numbers[y] = number{of, o + 1}
				}
			}
			switch x := x.(type) {
			case *ast.FuncDecl:
				of = w.info.Defs[x.Name]
				each(x, of)
			case *ast.GenDecl:
				for _, s := range x.Specs {
					if s, ok := s.(*ast.ValueSpec); ok {
						for i, e := range s.Values {
							each(e, w.info.Defs[s.Names[min(i, len(s.Names)-1)]])
						}
					}
				}
			}
		}
	}
}

type number struct {
	of types.Object
	n  int
}

// shownFn adds the functions that the source does not name: they have steps, so they need a name for a person.
func (w *writer) shownFn(f *ssa.Function) {
	d := declarer{r: w.r, p: w.src}
	x := Decl{Name: w.name, Kind: "func"}
	if f.Synthetic == "package initializer" {
		x.Shown = w.r.folder(w.unit.Name) + ".init"
	} else if n, ok := w.numbers[f.Syntax()]; ok && f.Parent() != nil {
		x.Shown = fmt.Sprintf("%s.func%d", d.shown(n.of), n.n)
		if n.of.Name() == "_" {
			x.Shown = fmt.Sprintf("%s._.func%d", w.r.folder(w.unit.Name), n.n)
		}
	} else {
		return
	}
	w.unit.Decls = append(w.unit.Decls, x)
}
