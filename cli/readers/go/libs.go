package main

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"hash/fnv"
	"os"
	"reflect"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"text/template/parse"

	"golang.org/x/tools/go/packages"
)

// What the code of libraries can ask the values that it gets for: the methods of each interface in its source, and whether it finds methods by reflection. The
// linker of Go asks the same to leave methods out. Only the text is parsed. A type that the text alone does not say is a `?`, which can be any.

// libsUnit is the unit with this.
const libsUnit = "libraries of Go"

// spoken is what one package says.
type spoken struct {
	name    string
	imports []string
	asks    []Want
	finds   bool // methods by reflection
	fills   bool // it has a template, which finds methods by the names in its text
}

type library struct {
	mod     *module
	files   []string
	imports map[string]*packages.Package // as the source writes them
	edits   []string                     // those of the files that somebody can edit, such as in `vendor`. What Go keeps in its cache and in GOROOT never changes
	text    string                       // stands for what is in them
}

// libWord stands for the packages that are in the build now. The unit rests on it, since each import in the project can bring more.
func (r *reader) libWord() string {
	h := fnv.New64a()
	for _, p := range sorted(r.libraries) {
		fmt.Fprintln(h, p, r.libraries[p].files)
	}
	return fmt.Sprintf("libraries %x", h.Sum64())
}

func (l *library) hash() string {
	if l.text == "" {
		h := fnv.New64a()
		for _, f := range l.edits {
			b, err := os.ReadFile(f)
			fmt.Fprintln(h, len(b), err)
			h.Write(b)
		}
		l.text = fmt.Sprintf("%x", h.Sum64())
	}
	return l.text
}

func (r *reader) library(m *module, p *packages.Package) {
	if len(p.GoFiles) == 0 || strings.Contains(p.ID, " [") || strings.HasSuffix(p.ID, ".test") {
		return
	}
	l := r.libraries[p.PkgPath]
	if l == nil {
		l = &library{mod: m, imports: map[string]*packages.Package{}}
		r.libraries[p.PkgPath] = l
	}
	for _, f := range p.GoFiles { // two modules can have two versions of it
		if !slices.Contains(l.files, f) {
			l.files = append(l.files, f)
			if p.Module != nil && !strings.Contains(f, "/pkg/mod/") {
				l.edits = append(l.edits, f)
			}
		}
	}
	for path, i := range p.Imports {
		l.imports[path] = i
	}
}

// parsed is the source of a library, as far as the form of a type needs it.
type parsed struct {
	path  string
	lib   *library
	files []*ast.File
	types map[string]bool // what the package declares
	inner map[string]bool // type parameters, and types inside of functions: a name of them is no name of the package
}

func (r *reader) libs() Unit {
	paths := sorted(r.libraries)
	all := make([]*parsed, len(paths))
	each := func(do func(i int)) {
		var wait sync.WaitGroup
		next := make(chan int)
		for range runtime.GOMAXPROCS(0) {
			wait.Go(func() {
				for i := range next {
					do(i)
				}
			})
		}
		for i := range paths {
			next <- i
		}
		close(next)
		wait.Wait()
	}
	each(func(i int) { all[i] = parsing(paths[i], r.libraries[paths[i]]) })
	alias := aliases(all)
	libs := make([]spoken, len(all))
	each(func(i int) { libs[i] = all[i].says(alias) })
	r.reflects(libs)
	u := Unit{Name: libsUnit, Rests: []string{r.libWord()}, Asked: []Question{goEnv, driver}, Asks: union(libs), Finds: finders(libs)}
	for _, l := range sorted(r.libraries) {
		for _, f := range r.libraries[l].edits {
			u.Asked = append(u.Asked, Question{IsQuestion: QuestionFile, File: r.rel(f)})
		}
	}
	for _, q := range r.list {
		if q.IsQuestion == QuestionFile && !strings.HasSuffix(q.File, ".go") {
			u.Asked = append(u.Asked, q)
			if d, ok := strings.CutSuffix(q.File, "go.mod"); ok {
				u.Asked = append(u.Asked, Question{IsQuestion: QuestionFile, File: d + "go.sum"})
			}
		}
	}
	return u
}

// reflects looks with types at the few packages that have the word `Method` and import reflect: most of them have a field with this name. What does not
// load stays as it is.
func (r *reader) reflects(libs []spoken) {
	byModule, at := map[*module][]string{}, map[string]*spoken{}
	for i := range libs {
		if l := &libs[i]; l.finds || l.fills && !isTemplate(l.name) {
			at[l.name] = l
			m := r.libraries[l.name].mod
			byModule[m] = append(byModule[m], l.name)
		}
	}
	for m, paths := range byModule {
		ps, err := packages.Load(m.config(packages.LoadSyntax), paths...)
		if err != nil {
			continue
		}
		for _, p := range ps {
			l := at[p.PkgPath]
			if l == nil || len(p.Errors) > 0 || p.TypesInfo == nil {
				continue
			}
			l.finds = l.fills && given(p.Types)
			calls := callsMethods(p) // and does not only look at what the methods of a type are
			for _, f := range p.Syntax {
				called := map[*ast.Ident]string{} // with a name that is written there
				ast.Inspect(f, func(n ast.Node) bool {
					switch n := n.(type) {
					case *ast.CallExpr:
						if s, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok && len(n.Args) == 1 {
							if v := p.TypesInfo.Types[n.Args[0]].Value; v != nil && v.Kind() == constant.String {
								called[s.Sel] = constant.StringVal(v)
							}
						}
					case *ast.Ident:
						o, ok := p.TypesInfo.Uses[n].(*types.Func)
						if ok && o.Pkg() != nil && isTemplate(o.Pkg().Path()) && strings.Contains(o.Name(), "Parse") {
							names, known := filled(called[n])
							if o.Name() != "Parse" || called[n] == "" || !known {
								l.finds = true
							}
							for _, x := range names {
								l.asks = append(l.asks, Want{x, "?"})
							}
							break
						}
						if !ok || o.Pkg() == nil || o.Pkg().Path() != "reflect" || n.Name != "Method" && n.Name != "MethodByName" {
							break
						}
						recv := o.Signature().Recv().Type()
						if name := called[n]; name != "" {
							l.asks = append(l.asks, Want{name, "?"})
						} else if !types.IsInterface(recv) || calls {
							l.finds = true
						}
					}
					return true
				})
			}
		}
	}
}

// aliases says which type stands behind a name that is only another name.
func aliases(all []*parsed) map[string]string {
	type other struct {
		p     *parsed
		names map[string]string
		t     ast.Expr
	}
	others, out := map[string]other{}, map[string]string{}
	for _, p := range all {
		for _, f := range p.files {
			for s := range typeSpecs(f) {
				if s.Assign.IsValid() {
					n := p.path + "." + s.Name.Name
					if out[n] = "?"; s.TypeParams == nil && others[n].p == nil {
						others[n] = other{p, p.names(f), s.Type}
					} else {
						delete(others, n) // one for each system, or generic
					}
				}
			}
		}
	}
	for range 4 { // one can stand for another one
		for n, o := range others {
			out[n] = o.p.form(o.t, o.names, out)
		}
	}
	return out
}

// names are the packages that a file imports, by the name that they have there.
func (p *parsed) names(f *ast.File) map[string]string {
	names := map[string]string{}
	for _, s := range f.Imports {
		path, _ := strconv.Unquote(s.Path.Value)
		i := p.lib.imports[path]
		if i == nil {
			continue
		}
		name := i.Name
		if s.Name != nil {
			name = s.Name.Name
		}
		names[name] = i.PkgPath
	}
	return names
}

// union: a library can hand a value to another one that it does not import, through an interface. So what one asks for, each can ask for.
func union(libs []spoken) (out []Want) {
	asks := map[Want]bool{}
	for _, l := range libs {
		for _, w := range l.asks {
			asks[w] = true
		}
	}
	for w := range asks {
		out = append(out, w)
	}
	slices.SortFunc(out, func(a, b Want) int { return cmp.Or(strings.Compare(a.Word, b.Word), strings.Compare(a.Form, b.Form)) })
	return
}

// finders are the packages that find methods by reflection, by themselves or through one that they import.
func finders(libs []spoken) (out []string) {
	by, finds := map[string][]string{}, map[string]bool{ // the project can call these by itself
		"(reflect.Value).Method": true, "(reflect.Value).MethodByName": true, "(reflect.Type).Method": true, "(reflect.Type).MethodByName": true}
	var in func(path string)
	in = func(path string) {
		if !finds[path] {
			finds[path] = true
			for _, p := range by[path] {
				in(p)
			}
		}
	}
	for _, l := range libs {
		for _, i := range l.imports {
			if !isTemplate(i) || isTemplate(l.name) { // who has a template says itself what that finds
				by[i] = append(by[i], l.name)
			}
		}
	}
	for _, l := range libs {
		if l.finds {
			in(l.name)
		}
	}
	return sorted(finds)
}

// callsMethods: the package takes the function of a reflect.Method, or hands one on.
func callsMethods(p *packages.Package) bool {
	for _, o := range p.TypesInfo.Uses {
		if v, ok := o.(*types.Var); ok && v.IsField() && v.Name() == "Func" && v.Pkg() != nil && v.Pkg().Path() == "reflect" {
			return true
		}
	}
	isMethod := func(t types.Type) bool { return strings.Contains(types.TypeString(t, nil), "reflect.Method") }
	for _, o := range p.TypesInfo.Defs {
		switch o := o.(type) {
		case *types.Func:
			if isMethod(o.Type()) {
				return true
			}
		case *types.Var:
			if (o.IsField() || o.Parent() == p.Types.Scope()) && isMethod(o.Type()) {
				return true
			}
		}
	}
	return false
}

func isTemplate(path string) bool { return path == "text/template" || path == "html/template" }

// filled gives the names that the text of a template looks for.
func filled(text string) (names []string, known bool) {
	t := parse.New("")
	t.Mode = parse.SkipFuncCheck
	all := map[string]*parse.Tree{}
	if _, err := t.Parse(text, "", "", all); err != nil {
		return nil, false
	}
	var in func(v reflect.Value)
	in = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer, reflect.Interface:
			if v.IsNil() {
				return
			}
			switch n := v.Interface().(type) {
			case *parse.Tree:
				return
			case *parse.FieldNode:
				names = append(names, n.Ident...)
			case *parse.ChainNode:
				names = append(names, n.Field...)
			case *parse.VariableNode:
				names = append(names, n.Ident[1:]...)
			}
			in(v.Elem())
		case reflect.Slice:
			for i := range v.Len() {
				in(v.Index(i))
			}
		case reflect.Struct:
			for i := range v.NumField() {
				if v.Type().Field(i).IsExported() {
					in(v.Field(i))
				}
			}
		}
	}
	for _, t := range all {
		in(reflect.ValueOf(t.Root))
	}
	return names, true
}

// given: somebody else can give this package a template, so its text is not all that there is.
func given(p *types.Package) bool {
	seen := map[types.Type]bool{}
	var in func(t types.Type) bool
	in = func(t types.Type) bool {
		t = types.Unalias(t)
		if seen[t] {
			return false
		}
		seen[t] = true
		switch t := t.(type) {
		case *types.Named:
			if t.Obj().Pkg() != nil && isTemplate(t.Obj().Pkg().Path()) {
				return true
			}
			return t.Obj().Pkg() == p && in(t.Underlying())
		case *types.Pointer:
			return in(t.Elem())
		case *types.Slice:
			return in(t.Elem())
		case *types.Map:
			return in(t.Elem())
		case *types.Signature:
			for v := range t.Params().Variables() {
				if in(v.Type()) {
					return true
				}
			}
		case *types.Struct:
			for f := range t.Fields() {
				if f.Exported() && in(f.Type()) {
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
	for _, name := range p.Scope().Names() {
		o := p.Scope().Lookup(name)
		if !o.Exported() {
			continue
		}
		if in(o.Type()) {
			return true
		}
		if n, ok := types.Unalias(o.Type()).(*types.Named); ok && n.Obj() == o {
			for m := range n.Methods() {
				if m.Exported() && in(m.Type()) {
					return true
				}
			}
		}
	}
	return false
}

// typeSpecs gives the types that a file declares for its package.
func typeSpecs(f *ast.File) func(func(*ast.TypeSpec) bool) {
	return func(yield func(*ast.TypeSpec) bool) {
		for _, d := range f.Decls {
			if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.TYPE {
				for _, s := range g.Specs {
					if !yield(s.(*ast.TypeSpec)) {
						return
					}
				}
			}
		}
	}
}

func parsing(path string, l *library) *parsed {
	p := &parsed{path: path, lib: l, types: map[string]bool{}, inner: map[string]bool{}}
	top := map[*ast.TypeSpec]bool{}
	params := func(l *ast.FieldList) {
		if l != nil {
			for _, f := range l.List {
				for _, n := range f.Names {
					p.inner[n.Name] = true
				}
			}
		}
	}
	for _, name := range l.files {
		f, _ := parser.ParseFile(token.NewFileSet(), name, nil, parser.SkipObjectResolution)
		if f == nil {
			continue
		}
		p.files = append(p.files, f)
		for s := range typeSpecs(f) {
			p.types[s.Name.Name], top[s] = true, true
		}
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.TypeSpec:
				params(n.TypeParams)
				if !top[n] {
					p.inner[n.Name.Name] = true
				}
			case *ast.FuncDecl:
				params(n.Type.TypeParams)
				if n.Recv != nil && len(n.Recv.List) == 1 { // func (b *Box[T])
					t := n.Recv.List[0].Type
					if s, ok := ast.Unparen(t).(*ast.StarExpr); ok {
						t = s.X
					}
					var is []ast.Expr
					switch t := ast.Unparen(t).(type) {
					case *ast.IndexExpr:
						is = []ast.Expr{t.Index}
					case *ast.IndexListExpr:
						is = t.Indices
					}
					for _, i := range is {
						if i, ok := i.(*ast.Ident); ok {
							p.inner[i.Name] = true
						}
					}
				}
			}
			return true
		})
	}
	return p
}

func (p *parsed) says(alias map[string]string) spoken {
	l := spoken{name: p.path}
	for _, i := range p.lib.imports {
		if !slices.Contains(l.imports, i.PkgPath) {
			l.imports = append(l.imports, i.PkgPath)
		}
	}
	slices.Sort(l.imports)
	asks := map[Want]bool{}
	if p.path == "runtime" { // the interface `error` is of the language
		asks[Want{"Error", "()(string)"}] = true
	}
	for _, f := range p.files {
		names, reflects := p.names(f), false
		for _, path := range names {
			reflects = reflects || path == "reflect"
			l.fills = l.fills || isTemplate(path)
		}
		form := func(t ast.Expr) string { return p.form(t, names, alias) }
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.InterfaceType:
				for _, m := range n.Methods.List {
					t, ok := m.Type.(*ast.FuncType)
					for _, name := range m.Names {
						if ok && name.IsExported() { // one that is not belongs to the package, and nobody else can have it
							asks[Want{name.Name, signature(t, form)}] = true
						}
					}
				}
			case *ast.SelectorExpr:
				if reflects && (n.Sel.Name == "Method" || n.Sel.Name == "MethodByName") {
					l.finds = true
				}
			}
			return true
		})
	}
	for w := range asks {
		l.asks = append(l.asks, w)
	}
	slices.SortFunc(l.asks, func(a, b Want) int { return strings.Compare(a.Word+a.Form, b.Word+b.Form) })
	return l
}

func signature(t *ast.FuncType, form func(ast.Expr) string) string {
	more := ""
	in := func(l *ast.FieldList) string {
		var out []string
		if l != nil {
			for _, f := range l.List {
				x := f.Type
				if e, ok := x.(*ast.Ellipsis); ok {
					more, x = "...", &ast.ArrayType{Elt: e.Elt}
				}
				for range max(1, len(f.Names)) {
					out = append(out, form(x))
				}
			}
		}
		return "(" + strings.Join(out, ", ") + ")"
	}
	ps := in(t.Params)
	return ps + more + in(t.Results)
}

// form is the text of a type as `text` writes it.
func (p *parsed) form(t ast.Expr, names, alias map[string]string) string {
	whole := func(n string) string {
		if a := alias[n]; a != "" {
			return a
		}
		return n
	}
	in := func(t ast.Expr) string { return p.form(t, names, alias) }
	switch t := t.(type) {
	case *ast.ParenExpr:
		return in(t.X)
	case *ast.Ident:
		switch {
		case p.inner[t.Name]:
			return "?"
		case p.types[t.Name]:
			return whole(p.path + "." + t.Name)
		}
		if o, ok := types.Universe.Lookup(t.Name).(*types.TypeName); ok {
			return text(o.Type())
		}
	case *ast.SelectorExpr:
		if x, ok := t.X.(*ast.Ident); ok && names[x.Name] == "unsafe" {
			return "unsafe.Pointer"
		} else if ok && names[x.Name] != "" {
			return whole(names[x.Name] + "." + t.Sel.Name)
		}
	case *ast.IndexExpr:
		return in(t.X) + of([]string{in(t.Index)})
	case *ast.IndexListExpr:
		var args []string
		for _, i := range t.Indices {
			args = append(args, in(i))
		}
		return in(t.X) + of(args)
	case *ast.StarExpr:
		return "*" + in(t.X)
	case *ast.ArrayType:
		if t.Len == nil {
			return "[]" + in(t.Elt)
		}
		if n, ok := t.Len.(*ast.BasicLit); ok {
			if n, err := strconv.ParseInt(n.Value, 0, 64); err == nil {
				return fmt.Sprintf("[%d]%s", n, in(t.Elt))
			}
		}
	case *ast.MapType:
		return "map[" + in(t.Key) + "]" + in(t.Value)
	case *ast.ChanType:
		return []string{"", "chan<- ", "<-chan ", "chan "}[t.Dir] + "(" + in(t.Value) + ")"
	case *ast.FuncType:
		return "func" + signature(t, in)
	case *ast.InterfaceType:
		if len(t.Methods.List) == 0 {
			return "any"
		}
	case *ast.StructType:
		if len(t.Fields.List) == 0 {
			return "struct{}"
		}
	}
	return "?"
}

func of(args []string) string {
	if args == nil {
		return ""
	}
	return "[" + strings.Join(args, ", ") + "]"
}

// text writes a type so that the types of two packages, and the source of a library, give the same for the same type.
func text(t types.Type) string {
	switch t := types.Unalias(t).(type) {
	case *types.Basic:
		switch t.Kind() { // `byte` and `rune` are other names
		case types.Uint8:
			return "uint8"
		case types.Int32:
			return "int32"
		case types.UnsafePointer:
			return "unsafe.Pointer"
		}
		return t.Name()
	case *types.Named:
		if t.Obj().Pkg() == nil {
			return t.Obj().Name()
		}
		if t.Obj().Parent() == t.Obj().Pkg().Scope() {
			var args []string
			for a := range t.TypeArgs().Types() {
				args = append(args, text(a))
			}
			return t.Obj().Pkg().Path() + "." + t.Obj().Name() + of(args)
		}
	case *types.Pointer:
		return "*" + text(t.Elem())
	case *types.Slice:
		return "[]" + text(t.Elem())
	case *types.Array:
		return fmt.Sprintf("[%d]%s", t.Len(), text(t.Elem()))
	case *types.Map:
		return "map[" + text(t.Key()) + "]" + text(t.Elem())
	case *types.Chan:
		return []string{"chan ", "chan<- ", "<-chan "}[t.Dir()] + "(" + text(t.Elem()) + ")"
	case *types.Signature:
		return "func" + written(t)
	case *types.Interface:
		if t.Empty() {
			return "any"
		}
	case *types.Struct:
		if t.NumFields() == 0 {
			return "struct{}"
		}
	}
	return "?"
}

// written is the signature of a method with the whole name of each type.
func written(s *types.Signature) string {
	in := func(t *types.Tuple) string {
		var out []string
		for v := range t.Variables() {
			out = append(out, text(v.Type()))
		}
		return "(" + strings.Join(out, ", ") + ")"
	}
	more := ""
	if s.Variadic() {
		more = "..."
	}
	return in(s.Params()) + more + in(s.Results())
}
