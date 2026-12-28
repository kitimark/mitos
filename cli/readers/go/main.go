// Command go reads the gRPC wiring of the Go modules in a repository with Go's type checker, and prints it
// as links for `mitos ask`. It also lists each function and variable that it has read.
//
//	go run . <root of the repository> [<function>...]
//
// It also prints each call of the functions that are named, by the end of their name, with its arguments. An
// extension in Lean makes links of them.
//
// A name is the folder of the package from the root, the type and the function: `server/app.Server.Get`.
// Code outside the repository has the import path in place of the folder. Of such code only packages with
// generated gRPC code are read.
package main

import (
	"bufio"
	"cmp"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"runtime"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

const grpc = "google.golang.org/grpc"

var relations = []string{"uses", "can-be", "sends", "serves"}

// line is what `mitos` reads: a link, a hole or "I read all of this relation".
type line struct {
	Unit   string `json:"unit"`
	Rel    string `json:"rel,omitempty"`
	Reader string `json:"reader,omitempty"`
	From   string `json:"from,omitempty"`
	To     string `json:"to,omitempty"`
	At     string `json:"at,omitempty"`
	Hole   string `json:"hole,omitempty"`
	Name   string `json:"name,omitempty"` // it has been read, also if it uses nothing
	Read   bool   `json:"read,omitempty"`
	Call   bool   `json:"call,omitempty"`
	Path   string `json:"path,omitempty"`
	Line   int    `json:"line,omitempty"`
	Args   []arg  `json:"args,omitempty"`
}

// arg is a constant text, the name of a function or a variable, or neither.
type arg struct {
	Text *string `json:"text,omitempty"`
	Name string  `json:"name,omitempty"`
}

type reader struct {
	root, unit string
	fset       *token.FileSet
	dirs       map[*types.Package]string
	pkgs       []*packages.Package // those that are read
	out        map[link]bool
	lines      []line
	wants      []string
	// uses of interface methods and the bodies of functions, for the later steps
	dynamic map[*types.Func]bool
	bodies  map[*types.Func]body
}

type body struct {
	pkg  *packages.Package
	decl *ast.FuncDecl
}

type link struct{ rel, from, to, hole, name string }

func (r *reader) emit(l line) {
	l.Unit = r.unit
	key := link{l.Rel, l.From, l.To, l.Hole, l.Name}
	if !r.out[key] {
		r.out[key] = true
		r.lines = append(r.lines, l)
	}
}

func (r *reader) at(p token.Pos) string {
	at := r.fset.PositionFor(p, false)
	file := at.Filename
	if rel, err := filepath.Rel(r.root, file); err == nil && !strings.HasPrefix(rel, "..") {
		file = filepath.ToSlash(rel)
	} else if _, after, ok := strings.Cut(filepath.ToSlash(file), "/pkg/mod/"); ok {
		file = after
	}
	return fmt.Sprintf("%s:%d", file, at.Line)
}

func (r *reader) hole(rel, from, to, why string) {
	r.emit(line{Rel: rel, From: from, To: to, Hole: why})
}

// name gives a function or a variable of a package a name that every module of the repository agrees on.
func (r *reader) name(o types.Object) string {
	pkg := ""
	if o.Pkg() != nil {
		pkg = o.Pkg().Path()
		if d, ok := r.dirs[o.Pkg()]; ok {
			pkg = d
		}
		pkg += "."
	}
	f, ok := o.(*types.Func)
	if !ok {
		return pkg + o.Name()
	}
	f = f.Origin()
	recv := f.Signature().Recv()
	if recv == nil {
		return pkg + f.Name()
	}
	if n := named(recv.Type()); n != nil {
		owner := n.Obj().Name()
		if n.Obj().Parent() != nil && n.Obj().Pkg() != nil && n.Obj().Parent() != n.Obj().Pkg().Scope() {
			owner += "@" + r.at(n.Obj().Pos()) // two functions can declare types with one name
		}
		return pkg + owner + "." + f.Name()
	}
	return pkg + "interface@" + r.at(f.Pos()) + "." + f.Name()
}

func named(t types.Type) *types.Named {
	if p, ok := types.Unalias(t).(*types.Pointer); ok {
		t = p.Elem()
	}
	n, _ := types.Unalias(t).(*types.Named)
	return n
}

// function gives the function that a call names, if it names one.
func function(info *types.Info, e ast.Expr) *types.Func {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		f, _ := info.Uses[e].(*types.Func)
		return f
	case *ast.SelectorExpr:
		f, _ := info.Uses[e.Sel].(*types.Func)
		return f
	case *ast.IndexExpr:
		return function(info, e.X)
	case *ast.IndexListExpr:
		return function(info, e.X)
	}
	return nil
}

func text(info *types.Info, e ast.Expr) (string, bool) {
	if v := info.Types[e].Value; v != nil && v.Kind() == constant.String {
		return constant.StringVal(v), true
	}
	return "", false
}

func (r *reader) wanted(name string) bool {
	return slices.ContainsFunc(r.wants, func(w string) bool {
		return name == w || strings.HasSuffix(name, "."+w) || strings.HasSuffix(name, "/"+w)
	})
}

// call prints a call as it is written. A function that is named and not called has no arguments.
func (r *reader) call(info *types.Info, from string, f *types.Func, at token.Pos, args []ast.Expr) {
	where := r.at(at)
	i := strings.LastIndexByte(where, ':')
	l := line{Unit: r.unit, Call: true, From: from, To: r.name(f), Path: where[:i], Line: r.fset.PositionFor(at, false).Line, Args: []arg{}}
	for _, a := range args {
		l.Args = append(l.Args, r.arg(info, from, a))
	}
	r.lines = append(r.lines, l)
}

func (r *reader) arg(info *types.Info, from string, e ast.Expr) arg {
	if t, ok := text(info, e); ok {
		return arg{Text: &t}
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.FuncLit:
		return arg{Name: from} // what its body names belongs to the function around it
	case *ast.CallExpr:
		if info.Types[x.Fun].IsType() && len(x.Args) == 1 { // a conversion
			return r.arg(info, from, x.Args[0])
		}
	case *ast.UnaryExpr:
		return r.arg(info, from, x.X)
	}
	if f := function(info, e); f != nil {
		return arg{Name: r.name(f)}
	}
	if v, ok := object(info, e).(*types.Var); ok && !v.IsField() && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
		return arg{Name: r.name(v)}
	}
	return arg{}
}

// The place of the method name in the calls that send. Generated clients use the first two.
var methodArg = map[string]int{"Invoke": 1, "NewStream": 2, "NewClientStream": 3}

// code reads one declaration: what it names, and what it sends.
func (r *reader) code(p *packages.Package, node ast.Node, owner types.Object) {
	from := r.name(owner)
	r.emit(line{Rel: "uses", Name: from})
	called := map[*ast.Ident]bool{}
	ast.Inspect(node, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.Ident:
			o := p.TypesInfo.Uses[x]
			if o == nil || o == owner {
				return true
			}
			switch v := o.(type) {
			case *types.Func:
				if recv := v.Signature().Recv(); recv != nil && types.IsInterface(recv.Type()) {
					r.dynamic[v.Origin()] = true
				}
				if !called[x] && r.wanted(r.name(v)) {
					r.call(p.TypesInfo, from, v, x.Pos(), nil)
				}
			case *types.Var:
				if v.IsField() || v.Pkg() == nil || v.Parent() != v.Pkg().Scope() {
					return true
				}
			default:
				return true
			}
			r.emit(line{Rel: "uses", From: from, To: r.name(o), At: r.at(x.Pos())})
		case *ast.CallExpr:
			f := function(p.TypesInfo, x.Fun)
			if f != nil && r.wanted(r.name(f)) {
				ast.Inspect(x.Fun, func(y ast.Node) bool {
					if id, ok := y.(*ast.Ident); ok && p.TypesInfo.Uses[id] == f {
						called[id] = true
					}
					return true
				})
				r.call(p.TypesInfo, from, f, x.Pos(), x.Args)
			}
			if f == nil || f.Pkg() == nil || f.Pkg().Path() != grpc {
				return true
			}
			i, ok := methodArg[f.Name()]
			if !ok || i >= len(x.Args) {
				return true
			}
			if op, ok := text(p.TypesInfo, x.Args[i]); ok {
				r.emit(line{Rel: "sends", From: from, To: strings.TrimPrefix(op, "/"), At: r.at(x.Pos())})
			} else if _, passesOn := methodArg[owner.Name()]; !passesOn {
				// A connection that wraps another one passes on a name that its caller has sent already.
				r.hole("sends", from, "", r.at(x.Pos())+" sends an operation whose name is computed")
			}
		}
		return true
	})
}

// implementations links each interface method that the code uses to the methods that it can be.
func (r *reader) implementations() {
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
	for m := range r.dynamic {
		it, _ := m.Signature().Recv().Type().Underlying().(*types.Interface)
		if it == nil {
			continue
		}
		for _, c := range having[types.Id(m.Pkg(), m.Name())] {
			if impl := method(c.t, c.set, it, m); impl != nil && impl.Origin() != m {
				r.emit(line{Rel: "can-be", From: r.name(m), To: r.name(impl), At: r.at(impl.Pos())})
			}
		}
	}
}

// method gives the method of t that a call of m can reach, or nil if t is no such interface. set has the methods of *t.
func method(t *types.Named, set *types.MethodSet, it *types.Interface, m *types.Func) *types.Func {
	sel := set.Lookup(m.Pkg(), m.Name())
	if sel == nil {
		return nil
	}
	recv := named(m.Signature().Recv().Type())
	if t.TypeParams().Len() > 0 || recv != nil && recv.TypeParams().Len() > 0 {
		// Before it is known what the parameters are, the names of the methods have to do.
		for i := range it.NumMethods() {
			if set.Lookup(it.Method(i).Pkg(), it.Method(i).Name()) == nil {
				return nil
			}
		}
	} else if !types.Implements(types.NewPointer(t), it) {
		return nil
	}
	f, _ := sel.Obj().(*types.Func)
	return f
}

// service is one grpc.ServiceDesc: each operation, with the method of the server interface that it calls.
type service struct {
	handler *types.Interface
	ops     map[string]*types.Func
}

func fields(l *ast.CompositeLit) map[string]ast.Expr {
	m := map[string]ast.Expr{}
	for _, e := range l.Elts {
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			if k, ok := kv.Key.(*ast.Ident); ok {
				m[k.Name] = kv.Value
			}
		}
	}
	return m
}

func (r *reader) services() map[types.Object]*service {
	all := map[types.Object]*service{}
	for _, p := range r.pkgs {
		for _, f := range p.Syntax {
			ast.Inspect(f, func(x ast.Node) bool {
				vs, ok := x.(*ast.ValueSpec)
				if !ok || len(vs.Names) != 1 || len(vs.Values) != 1 {
					return true
				}
				l, ok := ast.Unparen(vs.Values[0]).(*ast.CompositeLit)
				if !ok || !isDesc(p.TypesInfo.TypeOf(l)) {
					return true
				}
				all[p.TypesInfo.Defs[vs.Names[0]]] = r.service(p, l)
				return false
			})
		}
	}
	return all
}

func isDesc(t types.Type) bool {
	n := named(t)
	return n != nil && n.Obj().Name() == "ServiceDesc" && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == grpc
}

func (r *reader) service(p *packages.Package, l *ast.CompositeLit) *service {
	s := &service{ops: map[string]*types.Func{}}
	fs := fields(l)
	name, ok := text(p.TypesInfo, fs["ServiceName"])
	if !ok {
		r.hole("serves", "", "", r.at(l.Pos())+" describes a service whose name is computed")
		return s
	}
	if pt, ok := p.TypesInfo.TypeOf(fs["HandlerType"]).(*types.Pointer); ok {
		s.handler, _ = pt.Elem().Underlying().(*types.Interface)
	}
	for list, key := range map[string]string{"Methods": "MethodName", "Streams": "StreamName"} {
		ml, ok := fs[list].(*ast.CompositeLit)
		if !ok {
			continue
		}
		for _, e := range ml.Elts {
			el, ok := e.(*ast.CompositeLit)
			if !ok {
				r.hole("serves", "", "", r.at(e.Pos())+" describes an operation in a way that is not read")
				continue
			}
			mf := fields(el)
			m, ok := text(p.TypesInfo, mf[key])
			if !ok {
				r.hole("serves", "", "", r.at(e.Pos())+" describes an operation whose name is computed")
				continue
			}
			op := name + "/" + m
			s.ops[op] = r.called(function(p.TypesInfo, mf["Handler"]), s.handler)
			if s.ops[op] == nil {
				r.hole("serves", "", op, r.at(e.Pos())+" does not show which method serves "+op)
			}
		}
	}
	return s
}

// called finds the method of the server interface that a generated handler calls.
func (r *reader) called(h *types.Func, it *types.Interface) (found *types.Func) {
	b, ok := r.bodies[h]
	if !ok || it == nil {
		return nil
	}
	ast.Inspect(b.decl, func(x ast.Node) bool {
		if s, ok := x.(*ast.SelectorExpr); ok && found == nil {
			if f, ok := b.pkg.TypesInfo.Uses[s.Sel].(*types.Func); ok {
				for i := range it.NumMethods() {
					if it.Method(i) == f {
						found = f
					}
				}
			}
		}
		return found == nil
	})
	return found
}

// registrations finds what is registered for each service, through functions that pass their parameter on.
func (r *reader) registrations(all map[types.Object]*service) {
	type param struct {
		f *types.Func
		i int
	}
	passes := map[param]map[*service]bool{}
	type reg struct {
		s  *service
		at token.Pos
		t  types.Type
	}
	seen := map[reg]bool{}
	// note records that `arg`, written in a body of `in`, is registered for s. It is true if that is news.
	note := func(p *packages.Package, in types.Object, s *service, arg ast.Expr) bool {
		if id, ok := ast.Unparen(arg).(*ast.Ident); ok {
			if f, ok := in.(*types.Func); ok {
				for i := range f.Signature().Params().Len() {
					if p.TypesInfo.Uses[id] == f.Signature().Params().At(i) {
						k := param{f, i}
						if passes[k][s] {
							return false
						}
						if passes[k] == nil {
							passes[k] = map[*service]bool{}
						}
						passes[k][s] = true
						return true
					}
				}
			}
		}
		g := reg{s, arg.Pos(), p.TypesInfo.TypeOf(arg)}
		if seen[g] {
			return false
		}
		seen[g] = true
		r.register(s, g.t, r.at(arg.Pos()))
		return true
	}
	for news := true; news; {
		news = false
		r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
			ast.Inspect(node, func(x ast.Node) bool {
				c, ok := x.(*ast.CallExpr)
				if !ok {
					return true
				}
				f := function(p.TypesInfo, c.Fun)
				if f == nil {
					return true
				}
				if f.Name() == "RegisterService" && len(c.Args) == 2 && isDesc(p.TypesInfo.TypeOf(c.Args[0])) {
					s := all[object(p.TypesInfo, c.Args[0])]
					if s == nil {
						if o, ok := owner.(*types.Func); !ok || o.Name() != "RegisterService" { // a wrapper passes it on
							r.hole("serves", "", "", r.at(c.Pos())+" registers a service that is not read")
						}
						return true
					}
					news = note(p, owner, s, c.Args[1]) || news
				}
				for i, a := range c.Args {
					for s := range passes[param{f.Origin(), i}] {
						news = note(p, owner, s, a) || news
					}
				}
				return true
			})
		})
	}
	// A registering function that is stored or passed can be called where nothing shows the value.
	r.each(func(p *packages.Package, node ast.Node, owner types.Object) {
		calls := map[ast.Expr]bool{}
		ast.Inspect(node, func(x ast.Node) bool {
			switch x := x.(type) {
			case *ast.CallExpr:
				calls[ast.Unparen(x.Fun)] = true
			case *ast.SelectorExpr:
				if calls[x] {
					calls[x.Sel] = true
				}
			case *ast.Ident:
				f, ok := p.TypesInfo.Uses[x].(*types.Func)
				if !ok || calls[x] {
					return true
				}
				for i := range f.Signature().Params().Len() {
					for s := range passes[param{f.Origin(), i}] {
						for op := range s.ops {
							r.hole("serves", "", op, r.at(x.Pos())+" passes "+f.Name()+" on, so what it registers is not read")
						}
					}
				}
			}
			return true
		})
	})
}

func object(info *types.Info, e ast.Expr) types.Object {
	switch e := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		return object(info, e.X)
	case *ast.Ident:
		return info.Uses[e]
	case *ast.SelectorExpr:
		return info.Uses[e.Sel]
	}
	return nil
}

func (r *reader) register(s *service, t types.Type, at string) {
	for op, m := range s.ops {
		if m == nil {
			continue
		}
		link := func(f *types.Func) {
			r.emit(line{Rel: "serves", From: r.name(f), To: op, At: r.at(f.Pos())})
		}
		if t == nil || types.IsInterface(t) {
			// Then it can be anything that fits. The method of the interface leads there.
			r.dynamic[m] = true
			link(m)
			continue
		}
		if sel := types.NewMethodSet(t).Lookup(m.Pkg(), m.Name()); sel != nil {
			if f, ok := sel.Obj().(*types.Func); ok {
				if types.IsInterface(f.Signature().Recv().Type()) {
					r.dynamic[f.Origin()] = true
				}
				link(f)
				continue
			}
		}
		r.hole("serves", "", op, at+" registers a value whose method for "+op+" is not found")
	}
}

// each visits every declaration with the function or variable that it belongs to.
func (r *reader) each(visit func(*packages.Package, ast.Node, types.Object)) {
	for _, p := range r.pkgs {
		for _, f := range p.Syntax {
			for _, d := range f.Decls {
				switch d := d.(type) {
				case *ast.FuncDecl:
					if o := p.TypesInfo.Defs[d.Name]; o != nil {
						visit(p, d, o)
					}
				case *ast.GenDecl:
					for _, s := range d.Specs {
						if s, ok := s.(*ast.ValueSpec); ok && d.Tok == token.VAR {
							for i, n := range s.Names {
								o := p.TypesInfo.Defs[n]
								if o == nil && len(s.Values) > 0 { // `var _ = f()`
									o = types.NewVar(n.Pos(), p.Types, "_", nil)
								}
								if len(s.Values) == len(s.Names) {
									visit(p, s.Values[i], o)
								} else if len(s.Values) == 1 {
									visit(p, s.Values[0], o)
								}
							}
						}
					}
				}
			}
		}
	}
}

// generated says whether a package outside the repository has gRPC code of its own.
func generated(p *packages.Package) bool {
	if p.Imports[grpc] == nil || strings.HasPrefix(p.PkgPath, grpc+"/internal") || p.Types == nil {
		return false
	}
	for _, n := range p.Types.Scope().Names() {
		if v, ok := p.Types.Scope().Lookup(n).(*types.Var); ok && isDesc(v.Type()) {
			return true
		}
	}
	return false
}

func (r *reader) module(dir string) error {
	cfg := &packages.Config{Dir: filepath.Join(r.root, dir), Fset: r.fset, Mode: packages.LoadAllSyntax | packages.NeedModule}
	pkgs, err := packages.Load(cfg, "./...")
	if err != nil {
		return err
	}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		inside := false
		if len(p.GoFiles) > 0 {
			if rel, err := filepath.Rel(r.root, filepath.Dir(p.GoFiles[0])); err == nil && !strings.HasPrefix(rel, "..") {
				if inside = true; rel == "." {
					rel = path.Base(p.PkgPath)
				}
				r.dirs[p.Types] = filepath.ToSlash(rel)
			}
		}
		if inside || generated(p) {
			r.pkgs = append(r.pkgs, p)
			if len(p.Errors) > 0 {
				for _, rel := range relations {
					r.hole(rel, "", "", p.PkgPath+" does not compile: "+p.Errors[0].Msg)
				}
			}
		}
	})
	r.each(func(p *packages.Package, node ast.Node, o types.Object) {
		if d, ok := node.(*ast.FuncDecl); ok {
			r.bodies[o.(*types.Func)] = body{p, d}
		}
	})
	r.each(r.code)
	r.registrations(r.services())
	r.implementations()
	return nil
}

func main() {
	if len(os.Args) < 2 {
		fmt.Fprintln(os.Stderr, "usage: go run . <root of the repository> [<function>...]")
		os.Exit(2)
	}
	root, err := filepath.EvalSymlinks(os.Args[1])
	if err != nil {
		panic(err)
	}
	out, err := exec.Command("git", "-C", root, "ls-files", "-z", "-co", "--exclude-standard", "--", "go.mod", "**/go.mod").Output()
	if err != nil {
		panic(err)
	}
	w := bufio.NewWriter(os.Stdout)
	defer w.Flush()
	enc := json.NewEncoder(w)
	enc.SetEscapeHTML(false)
	who := fmt.Sprintf("Go's type checker (%s, %s/%s, without tests)", runtime.Version(), cmp.Or(os.Getenv("GOOS"), runtime.GOOS), cmp.Or(os.Getenv("GOARCH"), runtime.GOARCH))
	// Modules of one repository read each other, and a link is the same fact in each. So it is printed once. Each module
	// still has its own holes, and says itself what it has read.
	printed := map[link]bool{}
	for _, m := range strings.Split(strings.TrimSuffix(string(out), "\x00"), "\x00") {
		if m == "" || strings.Contains("/"+m, "/testdata/") {
			continue
		}
		dir := path.Dir(m)
		r := &reader{root: root, wants: os.Args[2:], unit: "Go module " + dir, fset: token.NewFileSet(), dirs: map[*types.Package]string{},
			out: map[link]bool{}, dynamic: map[*types.Func]bool{}, bodies: map[*types.Func]body{}}
		if err := r.module(dir); err != nil {
			for _, rel := range relations {
				r.hole(rel, "", "", m+" could not be loaded: "+err.Error())
			}
		}
		for _, rel := range relations {
			r.lines = append(r.lines, line{Unit: r.unit, Rel: rel, Reader: who, Read: true})
		}
		slices.SortStableFunc(r.lines, func(a, b line) int {
			return cmp.Or(cmp.Compare(a.Rel, b.Rel), cmp.Compare(a.Name, b.Name), cmp.Compare(a.From, b.From), cmp.Compare(a.To, b.To), cmp.Compare(a.Path, b.Path), cmp.Compare(a.Line, b.Line))
		})
		for _, l := range r.lines {
			if !l.Call && !l.Read && l.Hole == "" {
				key := link{l.Rel, l.From, l.To, "", l.Name}
				if printed[key] {
					continue
				}
				printed[key] = true
			}
			if err := enc.Encode(l); err != nil {
				panic(err)
			}
		}
	}
}
