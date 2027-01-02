package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strings"
	"sync"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
	"golang.org/x/tools/go/types/typeutil"
)

var fset *token.FileSet // of the packages that are read now

// read gives each of these units to done, and keeps none. What it imports comes from the compiled files, so nothing else is read from source.
func (r *reader) read(units []string, done func(Unit)) error {
	byDir := map[*module][]string{} // each module by itself
	var mods []*module
	for _, u := range units {
		if u == libsUnit {
			done(r.libs())
			continue
		}
		if r.units[u] == nil {
			r.units[u] = &unit{failed: u + " is no package now"}
		}
		if why := r.units[u].failed; why != "" {
			done(Unit{Name: u, Gaps: []Gap{{Why: why, At: u + ":1"}}, Asked: r.asked(u), Rests: []string{r.fromWord(u)}})
		}
		if m := r.units[u].mod; r.units[u].failed == "" {
			if byDir[m] == nil {
				mods = append(mods, m)
			}
			byDir[m] = append(byDir[m], u)
		}
	}
	out := func(u Unit) {
		x := r.units[u.Name]
		for _, f := range x.twice {
			u.Gaps = append(u.Gaps, Gap{Why: u.Name + " is also in this folder, for another module, and only " + r.rel(filepath.Dir(x.files[0])) + " was read", At: r.rel(f) + ":1"})
		}
		u.Asked, u.Imports, u.Rests = r.asked(u.Name), x.imports, append(u.Rests, r.fromWord(u.Name))
		done(u)
	}
	for _, m := range mods {
		var code, tests []string
		for _, u := range byDir[m] {
			if p, ok := strings.CutSuffix(u, testUnit); ok {
				tests = append(tests, p)
			} else {
				code = append(code, u)
			}
		}
		for _, us := range r.batches(code) {
			ps, err := packages.Load(m.config(packages.LoadSyntax), us...)
			if err != nil {
				return err
			}
			r.steps(ps, out)
		}
		if len(tests) > 0 {
			c := m.config(packages.LoadSyntax | packages.NeedForTest)
			c.Tests = true
			ps, err := packages.Load(c, tests...)
			if err != nil {
				return err
			}
			r.tests(ps, out)
		}
		mattersOf.Clear()
		carriesOf.Clear()
	}
	return nil
}

// batches: what the type checker knows of a package is large, so a large project is read in parts.
func (r *reader) batches(units []string) (out [][]string) {
	const most = 12 << 20 // bytes of source
	size := most
	for _, u := range units {
		if size >= most {
			out, size = append(out, nil), 0
		}
		out[len(out)-1] = append(out[len(out)-1], u)
		for _, f := range r.units[u].files {
			if i, err := os.Stat(f); err == nil {
				size += int(i.Size())
			}
		}
	}
	return
}

// broken says that a package does not compile. What the type checker knows of it all the same is used, but nobody knows what it runs.
func (r *reader) broken(p *packages.Package) (Gap, bool) {
	errs := slices.DeleteFunc(slices.Clone(p.Errors), noFile)
	if len(errs) == 0 && (!p.IllTyped || whole(p)) {
		return Gap{}, false
	}
	why := p.PkgPath + " does not compile"
	at := ""
	if len(errs) > 0 {
		if x := strings.Split(errs[0].Pos, ":"); len(x) > 1 {
			at = r.rel(x[0]) + ":" + x[1]
		}
		for msg := range strings.Lines(errs[0].Msg) {
			if !strings.HasPrefix(msg, "# ") { // the name of the package
				why += ": " + strings.TrimSpace(msg)
				break
			}
		}
	}
	return Gap{Why: why, At: at}, true
}

// noFile: what `//go:embed` names is not there, such as a page that a build makes. Go builds no program then, and all of the code is known.
func noFile(e packages.Error) bool {
	return e.Kind == packages.ListError && strings.HasPrefix(e.Msg, "pattern ") && (strings.HasSuffix(e.Msg, "no matching files found") || strings.Contains(e.Msg, "cannot embed"))
}

// whole says that the types of a package are all known, though one that it imports does not compile. Then its own code is right, and only what the other one runs is not known.
func whole(p *packages.Package) bool {
	if p.TypesInfo == nil || len(p.TypeErrors) > 0 || p.Name == "" {
		return false
	}
	seen := map[types.Type]bool{}
	var good func(t types.Type) bool
	good = func(t types.Type) bool {
		if t == nil || seen[t] {
			return true
		}
		seen[t] = true
		switch t := t.(type) {
		case *types.Basic:
			return t.Kind() != types.Invalid
		case *types.Alias:
			return good(types.Unalias(t))
		case *types.Named:
			for a := range t.TypeArgs().Types() {
				if !good(a) {
					return false
				}
			}
			for m := range t.Methods() {
				if !good(m.Type()) {
					return false
				}
			}
			return good(t.Underlying())
		case *types.Pointer:
			return good(t.Elem())
		case *types.Slice:
			return good(t.Elem())
		case *types.Array:
			return good(t.Elem())
		case *types.Chan:
			return good(t.Elem())
		case *types.Map:
			return good(t.Key()) && good(t.Elem())
		case *types.Tuple:
			for v := range t.Variables() {
				if !good(v.Type()) {
					return false
				}
			}
		case *types.Signature:
			return good(t.Params()) && good(t.Results())
		case *types.Struct:
			for f := range t.Fields() {
				if !good(f.Type()) {
					return false
				}
			}
		case *types.Interface:
			for m := range t.Methods() {
				if !good(m.Type()) {
					return false
				}
			}
		case *types.TypeParam:
			return good(t.Constraint())
		}
		return true
	}
	for _, t := range p.TypesInfo.Types {
		if !t.IsBuiltin() && !good(t.Type) { // the name `len` itself has no type
			return false
		}
	}
	for _, o := range p.TypesInfo.Uses {
		switch o.(type) {
		case *types.PkgName, *types.Builtin, *types.Nil, *types.Label: // they have no type
		default:
			if !good(o.Type()) {
				return false
			}
		}
	}
	return true
}

// program makes the steps of SSA. `ssautil` makes none for a package that imports one which does not compile.
func program(p *packages.Package) (*ssa.Program, *ssa.Package) {
	if !p.IllTyped {
		prog, sp := ssautil.Packages([]*packages.Package{p}, 0)
		if sp[0] != nil {
			sp[0].Build()
		}
		return prog, sp[0]
	}
	prog := ssa.NewProgram(p.Fset, 0)
	packages.Visit([]*packages.Package{p}, nil, func(q *packages.Package) {
		if q.Types != nil && q != p {
			prog.CreatePackage(q.Types, nil, nil, true)
		}
	})
	sp := prog.CreatePackage(p.Types, p.Syntax, p.TypesInfo, true)
	sp.Build()
	return prog, sp
}

// steps reads the packages, each with an SSA program of its own. So nothing of a package stays when its unit is made.
func (r *reader) steps(ps []*packages.Package, out func(Unit)) {
	if len(ps) == 0 {
		return
	}
	fset = ps[0].Fset
	isOwn = func(p *types.Package) bool { return p != nil && r.units[p.Path()] != nil }
	var wait sync.WaitGroup
	var lock sync.Mutex
	next := make(chan int)
	for range min(runtime.GOMAXPROCS(0), len(ps)) {
		wait.Go(func() {
			for i := range next {
				u := r.unit(ps[i])
				ps[i].Syntax, ps[i].TypesInfo = nil, nil
				lock.Lock()
				out(u)
				lock.Unlock()
			}
		})
	}
	for i := range ps {
		next <- i
	}
	close(next)
	wait.Wait()
}

func (r *reader) unit(p *packages.Package) Unit {
	u := Unit{Name: p.PkgPath}
	if p.TypesInfo != nil {
		r.declare(p, &u, false)
	}
	if g, bad := r.broken(p); bad {
		u.Gaps = append(u.Gaps, g)
		w := &writer{r: r, src: p, info: p.TypesInfo, said: map[said]bool{}, out: map[Name]bool{}, forms: map[Name]bool{}, impls: map[string]bool{}, unit: u}
		for _, path := range sorted(p.Imports) {
			if q := p.Imports[path]; r.units[q.PkgPath] != nil && q.Types != nil {
				w.unread(q.Types)
			}
		}
		w.heads()
		return w.unit
	}
	prog, sp := program(p)
	if sp == nil {
		u.Gaps = append(u.Gaps, Gap{Why: p.PkgPath + " has no code"})
		return u
	}
	w := &writer{r: r, prog: prog, pkg: sp, src: p, info: p.TypesInfo, said: map[said]bool{}, unit: u, impls: map[string]bool{}, out: map[Name]bool{}, forms: map[Name]bool{}, params: map[*types.TypeParam]Name{},
		unsafe: p.Imports["unsafe"] != nil, owners: map[types.Object]int{}, numbers: map[ast.Node]number{}}
	w.spoken(r.units[p.PkgPath].speaks)
	w.generics()
	w.linked()
	w.unnamed()
	w.all()
	if init, m := sp.Func("init"), sp.Func("main"); init != nil && m != nil && p.Name == "main" { // the language calls it first
		w.calls(Call{Site: Name{w.unit.Name, nameOf(m).Text, w.at(m.Pos())}, Callee: Callee{IsCallee: CalleeKnown, Known: nameOf(init)}})
	}
	w.leftOut()
	if r.units[p.PkgPath].unread {
		w.unread(p.Types)
	}
	if p.Name != "main" {
		w.others()
	}
	return w.unit
}

// heads gives the functions of a package that does not compile, with their parameters and without steps. What they run is not known, and the gap says so, but Go lets nobody
// call one as a value with another number of arguments.
func (w *writer) heads() {
	if w.info == nil {
		return
	}
	for _, file := range w.src.Syntax {
		for _, x := range file.Decls {
			d, ok := x.(*ast.FuncDecl)
			if !ok {
				continue
			}
			f, ok := w.info.Defs[d.Name].(*types.Func)
			if !ok || d.Name.Name == "_" || d.Name.Name == "init" {
				continue
			}
			h := Fn{Name: funcName(f), Line: w.at(f.Pos()), Method: d.Recv != nil}
			n := f.Signature().Params().Len()
			if h.Method {
				n++
			}
			for i := range n {
				h.Params = append(h.Params, h.Name.sub(fmt.Sprintf("(%d)", i)))
			}
			w.unit.Fns = append(w.unit.Fns, h)
			w.form(h.Name, f.Signature(), receiver(f.Signature()))
		}
	}
}

// others: a program that imports this package can make a value of each exported type, and give it to whoever asks for an interface.
func (w *writer) others() {
	for _, name := range w.pkg.Pkg.Scope().Names() {
		t, ok := w.pkg.Pkg.Scope().Lookup(name).(*types.TypeName)
		if !ok || !t.Exported() || t.IsAlias() || types.IsInterface(t.Type()) {
			continue
		}
		for _, x := range []types.Type{t.Type(), types.NewPointer(t.Type())} {
			if types.NewMethodSet(x).Len() > 0 {
				w.inst(libVal.Obj.At, x)
			}
		}
	}
}

// tests gives the declarations and the references of tests, and no steps: a walk from a program must not go through the mock of a test.
func (r *reader) tests(ps []*packages.Package, out func(Unit)) {
	all := map[string]Unit{}
	for _, p := range ps {
		fset = p.Fset
		of := testsOf(p)
		if of == "" || p.TypesInfo == nil {
			continue
		}
		u := all[of+testUnit]
		u.Name, u.Test = of+testUnit, true
		r.declare(p, &u, true)
		if g, bad := r.broken(p); bad {
			u.Gaps = append(u.Gaps, g)
		}
		all[u.Name] = u
	}
	for _, name := range sorted(all) {
		out(all[name])
	}
}

type writer struct {
	r        *reader
	prog     *ssa.Program
	pkg      *ssa.Package
	src      *packages.Package
	info     *types.Info
	unit     Unit
	fn       *ssa.Function
	name     Name
	n        int
	unsafe   bool // it imports unsafe, so a variable can be used as a list
	unsafely []types.Type
	said     map[said]bool
	impls    map[string]bool
	forms    map[Name]bool // the functions, and the places that are called, whose type is said
	out      map[Name]bool // the objects of libraries whose fields are said
	// the place with the types that a type parameter can be
	params   map[*types.TypeParam]Name
	insides  typeutil.Map // what reflection finds in a type
	richly   typeutil.Map
	owners   map[types.Object]int // how many functions without a name it has
	numbers  map[ast.Node]number
	pulls    map[string]string // by go:linkname, the other name of a function without a body
	assembly map[string]*asm   // what the assembly of the package has, by the name of the function
}

func (w *writer) own(p *types.Package) bool { return p != nil && w.r.units[p.Path()] != nil }

// said is a step that was written already.
type said struct {
	d, s Name
	kind int
	n    int
	text string
}

// ownVal is a value that a library made by itself: nothing of the project is in it (`own` in Ir/Only.lean).
var ownVal = Val{IsVal: ValObj, Obj: Obj{Name{"", " box", "its own box"}, 0}}

// libVal is a value of the code outside of the project.
var libVal = Val{IsVal: ValObj, Obj: Obj{Name{"", "", "outside"}, 0}}

func (w *writer) once(k said) bool {
	if k.d == (Name{}) || w.said[k] {
		return false
	}
	w.said[k] = true
	return true
}

func (w *writer) is(d Name, v Val) {
	k := said{d: d, kind: 1 + v.IsVal, text: v.Text + v.Inst + strings.Join(v.Mix, "\x00")}
	switch v.IsVal {
	case ValFunc:
		k.s = v.Func
	case ValObj:
		k.s, k.n = v.Obj.At, v.Obj.Size
	}
	if w.once(k) {
		w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepIs, Is: Is{d, v}})
	}
}

func (w *writer) copy(d, s Name) {
	if d != s && s != (Name{}) && w.once(said{d: d, s: s}) {
		w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCopy, Copy: Copy{d, s}})
	}
}

func (w *writer) load(d, p Name, path string) {
	if p != (Name{}) && w.once(said{d: d, s: p, kind: 10, text: path}) {
		w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepLoad, Load: Load{d, p, path}})
	}
}

func (w *writer) store(p Name, path string, s Name) {
	if s != (Name{}) && w.once(said{d: p, s: s, kind: 11, text: path}) {
		w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepStore, Store: Store{p, path, s}})
	}
}

func (w *writer) dark(d Name, why string) {
	if w.once(said{d: d, kind: 12}) {
		w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepDark, Dark: Dark{d, why}})
	}
}

func (w *writer) calls(c Call) { w.unit.Steps = append(w.unit.Steps, Step{IsStep: StepCall, Call: c}) }

// form says the type of a function, or of what is called at this place. Go gives a function only to a place that has the same type, but for the name of the type.
// `recv` is for a method: `T.Run` takes its object first.
func (w *writer) form(n Name, s *types.Signature, recv types.Type) {
	if n.Text == "" || w.forms[n] {
		return
	}
	w.forms[n] = true
	w.unit.Refs = append(w.unit.Refs, Ref{n, n, "form", written(s)})
	if recv != nil {
		ps := []*types.Var{types.NewParam(token.NoPos, nil, "", recv)}
		for p := range s.Params().Variables() {
			ps = append(ps, p)
		}
		w.unit.Refs = append(w.unit.Refs, Ref{n, n, "form", written(types.NewSignatureType(nil, nil, nil, types.NewTuple(ps...), s.Results(), s.Variadic()))})
	}
}

func (w *writer) local(s string) Name { return Name{w.unit.Name, "", w.name.Text + s} }
func (w *writer) fresh(t types.Type) Name {
	w.n++
	return ofType(w.local(fmt.Sprintf(" ~%d", w.n)), t)
}

// ofType marks a place that can hold only lists of texts (`Name.isText` in Ir/Text.lean). A question about calls leaves it out.
func ofType(n Name, t types.Type) Name {
	if t != nil && !carries(t) && !isString(t) && !strings.HasPrefix(n.Text, "'") {
		n.Text = "'" + n.Text
	}
	return n
}

func (w *writer) site(p token.Pos) Name {
	return Name{w.unit.Name, w.name.Text, w.at(p)}
}

func (w *writer) at(p token.Pos) string {
	if !p.IsValid() {
		return ""
	}
	q := fset.Position(p)
	return fmt.Sprintf("%s:%d", w.r.rel(q.Filename), q.Line)
}

func receiver(s *types.Signature) types.Type {
	if s.Recv() == nil {
		return nil
	}
	return s.Recv().Type()
}

func nameOf(f *ssa.Function) Name {
	if o := f.Origin(); o != nil {
		f = o
	}
	if o, ok := f.Object().(*types.Func); ok {
		n := funcName(o)
		if o.Name() == "init" && o.Signature().Recv() == nil { // a package can have many
			n.Text = o.Pkg().Path() + "." + f.Name()
		}
		return n
	}
	u := ""
	if p := f.Package(); p != nil {
		u = p.Pkg.Path()
	}
	if f.Parent() != nil {
		return Name{u, "", nameOf(f.Parent()).Text + "$" + f.Name()}
	}
	return Name{u, "", u + "." + f.Name()}
}

func funcName(o *types.Func) Name {
	o = o.Origin()
	u := ""
	if o.Pkg() != nil {
		u = o.Pkg().Path()
	}
	return Name{u, o.Name(), o.FullName()}
}

// safely: if the reader fails in a function, only what this function does is not known.
func (w *writer) safely(f *ssa.Function) {
	n := len(w.unit.Fns)
	defer func() {
		if e := recover(); e != nil {
			w.unit.Gaps = append(w.unit.Gaps, Gap{Src: nameOf(f), Why: fmt.Sprintf("the reader failed in this function: %v", e), At: w.at(f.Pos())})
			if len(w.unit.Fns) > n {
				for _, o := range w.unit.Fns[n].Outs {
					w.dark(o, "the reader failed here")
				}
			}
		}
	}()
	w.function(f)
}

// all goes through the functions of the package, always in the same order.
func (w *writer) all() {
	var fn func(f *ssa.Function)
	fn = func(f *ssa.Function) {
		w.safely(f)
		for _, a := range f.AnonFuncs {
			fn(a)
		}
	}
	for _, name := range sorted(w.pkg.Members) {
		if f, ok := w.pkg.Members[name].(*ssa.Function); ok && name != "_" && (f.Synthetic == "" || name == "init") {
			fn(f)
		}
	}
	for _, f := range w.src.Syntax { // the methods
		for _, d := range f.Decls {
			if d, ok := d.(*ast.FuncDecl); ok {
				if o, ok := w.info.Defs[d.Name].(*types.Func); ok && d.Recv != nil && o.Name() != "_" {
					if g := w.prog.FuncValue(o); g != nil {
						fn(g)
					}
				}
			}
		}
	}
}

// inOrder gives the keys as they stand in the source.
func inOrder[V any](m map[*ast.Ident]V) []*ast.Ident {
	out := make([]*ast.Ident, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Pos() < out[j].Pos() })
	return out
}

// linknames gives the two names of each `//go:linkname local remote`.
func linknames(files []*ast.File) (out []link) {
	for _, f := range files {
		for _, g := range f.Comments {
			for _, c := range g.List {
				if s := strings.Fields(c.Text); len(s) == 3 && s[0] == "//go:linkname" && !strings.HasPrefix(strings.TrimLeft(s[1], "_"), "cgo") {
					out = append(out, link{s[1], s[2], c.Pos()})
				}
			}
		}
	}
	return out
}
