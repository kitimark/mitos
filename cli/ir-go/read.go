package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"sort"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
	"golang.org/x/tools/go/types/typeutil"
)

var fset *token.FileSet // of the packages that are read now

// read gives these units. What it imports comes from the compiled files, so nothing else is read from source.
func (r *reader) read(units []string) ([]Unit, error) {
	byDir := map[*module][]string{} // each module by itself
	var mods []*module
	for _, u := range units {
		if r.units[u] == nil {
			r.units[u] = &unit{failed: u + " is no package now"}
		}
		if m := r.units[u].mod; r.units[u].failed == "" {
			if byDir[m] == nil {
				mods = append(mods, m)
			}
			byDir[m] = append(byDir[m], u)
		}
	}
	out := map[string]Unit{}
	for _, m := range mods {
		var code, tests []string
		for _, u := range byDir[m] {
			if p, ok := strings.CutSuffix(u, testUnit); ok {
				tests = append(tests, p)
			} else {
				code = append(code, u)
			}
		}
		if len(code) > 0 {
			ps, err := packages.Load(m.config(packages.LoadSyntax), code...)
			if err != nil {
				return nil, err
			}
			r.steps(ps, out)
		}
		if len(tests) > 0 {
			c := m.config(packages.LoadSyntax | packages.NeedForTest)
			c.Tests = true
			ps, err := packages.Load(c, tests...)
			if err != nil {
				return nil, err
			}
			r.tests(ps, out)
		}
		clear(mattersOf)
		clear(carriesOf)
	}
	all := make([]Unit, 0, len(units))
	for _, u := range units {
		x := out[u]
		x.Name = u
		x.Asked = r.asked(u)
		x.Imports = r.units[u].imports
		if why := r.units[u].failed; why != "" {
			x.Gaps = append(x.Gaps, Gap{Why: why, At: u + ":1"})
		}
		all = append(all, x)
	}
	return all, nil
}

// broken says that a package does not compile. What the type checker knows of it all the same is used, but nobody knows what it runs.
func (r *reader) broken(p *packages.Package) (Gap, bool) {
	if len(p.Errors) == 0 && !p.IllTyped {
		return Gap{}, false
	}
	why := p.PkgPath + " does not compile"
	at := ""
	if len(p.Errors) > 0 {
		if x := strings.Split(p.Errors[0].Pos, ":"); len(x) > 1 {
			at = r.rel(x[0]) + ":" + x[1]
		}
		msg, _, _ := strings.Cut(p.Errors[0].Msg, "\n")
		why += ": " + msg
	}
	return Gap{Why: why, At: at}, true
}

func (r *reader) steps(ps []*packages.Package, out map[string]Unit) {
	var whole []*packages.Package
	fset = nil
	for _, p := range ps {
		fset = p.Fset
		u := Unit{Name: p.PkgPath}
		if p.TypesInfo != nil {
			r.declare(p, &u, false)
		}
		if g, bad := r.broken(p); bad {
			u.Gaps = append(u.Gaps, g)
		} else {
			whole = append(whole, p)
		}
		out[p.PkgPath] = u
	}
	prog, sp := ssautil.Packages(whole, 0)
	for i, p := range sp {
		if p == nil {
			continue
		}
		p.Build()
		src := whole[i]
		w := &writer{r: r, prog: prog, pkg: p, src: src, info: src.TypesInfo, said: map[said]bool{}, unit: out[src.PkgPath], impls: map[string]bool{}, params: map[*types.TypeParam]Name{},
			unsafe: src.Imports["unsafe"] != nil, owners: map[types.Object]int{}, numbers: map[ast.Node]number{}}
		w.generics()
		w.linked()
		w.unnamed()
		w.all()
		if init := p.Func("init"); init != nil && p.Func("main") != nil && src.Name == "main" { // the language calls it first
			m := p.Func("main")
			w.calls(Call{Site: Name{w.unit.Name, nameOf(m).Text, w.at(m.Pos())}, Callee: Callee{IsCallee: CalleeKnown, Known: nameOf(init)}})
		}
		w.leftOut()
		out[src.PkgPath] = w.unit
	}
}

// tests gives the declarations and the references of tests, and no steps: a walk from a program must not go through the mock of a test.
func (r *reader) tests(ps []*packages.Package, out map[string]Unit) {
	for _, p := range ps {
		fset = p.Fset
		of := testsOf(p)
		if of == "" || p.TypesInfo == nil {
			continue
		}
		u := out[of+testUnit]
		u.Name, u.Test = of+testUnit, true
		r.declare(p, &u, true)
		if g, bad := r.broken(p); bad {
			u.Gaps = append(u.Gaps, g)
		}
		out[u.Name] = u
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

func (w *writer) local(s string) Name { return Name{w.unit.Name, "", w.name.Text + s} }
func (w *writer) fresh() Name         { w.n++; return w.local(fmt.Sprintf(" ~%d", w.n)) }
func (w *writer) site(p token.Pos) Name {
	return Name{w.unit.Name, w.name.Text, w.at(p)}
}

func (w *writer) at(p token.Pos) string {
	if !p.IsValid() {
		return ""
	}
	q := w.prog.Fset.Position(p)
	return fmt.Sprintf("%s:%d", w.r.rel(q.Filename), q.Line)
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

// all goes through the functions of the package, always in the same order.
func (w *writer) all() {
	var fn func(f *ssa.Function)
	fn = func(f *ssa.Function) {
		w.function(f)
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
func linknames(files []*ast.File) (out [][2]string) {
	for _, f := range files {
		for _, g := range f.Comments {
			for _, c := range g.List {
				if s := strings.Fields(c.Text); len(s) == 3 && s[0] == "//go:linkname" && !strings.HasPrefix(strings.ToLower(s[1]), "_cgo") {
					out = append(out, [2]string{s[1], s[2]})
				}
			}
		}
	}
	return out
}
