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

// read gives the steps of these packages. What it imports comes from the compiled files, so nothing else is read from source.
func (r *reader) read(units []string) ([]Unit, error) {
	ps, err := packages.Load(&packages.Config{Dir: r.root, Mode: packages.LoadSyntax | packages.NeedModule}, units...)
	if err != nil {
		return nil, err
	}
	for _, p := range ps {
		if len(p.Errors) > 0 {
			return nil, fmt.Errorf("%s: %v", p.PkgPath, p.Errors[0])
		}
	}
	prog, sp := ssautil.Packages(ps, 0)
	prog.Build()
	fset = prog.Fset
	var out []Unit
	for i, p := range sp {
		if p == nil {
			return nil, fmt.Errorf("%s has no code", ps[i].PkgPath)
		}
		w := &writer{r: r, prog: prog, pkg: p, src: ps[i], info: ps[i].TypesInfo, said: map[said]bool{}, unit: Unit{Name: ps[i].PkgPath}, impls: map[string]bool{}, params: map[*types.TypeParam]Name{},
			unsafe: ps[i].Imports["unsafe"] != nil}
		w.generics()
		w.linked()
		w.all()
		w.leftOut()
		out = append(out, w.unit)
	}
	clear(mattersOf)
	clear(carriesOf)
	return out, nil
}

type writer struct {
	r      *reader
	prog   *ssa.Program
	pkg    *ssa.Package
	src    *packages.Package
	info   *types.Info
	unit   Unit
	fn     *ssa.Function
	name   Name
	n      int
	unsafe bool // it imports unsafe, so a variable can be used as a list
	said   map[said]bool
	impls  map[string]bool
	// the place with the types that a type parameter can be
	params   map[*types.TypeParam]Name
	insides  typeutil.Map // what reflection finds in a type
	richly   typeutil.Map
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

func (w *writer) gap(src Name, why string, at token.Pos) {
	w.unit.Gaps = append(w.unit.Gaps, Gap{src, why, w.at(at)})
}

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
