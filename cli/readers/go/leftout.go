package main

import (
	"fmt"
	"go/ast"
	"go/build"
	"go/build/constraint"
	"go/parser"
	"go/token"
	"go/types"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

// A file that the build leaves out by a tag of the project itself, such as `//go:build extra`, can put a function into a place that the other files call:
// `func init() { hook = target }`. What is in such a place is not known. Only what runs at the start of the program counts, in `init` or for a variable:
// a file that only declares other functions changes nothing for the files that are read. Files for another system are not in this program.

// systems are the tags that Go sets itself.
var systems = strings.Fields(`aix android darwin dragonfly freebsd hurd illumos ios js linux nacl netbsd openbsd plan9 solaris wasip1 windows zos unix
	386 amd64 amd64p32 arm arm64 armbe arm64be loong64 mips mips64 mips64le mips64p32 mips64p32le mipsle ppc ppc64 ppc64le riscv riscv64 s390 s390x sparc sparc64 wasm
	cgo gc gccgo race msan asan ignore compiler_bootstrap`)

// tagFor gives the one tag with which the build takes a file that it leaves out.
func tagFor(name string, f *ast.File) string {
	for _, g := range f.Comments {
		if g.Pos() > f.Package {
			break
		}
		for _, l := range g.List {
			x, err := constraint.Parse(l.Text)
			if err != nil || !constraint.IsGoBuild(l.Text) {
				continue
			}
			var tags []string
			x.Eval(func(tag string) bool { tags = append(tags, tag); return true })
			x.Eval(func(tag string) bool { tags = append(tags, tag); return false })
			for _, tag := range tags {
				c := build.Default
				c.BuildTags = append(slices.Clone(c.BuildTags), tag)
				if ok, err := c.MatchFile(filepath.Dir(name), filepath.Base(name)); ok && err == nil && !slices.Contains(systems, tag) && !strings.HasPrefix(tag, "go1") {
					return tag
				}
			}
		}
	}
	return ""
}

func (w *writer) leftOut() {
	for _, name := range w.src.IgnoredFiles {
		if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		f, err := parser.ParseFile(token.NewFileSet(), name, nil, parser.SkipObjectResolution|parser.ParseComments)
		if err != nil || f.Name.Name != w.src.Name {
			continue
		}
		tag := tagFor(name, f)
		if tag == "" {
			continue
		}
		why := fmt.Sprintf("%s is left out by the build tag `%s`", w.r.rel(name), tag)
		for _, d := range f.Decls {
			if x, ok := d.(*ast.FuncDecl); !ok || x.Recv == nil && x.Name.Name == "init" {
				ast.Inspect(d, func(n ast.Node) bool { w.fills(f, n, why); return true })
			}
		}
	}
}

// fills: what this code can put into a variable, or give to a function, of the files that are read.
func (w *writer) fills(f *ast.File, n ast.Node, why string) {
	written := func(e ast.Expr) {
		v, ok := w.named(f, e).(*types.Var)
		if !ok || !matters(v.Type()) {
			return
		}
		if v.IsField() {
			if x := w.named(f, ast.Unparen(e).(*ast.SelectorExpr).X); x != nil {
				if of := owner(x.Type(), v); of != nil {
					w.field(v, typeName(of), "any")
					w.dark(w.field(v, typeName(of), "far"), why)
				}
			}
			return
		}
		w.dark(Name{v.Pkg().Path(), v.Name(), v.Pkg().Path() + "." + v.Name()}, why)
		if s := structOf(v.Type()); s != nil {
			for g := range s.Fields() {
				if matters(g.Type()) && structOf(g.Type()) == nil {
					w.field(g, typeName(v.Type()), "any")
					w.dark(w.field(g, typeName(v.Type()), "far"), why)
				}
			}
		}
	}
	switch n := n.(type) {
	case *ast.Ident, *ast.SelectorExpr: // what it can put there
		if g, ok := w.named(f, n.(ast.Expr)).(*types.Func); ok && w.own(g.Pkg()) {
			w.is(Name{w.unit.Name, "", "left out of the build"}, Val{IsVal: ValFunc, Func: funcName(g)})
		}
	case *ast.AssignStmt:
		for _, l := range n.Lhs {
			if n.Tok == token.ASSIGN {
				written(l)
			}
		}
	case *ast.UnaryExpr:
		if n.Op == token.AND {
			written(n.X)
		}
	case *ast.CallExpr:
		if g, ok := w.named(f, n.Fun).(*types.Func); ok && w.own(g.Pkg()) {
			x := funcName(g)
			k := 0
			if g.Signature().Recv() != nil {
				k = 1
			}
			for i := range g.Signature().Params().Len() {
				if matters(g.Signature().Params().At(i).Type()) {
					w.dark(ofType(x.sub(fmt.Sprintf("(%d)", i+k)), g.Signature().Params().At(i).Type()), why)
				}
			}
		}
	}
}

// owner is the struct in t that has this field.
func owner(t types.Type, v *types.Var) types.Type {
	for range 8 {
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
		}
		s := structOf(t)
		if s == nil {
			return nil
		}
		next := types.Type(nil)
		for f := range s.Fields() {
			if f.Origin() == v.Origin() {
				return t
			}
			if f.Embedded() {
				if o, _, _ := types.LookupFieldOrMethod(f.Type(), true, v.Pkg(), v.Name()); o == v {
					next = f.Type()
				}
			}
		}
		if next == nil {
			return nil
		}
		t = next
	}
	return nil
}

// named finds what an expression names among what the other files declare. The file itself has no types.
func (w *writer) named(f *ast.File, e ast.Expr) types.Object {
	in := w.src.Types
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return in.Scope().Lookup(e.Name)
	case *ast.IndexExpr:
		return w.named(f, e.X)
	case *ast.StarExpr:
		return w.named(f, e.X)
	case *ast.SelectorExpr:
		if x := w.named(f, e.X); x != nil {
			o, _, _ := types.LookupFieldOrMethod(x.Type(), true, in, e.Sel.Name)
			return o
		}
		x, ok := e.X.(*ast.Ident)
		if !ok {
			return nil
		}
		for _, i := range f.Imports {
			path, _ := strconv.Unquote(i.Path.Value)
			for _, p := range in.Imports() {
				if p.Path() == path && (i.Name == nil && p.Name() == x.Name || i.Name != nil && i.Name.Name == x.Name) {
					return p.Scope().Lookup(e.Sel.Name)
				}
			}
		}
	}
	return nil
}
