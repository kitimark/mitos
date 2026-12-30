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
// `func init() { hook = target }`. Such a place gets a reason that is a sentence of the answer: it is right, unless the build uses the tag.
//
// It can only be what the file names, so an answer about another function says nothing of the tag.
//
// Only what runs at the start of the program counts, in `init` or for a variable. A file that only declares other functions is not told about. Files for
// another system are not either.

// systems are the tags that Go sets itself.
var systems = strings.Fields(`aix android darwin dragonfly freebsd hurd illumos ios js linux nacl netbsd openbsd plan9 solaris wasip1 windows zos unix
	386 amd64 amd64p32 arm arm64 armbe arm64be loong64 mips mips64 mips64le mips64p32 mips64p32le mipsle ppc ppc64 ppc64le riscv riscv64 s390 s390x sparc sparc64 wasm
	cgo gc gccgo race msan asan ignore`)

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

// leftOut looks at the files that a build tag leaves out.
func (v *values) leftOut() {
	for _, p := range v.r.pkgs {
		for _, name := range p.IgnoredFiles {
			if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
				continue
			}
			f, err := parser.ParseFile(v.r.fset, name, nil, parser.SkipObjectResolution|parser.ParseComments)
			if err != nil || f.Name.Name != p.Name {
				continue
			}
			if tag := tagFor(name, f); tag != "" {
				t := tagged{v: v, in: p.Types, f: f, why: single(&spot{})}
				for _, d := range f.Decls {
					if x, ok := d.(*ast.FuncDecl); !ok || x.Recv == nil && x.Name.Name == "init" {
						ast.Inspect(d, t.fills)
					}
				}
				if len(t.why.out) == 0 {
					continue
				}
				rel, _ := v.r.fromRoot(name)
				t.why.unknown = fmt.Sprintf("%s is left out by the build tag `%s`", rel, tag)
				t.why.among = v.r.group("names in "+rel+" for "+v.r.unit, nil, namesIn(f))
				v.r.lines = append(v.r.lines, line{Unless: fmt.Sprintf("the build uses the tag `%s`, for %s", tag, rel), Holes: []string{t.why.unknown}})
			}
		}
	}
}

func namesIn(f *ast.File) set {
	words := set{}
	ast.Inspect(f, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && id != f.Name {
			words[id.Name] = true
		}
		return true
	})
	return words
}

type tagged struct {
	v   *values
	in  *types.Package
	f   *ast.File
	why *spot
}

// fills gives the reason to each place that a statement puts something into.
func (t tagged) fills(n ast.Node) bool {
	switch n := n.(type) {
	case *ast.AssignStmt:
		if n.Tok == token.ASSIGN {
			for _, l := range n.Lhs {
				if o, ok := t.object(l).(*types.Var); ok && t.v.holds(o.Type()) {
					t.v.add(t.v.variable(o), t.why, n.Pos())
				}
			}
		}
	case *ast.CallExpr:
		f, ok := t.object(n.Fun).(*types.Func)
		if !ok || f.Pkg() == nil || !t.v.read[f.Pkg()] {
			break
		}
		ps := f.Signature().Params()
		for i, a := range n.Args {
			if _, plain := ast.Unparen(a).(*ast.BasicLit); !plain && ps.Len() > 0 {
				if i = min(i, ps.Len()-1); t.v.holds(ps.At(i).Type()) {
					t.v.add(t.v.param(t.v.function(f, false), i), t.why, a.Pos())
				}
			}
		}
	}
	return true
}

// object finds what an expression names among what the other files declare. The file itself has no types.
func (t tagged) object(e ast.Expr) types.Object {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return t.in.Scope().Lookup(e.Name)
	case *ast.IndexExpr:
		return t.object(e.X)
	case *ast.StarExpr:
		return t.object(e.X)
	case *ast.SelectorExpr:
		if x := t.object(e.X); x != nil {
			o, _, _ := types.LookupFieldOrMethod(x.Type(), true, t.in, e.Sel.Name)
			return o
		}
		x, ok := e.X.(*ast.Ident)
		if !ok {
			return nil
		}
		for _, i := range t.f.Imports {
			name, _ := strconv.Unquote(i.Path.Value)
			for _, p := range t.v.r.pkgs {
				if p.PkgPath == name && (i.Name == nil && p.Name == x.Name || i.Name != nil && i.Name.Name == x.Name) {
					return p.Types.Scope().Lookup(e.Sel.Name)
				}
			}
		}
	}
	return nil
}
