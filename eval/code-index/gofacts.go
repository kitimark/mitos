// Command gofacts writes the facts of a Go checkout for mitos-code, all from Go's type checker. It does
// the work of scip-go, scipfacts and goimpl together.
//
//	cd <checkout> && gofacts [<package pattern>...] > facts.tsv
//
// The patterns are ./... by default. A module in the same checkout that go.mod replaces can be added by
// its path, and then its types are the same types as those that the main module sees.
package main

import (
	"bufio"
	"bytes"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"

	"golang.org/x/tools/go/packages"
)

type span struct{ start, end, line int }

type fact struct {
	path   string
	at     span
	symbol string
	in     string
}

// namer gives each object that a file can share with another file a symbol, in the grammar of scip-go.
type namer struct {
	fields map[*types.Var]string
	seen   map[*types.Package]bool
}

func pkgSymbol(p *types.Package) string { return "go/types `" + p.Path() + "`/" }

// scan notes which type declares each field of the package.
func (n *namer) scan(p *types.Package) {
	if n.seen[p] {
		return
	}
	n.seen[p] = true
	// `type A B` gives A the fields of B. They belong to the last type that starts before them.
	from := map[*types.Var]token.Pos{}
	var start token.Pos
	var walk func(t types.Type, owner string)
	walk = func(t types.Type, owner string) {
		switch t := t.(type) {
		case *types.Struct:
			for i := range t.NumFields() {
				f := t.Field(i)
				if old, ok := from[f]; start > f.Pos() || ok && old > start {
					continue
				}
				from[f] = start
				n.fields[f] = owner + f.Name() + "."
				walk(f.Type(), owner+f.Name()+".")
			}
		case *types.Pointer:
			walk(t.Elem(), owner)
		case *types.Slice:
			walk(t.Elem(), owner)
		case *types.Array:
			walk(t.Elem(), owner)
		case *types.Map:
			walk(t.Elem(), owner)
		}
	}
	for _, name := range p.Scope().Names() {
		start = p.Scope().Lookup(name).Pos()
		switch o := p.Scope().Lookup(name).(type) {
		case *types.TypeName:
			if t, ok := o.Type().(*types.Named); ok && !o.IsAlias() {
				walk(t.Underlying(), pkgSymbol(p)+name+"#")
			}
		case *types.Var:
			walk(o.Type(), pkgSymbol(p)+name+".")
		}
	}
}

func receiver(f *types.Func) *types.Named {
	r := f.Type().(*types.Signature).Recv()
	if r == nil {
		return nil
	}
	t := r.Type()
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem()
	}
	nt, _ := t.(*types.Named)
	return nt
}

func (n *namer) symbol(o types.Object) string {
	if p, ok := o.(*types.PkgName); ok {
		return pkgSymbol(p.Imported())
	}
	if o == nil || o.Pkg() == nil || o.Name() == "_" {
		return ""
	}
	p := o.Pkg()
	top := o.Parent() == p.Scope()
	switch o := o.(type) {
	case *types.TypeName:
		if top {
			return pkgSymbol(p) + o.Name() + "#"
		}
	case *types.Const:
		if top {
			return pkgSymbol(p) + o.Name() + "."
		}
	case *types.Func:
		o = o.Origin()
		if o.Type().(*types.Signature).Recv() == nil {
			return pkgSymbol(p) + o.Name() + "()."
		}
		if t := receiver(o); t != nil {
			if t.Obj().Parent() != p.Scope() {
				return "" // the type is local to a function
			}
			end := "()."
			if types.IsInterface(t) {
				end = "."
			}
			return pkgSymbol(p) + t.Obj().Name() + "#" + o.Name() + end
		}
	case *types.Var:
		o = o.Origin()
		if o.IsField() {
			n.scan(p)
			return n.fields[o]
		}
		if top {
			return pkgSymbol(p) + o.Name() + "."
		}
	}
	return ""
}

func check(err error) {
	if err != nil {
		panic(err)
	}
}

func main() {
	patterns := os.Args[1:]
	if len(patterns) == 0 {
		patterns = []string{"./..."}
	}
	root, err := os.Getwd()
	check(err)
	fset := token.NewFileSet()
	pkgs, err := packages.Load(&packages.Config{Fset: fset, Tests: true, Mode: packages.NeedName | packages.NeedFiles |
		packages.NeedCompiledGoFiles | packages.NeedTypes | packages.NeedImports | packages.NeedDeps | packages.NeedSyntax |
		packages.NeedTypesInfo | packages.NeedModule}, patterns...)
	check(err)
	if packages.PrintErrors(pkgs) > 0 {
		panic("the packages do not compile")
	}
	n := &namer{map[*types.Var]string{}, map[*types.Package]bool{}}
	at := func(id ast.Node) (string, span) {
		a, b := fset.PositionFor(id.Pos(), false), fset.PositionFor(id.End(), false)
		rel, err := filepath.Rel(root, a.Filename)
		if err != nil || strings.HasPrefix(rel, "..") {
			return "", span{}
		}
		return rel, span{a.Offset, b.Offset, a.Line}
	}
	seen := map[string]bool{}
	place := map[string]fact{}
	var defs, refs []fact
	for _, p := range pkgs {
		for _, f := range p.Syntax {
			path, _ := at(f.Name)
			if path == "" || seen[path] {
				continue // a file is in the package and again in its test variant
			}
			seen[path] = true
			for _, d := range f.Decls {
				visit := func(node ast.Node, in string) {
					ast.Inspect(node, func(x ast.Node) bool {
						id, ok := x.(*ast.Ident)
						if !ok {
							return true
						}
						if s := n.symbol(p.TypesInfo.Defs[id]); s != "" {
							_, sp := at(id)
							defs = append(defs, fact{path, sp, s, ""})
						}
						if s := n.symbol(p.TypesInfo.Uses[id]); s != "" {
							_, sp := at(id)
							refs = append(refs, fact{path, sp, s, in})
						}
						return true
					})
				}
				switch d := d.(type) {
				case *ast.FuncDecl:
					visit(d, n.symbol(p.TypesInfo.Defs[d.Name]))
				case *ast.GenDecl:
					for _, s := range d.Specs {
						switch s := s.(type) {
						case *ast.TypeSpec:
							visit(s, n.symbol(p.TypesInfo.Defs[s.Name]))
						case *ast.ValueSpec:
							visit(s, n.symbol(p.TypesInfo.Defs[s.Names[0]]))
						}
					}
				}
			}
		}
	}
	for _, d := range defs {
		if _, dup := place[d.symbol]; !dup {
			place[d.symbol] = d
		}
	}

	// Implementations, only among packages without their tests: a package and its test variant have
	// different types for one name, so a type of the one does not implement an interface of the other.
	var ifaces, concrete []*types.Named
	for _, p := range pkgs {
		if p.ID != p.PkgPath {
			continue
		}
		for _, name := range p.Types.Scope().Names() {
			o, ok := p.Types.Scope().Lookup(name).(*types.TypeName)
			if !ok || o.IsAlias() {
				continue
			}
			t, ok := o.Type().(*types.Named)
			if !ok || t.TypeParams().Len() > 0 {
				continue
			}
			if i, ok := t.Underlying().(*types.Interface); !ok {
				concrete = append(concrete, t)
			} else if i.NumMethods() > 0 {
				ifaces = append(ifaces, t)
			}
		}
	}
	type pair struct{ m, i string }
	impls := map[pair]bool{}
	for _, c := range concrete {
		ptr := types.NewPointer(c)
		ms := types.NewMethodSet(ptr)
		if ms.Len() == 0 {
			continue
		}
		for _, t := range ifaces {
			it := t.Underlying().(*types.Interface)
			if !types.Implements(ptr, it) {
				continue
			}
			for k := range it.NumMethods() {
				m := it.Method(k)
				// A promoted method belongs to the type that declares it, on both sides.
				a, b := n.symbol(ms.Lookup(m.Pkg(), m.Name()).Obj()), n.symbol(m)
				if _, ok := place[a]; ok && a != b && b != "" {
					impls[pair{a, b}] = true
				}
			}
		}
	}

	w := bufio.NewWriter(os.Stdout)
	defer w.Flush()
	fmt.Fprintf(w, "tool\tgo/types %s\n", runtime.Version())
	ids := map[string]int{}
	id := func(s string) int {
		if s == "" {
			return -1
		}
		if _, ok := ids[s]; !ok {
			ids[s] = len(ids)
			fmt.Fprintf(w, "sym\t%s\n", s)
		}
		return ids[s]
	}
	line := func(kind string, f fact, more ...int) {
		fmt.Fprintf(w, "%s\t%s\t%d\t%d\t%d", kind, f.path, f.at.start, f.at.end-f.at.start, f.at.line)
		for _, m := range more {
			fmt.Fprintf(w, "\t%d", m)
		}
		fmt.Fprintln(w)
	}
	for _, d := range defs {
		line("def", d, id(d.symbol))
	}
	for _, r := range refs {
		a, b := id(r.symbol), id(r.in)
		line("ref", r, a, b)
	}
	var ps []pair
	for p := range impls {
		ps = append(ps, p)
	}
	sort.Slice(ps, func(i, j int) bool { return ps[i].m+ps[i].i < ps[j].m+ps[j].i })
	for _, p := range ps {
		a, b := id(p.m), id(p.i)
		line("impl", place[p.m], a, b)
	}
	out, err := exec.Command("git", "ls-files", "-z", "*.go").Output()
	check(err)
	skips := 0
	for _, p := range bytes.Split(out, []byte{0}) {
		if len(p) > 0 && !seen[string(p)] {
			skips++
			fmt.Fprintf(w, "skip\t%s\n", p)
		}
	}
	fmt.Fprintln(os.Stderr, len(seen), "files,", len(defs), "definitions,", len(refs), "uses,", len(ps), "implementations,", skips, "files not read")
}
