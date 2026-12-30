// The forms of code that the Go of this machine knows, one in each line: its name, whether a program can be searched for it, and the cases
// that have it. `mitos-coverage forms` compares them with go.tsv. Nothing here is typed by hand: the nodes come from go/ast, the kinds of
// types and of selections from go/types, the functions from the universe, and the places where a value gets another type from the compiler.
package main

import (
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strings"
)

func check(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func main() {
	searched := map[string]map[string]bool{} // a form, and the cases that have it
	named := map[string]bool{}               // forms that no search finds
	imp := importer.ForCompiler(token.NewFileSet(), "source", nil)

	// Each type of go/ast that is a node, and each type of go/types that is a type.
	kinds := func(path, of, prefix string) {
		p, err := imp.Import(path)
		check(err)
		it := p.Scope().Lookup(of).Type().Underlying().(*types.Interface)
		for _, n := range p.Scope().Names() {
			t, ok := p.Scope().Lookup(n).(*types.TypeName)
			if ok && t.Exported() && !types.IsInterface(t.Type()) && types.Implements(types.NewPointer(t.Type()), it) {
				if prefix == "node " {
					searched[prefix+n] = map[string]bool{}
				} else {
					named[prefix+n] = true
				}
			}
		}
	}
	kinds("go/ast", "Node", "node ")
	kinds("go/types", "Type", "type ")
	p, err := imp.Import("go/types")
	check(err)
	for _, n := range p.Scope().Names() {
		if c, ok := p.Scope().Lookup(n).(*types.Const); ok && strings.HasSuffix(c.Type().String(), "types.SelectionKind") {
			named["selection "+n] = true
		}
	}
	for prefix, scope := range map[string]*types.Scope{"": types.Universe, "unsafe.": types.Unsafe.Scope()} {
		for _, n := range scope.Names() {
			if _, ok := scope.Lookup(n).(*types.Builtin); ok {
				searched["builtin "+prefix+n] = map[string]bool{}
			}
		}
	}

	// Where the compiler writes down that a value gets another type.
	writer, err := parser.ParseFile(token.NewFileSet(), filepath.Join(runtime.GOROOT(), "src/cmd/compile/internal/noder/writer.go"), nil, 0)
	check(err)
	for _, d := range writer.Decls {
		f, ok := d.(*ast.FuncDecl)
		if !ok {
			continue
		}
		var stack []ast.Node
		ast.Inspect(f, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			stack = append(stack, n)
			c, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			if s, ok := c.Fun.(*ast.SelectorExpr); ok && slices.Contains([]string{"implicitConvExpr", "convertExpr", "multiExpr", "convRTTI"}, s.Sel.Name) {
				where := f.Name.Name
				for _, up := range stack {
					if cc, ok := up.(*ast.CaseClause); ok && len(cc.List) > 0 {
						where += " " + strings.TrimPrefix(types.ExprString(cc.List[0]), "*syntax.")
					}
				}
				named["converts in "+where] = true
			}
			return true
		})
	}

	// What the cases have.
	for _, dir := range os.Args[1:] {
		files, err := filepath.Glob(filepath.Join(dir, "*.txt"))
		check(err)
		for _, file := range files {
			name := filepath.Base(dir) + "/" + strings.TrimSuffix(filepath.Base(file), ".txt")
			text, err := os.ReadFile(file)
			check(err)
			for _, part := range strings.Split("\n"+string(text), "\n== ")[1:] {
				path, code, _ := strings.Cut(part, "\n")
				if !strings.HasSuffix(path, ".go") {
					continue
				}
				// A form that is newer than this Go is an error here, and all around it is still read.
				f, _ := parser.ParseFile(token.NewFileSet(), name, code, parser.ParseComments)
				if f == nil {
					continue
				}
				ast.Inspect(f, func(n ast.Node) bool {
					if n == nil {
						return true
					}
					has := func(form string) {
						if cases, ok := searched[form]; ok {
							cases[name] = true
						}
					}
					has("node " + reflect.TypeOf(n).Elem().Name())
					if c, ok := n.(*ast.Comment); ok && strings.HasPrefix(c.Text, "//go:") {
						has("node Directive") // the parser leaves it in the comment
					}
					if c, ok := n.(*ast.CallExpr); ok {
						has("builtin " + types.ExprString(c.Fun))
					}
					return true
				})
			}
		}
	}
	for _, f := range slices.Sorted(maps.Keys(searched)) {
		fmt.Printf("%s\tyes\t%s\n", f, strings.Join(slices.Sorted(maps.Keys(searched[f])), " "))
	}
	for _, f := range slices.Sorted(maps.Keys(named)) {
		fmt.Printf("%s\tno\t\n", f)
	}
}
