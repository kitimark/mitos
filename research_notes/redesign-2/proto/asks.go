// zasks: each place where a package of the standard library asks a value for an interface that is not declared in that package.
package main

import (
	"fmt"
	"go/ast"
	"go/types"
	"path/filepath"

	"golang.org/x/tools/go/packages"
)

func main() {
	ps, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax}, "std")
	if err != nil {
		panic(err)
	}
	for _, p := range ps {
		ask := func(e ast.Expr, pos ast.Node) {
			t := p.TypesInfo.TypeOf(e)
			if t == nil {
				return
			}
			it, ok := t.Underlying().(*types.Interface)
			if !ok || it.NumMethods() == 0 {
				return
			}
			kind := "own"
			if n, ok := types.Unalias(t).(*types.Named); !ok {
				kind = "literal"
			} else if n.Obj().Pkg() == nil {
				kind = "error"
			} else if n.Obj().Pkg() != p.Types {
				kind = "other"
			} else if n.Obj().Parent() != p.Types.Scope() {
				kind = "local"
			}
			at := p.Fset.Position(pos.Pos())
			fmt.Printf("%s\t%s\t%s\t%s:%d\n", kind, p.PkgPath, types.TypeString(t, nil), filepath.Base(at.Filename), at.Line)
		}
		for _, f := range p.Syntax {
			ast.Inspect(f, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.TypeAssertExpr:
					if n.Type != nil {
						ask(n.Type, n)
					}
				case *ast.TypeSwitchStmt:
					for _, c := range n.Body.List {
						for _, t := range c.(*ast.CaseClause).List {
							ask(t, t)
						}
					}
				case *ast.CallExpr: // errors.AsType, reflect.TypeFor[I]
					if x, ok := n.Fun.(*ast.IndexExpr); ok {
						if s, ok := x.X.(*ast.SelectorExpr); ok && (s.Sel.Name == "TypeFor" || s.Sel.Name == "AsType") {
							ask(x.Index, n)
						}
					}
				}
				return true
			})
		}
	}
}
