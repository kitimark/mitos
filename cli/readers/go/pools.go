package main

import (
	"go/ast"
	"go/types"

	"golang.org/x/tools/go/packages"
)

// Each `sync.Pool` in a variable of a package or in a field has its own `New`. For any other field all values of its type are one place, and `Get` of one pool
// led to what every pool of the repository makes. A pool must not be copied, as `go vet` says. If the repository copies one all the same, there is one place.

// findPools notes which variable each literal of a pool is for. It comes before any of them is read.
func (v *values) findPools(pkgs []*packages.Package) {
	for _, p := range pkgs {
		keep := func(o types.Object, e ast.Expr) {
			l, ok := ast.Unparen(e).(*ast.CompositeLit)
			if x := ownsPool(o); ok && x != nil && isPool(p.TypesInfo.Types[l].Type) {
				v.poolLits[l] = x
			}
		}
		for _, f := range p.Syntax {
			var up []ast.Node
			ast.Inspect(f, func(n ast.Node) bool {
				if n == nil {
					up = up[:len(up)-1]
					return true
				}
				if e, ok := n.(ast.Expr); ok && !v.poolCopied && len(up) > 0 {
					t := p.TypesInfo.Types[e]
					_, literal := ast.Unparen(e).(*ast.CompositeLit)
					v.poolCopied = !literal && t.IsValue() && isPool(t.Type) && copies(e, up[len(up)-1])
				}
				switch n := n.(type) {
				case *ast.ValueSpec:
					for i := range min(len(n.Names), len(n.Values)) {
						keep(p.TypesInfo.Defs[n.Names[i]], n.Values[i])
					}
				case *ast.AssignStmt:
					for i := range min(len(n.Lhs), len(n.Rhs)) {
						if _, there := ast.Unparen(n.Lhs[i]).(*ast.StarExpr); !there {
							keep(object(p.TypesInfo, n.Lhs[i]), n.Rhs[i])
						}
					}
				case *ast.CompositeLit:
					st := structOf(p.TypesInfo.Types[n].Type)
					for i, e := range n.Elts {
						if kv, ok := e.(*ast.KeyValueExpr); ok {
							keep(object(p.TypesInfo, kv.Key), kv.Value)
						} else if st != nil && i < st.NumFields() {
							keep(st.Field(i), e)
						}
					}
				}
				up = append(up, n)
				return true
			})
		}
	}
}

// copies says whether the value of an expression goes on to something else, by what is around it.
func copies(e ast.Expr, around ast.Node) bool {
	switch n := around.(type) {
	case *ast.SelectorExpr, *ast.UnaryExpr, *ast.ParenExpr: // `p.Get`, `&p`, and what is around the parentheses is asked too
		return false
	case *ast.AssignStmt:
		for _, l := range n.Lhs {
			if l == e {
				return false
			}
		}
	}
	return true
}

func isPool(t types.Type) bool {
	if t == nil {
		return false
	}
	_, pointer := types.Unalias(t).(*types.Pointer)
	return !pointer && isType(t, "sync", "Pool")
}

// isNew says that something is the field `New` of a pool.
func isNew(o types.Object) bool {
	x, ok := o.(*types.Var)
	return ok && x.IsField() && x.Name() == "New" && x.Pkg() != nil && x.Pkg().Path() == "sync"
}

// ownsPool gives a variable back if it is one of a package or a field, and holds a pool itself.
func ownsPool(o types.Object) *types.Var {
	x, ok := o.(*types.Var)
	if !ok || !isPool(x.Type()) || !x.IsField() && (x.Pkg() == nil || x.Parent() != x.Pkg().Scope()) {
		return nil
	}
	return x.Origin()
}

// poolOf gives the variable whose own pool an expression names.
func (v *values) poolOf(e ast.Expr) *types.Var {
	if _, pointer := ast.Unparen(e).(*ast.UnaryExpr); pointer || v.poolCopied {
		return nil
	}
	return ownsPool(object(v.info, e))
}

// pool is the place of `New` of one variable. That of nil has what is given to a pool that no variable names.
func (v *values) pool(o *types.Var) *spot {
	if v.pools[o] == nil {
		v.pools[o] = place("")
	}
	return v.pools[o]
}

// fillsPool puts a function into `New` of a pool.
func (v *values) fillsPool(o *types.Var, e ast.Expr) {
	for _, s := range v.of(e) {
		v.add(v.pool(o), s, e.Pos())
	}
}

// getsFromPool says that the code around here can run `New` of the pool. `get` is the method.
func (v *values) getsFromPool(c *ast.CallExpr, x ast.Expr, get *types.Func) {
	if o := v.poolOf(x); o != nil {
		v.uses = append(v.uses, use{v.around, v.pool(o), c.Pos()}, use{v.around, v.pool(nil), c.Pos()})
		return
	}
	for f := range structOf(named(get.Signature().Recv().Type())).Fields() {
		if isNew(f) {
			v.uses = append(v.uses, use{v.around, v.variable(f), c.Pos()})
		}
	}
}
