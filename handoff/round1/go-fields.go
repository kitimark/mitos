// Command fields lists, for each function of a Go package, which fields of its structs it reads and writes and which
// functions of the package it calls. With a second argument, a file of lines `<cluster> <function>`, it sums by cluster.
package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"os"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

type fact struct {
	r, w  map[string]bool
	calls map[string]bool
	lines int
	file  string
	at    int
}

func main() {
	pkgs, err := packages.Load(&packages.Config{Dir: os.Args[1], Mode: packages.LoadSyntax}, ".")
	if err != nil {
		panic(err)
	}
	p := pkgs[0]
	owner := map[*types.Var]string{}
	for _, n := range p.Types.Scope().Names() {
		if t, ok := p.Types.Scope().Lookup(n).(*types.TypeName); ok {
			if s, ok := t.Type().Underlying().(*types.Struct); ok {
				for f := range s.Fields() {
					owner[f] = n + "." + f.Name()
				}
			}
		}
	}
	facts := map[string]*fact{}
	name := func(f *types.Func) string {
		if r := f.Signature().Recv(); r != nil {
			t := r.Type()
			if q, ok := t.(*types.Pointer); ok {
				t = q.Elem()
			}
			if n, ok := t.(*types.Named); ok {
				return n.Obj().Name() + "." + f.Name()
			}
		}
		return f.Name()
	}
	for _, f := range p.Syntax {
		for _, d := range f.Decls {
			d, ok := d.(*ast.FuncDecl)
			if !ok || d.Body == nil {
				continue
			}
			x := &fact{map[string]bool{}, map[string]bool{}, map[string]bool{}, 0, "", 0}
			facts[name(p.TypesInfo.Defs[d.Name].(*types.Func))] = x
			a, b := p.Fset.Position(d.Pos()), p.Fset.Position(d.End())
			x.lines, x.at = b.Line-a.Line+1, a.Line
			x.file = a.Filename[strings.LastIndexByte(a.Filename, '/')+1:]
			writes := map[*ast.SelectorExpr]bool{}
			var target func(ast.Expr)
			target = func(e ast.Expr) {
				switch e := ast.Unparen(e).(type) {
				case *ast.SelectorExpr:
					writes[e] = true
				case *ast.IndexExpr:
					target(e.X)
				case *ast.StarExpr:
					target(e.X)
				}
			}
			ast.Inspect(d, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.AssignStmt:
					if n.Tok != token.DEFINE {
						for _, l := range n.Lhs {
							target(l)
						}
					}
				case *ast.IncDecStmt:
					target(n.X)
				case *ast.UnaryExpr:
					if n.Op == token.AND {
						target(n.X)
					}
				case *ast.CallExpr:
					if s, ok := n.Fun.(*ast.SelectorExpr); ok { // v.holding.Set(…), folders.LoadOrStore(…)
						if s.Sel.Name == "Set" || s.Sel.Name == "LoadOrStore" {
							target(s.X)
						}
						if s.Sel.Name == "Copy" && len(n.Args) > 0 {
							target(n.Args[0])
						}
					}
					if i, ok := n.Fun.(*ast.Ident); ok && i.Name == "delete" {
						target(n.Args[0])
					}
				}
				return true
			})
			ast.Inspect(d, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.SelectorExpr:
					if o, ok := p.TypesInfo.Uses[n.Sel].(*types.Var); ok && owner[o] != "" {
						if writes[n] {
							x.w[owner[o]] = true
						} else {
							x.r[owner[o]] = true
						}
					}
				case *ast.CompositeLit:
					for _, e := range n.Elts {
						if kv, ok := e.(*ast.KeyValueExpr); ok {
							if k, ok := kv.Key.(*ast.Ident); ok {
								if o, ok := p.TypesInfo.Uses[k].(*types.Var); ok && owner[o] != "" {
									x.w[owner[o]] = true
								}
							}
						}
					}
				case *ast.Ident:
					if o, ok := p.TypesInfo.Uses[n].(*types.Func); ok && o.Pkg() == p.Types {
						x.calls[name(o)] = true
					}
				}
				return true
			})
		}
	}
	names := slices.Sorted(maps.Keys(facts))
	list := func(m map[string]bool) string { return strings.Join(slices.Sorted(maps.Keys(m)), " ") }
	if len(os.Args) < 3 {
		slices.SortFunc(names, func(a, b string) int { return strings.Compare(fmt.Sprintf("%s%5d", facts[a].file, facts[a].at), fmt.Sprintf("%s%5d", facts[b].file, facts[b].at)) })
		for _, n := range names {
			f := facts[n]
			fmt.Printf("%s:%d %s (%d)\n    W %s\n    R %s\n    C %s\n", f.file, f.at, n, f.lines, list(f.w), list(f.r), list(f.calls))
		}
		return
	}
	src, _ := os.ReadFile(os.Args[2])
	of := map[string]string{}
	var order []string
	for _, l := range strings.Split(string(src), "\n") {
		fs := strings.Fields(l)
		if len(fs) < 2 || fs[0] == "#" {
			continue
		}
		if !slices.Contains(order, fs[0]) {
			order = append(order, fs[0])
		}
		for _, f := range fs[1:] {
			if facts[f] == nil {
				fmt.Println("no function", f)
			}
			of[f] = fs[0]
		}
	}
	for _, n := range names {
		if of[n] == "" {
			fmt.Println("in no cluster:", n)
		}
	}
	sums := map[string]*fact{}
	for _, c := range order {
		sums[c] = &fact{map[string]bool{}, map[string]bool{}, map[string]bool{}, 0, "", 0}
	}
	edges := map[string]map[string][]string{}
	for n, f := range facts {
		s := sums[of[n]]
		if s == nil {
			continue
		}
		s.lines += f.lines
		maps.Copy(s.r, f.r)
		maps.Copy(s.w, f.w)
		for c := range f.calls {
			if facts[c] != nil && of[c] != of[n] {
				if edges[of[n]] == nil {
					edges[of[n]] = map[string][]string{}
				}
				edges[of[n]][of[c]] = append(edges[of[n]][of[c]], n+">"+c)
			}
		}
	}
	for _, c := range order {
		s := sums[c]
		fmt.Printf("== %s (%d lines in functions)\n  W %s\n  R %s\n", c, s.lines, list(s.w), list(s.r))
		for _, d := range order {
			if es := edges[c][d]; len(es) > 0 {
				slices.Sort(es)
				if len(es) > 4 {
					fmt.Printf("  -> %s %d calls, such as %s\n", d, len(es), strings.Join(es[:3], ", "))
				} else {
					fmt.Printf("  -> %s %s\n", d, strings.Join(es, ", "))
				}
			}
		}
	}
	// one writer
	by := map[string][]string{}
	rd := map[string][]string{}
	for _, c := range order {
		for f := range sums[c].w {
			by[f] = append(by[f], c)
		}
		for f := range sums[c].r {
			rd[f] = append(rd[f], c)
		}
	}
	fmt.Println("== fields: written by | read by")
	for _, f := range slices.Sorted(maps.Keys(owner2(owner))) {
		fmt.Printf("  %-22s %s | %s\n", f, strings.Join(by[f], " "), strings.Join(rd[f], " "))
	}
}

func owner2(m map[*types.Var]string) map[string]bool {
	out := map[string]bool{}
	for _, n := range m {
		out[n] = true
	}
	return out
}
