// Direct calls between functions of a project, by the VTA analysis of golang.org/x/tools. It shares nothing with the steps but SSA.
package main

import (
	"fmt"
	"go/types"
	"os"
	"strings"

	"golang.org/x/tools/go/callgraph/cha"
	"golang.org/x/tools/go/callgraph/vta"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

func name(f *ssa.Function) string {
	if o := f.Origin(); o != nil {
		f = o
	}
	if o, ok := f.Object().(*types.Func); ok {
		if (o.Name() == "init" || o.Name() == "_") && o.Signature().Recv() == nil {
			return o.Pkg().Path() + "." + f.Name()
		}
		return o.Origin().FullName()
	}
	if f.Parent() != nil {
		return name(f.Parent()) + "$" + f.Name()
	}
	if f.Package() != nil {
		return f.Package().Pkg.Path() + "." + f.Name()
	}
	return f.Name()
}

func main() {
	ps, err := packages.Load(&packages.Config{Dir: os.Args[1], Mode: packages.LoadSyntax}, os.Args[2:]...)
	if err != nil {
		panic(err)
	}
	if packages.PrintErrors(ps) > 0 {
		os.Exit(1)
	}
	fmt.Fprintln(os.Stderr, len(ps), "packages")
	own := map[string]bool{}
	for _, p := range ps {
		own[p.PkgPath] = true
	}
	prog, _ := ssautil.Packages(ps, ssa.InstantiateGenerics)
	prog.Build()
	all := ssautil.AllFunctions(prog)
	g := vta.CallGraph(all, cha.CallGraph(prog))
	mine := func(f *ssa.Function) bool {
		if f == nil {
			return false
		}
		for f.Parent() != nil {
			f = f.Parent()
		}
		if o := f.Origin(); o != nil {
			f = o
		}
		return f.Package() != nil && own[f.Package().Pkg.Path()] && (f.Synthetic == "" || f.Name() == "init" || strings.Contains(f.Synthetic, "instance"))
	}
	seen := map[string]bool{}
	for f, n := range g.Nodes {
		if !mine(f) {
			continue
		}
		for _, e := range n.Out {
			if !mine(e.Callee.Func) {
				continue
			}
			how := "static"
			if e.Site != nil && e.Site.Common().IsInvoke() {
				how = "method"
			} else if e.Site != nil && e.Site.Common().StaticCallee() == nil {
				how = "value"
			}
			s := name(f) + "\t" + name(e.Callee.Func) + "\t" + how
			if !seen[s] {
				seen[s] = true
				fmt.Println(s + "\t" + prog.Fset.Position(e.Pos()).String())
			}
		}
	}
}
