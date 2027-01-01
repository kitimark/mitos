// Direct calls between functions of a project, by the VTA analysis of golang.org/x/tools. It shares nothing with the steps but SSA.
package main

import (
	"fmt"
	"go/constant"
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
	lines, dead := map[string]string{}, map[string]string{}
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
			s := name(f) + "\t" + name(e.Callee.Func)
			to := lines
			if e.Site != nil && !runs(e.Site) {
				to, how = dead, "dead"
			}
			if to[s] == "" {
				to[s] = s + "\t" + how + "\t" + prog.Fset.Position(e.Pos()).String()
			}
		}
	}
	for s, l := range dead { // only if it is called nowhere else
		if lines[s] == "" {
			lines[s] = l
		}
	}
	for _, l := range lines {
		fmt.Println(l)
	}
}

// runs says that this is not behind a constant that is false, such as `if debug`. The compiler leaves such code out.
func runs(i ssa.Instruction) bool {
	f := i.Parent()
	live := map[*ssa.BasicBlock]bool{}
	todo := []*ssa.BasicBlock{f.Blocks[0], f.Recover}
	for len(todo) > 0 {
		b := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if b == nil || live[b] {
			continue
		}
		live[b] = true
		next := b.Succs
		if i, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If); ok {
			if c, ok := i.Cond.(*ssa.Const); ok && c.Value != nil {
				if next = b.Succs[:1]; !constant.BoolVal(c.Value) {
					next = b.Succs[1:]
				}
			}
		}
		todo = append(todo, next...)
	}
	if !live[i.Block()] {
		return false
	}
	if f.Parent() == nil {
		return true
	}
	for _, b := range f.Parent().Blocks { // it is made in code that runs
		for _, i := range b.Instrs {
			if m, ok := i.(*ssa.MakeClosure); ok && m.Fn == f {
				return runs(m)
			}
		}
	}
	return true
}
