package main

import (
	"bufio"
	"fmt"
	"go/types"
	"os"
	"path"
	"path/filepath"
	"strings"
	"time"

	"golang.org/x/tools/go/callgraph"
	"golang.org/x/tools/go/callgraph/cha"
	"golang.org/x/tools/go/callgraph/vta"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

func main() {
	root, _ := filepath.EvalSymlinks(os.Args[1])
	t0 := time.Now()
	dir := root
	if len(os.Args) > 2 {
		dir = filepath.Join(root, os.Args[2])
	}
	pkgs, err := packages.Load(&packages.Config{Dir: dir, Mode: packages.LoadAllSyntax | packages.NeedModule}, "./...")
	if err != nil {
		panic(err)
	}
	prog, _ := ssautil.AllPackages(pkgs, ssa.InstantiateGenerics)
	prog.Build()
	t1 := time.Now()
	fns := ssautil.AllFunctions(prog)
	g := vta.CallGraph(fns, cha.CallGraph(prog))
	g = vta.CallGraph(fns, g)
	t2 := time.Now()
	dirs := map[*types.Package]string{}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		if len(p.GoFiles) > 0 {
			if rel, err := filepath.Rel(root, filepath.Dir(p.GoFiles[0])); err == nil && !strings.HasPrefix(rel, "..") {
				if rel == "." {
					rel = path.Base(p.PkgPath)
				}
				dirs[p.Types] = rel
			}
		}
	})
	name := func(f *ssa.Function) string {
		for f.Parent() != nil {
			f = f.Parent()
		}
		if f.Origin() != nil {
			f = f.Origin()
		}
		o, _ := f.Object().(*types.Func)
		if o == nil {
			if f.Pkg != nil && dirs[f.Pkg.Pkg] != "" && strings.HasPrefix(f.Name(), "init") {
				return dirs[f.Pkg.Pkg] + ".init"
			}
			return ""
		}
		o = o.Origin()
		d, ok := dirs[o.Pkg()]
		if !ok {
			return ""
		}
		if r := o.Signature().Recv(); r != nil {
			t := types.Unalias(r.Type())
			if p, ok := t.(*types.Pointer); ok {
				t = types.Unalias(p.Elem())
			}
			if n, ok := t.(*types.Named); ok {
				return d + "." + n.Obj().Name() + "." + o.Name()
			}
			return ""
		}
		return d + "." + o.Name()
	}
	w := bufio.NewWriter(os.Stdout)
	defer w.Flush()
	seen := map[string]bool{}
	n := 0
	for f, node := range g.Nodes {
		if f == nil || name(f) == "" {
			continue
		}
		from := name(f)
		// Over code outside of the repository to the next function in it.
		old := map[*callgraph.Node]bool{node: true}
		todo := []*callgraph.Node{node}
		for len(todo) > 0 {
			x := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			for _, e := range x.Out {
				if to := name(e.Callee.Func); to != "" {
					how := "direct"
					if x != node {
						how = "through " + x.Func.String()
					}
					if k := from + "\t" + to; from != to && !seen[k] {
						seen[k] = true
						n++
						fmt.Fprintf(w, "%s\t%s\t%s\n", from, to, how)
					}
				} else if !old[e.Callee] {
					old[e.Callee] = true
					todo = append(todo, e.Callee)
				}
			}
		}
	}
	fmt.Fprintf(os.Stderr, "ssa %.1fs vta %.1fs, %d functions, %d edges\n", t1.Sub(t0).Seconds(), t2.Sub(t1).Seconds(), len(fns), n)
}
