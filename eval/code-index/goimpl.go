// Command goimpl lists which methods implement which interface methods, as Go's type checker says, in
// the symbols of scip-go. It is a second source for the one relation that scip-go leaves out in places.
//
//	cd <checkout> && goimpl <facts.tsv> > facts-with-impl.tsv
//
// It copies the facts, drops their `impl` lines and writes its own.
package main

import (
	"bufio"
	"fmt"
	"go/types"
	"os"
	"sort"
	"strings"

	"golang.org/x/tools/go/packages"
)

func main() {
	pkgs, err := packages.Load(&packages.Config{Mode: packages.NeedName | packages.NeedTypes | packages.NeedImports |
		packages.NeedDeps | packages.NeedModule | packages.NeedSyntax | packages.NeedTypesInfo}, "./...")
	if err != nil || packages.PrintErrors(pkgs) > 0 {
		panic(fmt.Sprint("load: ", err))
	}
	type named struct {
		t   *types.Named
		sym string // up to the name's `#`
	}
	// The part of a symbol before the descriptor of its package, read off the facts.
	in, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	w := bufio.NewWriter(os.Stdout)
	defer w.Flush()
	ids, defs := map[string]int{}, map[int]string{}
	sc := bufio.NewScanner(in)
	sc.Buffer(nil, 1<<20)
	old := 0
	pre := ""
	for sc.Scan() {
		f := strings.Split(sc.Text(), "\t")
		switch f[0] {
		case "impl":
			old++
			continue
		case "sym":
			ids[f[1]] = len(ids)
		case "def":
			var n int
			fmt.Sscan(f[5], &n)
			defs[n] = strings.Join(f[1:5], "\t")
		}
		fmt.Fprintln(w, sc.Text())
	}
	for s := range ids {
		if i := strings.Index(s, "`"); i > 0 && strings.HasPrefix(s[i+1:], pkgs[0].Module.Path) {
			pre = s[:i]
			break
		}
	}
	var ifaces, concrete []named
	for _, p := range pkgs {
		for _, n := range p.Types.Scope().Names() {
			o, ok := p.Types.Scope().Lookup(n).(*types.TypeName)
			if !ok || o.IsAlias() {
				continue
			}
			t, ok := o.Type().(*types.Named)
			if !ok || t.TypeParams().Len() > 0 {
				continue
			}
			x := named{t, pre + "`" + p.PkgPath + "`/" + n + "#"}
			if i, ok := t.Underlying().(*types.Interface); ok {
				if i.NumMethods() > 0 {
					ifaces = append(ifaces, x)
				}
			} else {
				concrete = append(concrete, x)
			}
		}
	}
	var out []string
	for _, c := range concrete {
		ptr := types.NewPointer(c.t)
		ms := types.NewMethodSet(ptr)
		if ms.Len() == 0 {
			continue
		}
		for _, i := range ifaces {
			it := i.t.Underlying().(*types.Interface)
			if !types.Implements(ptr, it) {
				continue
			}
			for k := 0; k < it.NumMethods(); k++ {
				m := it.Method(k)
				s := ms.Lookup(m.Pkg(), m.Name())
				// A promoted method belongs to the type that declares it.
				recv := s.Obj().(*types.Func).Type().(*types.Signature).Recv().Type()
				if q, ok := recv.(*types.Pointer); ok {
					recv = q.Elem()
				}
				r, ok := recv.(*types.Named)
				if !ok || r.Obj().Pkg() == nil {
					continue
				}
				a, ok := ids[pre+"`"+r.Obj().Pkg().Path()+"`/"+r.Obj().Name()+"#"+m.Name()+"()."]
				b, ok2 := ids[i.sym+m.Name()+"."]
				if d := defs[a]; ok && ok2 && d != "" {
					out = append(out, fmt.Sprintf("impl\t%s\t%d\t%d", d, a, b))
				}
			}
		}
	}
	sort.Strings(out)
	fmt.Fprintln(w, "tool\tgo/types")
	n := 0
	for i, l := range out {
		if i == 0 || l != out[i-1] {
			n++
			fmt.Fprintln(w, l)
		}
	}
	fmt.Fprintln(os.Stderr, len(concrete), "types,", len(ifaces), "interfaces,", n, "method pairs; the index had", old)
}
