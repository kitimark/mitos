package main

import (
	"bufio"
	"fmt"
	"go/types"
	"os"
	"slices"
	"strings"
	"time"
)

// dump writes the constraints and the claimed solution, one per line:
//
//	f <node> <param nodes, - if it holds no function> / <results>     a function, with which of these are shared (~)
//	e <to> <from>                                                     all that is in <from> is in <to>
//	c <place> <args> / <results>                                      a call of what is in <place>
//	g <place> <who>                                                   code of <who> can call what is in <place>
//	p <node> <functions>                                              the claim
func (v *values) dump(took time.Duration) {
	began := time.Now()
	ids := map[*spot]int{}
	var all []*spot
	var see func(s *spot)
	see = func(s *spot) {
		if s == nil {
			return
		}
		if _, ok := ids[s]; ok {
			return
		}
		ids[s] = len(all)
		all = append(all, s)
	}
	for e := range v.edges {
		see(e[0])
		see(e[1])
	}
	for _, u := range v.uses {
		see(u.s)
	}
	for _, s := range v.sites {
		for _, f := range s.fun {
			see(f)
		}
	}
	for i := 0; i < len(all); i++ {
		for _, c := range all[i].calls {
			for _, a := range c.args {
				see(a)
			}
			for _, a := range c.results {
				see(a)
			}
		}
		for f := range all[i].has {
			see(f)
		}
	}
	path := os.Getenv("MITOS_FACTS")
	if path == "" {
		return
	}
	file, _ := os.OpenFile(path, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
	w := bufio.NewWriter(file)
	list := func(ss []*spot) string {
		var b strings.Builder
		for _, s := range ss {
			if s == nil {
				b.WriteString(" -")
			} else {
				fmt.Fprintf(&b, " %d", ids[s])
			}
		}
		return b.String()
	}
	nf, nc, ng, np, named, distinct := 0, 0, 0, 0, 0, map[string]bool{}
	joins := 0
	gave := map[string]bool{}
	fmt.Fprintf(w, "m %s\n", v.r.unit)
	for _, s := range all {
		if s.name != "" {
			named++
		}
		if s.has[s] {
			nf++
			if s.sig != nil {
				ports := func(vars []*types.Var) string {
					var b strings.Builder
					for _, p := range vars {
						x := v.vars[p.Origin()]
						if x == nil || !v.holds(p.Type()) {
							b.WriteString(" -")
							continue
						}
						if _, ok := ids[x]; !ok {
							see(x)
						}
						fmt.Fprintf(&b, " %d", ids[x])
						if holder(p.Type()) {
							b.WriteString("~")
						}
					}
					return b.String()
				}
				ps := slices.Collect(s.sig.Params().Variables())
				if s.expr {
					ps = append([]*types.Var{s.sig.Recv()}, ps...)
				}
				fmt.Fprintf(w, "f %d%s /%s\n", ids[s], ports(ps), ports(slices.Collect(s.sig.Results().Variables())))
			}
			continue
		}
		for _, c := range s.calls {
			nc++
			joins += len(c.done)
			fmt.Fprintf(w, "c %d%s /%s\n", ids[s], list(c.args), list(c.results))
		}
		if s.given != "" {
			ng++
			fmt.Fprintf(w, "g %d %s\n", ids[s], s.given)
			for f := range s.has {
				if k := fmt.Sprint(s.given, ids[f]); !gave[k] {
					gave[k] = true
					fmt.Fprintf(w, "w %s %d", s.given, ids[f])
					if f.sig != nil && (f.fn == nil || !v.outer(f.fn)) {
						edge := func(a, b *spot) {
							if a != b {
								fmt.Fprintf(w, " %d,%d", ids[a], ids[b])
							}
						}
						for i := range f.sig.Params().Len() {
							if p := f.sig.Params().At(i); v.holds(p.Type()) {
								edge(v.param(f, i), v.hub(s.given, core(p.Type()), true))
							}
						}
						for p := range f.sig.Results().Variables() {
							if v.holds(p.Type()) {
								edge(v.hub(s.given, core(p.Type()), false), v.variable(p))
							}
						}
					}
					fmt.Fprintln(w)
				}
			}
		}
		var fs []int
		for f := range s.has {
			fs = append(fs, ids[f])
		}
		slices.Sort(fs)
		np += len(fs)
		k := fmt.Sprint(fs)
		distinct[k] = true
		if len(fs) > 0 {
			fmt.Fprintf(w, "p %d %s\n", ids[s], strings.Trim(k, "[]"))
		}
	}
	for e := range v.edges {
		fmt.Fprintf(w, "e %d %d\n", ids[e[0]], ids[e[1]])
	}
	w.Flush()
	file.Close()
	fmt.Fprintf(os.Stderr, "%-34s nodes %6d named %6d functions %5d edges %6d calls %5d joins %6d given %4d members %7d sets %5d uses %6d sites %5d solve %v dump %v\n", v.r.unit, len(all), named, nf, len(v.edges), nc, joins, ng, np, len(distinct), len(v.uses), len(v.sites), took, time.Since(began))
}
