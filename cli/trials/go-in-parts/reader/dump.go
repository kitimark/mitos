package main

import (
	"bufio"
	"fmt"
	"os"
	"slices"
)

// dump writes the two parts of the join as numbers for a trial in Lean: what fits what, and where each function goes.
func (j *join) dumpFit(file string) (questions int) {
	f, err := os.Create(file)
	must(err)
	defer f.Close()
	w := bufio.NewWriter(f)
	defer w.Flush()
	bit := func(b bool) int {
		if b {
			return 1
		}
		return 0
	}
	ks := []*jcand{}
	for _, c := range j.cands {
		ks = append(ks, c)
	}
	slices.SortFunc(ks, func(a, b *jcand) int { return int(a.key - b.key) })
	for _, c := range ks {
		fmt.Fprintf(w, "T %d %d", c.key, bit(c.generic))
		for id, m := range c.m {
			fmt.Fprintf(w, " %d %d %d", id, m.sig, m.fn.Name)
		}
		fmt.Fprintln(w)
	}
	for m := range j.dynamic {
		if m.iface == nil {
			continue
		}
		questions++
		fmt.Fprintf(w, "Q %d %d %d", m.Name, m.ID, bit(m.Generic || m.iface.Vague))
		for _, x := range m.iface.M {
			fmt.Fprintf(w, " %d %d", x.ID, x.Sig)
		}
		fmt.Fprintln(w)
	}
	return
}
func (j *join) dumpFlow(file string) {
	f, err := os.Create(file)
	must(err)
	defer f.Close()
	w := bufio.NewWriter(f)
	defer w.Flush()
	num := map[*jspot]int{}
	id := func(s *jspot) int {
		if i, ok := num[s]; ok {
			return i
		}
		num[s] = len(num)
		return num[s]
	}
	total := 0
	for e := range j.edges {
		fmt.Fprintf(w, "E %d %d\n", id(e[1]), id(e[0]))
	}
	for s := range num {
		total += len(s.has)
		if s.has[s] {
			fmt.Fprintf(w, "F %d\n", id(s))
		}
	}
	calls := 0
	for _, c := range j.given {
		calls += len(c.done)
	}
	fmt.Fprintf(os.Stderr, "spots %d edges %d has %d calls %d joins %d types %d dynamic %d uses %d lines %d strings %d ifaces outside %d\n", len(num), len(j.edges), total, len(j.given), calls, len(j.cands), len(j.dynamic), len(j.uses), len(j.out), len(j.strs), len(j.outD))
}
