// Command scipfacts turns a SCIP index into the fact file that mitos-code reads.
//
//	scipfacts <index.scip> <checkout> > facts.tsv
//
// It decides nothing. mitos-code reads every place that it prints back from Git.
package main

import (
	"bufio"
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"

	"github.com/scip-code/scip/bindings/go/scip"
	"google.golang.org/protobuf/proto"
)

func check(err error) {
	if err != nil {
		panic(err)
	}
}

func enclosing(o *scip.Occurrence) (scip.Range, bool) {
	at := func(l, c int32) scip.Position { return scip.Position{Line: l, Character: c} }
	if r := o.GetMultiLineEnclosingRange(); r != nil {
		return scip.Range{Start: at(r.StartLine, r.StartCharacter), End: at(r.EndLine, r.EndCharacter)}, true
	}
	if r := o.GetSingleLineEnclosingRange(); r != nil {
		return scip.Range{Start: at(r.Line, r.StartCharacter), End: at(r.Line, r.EndCharacter)}, true
	}
	return scip.Range{}, false
}

func main() {
	b, err := os.ReadFile(os.Args[1])
	check(err)
	var ix scip.Index
	check(proto.Unmarshal(b, &ix))
	root := os.Args[2]
	w := bufio.NewWriter(os.Stdout)
	defer w.Flush()
	fmt.Fprintf(w, "tool\t%s %s\n", ix.Metadata.ToolInfo.Name, ix.Metadata.ToolInfo.Version)
	syms := map[string]int{}
	id := func(s string) int {
		if i, ok := syms[s]; ok {
			return i
		}
		syms[s] = len(syms)
		fmt.Fprintf(w, "sym\t%s\n", s)
		return syms[s]
	}
	type span struct{ start, end, line int }
	type def struct {
		span
		path string
		body span
	}
	defs := map[string]def{}
	seen := map[string]bool{}
	type doc struct {
		d    *scip.Document
		at   func(r scip.Range) span
		defs []string
	}
	var docs []doc
	for _, d := range ix.Documents {
		seen[d.RelativePath] = true
		if d.PositionEncoding != scip.PositionEncoding_UTF8CodeUnitOffsetFromLineStart {
			panic("position encoding of " + d.RelativePath)
		}
		src, err := os.ReadFile(filepath.Join(root, d.RelativePath))
		check(err)
		lines := []int{0}
		for i := range src {
			if src[i] == '\n' {
				lines = append(lines, i+1)
			}
		}
		at := func(r scip.Range) span {
			return span{lines[r.Start.Line] + int(r.Start.Character), lines[r.End.Line] + int(r.End.Character), int(r.Start.Line) + 1}
		}
		x := doc{d: d, at: at}
		for _, o := range d.Occurrences {
			if o.SymbolRoles&int32(scip.SymbolRole_Definition) == 0 || strings.HasPrefix(o.Symbol, "local ") {
				continue
			}
			r, ok := o.SourceRange()
			if !ok {
				panic("no range: " + o.Symbol)
			}
			v := def{span: at(r), path: d.RelativePath}
			if e, ok := enclosing(o); ok {
				v.body = at(e)
			}
			if _, dup := defs[o.Symbol]; dup {
				continue // a package symbol is defined once a file
			}
			defs[o.Symbol] = v
			x.defs = append(x.defs, o.Symbol)
		}
		docs = append(docs, x)
	}
	for _, x := range docs {
		p := x.d.RelativePath
		sort.Slice(x.defs, func(i, j int) bool { return defs[x.defs[i]].start < defs[x.defs[j]].start })
		for _, s := range x.defs {
			v := defs[s]
			fmt.Fprintf(w, "def\t%s\t%d\t%d\t%d\t%d\n", p, v.start, v.end-v.start, v.line, id(s))
		}
		for _, o := range x.d.Occurrences {
			if o.SymbolRoles&int32(scip.SymbolRole_Definition) != 0 || strings.HasPrefix(o.Symbol, "local ") {
				continue
			}
			r, ok := o.SourceRange()
			if !ok {
				panic("no range: " + o.Symbol)
			}
			v := x.at(r)
			in, size := -1, 1<<60
			for _, s := range x.defs {
				if e := defs[s].body; e.end > 0 && e.start <= v.start && v.end <= e.end && e.end-e.start < size {
					in, size = id(s), e.end-e.start
				}
			}
			fmt.Fprintf(w, "ref\t%s\t%d\t%d\t%d\t%d\t%d\n", p, v.start, v.end-v.start, v.line, id(o.Symbol), in)
		}
		for _, s := range x.d.Symbols {
			v, ok := defs[s.Symbol]
			for _, r := range s.Relationships {
				if ok && r.IsImplementation {
					fmt.Fprintf(w, "impl\t%s\t%d\t%d\t%d\t%d\t%d\n", v.path, v.start, v.end-v.start, v.line, id(s.Symbol), id(r.Symbol))
				}
			}
		}
	}
	out, err := exec.Command("git", "-C", root, "ls-files", "-z", "*.go").Output()
	check(err)
	for _, p := range bytes.Split(out, []byte{0}) {
		if len(p) > 0 && !seen[string(p)] {
			fmt.Fprintf(w, "skip\t%s\n", p)
		}
	}
}
