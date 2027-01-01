// The Go reader of the trial. It answers what mitos asks, and knows no protocol: nothing here names gRPC or HTTP.
package main

import (
	"bufio"
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

type reader struct {
	root      string
	units     map[string]*unit
	temporary []*module                  // with a go.mod of their own
	list      []Question                 // what the list of units rests on
	folders   map[string]string          // of each package, from the root
	words     map[string]map[string]bool // the words of each unit, if somebody asked
	libraries map[string]*library        // each package of the build that is not of the project
}

func main() {
	r := &reader{root: abs(os.Args[1])}
	defer func() {
		for _, m := range r.temporary {
			os.RemoveAll(filepath.Dir(strings.TrimPrefix(m.flags[1], "-modfile=")))
		}
	}()
	in, out := bufio.NewReader(os.Stdin), bufio.NewWriter(os.Stdout)
	for {
		q, err := receive(in)
		if err != nil || q.IsAsk == AskStop {
			break
		}
		b, err := r.answer(q)
		if err != nil {
			b = encode(Say{IsSay: SayFailed, Failed: err.Error()})
		}
		out.Write(binary.AppendUvarint(nil, uint64(len(b))))
		out.Write(b)
		out.Flush()
	}
}

func (r *reader) answer(q Ask) ([]byte, error) {
	switch q.IsAsk {
	case AskIndex:
		us, err := r.index(q.Index)
		return encode(Say{IsSay: SayUnits, Units: Index{Names: us, Asked: r.list}}), err
	case AskHaving:
		rows := make([]Row, 0)
		for _, u := range sorted(r.units) {
			ws := r.wordsOf(u)
			var has []string
			for _, w := range q.Having {
				if ws[w] {
					has = append(has, w)
				}
			}
			if has != nil {
				rows = append(rows, Row{u, has})
			}
		}
		return encode(Say{IsSay: SayHaving, Having: rows}), nil
	default:
		p, parts := newPen(), map[string][]byte{} // a unit is bytes as soon as it is made: as values they take gigabytes
		err := r.read(q.Read, func(u Unit) {
			p.out = nil
			p.Unit(u)
			parts[u.Name] = p.out
		})
		p.out = nil
		p.Say(Say{IsSay: SayRead})
		p.out = p.out[:len(p.out)-1] // no unit
		p.nat(len(q.Read))
		for _, u := range q.Read {
			if parts[u] == nil && err == nil {
				err = fmt.Errorf("Go says nothing of %s", u)
			}
			p.out = append(p.out, parts[u]...)
			parts[u] = nil
		}
		return p.all(), err
	}
}

func (r *reader) rel(f string) string {
	if s, err := filepath.Rel(r.root, f); err == nil && !strings.HasPrefix(s, "..") {
		return s
	}
	if _, s, ok := strings.Cut(f, "/pkg/mod/"); ok {
		return s
	}
	return f
}

func abs(d string) string {
	if a, err := filepath.Abs(d); err == nil {
		return a
	}
	return d
}

func sorted[V any](m map[string]V) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}
