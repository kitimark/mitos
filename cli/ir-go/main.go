// The Go reader of the trial. It answers what mitos asks, and knows no protocol: nothing here names gRPC or HTTP.
package main

import (
	"bufio"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"golang.org/x/tools/go/packages"
)

type reader struct {
	root  string
	units map[string][]string        // the files of each unit
	words map[string]map[string]bool // the words of each unit, if somebody asked
}

func main() {
	r := &reader{root: abs(os.Args[1]), words: map[string]map[string]bool{}}
	in, out := bufio.NewReader(os.Stdin), bufio.NewWriter(os.Stdout)
	var asJSON, asBytes int
	for {
		q, err := receive(in)
		if err != nil || q.IsAsk == AskStop {
			break
		}
		a, err := r.answer(q)
		if err != nil {
			a = Say{IsSay: SayFailed, Failed: err.Error()}
		}
		b := encode(a)
		if os.Getenv("IR_SIZE") != "" {
			j, _ := json.Marshal(a)
			asJSON, asBytes = asJSON+len(j), asBytes+len(b)
		}
		out.Write(binary.AppendUvarint(nil, uint64(len(b))))
		out.Write(b)
		out.Flush()
	}
	if asBytes > 0 {
		fmt.Fprintf(os.Stderr, "size: %d bytes, as JSON %d\n", asBytes, asJSON)
	}
}

func (r *reader) answer(q Ask) (Say, error) {
	switch q.IsAsk {
	case AskIndex:
		us, err := r.index(q.Index)
		return Say{IsSay: SayUnits, Units: Index{Names: us}}, err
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
		return Say{IsSay: SayHaving, Having: rows}, nil
	default:
		us, err := r.read(q.Read)
		return Say{IsSay: SayRead, Read: us}, err
	}
}

// index names the packages of the project, and those of others that import one of these. No type is checked.
func (r *reader) index(through []string) ([]string, error) {
	all := "./..."
	if _, err := os.Stat(filepath.Join(r.root, "go.work")); err == nil {
		all = "work" // each module of the workspace
	}
	ps, err := packages.Load(&packages.Config{Dir: r.root, Mode: packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles | packages.NeedImports | packages.NeedDeps | packages.NeedModule}, all)
	if err != nil {
		return nil, err
	}
	r.units = map[string][]string{}
	for _, p := range ps {
		if len(p.Errors) > 0 {
			return nil, fmt.Errorf("%s: %v", p.PkgPath, p.Errors[0])
		}
	}
	packages.Visit(ps, nil, func(p *packages.Package) {
		own := p.Module != nil && p.Module.Main
		for _, t := range through {
			if p.PkgPath == t {
				return // the library itself is what the rules speak of
			}
			own = own || p.Imports[t] != nil
		}
		if own && len(p.CompiledGoFiles) > 0 {
			r.units[p.PkgPath] = p.CompiledGoFiles
		}
	})
	if len(r.units) == 0 {
		return nil, fmt.Errorf("no package is in %s", r.root) // to read nothing is no answer
	}
	return sorted(r.units), nil
}

func (r *reader) wordsOf(u string) map[string]bool {
	if w := r.words[u]; w != nil {
		return w
	}
	w := map[string]bool{}
	for _, name := range r.units[u] {
		f, _ := parser.ParseFile(token.NewFileSet(), name, nil, parser.SkipObjectResolution|parser.ParseComments)
		if f == nil {
			continue
		}
		for _, l := range linknames([]*ast.File{f}) {
			for _, s := range l {
				w[s[strings.LastIndexByte(s, '.')+1:]] = true
			}
		}
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.Ident:
				w[n.Name] = true
				w[aStore] = w[aStore] || n.Name == "append" || n.Name == "copy"
			case *ast.AssignStmt:
				for _, l := range n.Lhs {
					part(w, l)
				}
			case *ast.RangeStmt:
				part(w, n.Key)
				part(w, n.Value)
			case *ast.SendStmt, *ast.CompositeLit:
				w[aStore] = true
			}
			return true
		})
	}
	r.words[u] = w
	return w
}

// aStore is the word of each unit with a step `store` (`storeWord` in Ir/Mean.lean).
const aStore = "a store"

// part: a write to an element, or through an address.
func part(w map[string]bool, l ast.Expr) {
	switch ast.Unparen(l).(type) {
	case *ast.IndexExpr, *ast.StarExpr:
		w[aStore] = true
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
