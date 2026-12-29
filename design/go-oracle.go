// Prototype: compare the links of the Go reader with what a run of the program does.
//
//	go-oracle <reader> <module> <package to run>
//
// It copies the module, puts a call of `calls.In` at the start of each function, and runs the package. Each function above
// another one on the stack, with no code of a library between them, has to lead to it by `uses` and `can-be`, or to a hole.
package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

const in = `package calls

import ("fmt"; "os"; "runtime")

func In() {
	pc := make([]uintptr, 64)
	fs := runtime.CallersFrames(pc[:runtime.Callers(2, pc)])
	fmt.Fprint(os.Stderr, "\nSTACK")
	for { f, more := fs.Next(); fmt.Fprint(os.Stderr, " ", f.Function); if !more { break } }
	fmt.Fprintln(os.Stderr)
}
`

func must(err error) {
	if err != nil {
		panic(err)
	}
}

func main() {
	reader, module, pkg := os.Args[1], os.Args[2], os.Args[3]
	dir, err := os.MkdirTemp("", "oracle")
	must(err)
	defer os.RemoveAll(dir)
	must(os.CopyFS(dir, os.DirFS(module)))
	mod, err := os.ReadFile(filepath.Join(dir, "go.mod"))
	must(err)
	path := regexp.MustCompile(`(?m)^module (\S+)`).FindStringSubmatch(string(mod))[1]
	must(os.Mkdir(filepath.Join(dir, "calls"), 0o755))
	must(os.WriteFile(filepath.Join(dir, "calls/calls.go"), []byte(in), 0o644))
	must(filepath.WalkDir(dir, func(f string, d os.DirEntry, _ error) error {
		if d.IsDir() && f != dir {
			if _, err := os.Stat(filepath.Join(f, "go.mod")); err == nil || d.Name() == "calls" {
				return filepath.SkipDir
			}
		}
		if !strings.HasSuffix(f, ".go") {
			return nil
		}
		src, err := os.ReadFile(f)
		must(err)
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, f, src, 0)
		must(err)
		cuts := map[int]string{fset.Position(file.Name.End()).Offset: "; import calls__ " + fmt.Sprintf("%q", path+"/calls") + "; var _ = calls__.In"}
		ast.Inspect(file, func(x ast.Node) bool {
			var b *ast.BlockStmt
			switch x := x.(type) {
			case *ast.FuncDecl:
				b = x.Body
			case *ast.FuncLit:
				b = x.Body
			}
			if b != nil {
				cuts[fset.Position(b.Lbrace).Offset+1] = " calls__.In(); "
			}
			return true
		})
		var out bytes.Buffer
		var vars string
		for i := range src {
			if c, ok := cuts[i]; ok {
				if i == fset.Position(file.Name.End()).Offset { // the variable has to come after all imports
					c, vars, _ = strings.Cut(c, "; var")
					vars = "\nvar" + vars + "\n"
				}
				out.WriteString(c)
			}
			out.WriteByte(src[i])
		}
		out.WriteString(vars)
		return os.WriteFile(f, out.Bytes(), 0o644)
	}))
	run := exec.Command("go", "run", pkg)
	run.Dir = dir
	var stacks bytes.Buffer
	run.Stderr = &stacks
	if err := run.Run(); err != nil {
		fmt.Println("the run ended with", err, stacks.String()[max(0, stacks.Len()-600):])
	}

	next, takes, open := map[string][]string{}, map[string][]string{}, map[string]bool{}
	out, err := exec.Command(reader, module).Output()
	must(err)
	for l := range strings.Lines(string(out)) {
		var j struct{ Rel, From, To, Hole string }
		if json.Unmarshal([]byte(l), &j) == nil && (j.Rel == "uses" || j.Rel == "can-be" || j.Rel == "takes") {
			if j.Hole != "" {
				open[j.From] = true
			} else if j.Rel == "takes" {
				takes[j.From] = append(takes[j.From], j.To) // followed only from the start, as in wiring/grpc.toml
			} else if j.To != "" {
				next[j.From] = append(next[j.From], j.To)
			}
		}
	}
	reach := map[string]map[string]bool{}
	leads := func(a, b string) bool {
		if reach[a] == nil {
			seen, todo := map[string]bool{a: true}, append([]string{a}, takes[a]...)
			for len(todo) > 0 {
				x := todo[0]
				todo = todo[1:]
				seen["?"] = seen["?"] || open[x] || open[""]
				for _, y := range next[x] {
					if !seen[y] {
						seen[y] = true
						todo = append(todo, y)
					}
				}
			}
			reach[a] = seen
		}
		return reach[a][b] || reach[a]["?"]
	}
	lit, star, inst := regexp.MustCompile(`(\.func\d+|\.gowrap\d+|-range\d+|\.\d+)+$`), regexp.MustCompile(`\(\*([^)]*)\)`), regexp.MustCompile(`\[[^]]*\]`)
	name := func(f string) (string, bool) {
		if f, ok := strings.CutPrefix(f, "main."); ok {
			return strings.TrimPrefix(pkg, "./") + "." + lit.ReplaceAllString(f, ""), lit.MatchString(f)
		}
		f, ok := strings.CutPrefix(f, path+"/")
		if !ok {
			return "", false
		}
		f = inst.ReplaceAllString(star.ReplaceAllString(f, "$1"), "")
		return strings.TrimSuffix(lit.ReplaceAllString(f, ""), "-fm"), lit.MatchString(f)
	}
	pairs, bad := map[[2]string]bool{}, []string{}
	sc := bufio.NewScanner(&stacks)
	sc.Buffer(nil, 1<<20)
	for sc.Scan() {
		fs := strings.Fields(sc.Text())
		if len(fs) < 2 || fs[0] != "STACK" {
			continue
		}
		to, isLit := name(fs[1])
		if to == "" || isLit {
			continue
		}
		for _, f := range fs[2:] {
			from, isLit := name(f)
			if from == "" {
				break // code of a library calls it
			}
			k := [2]string{from, to}
			if from == to || isLit || pairs[k] {
				continue
			}
			pairs[k] = true
			if !leads(from, to) {
				bad = append(bad, from+" called "+to+", and nothing leads there")
			}
		}
	}
	slices.Sort(bad)
	fmt.Printf("%d pairs of a run, %d without a link\n", len(pairs), len(bad))
	for _, b := range bad {
		fmt.Println("  " + b)
	}
}
