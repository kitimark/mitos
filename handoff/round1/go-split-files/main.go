package main

import (
	"bufio"
	"cmp"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"

	"golang.org/x/tools/go/packages"
)

func main() {
	if len(os.Args) < 2 {
		fmt.Fprintln(os.Stderr, "usage: go run . <root of the repository> [<function>...]")
		os.Exit(2)
	}
	root, err := filepath.EvalSymlinks(os.Args[1])
	if err != nil {
		panic(err)
	}
	out, err := exec.Command("git", "-C", root, "ls-files", "-z", "-co", "--exclude-standard", "--", "go.mod", "**/go.mod").Output()
	if err != nil {
		panic(err)
	}
	deps, err := dependencies(root)
	if err != nil {
		panic(err)
	}
	folders := &sync.Map{}
	w := bufio.NewWriter(os.Stdout)
	defer w.Flush()
	enc := json.NewEncoder(w)
	enc.SetEscapeHTML(false)
	who := fmt.Sprintf("Go's type checker (%s, %s/%s, without tests)", runtime.Version(), cmp.Or(os.Getenv("GOOS"), runtime.GOOS), cmp.Or(os.Getenv("GOARCH"), runtime.GOARCH))
	// Modules of one repository read each other, and a link is the same fact in each. So it is printed once. Each module
	// still has its own holes, and says itself what it has read.
	printed := map[link]bool{}
	const kept, called = "kept", "only called"
	write := func(l any) {
		if err := enc.Encode(l); err != nil {
			panic(err)
		}
	}
	stored, plain, narrow := map[string]bool{}, map[string]string{}, false
	for _, m := range strings.Split(strings.TrimSuffix(string(out), "\x00"), "\x00") {
		if m == "" || strings.Contains("/"+m, "/testdata/") {
			continue
		}
		dir := path.Dir(m)
		r := &reader{root: root, deps: deps, folders: folders, wants: os.Args[2:], unit: "Go module " + dir, fset: token.NewFileSet(), dirs: map[*types.Package]string{},
			out: map[link]bool{}, dynamic: map[*types.Func]bool{}, bodies: map[*types.Func]body{}, broken: map[*packages.Package]*broken{}, modules: map[string]string{}, passes: map[string]map[*service]bool{},
			lits: map[*ast.FuncLit]literal{}, kept: map[*ast.FuncLit]bool{}, led: map[*types.Func]bool{}, count: map[string]int{}, stored: stored, sent: map[ast.Node][]line{}}
		if err := r.module(dir); err != nil {
			why := m + " could not be loaded: " + err.Error()
			for _, rel := range relations {
				r.hole(rel, "", "", why)
			}
			for _, w := range r.wants {
				r.lostCall(w, why)
			}
		}
		for f := range r.bodies {
			if f.Signature().Recv() == nil {
				plain[r.name(f)] = r.unit
			}
		}
		for _, rel := range relations {
			r.lines = append(r.lines, line{Unit: r.unit, Rel: rel, Reader: who, Read: true})
		}
		slices.SortStableFunc(r.lines, func(a, b line) int {
			return cmp.Or(cmp.Compare(a.Rel, b.Rel), cmp.Compare(a.Name, b.Name), cmp.Compare(a.From, b.From), cmp.Compare(a.To, b.To), cmp.Compare(a.Path, b.Path), cmp.Compare(a.Line, b.Line))
		})
		for _, l := range r.lines {
			if l.Among == storable && !narrow {
				narrow = true
				write(map[string]any{"group": storable, "in": []string{kept}})
			}
			if !l.Call && !l.Read && l.Hole == "" && l.Group == "" {
				key := link{rel: l.Rel, from: l.From, to: l.To, name: l.Name}
				if printed[key] {
					continue
				}
				printed[key] = true
			}
			if err := enc.Encode(l); err != nil {
				panic(err)
			}
		}
	}
	if narrow {
		for _, n := range slices.Sorted(maps.Keys(plain)) {
			if !stored[n] {
				write(map[string]string{"unit": plain[n], "rel": "uses", "name": n, "in": called})
			}
		}
	}
}
