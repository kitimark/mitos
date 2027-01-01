// Command go reads the gRPC wiring of the Go modules in a repository with Go's type checker, and prints it
// as links for `mitos ask`. It also lists each function and variable that it has read.
//
//	go run . <root of the repository> [--direct] [<function>...]
//
// With `--direct` it reads the tests too. See tests.go.
//
// It also prints each call of the functions that are named, by the end of their name, with its arguments. An
// extension in Lean makes links of them.
//
// A name is the folder of the package from the root, the type and the function: `server/app.Server.Get`.
// Code outside the repository has the import path in place of the folder. Of such code only packages with
// generated gRPC code are read.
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
	"runtime/debug"
	"slices"
	"strings"
	"sync"

	"golang.org/x/tools/go/packages"
)

func main() {
	if len(os.Args) < 2 {
		fmt.Fprintln(os.Stderr, "usage: go run . <root of the repository> [--direct] [<function>...]")
		os.Exit(2)
	}
	// By default Go lets its memory grow to twice of what is in use, which was 8 GB for Teleport. Near this limit it collects more
	// often. A smaller repository never comes there.
	if os.Getenv("GOMEMLIMIT") == "" {
		debug.SetMemoryLimit(6 << 30)
	}
	root, err := filepath.Abs(os.Args[1])
	if err == nil {
		root, err = filepath.EvalSymlinks(root)
	}
	if err != nil {
		panic(err)
	}
	modules := []string{"ls-files", "-z", "-co", "--exclude-standard", "--", "go.mod", "**/go.mod"}
	out, err := exec.Command("git", append([]string{"-C", root}, modules...)...).Output()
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
	wants, without := os.Args[2:], "out"
	tested := len(wants) > 0 && wants[0] == direct
	if tested {
		wants, without = wants[1:], ""
	}
	who := fmt.Sprintf("Go's type checker (%s, %s/%s, with%s tests)", runtime.Version(), cmp.Or(os.Getenv("GOOS"), runtime.GOOS), cmp.Or(os.Getenv("GOARCH"), runtime.GOARCH), without)
	// Modules of one repository read each other, and a link is the same fact in each. So it is printed once. Each module
	// still has its own holes, and says itself what it has read.
	printed := map[link]bool{}
	const kept, called = "/kept", "/only called" // no file: see `Homes.of`
	write := func(l any) {
		if err := enc.Encode(l); err != nil {
			panic(err)
		}
	}
	const allOfGo = "all of Go"
	every := false
	stored, plain, narrow, general := map[string]bool{}, map[string]string{}, false, map[string]set{throughInterceptor: {}, onlyTests: {}}
	mods := slices.DeleteFunc(strings.Split(string(out), "\x00"), func(m string) bool {
		_, err := os.Stat(filepath.Join(root, m)) // Git lists one too that was deleted and not yet committed
		return m == "" || strings.Contains("/"+m, "/testdata/") || os.IsNotExist(err)
	})
	repo, err := newRepository(root, mods)
	if err != nil {
		panic(err)
	}
	progs := &programs{map[string]set{}, set{}, set{}, set{}}
	asked := newAsked(repo, deps)
	asked.git(modules, mods)
	tests := repo.testOnly(asked)
	fset, work := token.NewFileSet(), &workspace{typed: map[string]bool{}}
	for _, m := range mods {
		dir := path.Dir(m)
		r := &reader{work: work, root: root, deps: deps, folders: folders, wants: wants, withTests: tested, unnamed: set{}, inTests: map[*types.Info]bool{}, unit: "Go module " + dir, fset: fset, dirs: map[*types.Package]string{},
			out: map[link]int{}, dynamic: map[*types.Func]bool{}, bodies: map[*types.Func]body{}, broken: map[*packages.Package]*broken{}, modules: repo.modules, passes: map[string]map[*service]bool{},
			lits: map[ast.Node]literal{}, kept: map[ast.Node]bool{}, led: map[*types.Func]bool{}, count: map[string]int{}, stored: stored, general: general, tests: tests, programs: progs, sent: map[ast.Node][]line{}}
		repair := sync.OnceValue(func() repair { return repo.repair(dir) })
		// Without a go.sum, or outside of the go.work around it, Go gives no error for the module. A package that is not
		// in a folder where Go looks for it is another case, since nothing can find that one.
		asked.module(filepath.Join(root, dir), true)
		err := r.module(dir, packages.Config{}, func(name string) bool { return !repair().looks(repo, name) })
		if err != nil {
			why, _, _ := strings.Cut(err.Error(), "; to add:\n") // what Go says next is a command, and often not the right one
			r.unloaded(repo, repair(), dir, m+" could not be loaded: "+strings.TrimSpace(why))
		}
		asked.loaded(r, dir, err == nil && !slices.ContainsFunc(r.lines, func(l line) bool { return l.Hole != "" }))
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
		r.join()
		if read := r.filesRead(); len(read) > 0 {
			write(line{Unit: r.unit, Files: read})
		}
		for _, l := range r.lines {
			// A hole with an open end is one for each name of Go there, and for none of another language.
			from, to := l.From == "" && l.FromAmong == "", l.To == "" && l.Among == ""
			if l.Hole != "" && !l.Call && (from || to) && (l.Rel == "uses" || l.Rel == "can-be" || l.Rel == "takes") {
				if !every {
					every = true
					write(map[string]any{"group": allOfGo, "own": true})
				}
				if from {
					l.FromAmong = allOfGo
				}
				if to {
					l.Among = allOfGo
				}
			}
			if l.Among == storable && !narrow {
				narrow = true
				write(map[string]any{"group": storable, "in": []string{kept}, "own": true})
			}
			if !l.Call && !l.Read && l.Hole == "" && l.Group == "" && l.Unless == "" && l.Resolves == "" {
				key := r.key(l)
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
	for _, why := range []string{throughInterceptor, onlyTests} {
		if len(general[why]) > 0 {
			write(map[string]any{"apart": why, "names": slices.Sorted(maps.Keys(general[why]))})
		}
	}
	for _, l := range progs.lines(root, asked) {
		write(l)
	}
	if narrow {
		for _, n := range slices.Sorted(maps.Keys(plain)) {
			if !stored[n] {
				write(map[string]string{"unit": plain[n], "rel": "uses", "name": n, "in": called})
			}
		}
	}
	for _, q := range asked.list {
		write(q)
	}
}
