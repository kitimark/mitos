package main

import (
	"go/ast"
	"maps"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// What one program can have in it. Go links a package only if `main` imports it, also through others, so nothing else can run
// there: https://go.dev/ref/spec#Program_execution. `mitos` leaves a package out of a walk only if this list names it.

// inProgram are the relations whose links never lead from one program to another, as a call of gRPC does.
var inProgram = []string{"uses", "can-be", "takes"}

// programs is what each package `main` imports, by the start of the names in it, and the start of each name that was read.
type programs struct {
	holds  map[string]set // empty if nobody knows it all
	starts set
	loads  set // those that can load a plugin while they run
	loaded set // those that can be one, since they do nothing as a program
}

// note adds the programs of a module.
func (o *programs) note(r *reader, pkgs []*packages.Package) {
	start := func(p *packages.Package) string {
		if d, ok := r.dirs[p.Types]; ok {
			return d
		}
		return p.PkgPath
	}
	if r.withTests { // a test is a program too, and a question about direct uses leaves nothing out by program
		return
	}
	for _, p := range r.pkgs {
		o.starts[start(p)] = true
	}
	for _, p := range pkgs {
		if p.Name != "main" || missing(p) || p.Types == nil {
			continue
		}
		name, holds, known := start(p), set{}, true
		packages.Visit([]*packages.Package{p}, nil, func(q *packages.Package) {
			known = known && !missing(q) && !slices.ContainsFunc(q.Errors, func(e packages.Error) bool { return e.Kind != packages.TypeError })
			holds[start(q)] = true
			o.loads[name] = o.loads[name] || q.PkgPath == "plugin"
		})
		if !known || o.holds[name] != nil { // or two packages have one start
			holds = set{}
		}
		o.holds[name] = holds
		// `go build ./...` wants a `main` in a plugin too, and nobody runs it.
		o.loaded[name] = o.loaded[name] || p.Types.Scope().Lookup("main") == nil || slices.ContainsFunc(p.Syntax, func(f *ast.File) bool {
			return slices.ContainsFunc(f.Decls, func(d ast.Decl) bool {
				f, ok := d.(*ast.FuncDecl)
				return ok && f.Recv == nil && f.Name.Name == "main" && f.Body != nil && len(f.Body.List) == 0
			})
		})
	}
}

// has gives all that a program can have in it, or false if nobody knows that. A plugin from outside of this repository is not read,
// so nothing is said of what it brings.
func (o *programs) has(p string) (set, bool) {
	all, known := maps.Clone(o.holds[p]), len(o.holds[p]) > 0
	for q := range o.holds {
		if o.loads[p] && o.loaded[q] {
			maps.Copy(all, o.holds[q])
			known = known && len(o.holds[q]) > 0
		}
	}
	return all, known
}

// lines gives one line for each program, with the packages that it does not have.
func (o *programs) lines(root string, a *asked) (all []map[string]any) {
	// A name of another language can start in the same way, and it says nothing of a program in Go.
	maps.DeleteFunc(o.starts, func(s string, _ bool) bool { return s == "any" || s == "given" || a.besides(root, s) })
	// `v1.beta.Get` is in the package `v1.beta`, or a method of the type `beta` in `v1`. So neither of the two is left out.
	packages := maps.Clone(o.starts)
	for _, holds := range o.holds {
		maps.Copy(packages, holds)
	}
	for s := range packages {
		for i := strings.LastIndexByte(s, '/') + 1; i < len(s); i++ {
			if s[i] == '.' && packages[s[:i]] {
				delete(o.starts, s)
				delete(o.starts, s[:i])
			}
		}
	}
	// One that can be a plugin is in each program that loads it, so nothing is said of it alone.
	for _, p := range slices.Sorted(maps.Keys(o.holds)) {
		if holds, known := o.has(p); known && !o.loaded[p] && o.starts[p] {
			without := slices.DeleteFunc(slices.Sorted(maps.Keys(o.starts)), func(s string) bool { return holds[s] })
			all = append(all, map[string]any{"program": p, "rels": inProgram, "without": append([]string{}, without...)})
		}
	}
	return all
}

// besides says whether a file has the name of a folder and an ending, as `web/app.ts` next to `web/app`.
func (a *asked) besides(root, folder string) bool {
	a.list = append(a.list, question{Asked: "beside", Path: folder})
	es, _ := os.ReadDir(filepath.Join(root, path.Dir(folder)))
	return slices.ContainsFunc(es, func(e os.DirEntry) bool { return !e.IsDir() && strings.HasPrefix(e.Name(), path.Base(folder)+".") })
}
