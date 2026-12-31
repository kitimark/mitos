package main

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"path/filepath"
	"reflect"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// Tests are read only if the call asks for them. With them the reader takes up to two and a half times as long, and a walk from a program must not
// go through the mock of a test.
//
// For the tests of a package p, Go compiles p once more with the files `_test.go` in it, and so each package between p and the
// package `p_test`. In such a version each type and each function is another one than in p. No program has both, so no value
// goes from one to the other, and each version is read by itself. What they say is put together by the names, which are the same.

// direct is what Mitos adds for a question about direct uses. Only then the tests are read.
const direct = "--direct"

// load asks Go for the packages of a module. If only a test needs a package that is not found, the tests are left out: a hole
// for all that such a package can bring together would open each answer. Then nobody has read these files. An answer says so, and Mitos looks
// for the name in their text.
func (r *reader) load(with packages.Config) ([]*packages.Package, error) {
	pkgs, whole, err := r.loads(with, "./...")
	r.testless = ""
	if !whole {
		why := ""
		if err != nil {
			why, _, _ = strings.Cut(err.Error(), "\n")
		}
		packages.Visit(pkgs, nil, func(p *packages.Package) {
			if missing(p) && (why == "" || p.PkgPath+" is not found" < why) {
				why = p.PkgPath + " is not found"
			}
		})
		r.testless = "no test of " + r.unit + " is read: " + why
		with.Tests = false
		return packages.Load(&with, "./...")
	}
	return pkgs, err
}

// loads gives the packages of these folders. It is not whole if only the tests keep Go from it, or lack a package.
func (r *reader) loads(with packages.Config, folders ...string) (pkgs []*packages.Package, whole bool, err error) {
	with.Tests, with.Mode = r.withTests, with.Mode|packages.NeedForTest
	pkgs, err = packages.Load(&with, folders...)
	if !r.withTests {
		return pkgs, true, err
	}
	reaches := func(test bool) (all int) {
		roots := slices.DeleteFunc(slices.Clone(pkgs), func(p *packages.Package) bool { return !test && isTest(p) })
		packages.Visit(roots, nil, func(p *packages.Package) {
			if missing(p) {
				all++
			}
		})
		return
	}
	return pkgs, err == nil && reaches(true) <= reaches(false), err
}

// isTest says whether a package is one that only a test has: a version of another one, `p_test`, or the program that Go makes.
func isTest(p *packages.Package) bool { return p.ForTest != "" || strings.HasSuffix(p.ID, ".test") }

// outsideTest says whether these are the tests in the package `p_test`, next to p in one folder.
func outsideTest(p *packages.Package) bool { return p.ForTest != "" && p.PkgPath == p.ForTest+"_test" }

// ownTrees gives each version of a package syntax trees of its own. Go parses a file once for all of them, and what is known here
// of a function without a name or of a call is kept by its place in the tree.
func (r *reader) ownTrees() {
	seen := map[*ast.File]bool{}
	for _, p := range r.pkgs {
		if p.ForTest != "" {
			r.inTests[p.TypesInfo] = true
		}
		c := copier{}
		for i, f := range p.Syntax {
			if seen[f] {
				p.Syntax[i] = c.of(reflect.ValueOf(f)).Interface().(*ast.File)
			}
			seen[f] = true
		}
		if len(c) > 0 {
			t := p.TypesInfo
			t.Types, t.Instances, t.Defs, t.Uses = moved(c, t.Types), moved(c, t.Instances), moved(c, t.Defs), moved(c, t.Uses)
			t.Implicits, t.Selections, t.Scopes = moved(c, t.Implicits), moved(c, t.Selections), moved(c, t.Scopes)
		}
	}
}

// copier has the copy of each node.
type copier map[ast.Node]ast.Node

func (c copier) of(x reflect.Value) reflect.Value {
	switch x.Kind() {
	case reflect.Interface:
		if !x.IsNil() {
			y := reflect.New(x.Type()).Elem()
			y.Set(c.of(x.Elem()))
			return y
		}
	case reflect.Pointer:
		n, ok := x.Interface().(ast.Node)
		if x.IsNil() || !ok { // an `ast.Object` is not made here
			return x
		}
		if y, ok := c[n]; ok { // a comment is there twice, and so is an import
			return reflect.ValueOf(y)
		}
		y := reflect.New(x.Type().Elem())
		c[n] = y.Interface().(ast.Node)
		y.Elem().Set(x.Elem())
		for i := range y.Elem().NumField() {
			if f := y.Elem().Field(i); f.CanSet() {
				f.Set(c.of(f))
			}
		}
		return y
	case reflect.Slice:
		if !x.IsNil() {
			y := reflect.MakeSlice(x.Type(), x.Len(), x.Len())
			for i := range x.Len() {
				y.Index(i).Set(c.of(x.Index(i)))
			}
			return y
		}
	}
	return x
}

// moved gives what is known of each node to its copy.
func moved[N interface {
	comparable
	ast.Node
}, T any](c copier, m map[N]T) map[N]T {
	all := make(map[N]T, len(m))
	for n, t := range m {
		if o, ok := c[n]; ok {
			n = o.(N)
		}
		all[n] = t
	}
	return all
}

// belongs says whether a file in the folder of a package is one of it. A test is in the version of the package that it has the name
// of, and if that cannot be read it is in both.
func belongs(p *packages.Package, file string) bool {
	if !strings.HasSuffix(file, "_test.go") {
		return !outsideTest(p)
	}
	if p.ForTest == "" || p.ForTest != p.PkgPath && !outsideTest(p) {
		return false
	}
	f, err := parser.ParseFile(token.NewFileSet(), file, nil, parser.PackageClauseOnly)
	return err != nil || f.Name == nil || strings.HasSuffix(f.Name.Name, "_test") == outsideTest(p)
}

// testFile says whether a place is in a test.
func testFile(at string) bool {
	file, _, _ := strings.Cut(at, ":")
	return strings.HasSuffix(filepath.Base(file), "_test.go")
}

// join puts the places of one use into one line, `pay/pay.go:3,8`, for each file.
func (r *reader) join() {
	if !r.withTests {
		return
	}
	type use struct{ rel, from, to, file string }
	first, all := map[use]int{}, []line{}
	slices.SortStableFunc(r.lines, func(a, b line) int { return comparePlaces(a.At, b.At) })
	for _, l := range r.lines {
		if i := strings.LastIndexByte(l.At, ':'); l.Rel == "uses" && l.To != "" && i > 0 {
			u := use{l.Rel, l.From, l.To, l.At[:i]}
			if n, ok := first[u]; ok {
				all[n].At += "," + l.At[i+1:]
				continue
			}
			first[u] = len(all)
		}
		all = append(all, l)
	}
	slices.SortStableFunc(all, func(a, b line) int {
		return cmp.Or(cmp.Compare(a.Rel, b.Rel), cmp.Compare(a.Name, b.Name), cmp.Compare(a.From, b.From), cmp.Compare(a.To, b.To))
	})
	r.lines = all
}

// next numbers the functions without a name. Each version of a package starts again, so that one function has one name.
func (r *reader) next(p *packages.Package, from string) string {
	r.count[p.ID+" "+from]++
	name := fmt.Sprintf("%s.func%d", from, r.count[p.ID+" "+from])
	r.unnamed[name] = true
	return name
}
