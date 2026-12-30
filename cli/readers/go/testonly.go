package main

import (
	"go/parser"
	"go/token"
	"os/exec"
	"path"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
)

// onlyTests says why the names of `testOnly` are told apart.
const onlyTests = "code that nothing but a test of this repository imports"

// testOnly gives the folders of the packages that a test imports and that no other code does, but for more such packages. No
// program of this repository has a mock in such a package, unless a test runs. It is read all the same, and only told apart:
// a program elsewhere can import it, as with a driver for a library.
//
// What counts is each import that is written in a file, also if a build tag leaves the file out, and in any module of the
// repository. A test in the folder of a package itself says nothing about who uses it. A module that no program of the
// repository imports is a library, so none of its packages is in the result.
func (o *repository) testOnly(a *asked) set {
	args := []string{"ls-files", "-z", "-co", "--exclude-standard", "--", "*.go"}
	out, err := exec.Command("git", append([]string{"-C", o.root}, args...)...).Output()
	if err != nil {
		return nil
	}
	files := slices.DeleteFunc(strings.Split(string(out), "\x00"), func(f string) bool {
		return f == "" || strings.Contains("/"+f, "/testdata/") || strings.Contains("/"+f, "/vendor/")
	})
	a.git(args, files)
	type file struct {
		imports []string
		main    bool
	}
	read := make([]file, len(files))
	var wait sync.WaitGroup
	for n := range runtime.GOMAXPROCS(0) {
		wait.Go(func() {
			for i := n; i < len(files); i += runtime.GOMAXPROCS(0) {
				f, _ := parser.ParseFile(token.NewFileSet(), filepath.Join(o.root, files[i]), nil, parser.ImportsOnly)
				if f == nil || f.Name == nil {
					continue
				}
				read[i].main = f.Name.Name == "main"
				for _, x := range f.Imports {
					if name, err := strconv.Unquote(x.Path.Value); err == nil {
						read[i].imports = append(read[i].imports, name)
					}
				}
			}
		})
	}
	wait.Wait()
	tests, by, imports, mains := set{}, map[string]set{}, map[string]set{}, []string{}
	for i, f := range files {
		from, test := path.Dir(f), strings.HasSuffix(f, "_test.go")
		if read[i].main && !test {
			mains = append(mains, from)
		}
		for _, name := range read[i].imports {
			for _, to := range o.folders(name) {
				if to == from {
					continue
				}
				if test {
					tests[to] = true
					continue
				}
				if by[to] == nil {
					by[to] = set{}
				}
				by[to][from] = true
				if imports[from] == nil {
					imports[from] = set{}
				}
				imports[from][to] = true
			}
		}
	}
	reached, programs := set{}, set{} // the packages that programs have, and the modules of these
	for todo := mains; len(todo) > 0; {
		d := todo[len(todo)-1]
		if todo = todo[:len(todo)-1]; !reached[d] {
			reached[d], programs[o.moduleOf(d)] = true, true
			for q := range imports[d] {
				todo = append(todo, q)
			}
		}
	}
	for d := range tests {
		if reached[d] || !programs[o.moduleOf(d)] {
			delete(tests, d)
		}
	}
	for news := true; news; {
		news = false
		for d := range tests {
			for q := range by[d] {
				if !tests[q] {
					delete(tests, d)
					news = true
					break
				}
			}
		}
	}
	return tests
}

// forTests notes a name whose code is for tests only.
func (r *reader) forTests(name string, at token.Pos) {
	if file, _, _ := strings.Cut(r.at(at), ":"); r.tests[path.Dir(file)] || testFile(file) {
		r.general[onlyTests][name] = true
	}
}

// moduleOf gives the folder of the module that a folder is in.
func (o *repository) moduleOf(dir string) string {
	for {
		if _, ok := o.mods[dir]; ok || dir == "." {
			return dir
		}
		dir = path.Dir(dir)
	}
}

// folders gives the folders in this repository that an import can be.
func (o *repository) folders(name string) (all []string) {
	for m := name; m != "." && m != "/"; m = path.Dir(m) { // Go does not take an import like "/foo", and a file can have one
		for _, d := range o.modules[m] {
			all = append(all, path.Join(d, strings.TrimPrefix(name[len(m):], "/")))
		}
	}
	return all
}
