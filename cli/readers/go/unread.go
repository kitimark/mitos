package main

import (
	"go/parser"
	"go/token"
	"go/types"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

// unread says what code that cannot be read can do to a package that it imports, which is what any code outside can do: put values of its own into its variables and
// fields, call its functions with them, and hand on what it gets there. That it can make each type is said by `others`.
func (w *writer) unread(p *types.Package) {
	put := func(n Name, t types.Type) {
		if matters(t) {
			w.lib(n, t)
			if carries(t) {
				w.copy(libVal.Obj.At, n)
			}
		}
	}
	for _, name := range p.Scope().Names() {
		if !token.IsExported(name) {
			continue
		}
		switch o := p.Scope().Lookup(name).(type) {
		case *types.Var:
			put(Name{p.Path(), o.Name(), p.Path() + "." + o.Name()}, o.Type())
		case *types.Func:
			w.is(libVal.Obj.At, Val{IsVal: ValFunc, Func: funcName(o)})
		case *types.TypeName:
			s := structOf(o.Type())
			if s == nil {
				continue
			}
			for f := range s.Fields() {
				if f.Exported() {
					put(w.field(f, typeName(o.Type()), "far"), f.Type())
				}
			}
		}
	}
}

// importsOf finds what the code of a folder imports if Go does not load its module.
func importsOf(dir string) (files, paths []string) {
	filepath.WalkDir(dir, func(f string, e fs.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if e.IsDir() {
			if f != dir && (e.Name()[0] == '.' || e.Name()[0] == '_' || e.Name() == "testdata" || e.Name() == "vendor" || there(filepath.Join(f, "go.mod"))) {
				return fs.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(f, ".go") || strings.HasSuffix(f, "_test.go") {
			return nil
		}
		files = append(files, f)
		if x, _ := parser.ParseFile(token.NewFileSet(), f, nil, parser.ImportsOnly); x != nil {
			for _, i := range x.Imports {
				if p, err := strconv.Unquote(i.Path.Value); err == nil {
					paths = append(paths, p)
				}
			}
		}
		return nil
	})
	slices.Sort(paths)
	return files, slices.Compact(paths)
}

func there(file string) bool {
	_, err := os.Stat(file)
	return err == nil
}
