package main

import (
	"bytes"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"

	"golang.org/x/tools/go/packages"
)

// generated says whether a package outside the repository has gRPC code of its own.
func generated(p *packages.Package) bool {
	if p.Imports[grpc] == nil || strings.HasPrefix(p.PkgPath, grpc+"/internal") || p.Types == nil {
		return false
	}
	for _, n := range p.Types.Scope().Names() {
		if v, ok := p.Types.Scope().Lookup(n).(*types.Var); ok && isDesc(v.Type()) {
			return true
		}
	}
	return false
}

// parse leaves out the bodies of the functions of dependencies, which are most of the memory, but for what they ask a value. Only code of the repository
// and packages with gRPC code of their own are read. Such a package keeps all of its bodies: with half of them, its
// imports would look unused, as in a package that does not compile.
func (r *reader) parse(fset *token.FileSet, name string, src []byte) (*ast.File, error) {
	if !r.elsewhere(name) || r.speaksGrpc(filepath.Dir(name)) {
		f, err := parser.ParseFile(fset, name, src, parser.SkipObjectResolution|parser.ParseComments)
		if f != nil {
			r.work.mentions.note(name, f)
		}
		return f, err
	}
	f, err := parser.ParseFile(fset, name, src, parser.SkipObjectResolution)
	if f == nil {
		return f, err
	}
	r.work.mentions.note(name, f)
	for _, d := range f.Decls {
		if d, ok := d.(*ast.FuncDecl); ok {
			d.Body = onlyAsks(d.Body)
		}
	}
	return f, err
}

// elsewhere says that a file is not of the repository. What cgo makes of a package is in another folder, so being outside
// of the repository is not enough: the file is in a folder where Go keeps other code. The repository can be in such a
// folder itself, as Go's own source is, and one can be in the repository. So the nearest folder above the file decides.
func (r *reader) elsewhere(name string) bool {
	near := 0
	for _, d := range r.deps {
		if strings.HasPrefix(name, d) {
			near = max(near, len(d))
		}
	}
	root := r.root + string(filepath.Separator)
	return near > 0 && (!strings.HasPrefix(name, root) || near > len(root))
}

// forget drops the text of the packages that are not read, and what Go knows of each expression in it. For Teleport this is a
// gigabyte. Their types stay. If a package does not compile, its holes need the text of others.
func (r *reader) forget() {
	if len(r.broken) > 0 || r.work.broken {
		return
	}
	read := map[*packages.Package]bool{}
	for _, p := range r.pkgs {
		read[p] = true
	}
	for _, p := range r.all {
		if !read[p] {
			p.Syntax, p.TypesInfo = nil, nil
		}
	}
}

// filesRead gives the files of the repository that were read, from the root. A file that nobody read is searched for a name as
// text, and one without a link would look like one.
func (r *reader) filesRead() []string {
	all := set{}
	for _, p := range r.pkgs {
		for _, f := range p.Syntax {
			if rel, err := filepath.Rel(r.root, r.fset.File(f.FileStart).Name()); err == nil && filepath.IsLocal(rel) {
				all[filepath.ToSlash(rel)] = true
			}
		}
	}
	return slices.Sorted(maps.Keys(all))
}

// speaksGrpc says whether some file in the folder of a package names the library of gRPC or of Connect.
func (r *reader) speaksGrpc(dir string) bool {
	speaks, _ := r.folders.LoadOrStore(dir, sync.OnceValue(func() bool {
		files, err := os.ReadDir(dir)
		if err != nil {
			return true
		}
		return slices.ContainsFunc(files, func(f os.DirEntry) bool {
			if !strings.HasSuffix(f.Name(), ".go") || strings.HasSuffix(f.Name(), "_test.go") {
				return false
			}
			src, err := os.ReadFile(filepath.Join(dir, f.Name()))
			return err != nil || bytes.Contains(src, []byte(`"`+grpc+`"`)) || bytes.Contains(src, []byte(`"`+connect+`"`)) || bytes.Contains(src, []byte(`"`+connect2+`"`))
		})
	}))
	return speaks.(func() bool)()
}

// dependencies gives the folders in which Go keeps code that is not of the repository.
func dependencies(root string) ([]string, error) {
	out, err := goEnv(root, "GOROOT", "GOMODCACHE")
	if err != nil {
		return nil, err
	}
	var dirs []string
	for _, d := range out[:2] {
		if d, err := filepath.EvalSymlinks(d); err == nil {
			dirs = append(dirs, d+string(filepath.Separator))
		}
	}
	return dirs, nil
}
