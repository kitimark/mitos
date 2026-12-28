// Command go reads the gRPC wiring of the Go modules in a repository with Go's type checker, and prints it
// as links for `mitos ask`. It also lists each function and variable that it has read.
//
//	go run . <root of the repository> [<function>...]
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
	"bytes"
	"cmp"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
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

const grpc = "google.golang.org/grpc"

var relations = []string{"uses", "can-be", "sends", "serves"}

// line is what `mitos` reads: a link, a hole or "I read all of this relation".
type line struct {
	Unit   string `json:"unit"`
	Rel    string `json:"rel,omitempty"`
	Reader string `json:"reader,omitempty"`
	From   string `json:"from,omitempty"`
	To     string `json:"to,omitempty"`
	At     string `json:"at,omitempty"`
	Hole   string `json:"hole,omitempty"`
	Name   string `json:"name,omitempty"` // it has been read, also if it uses nothing
	Read   bool   `json:"read,omitempty"`
	Call   bool   `json:"call,omitempty"`
	Path   string `json:"path,omitempty"`
	Line   int    `json:"line,omitempty"`
	Args   []arg  `json:"args,omitempty"`
}

// arg is a constant text, the name of a function or a variable, or neither.
type arg struct {
	Text *string `json:"text,omitempty"`
	Name string  `json:"name,omitempty"`
}

type reader struct {
	root, unit string
	deps       []string  // the folders of dependencies
	folders    *sync.Map // whether the package in a folder names gRPC
	fset       *token.FileSet
	dirs       map[*types.Package]string
	pkgs       []*packages.Package // those that are read
	out        map[link]bool
	lines      []line
	wants      []string
	// uses of interface methods and the bodies of functions, for the later steps
	dynamic map[*types.Func]bool
	bodies  map[*types.Func]body
}

type body struct {
	pkg  *packages.Package
	decl *ast.FuncDecl
}

type link struct{ rel, from, to, hole, name string }

func (r *reader) emit(l line) {
	l.Unit = r.unit
	key := link{l.Rel, l.From, l.To, l.Hole, l.Name}
	if !r.out[key] {
		r.out[key] = true
		r.lines = append(r.lines, l)
	}
}

func (r *reader) at(p token.Pos) string {
	at := r.fset.PositionFor(p, false)
	file := at.Filename
	if rel, err := filepath.Rel(r.root, file); err == nil && !strings.HasPrefix(rel, "..") {
		file = filepath.ToSlash(rel)
	} else if _, after, ok := strings.Cut(filepath.ToSlash(file), "/pkg/mod/"); ok {
		file = after
	}
	return fmt.Sprintf("%s:%d", file, at.Line)
}

func (r *reader) hole(rel, from, to, why string) {
	r.emit(line{Rel: rel, From: from, To: to, Hole: why})
}

// each visits every declaration with the function or variable that it belongs to.
func (r *reader) each(visit func(*packages.Package, ast.Node, types.Object)) {
	for _, p := range r.pkgs {
		for _, f := range p.Syntax {
			for _, d := range f.Decls {
				switch d := d.(type) {
				case *ast.FuncDecl:
					if o := p.TypesInfo.Defs[d.Name]; o != nil {
						visit(p, d, o)
					}
				case *ast.GenDecl:
					for _, s := range d.Specs {
						if s, ok := s.(*ast.ValueSpec); ok && d.Tok == token.VAR {
							for i, n := range s.Names {
								o := p.TypesInfo.Defs[n]
								if o == nil && len(s.Values) > 0 { // `var _ = f()`
									o = types.NewVar(n.Pos(), p.Types, "_", nil)
								}
								if len(s.Values) == len(s.Names) {
									visit(p, s.Values[i], o)
								} else if len(s.Values) == 1 {
									visit(p, s.Values[0], o)
								}
							}
						}
					}
				}
			}
		}
	}
}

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

// parse leaves out the bodies of the functions of dependencies, which are most of the memory. Only code of the repository
// and packages with gRPC code of their own are read. Such a package keeps all of its bodies: with half of them, its
// imports would look unused, as in a package that does not compile.
func (r *reader) parse(fset *token.FileSet, name string, src []byte) (*ast.File, error) {
	f, err := parser.ParseFile(fset, name, src, parser.SkipObjectResolution|parser.ParseComments)
	// What cgo makes of a package is in another folder, so being outside of the repository is not enough.
	if f == nil || !slices.ContainsFunc(r.deps, func(d string) bool { return strings.HasPrefix(name, d) }) || r.speaksGrpc(filepath.Dir(name)) {
		return f, err
	}
	for _, d := range f.Decls {
		if d, ok := d.(*ast.FuncDecl); ok {
			d.Body = nil
		}
	}
	return f, err
}

// speaksGrpc says whether some file in the folder of a package names the gRPC library.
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
			return err != nil || bytes.Contains(src, []byte(`"`+grpc+`"`))
		})
	}))
	return speaks.(func() bool)()
}

// dependencies gives the folders in which Go keeps code that is not of the repository.
func dependencies(root string) ([]string, error) {
	out, err := exec.Command("go", "-C", root, "env", "GOROOT", "GOMODCACHE").Output()
	if err != nil {
		return nil, err
	}
	var dirs []string
	for _, d := range strings.Fields(string(out)) {
		if d, err := filepath.EvalSymlinks(d); err == nil {
			dirs = append(dirs, d+string(filepath.Separator))
		}
	}
	return dirs, nil
}

func (r *reader) module(dir string) error {
	cfg := &packages.Config{Dir: filepath.Join(r.root, dir), Fset: r.fset, Mode: packages.LoadAllSyntax | packages.NeedModule, ParseFile: r.parse}
	pkgs, err := packages.Load(cfg, "./...")
	if err != nil {
		return err
	}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		inside := false
		if len(p.GoFiles) > 0 {
			if rel, err := filepath.Rel(r.root, filepath.Dir(p.GoFiles[0])); err == nil && !strings.HasPrefix(rel, "..") {
				if inside = true; rel == "." {
					rel = path.Base(p.PkgPath)
				}
				r.dirs[p.Types] = filepath.ToSlash(rel)
			}
		}
		if inside || generated(p) {
			r.pkgs = append(r.pkgs, p)
			if len(p.Errors) > 0 {
				for _, rel := range relations {
					r.hole(rel, "", "", p.PkgPath+" does not compile: "+p.Errors[0].Msg)
				}
			}
		}
	})
	r.each(func(p *packages.Package, node ast.Node, o types.Object) {
		if d, ok := node.(*ast.FuncDecl); ok {
			r.bodies[o.(*types.Func)] = body{p, d}
		}
	})
	r.each(r.code)
	r.registrations(r.services())
	r.implementations()
	return nil
}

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
	for _, m := range strings.Split(strings.TrimSuffix(string(out), "\x00"), "\x00") {
		if m == "" || strings.Contains("/"+m, "/testdata/") {
			continue
		}
		dir := path.Dir(m)
		r := &reader{root: root, deps: deps, folders: folders, wants: os.Args[2:], unit: "Go module " + dir, fset: token.NewFileSet(), dirs: map[*types.Package]string{},
			out: map[link]bool{}, dynamic: map[*types.Func]bool{}, bodies: map[*types.Func]body{}}
		if err := r.module(dir); err != nil {
			for _, rel := range relations {
				r.hole(rel, "", "", m+" could not be loaded: "+err.Error())
			}
		}
		for _, rel := range relations {
			r.lines = append(r.lines, line{Unit: r.unit, Rel: rel, Reader: who, Read: true})
		}
		slices.SortStableFunc(r.lines, func(a, b line) int {
			return cmp.Or(cmp.Compare(a.Rel, b.Rel), cmp.Compare(a.Name, b.Name), cmp.Compare(a.From, b.From), cmp.Compare(a.To, b.To), cmp.Compare(a.Path, b.Path), cmp.Compare(a.Line, b.Line))
		})
		for _, l := range r.lines {
			if !l.Call && !l.Read && l.Hole == "" {
				key := link{l.Rel, l.From, l.To, "", l.Name}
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
}
