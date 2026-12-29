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
	"go/version"
	"maps"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"

	"golang.org/x/mod/modfile"
	"golang.org/x/mod/module"
	"golang.org/x/mod/semver"
	"golang.org/x/tools/go/ast/astutil"
	"golang.org/x/tools/go/packages"
)

const grpc = "google.golang.org/grpc"

var relations = []string{"uses", "can-be", "takes", "sends", "serves"}

// line is what `mitos` reads: a link, a hole, a group of names or "I read all of this relation".
type line struct {
	Unit   string `json:"unit,omitempty"`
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
	// The ends of a hole that are a group, and a group. See `readers/README.md`.
	FromAmong string   `json:"from-among,omitempty"`
	Among     string   `json:"among,omitempty"`
	Group     string   `json:"group,omitempty"`
	Under     []string `json:"under,omitempty"`
	Words     []string `json:"words,omitzero"` // an empty one has nobody
}

// storable is the group of functions that a value can be. A function that is only ever called by its name is not in it.
const storable = "functions that are kept as values"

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
	broken  map[*packages.Package]*broken
	modules map[string][]string // the folders in this repository of each module, by its path
	// each service that is read, and those that a function registers for its caller, by the name of the function
	descs  map[types.Object]*service
	passes map[string]map[*service]bool
	all    []*packages.Package // with those that are not read
	lits   map[*ast.FuncLit]literal
	led    map[*types.Func]bool  // methods of interfaces that some type here has
	kept   map[*ast.FuncLit]bool // those whose uses are printed
	count  map[string]int
	sent   map[ast.Node][]line // what a function without a name sends with Connect, or a method that is kept
	stored map[string]bool     // functions that are named and not called, in any module
}

// literal is a function without a name.
type literal struct {
	pkg   *packages.Package
	owner types.Object
	name  string
}

type body struct {
	pkg  *packages.Package
	decl *ast.FuncDecl
}

type link struct{ rel, from, to, hole, name, fromAmong, among, group string }

func (r *reader) emit(l line) {
	if l.Group == "" {
		l.Unit = r.unit
	}
	key := link{l.Rel, l.From, l.To, l.Hole, l.Name, l.FromAmong, l.Among, l.Group}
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

// module reads one module. It stops before that if a package is not found and gives says that Go could find it.
func (r *reader) module(dir string, with packages.Config, gives func(name string) bool) error {
	with.Dir, with.Fset, with.Mode, with.ParseFile = filepath.Join(r.root, dir), r.fset, packages.LoadAllSyntax|packages.NeedModule, r.parse
	pkgs, err := packages.Load(&with, "./...")
	if err != nil {
		return err
	}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		if missing(p) && err == nil && gives(p.PkgPath) {
			err = fmt.Errorf("%s is not found", p.PkgPath)
			if len(p.Errors) > 0 {
				err = fmt.Errorf("%w: %s", err, p.Errors[0].Msg)
			}
		}
	})
	if err != nil {
		return err
	}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		if missing(p) {
			return
		}
		r.all = append(r.all, p)
		inside := false
		if len(p.GoFiles) > 0 {
			if rel, err := filepath.Rel(r.root, filepath.Dir(p.GoFiles[0])); err == nil && !strings.HasPrefix(rel, "..") {
				if inside = true; rel == "." {
					rel = path.Base(p.PkgPath)
				}
				r.dirs[p.Types] = filepath.ToSlash(rel)
			}
		}
		if inside || generated(p) || usesConnect(p) {
			r.pkgs = append(r.pkgs, p)
		}
	})
	r.findBroken(pkgs)
	r.each(func(p *packages.Package, node ast.Node, o types.Object) {
		if d, ok := node.(*ast.FuncDecl); ok {
			r.bodies[o.(*types.Func)] = body{p, d}
		}
	})
	r.each(r.code)
	r.descs = r.services()
	r.registrations(r.descs)
	r.functions()
	r.brokenHoles()
	return nil
}

// Packages that are not read whole, and where a link of theirs can be missing.
//
// A package that uses a broken one can lose links too, and Go's type checker says nothing about it: what has a type
// that is not known is left out without an error. So each package above a broken one is searched for such names.
//
// The ends of a hole rest on two facts. The package that a name comes from is imported, maybe through others. And code
// that names a function has its last part in the text of its files, also where the file cannot be parsed.

type set = map[string]bool

// broken says what is not known about a package.
type broken struct {
	why string
	// Some type of the package can have methods that are not seen, or fewer than it seems.
	types bool
	// Such a type can have the methods of a type that is not found at all.
	embeds bool
	// Its imports are not all known.
	imports bool
}

// missing says whether an import was not found. Go can give it a file of the package that imports it, and a name.
func missing(p *packages.Package) bool { return p.Name == "" && p.Dir == "" }

// findBroken looks at the packages in the order of their imports.
func (r *reader) findBroken(roots []*packages.Package) {
	above := map[*packages.Package]bool{} // it is broken, or it imports a package that is
	hidden := map[*types.Package]bool{}   // `types` of broken
	guessed := map[types.Object]bool{}    // variables of a broken package that have the type of their value
	invalid := map[types.Object]bool{}    // whether its type has a part that is not known
	unknown := func(o types.Object) bool {
		switch o.(type) {
		case *types.PkgName, *types.Builtin, *types.Nil, *types.Label: // they have no type
			return false
		}
		bad, ok := invalid[o]
		if !ok {
			bad = isInvalid(o.Type(), map[types.Type]bool{})
			invalid[o] = bad
		}
		return bad || guessed[o]
	}
	packages.Visit(roots, nil, func(p *packages.Package) {
		if p.PkgPath == "unsafe" {
			return
		}
		b := &broken{}
		if missing(p) {
			why := p.PkgPath + " is not found"
			if len(p.Errors) > 0 {
				why += ": " + p.Errors[0].Msg
			}
			r.broken[p], above[p] = &broken{why: why, types: true, embeds: true, imports: true}, true
			return
		}
		whole := !r.dependency(p) // Its errors are real. Without the bodies of functions, most packages have some.
		for _, e := range p.Errors {
			if e.Kind == packages.TypeError && !whole {
				continue
			}
			if b.why == "" {
				b.why = p.PkgPath + " does not compile: " + e.Msg
			}
			if e.Kind != packages.TypeError {
				b.types, b.embeds, b.imports = true, true, b.imports || !r.knowsImports(p)
			} else if where, ok := r.position(p, e.Pos); !ok || strings.Contains(e.Msg, "declared in this block") || strings.Contains(e.Msg, "already declared") {
				// With two things of one name, the name can lead to the wrong one.
				b.types, b.embeds = true, true
			} else {
				b.note(where)
			}
		}
		for _, i := range p.Imports {
			above[p] = above[p] || above[i]
		}
		if p.TypesInfo != nil && (above[p] || len(p.Errors) > 0) {
			for _, f := range p.Syntax {
				ast.Inspect(f, func(x ast.Node) bool {
					if b.why != "" && b.types && b.embeds {
						return false // nothing is left to find
					}
					bad := false
					switch x := x.(type) {
					case *ast.Ident:
						if o := p.TypesInfo.Uses[x]; o != nil {
							bad = unknown(o)
						} else if o, ok := p.TypesInfo.Defs[x]; !ok {
							bad = true
						} else if v, ok := o.(*types.Var); ok {
							bad = v.Embedded() // it names a field, and also a type, which would be a use
						}
					case *ast.SelectorExpr:
						// A method that is not seen would come before one that is embedded.
						bad = p.TypesInfo.Selections[x] != nil && through(p.TypesInfo.Selections[x], hidden)
					}
					if bad {
						if b.why == "" {
							b.why = p.PkgPath + " uses code that does not compile: " + r.at(x.Pos())
						}
						where, _ := astutil.PathEnclosingInterval(f, x.Pos(), x.Pos())
						b.note(where)
					}
					return true
				})
			}
		}
		if b.why == "" {
			return
		}
		r.broken[p], above[p] = b, true
		if p.Types != nil {
			hidden[p.Types] = b.types
		}
		for _, f := range p.Syntax {
			for _, d := range f.Decls {
				if d, ok := d.(*ast.GenDecl); ok && d.Tok == token.VAR {
					for _, s := range d.Specs {
						if s := s.(*ast.ValueSpec); s.Type == nil {
							for _, n := range s.Names {
								guessed[p.TypesInfo.Defs[n]] = true
							}
						}
					}
				}
			}
		}
	})
}

// note records what an unknown name or an error means for the types of its package. where has the nodes around it, from
// the inside out.
func (b *broken) note(where []ast.Node) {
	direct := true // so far it can be the type that is embedded, or that a new type is made from
	for i, n := range where {
		switch n := n.(type) {
		case *ast.Ident, *ast.SelectorExpr, *ast.StarExpr, *ast.ParenExpr, *ast.IndexExpr, *ast.IndexListExpr:
			continue
		case *ast.TypeSpec:
			b.types, b.embeds = true, b.embeds || direct
			return
		case *ast.Field:
			_, inFunc := where[min(i+2, len(where)-1)].(*ast.FuncType)
			b.embeds = b.embeds || direct && len(n.Names) == 0 && !inFunc
		case *ast.FuncDecl:
			// The type of a method decides whether its receiver fits an interface.
			_, inBody := where[max(i-1, 0)].(*ast.BlockStmt)
			b.types = b.types || !inBody && n.Recv != nil
			return
		case *ast.GenDecl:
			return
		case *ast.File:
			b.types, b.embeds = true, true
			return
		}
		direct = false
	}
}

// dependency says whether the bodies of functions are left out. See parse.
func (r *reader) dependency(p *packages.Package) bool {
	return slices.ContainsFunc(r.deps, func(d string) bool { return strings.HasPrefix(p.Dir+string(filepath.Separator), d) }) && !r.speaksGrpc(p.Dir)
}

// position finds the nodes around the place `file:line:column` of an error.
func (r *reader) position(p *packages.Package, at string) ([]ast.Node, bool) {
	parts := strings.Split(at, ":")
	if len(parts) < 3 {
		return nil, false
	}
	line, err1 := strconv.Atoi(parts[len(parts)-2])
	col, err2 := strconv.Atoi(parts[len(parts)-1])
	for _, f := range p.Syntax {
		t := r.fset.File(f.FileStart)
		if t.Name() == strings.Join(parts[:len(parts)-2], ":") && err1 == nil && err2 == nil && line >= 1 && line <= t.LineCount() {
			pos := t.LineStart(line) + token.Pos(col-1)
			// A comment `//line` can give the place in another file.
			if pos < f.FileEnd && r.fset.Position(pos) == r.fset.PositionFor(pos, false) {
				where, _ := astutil.PathEnclosingInterval(f, pos, pos)
				return where, true
			}
		}
	}
	return nil, false
}

// isInvalid says whether a part of t is not known. A type with a name is looked at in its own package.
func isInvalid(t types.Type, seen map[types.Type]bool) bool {
	if t == nil || seen[t] {
		return false
	}
	seen[t] = true
	is := func(t types.Type) bool { return isInvalid(t, seen) }
	switch t := t.(type) {
	case *types.Basic:
		return t.Kind() == types.Invalid
	case *types.Alias:
		return is(types.Unalias(t))
	case *types.Named:
		for a := range t.TypeArgs().Types() {
			if is(a) {
				return true
			}
		}
		b, ok := t.Underlying().(*types.Basic)
		return ok && b.Kind() == types.Invalid
	case *types.Pointer:
		return is(t.Elem())
	case *types.Slice:
		return is(t.Elem())
	case *types.Array:
		return is(t.Elem())
	case *types.Chan:
		return is(t.Elem())
	case *types.Map:
		return is(t.Key()) || is(t.Elem())
	case *types.Tuple:
		for v := range t.Variables() {
			if is(v.Type()) {
				return true
			}
		}
	case *types.Signature:
		return is(t.Params()) || is(t.Results())
	case *types.Struct:
		for f := range t.Fields() {
			if is(f.Type()) {
				return true
			}
		}
	case *types.Interface:
		for m := range t.ExplicitMethods() {
			if is(m.Type()) {
				return true
			}
		}
		for e := range t.EmbeddedTypes() {
			if is(e) {
				return true
			}
		}
	}
	return false
}

// through says whether a selection goes through a type of one of these packages to a type that it embeds.
func through(s *types.Selection, in map[*types.Package]bool) bool {
	t := s.Recv()
	for _, i := range s.Index()[:len(s.Index())-1] {
		if n := named(t); n != nil && in[n.Obj().Pkg()] {
			return true
		}
		if p, ok := types.Unalias(t).Underlying().(*types.Pointer); ok {
			t = p.Elem()
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok {
			return false
		}
		t = st.Field(i).Type()
	}
	return false
}

// files gives the Go files in the folder of a package, without tests. It has those too that Go leaves out.
func files(p *packages.Package) []string {
	if p.Dir == "" {
		return nil
	}
	all, _ := filepath.Glob(filepath.Join(strings.NewReplacer(`\`, `\\`, `*`, `\*`, `?`, `\?`, `[`, `\[`).Replace(p.Dir), "*.go"))
	return slices.DeleteFunc(all, func(f string) bool { return strings.HasSuffix(f, "_test.go") })
}

// knowsImports says whether each import that the files write is one that Go found.
func (r *reader) knowsImports(p *packages.Package) bool {
	all := files(p)
	for _, name := range all {
		if slices.Contains(p.IgnoredFiles, name) {
			continue
		}
		f, err := parser.ParseFile(token.NewFileSet(), name, nil, parser.ImportsOnly)
		if err != nil {
			return false
		}
		for _, i := range f.Imports {
			if to, err := strconv.Unquote(i.Path.Value); err != nil || to != "C" && p.Imports[to] == nil {
				return false
			}
		}
	}
	return len(all) > 0
}

var word = regexp.MustCompile(`[\pL_][\pL_\p{Nd}]*`)

// spelled gives each word in the files of a package, also in comments, or nil if they are not found. It does not parse,
// so an error in a file hides nothing.
func spelled(p *packages.Package) set {
	var words set
	for _, f := range files(p) {
		src, err := os.ReadFile(f)
		if err != nil {
			return nil
		}
		if words == nil {
			words = set{}
		}
		for _, w := range word.FindAll(src, -1) {
			words[string(w)] = true
		}
	}
	return words
}

// reach gives what a package imports, also through others, and itself. It is false if that is not all.
func (r *reader) reach(p *packages.Package) ([]*packages.Package, bool) {
	var all []*packages.Package
	known := true
	packages.Visit([]*packages.Package{p}, nil, func(q *packages.Package) {
		all = append(all, q)
		if b := r.broken[q]; b != nil && b.imports {
			known = false
		}
	})
	return all, known
}

// folder gives the start of the names of a package, as name does. For one that is not found it can be two.
func (r *reader) folder(p *packages.Package) []string {
	if d, ok := r.dirs[p.Types]; ok {
		return []string{d}
	}
	all := []string{p.PkgPath}
	for m, ds := range r.modules {
		if sub, ok := strings.CutPrefix(p.PkgPath+"/", m+"/"); ok && missing(p) {
			for _, d := range ds {
				if d = path.Join(d, sub); d == "." {
					d = path.Base(p.PkgPath)
				}
				all = append(all, d)
			}
		}
	}
	return all
}

// group prints a set of names: those in one of the folders `under`, whose last part is in words. Without one of the
// two, that does not matter. Without both it is every name, and the end of the hole stays open.
func (r *reader) group(name string, under []string, words set) string {
	if under == nil && words == nil {
		return ""
	}
	l := line{Group: name}
	if words != nil {
		l.Words = slices.AppendSeq([]string{}, maps.Keys(words))
		slices.Sort(l.Words)
	}
	slices.Sort(under)
	has := set{}
	for _, u := range slices.Compact(under) {
		// The folder above has it already.
		in := false
		for d := path.Dir(u); d != "." && d != "/"; d = path.Dir(d) {
			in = in || has[d]
		}
		if !in {
			has[u] = true
			l.Under = append(l.Under, u)
		}
	}
	r.emit(l)
	return name
}

func hasAny(words set, of ...string) bool {
	return words == nil || slices.ContainsFunc(of, func(w string) bool { return words[w] })
}

// ownMethods gives the methods of each type that a package declares.
func ownMethods(p *packages.Package) map[string][]string {
	all := map[string][]string{}
	if p.Types == nil {
		return all
	}
	for _, n := range p.Types.Scope().Names() {
		if t, ok := p.Types.Scope().Lookup(n).(*types.TypeName); ok {
			if it, ok := t.Type().Underlying().(*types.Interface); ok {
				for m := range it.Methods() {
					all[n] = append(all[n], m.Name())
				}
				continue
			}
			for m := range types.NewMethodSet(types.NewPointer(t.Type())).Methods() {
				all[n] = append(all[n], m.Obj().Name())
			}
		}
	}
	return all
}

// interfaceMethods gives the names of the methods of each interface in a package, also inside of functions.
func interfaceMethods(p *packages.Package) set {
	all := set{}
	for _, o := range p.TypesInfo.Defs {
		if f, ok := o.(*types.Func); ok && f.Signature().Recv() != nil && types.IsInterface(f.Signature().Recv().Type()) {
			all[f.Name()] = true
		}
	}
	return all
}

// once keeps what f gives for each package, since many broken ones import the same.
func once[T any](f func(*packages.Package) T) func(*packages.Package) T {
	kept := map[*packages.Package]T{}
	return func(p *packages.Package) T {
		if _, ok := kept[p]; !ok {
			kept[p] = f(p)
		}
		return kept[p]
	}
}

// ofInterfaces gives those words that are a method of an interface in one of the packages. If one of them can have an
// interface that is not seen, it gives all of them.
func (r *reader) ofInterfaces(in []*packages.Package, words set, methods func(*packages.Package) set) set {
	some := set{}
	for _, p := range in {
		if p.PkgPath == "unsafe" {
			continue
		}
		if b := r.broken[p]; b != nil && b.types || p.TypesInfo == nil {
			return words
		}
		for m := range methods(p) {
			if words[m] {
				some[m] = true
			}
		}
	}
	if words["Error"] {
		some["Error"] = true // of the type `error`, which no package declares
	}
	return some
}

// embedded gives the packages of the types that the types of this repository embed.
func (r *reader) embedded() map[*types.Package]bool {
	from, seen := map[*types.Package]bool{}, map[types.Type]bool{}
	var visit func(types.Type)
	visit = func(t types.Type) {
		n := named(t)
		if n != nil {
			if seen[n] {
				return
			}
			seen[n], from[n.Obj().Pkg()] = true, true
			t = n
		}
		if s, ok := t.Underlying().(*types.Struct); ok {
			for f := range s.Fields() {
				if f.Embedded() {
					visit(f.Type())
				}
			}
		}
	}
	for _, p := range r.pkgs {
		for _, o := range p.TypesInfo.Defs {
			if t, ok := o.(*types.TypeName); ok {
				visit(t.Type())
			}
		}
	}
	return from
}

// embeddedInterfaces gives the folders of the interfaces that a struct embeds, and the names of their methods.
func (r *reader) embeddedInterfaces() ([]string, set) {
	in, names := set{}, set{}
	for _, p := range r.pkgs {
		for _, o := range p.TypesInfo.Defs {
			if f, ok := o.(*types.Var); ok && f.Embedded() && types.IsInterface(f.Type()) {
				if n := named(f.Type()); n != nil && n.Obj().Pkg() != nil {
					for m := range n.Underlying().(*types.Interface).Methods() {
						in[folderOf(r.name(m))] = true
						names[m.Name()] = true
					}
				}
			}
		}
	}
	return slices.Sorted(maps.Keys(in)), names
}

// brokenHere gives the broken packages that a link comes from or needs, and says which packages have links of their own.
func (r *reader) brokenHere() (counts []*packages.Package, mine map[*packages.Package]bool) {
	mine = map[*packages.Package]bool{}
	if len(r.broken) == 0 {
		return
	}
	for _, p := range r.pkgs {
		mine[p] = true
	}
	embedded := r.embedded()
	served := map[*types.Package]bool{} // packages that describe a service
	for o := range r.descs {
		if o != nil {
			served[o.Pkg()] = true
		}
	}
	for _, p := range slices.SortedFunc(maps.Keys(r.broken), func(a, b *packages.Package) int { return strings.Compare(a.PkgPath, b.PkgPath) }) {
		// It can be generated gRPC code that is too broken to be known as such, or that nobody made yet.
		if missing(p) || !mine[p] && (p.Imports[grpc] != nil && hasAny(spelled(p), "ServiceName") || usesConnect(p) && describesService(spelled(p))) {
			mine[p] = true
		}
		all, _ := r.reach(p)
		describes := slices.ContainsFunc(all, func(q *packages.Package) bool { return served[q.Types] })
		if mine[p] || r.broken[p].types && (p.Types != nil && embedded[p.Types] || describes) {
			counts = append(counts, p)
		}
	}
	return
}

// brokenHoles says for each package that is not read whole where its links can be missing.
func (r *reader) brokenHoles() {
	if len(r.broken) == 0 {
		return
	}
	counts, mine := r.brokenHere()
	own, ofInterface, wantedIn := once(ownMethods), once(interfaceMethods), once(r.wantedIn)
	methodsServed := set{} // the methods of all services
	for _, s := range r.descs {
		for _, m := range s.ops {
			if m != nil {
				methodsServed[m.Name()] = true
			}
		}
	}
	for _, p := range counts {
		b := r.broken[p]
		all, known := r.reach(p)
		words := spelled(p)
		id := p.PkgPath + " in " + r.unit
		var under []string
		if known {
			under = []string{"error"} // `error.Error` is of no package
			for _, q := range all {
				under = append(under, r.folder(q)...)
			}
		}
		hole := func(rel, from, to string) { r.emit(line{Rel: rel, FromAmong: from, Among: to, Hole: b.why}) }
		// What a type of this package can have as a method: one that is written here, or of a type that is.
		var its set
		if words != nil && (known || !b.embeds) {
			its = maps.Clone(words)
			// A type gets the methods of a type that it embeds, and it writes the name of that one.
			for _, q := range all {
				for t, ms := range own(q) {
					for _, m := range ms {
						if words[t] {
							its[m] = true
						}
					}
				}
			}
		}
		if mine[p] {
			r.lostCalls(b, words, all, known, wantedIn)
			from := r.group("package "+id, r.folder(p), nil)
			uses := r.group("what "+id+" can use", under, words)
			hole("uses", from, uses)
			if hasAny(words, "C") {
				hole("uses", from, from) // cgo makes functions with other names
			}
			if hasAny(words, slices.Collect(maps.Keys(methodArg))...) || hasAny(words, connectCalls...) {
				hole("sends", from, "")
			}
			// It can call a method of an interface, and then any type that fits is called.
			calls := words
			if words != nil && known {
				calls = r.ofInterfaces(all, words, ofInterface)
			}
			if calls == nil || len(calls) > 0 {
				hole("can-be", r.group("interfaces that "+id+" can use", under, calls), r.group("methods that "+id+" can call", nil, calls))
			}
			// The type that is called can have the method from an interface that is embedded in it, and that leads on.
			inner := calls
			if b.types && calls != nil {
				if inner = its; its != nil {
					inner = maps.Clone(calls)
					maps.Copy(inner, its)
				}
			}
			if folders, names := r.embeddedInterfaces(); len(folders) > 0 {
				if inner != nil {
					maps.DeleteFunc(names, func(m string, _ bool) bool { return !inner[m] })
				}
				if len(names) > 0 {
					hole("can-be", r.group("embedded interfaces that "+id+" can use", folders, names), r.group("methods that "+id+" can call through them", nil, names))
				}
			}
			r.brokenRegistrations(id, words, its, methodsServed, hole)
		}
		if b.types {
			// A type of it can fit an interface of any package, and can be what is registered in any package.
			from, to := r.group("methods that types of "+id+" can have", nil, its), r.group("methods of types of "+id, slices.Clone(under), its)
			hole("can-be", from, to)
			ops := set{}
			for _, s := range r.descs {
				for op, m := range s.ops {
					if m == nil || its == nil || its[m.Name()] {
						ops[last(op)] = true
					}
				}
			}
			if len(ops) > 0 {
				hole("serves", to, r.group("operations that types of "+id+" can serve", nil, ops))
			}
		}
	}
}

// lostCall says that a call of a wanted function can be missing. Only an extension knows what it makes of a call, so the
// line has no ends.
func (r *reader) lostCall(wanted, why string) {
	r.emit(line{Call: true, To: wanted, Hole: why})
}

// isNamed says whether a name ends with these parts, as wanted does for each of the wanted functions.
func isNamed(name, end string) bool {
	return name == end || strings.HasSuffix(name, "."+end) || strings.HasSuffix(name, "/"+end)
}

// wantedIn gives the wanted functions that a package declares.
func (r *reader) wantedIn(p *packages.Package) set {
	all := set{}
	if p.TypesInfo == nil {
		return all
	}
	for _, o := range p.TypesInfo.Defs {
		if f, ok := o.(*types.Func); ok {
			for _, w := range r.wants {
				if last(w) == f.Name() && isNamed(r.name(f), w) {
					all[w] = true
				}
			}
		}
	}
	return all
}

// lostCalls says which wanted calls can be missing in a broken package: its text has the name of the function, and it can
// use a package that has one, or that is not read whole itself.
func (r *reader) lostCalls(b *broken, words set, reach []*packages.Package, known bool, wantedIn func(*packages.Package) set) {
	for _, w := range r.wants {
		if hasAny(words, last(w)) && (!known || slices.ContainsFunc(reach, func(q *packages.Package) bool {
			return r.broken[q] != nil && r.broken[q].types || wantedIn(q)[w]
		})) {
			r.lostCall(w, b.why)
		}
	}
}

// brokenRegistrations is for the calls in a broken package that register a server. The server can be of any package.
func (r *reader) brokenRegistrations(id string, words, its, served set, hole func(rel, from, to string)) {
	if describesService(words) {
		// The service can be one that is not read.
		all := its
		if its != nil {
			all = maps.Clone(its)
			maps.Copy(all, served)
		}
		from := r.group("methods that "+id+" can register", nil, all)
		hole("serves", from, "")
		hole("can-be", from, from)
		return
	}
	names, ops := set{}, set{}
	for f, ss := range r.passes {
		if words[f] {
			for s := range ss {
				for op, m := range s.ops {
					if m != nil {
						names[m.Name()], ops[last(op)] = true, true
					}
				}
			}
		}
	}
	if len(names) > 0 {
		from := r.group("methods that "+id+" can register", nil, names)
		hole("serves", from, r.group("operations that "+id+" can register", nil, ops))
		hole("can-be", from, from)
	}
}

// describesService says whether code with these words can say which method serves an operation.
func describesService(words set) bool {
	return hasAny(words, "RegisterService", "ServiceName") || hasAny(words, connectHandlers...) ||
		hasAny(words, "SetUnknownHandler") || hasAny(words, "Method") && hasAny(words, "connectrpc")
}

// last is the last part of a name, as `words` of a group means it.
func last(name string) string {
	name = name[strings.LastIndexByte(name, '/')+1:]
	return name[strings.LastIndexByte(name, '.')+1:]
}

// A module that Go does not load whole, such as one without its go.sum or with a requirement that nobody can fetch.
//
// Its code is there, and most of what it imports is too. So it is loaded once more, with a go.mod that is made here and
// needs no network: each module that the real one leads to is replaced with the folder that has it, in this repository or
// in the cache of Go. A module is only taken if the real go.mod says exactly which version it is. What Go then reads is
// what it would read if the go.mod was repaired, and a package that does not compile has the holes from above.
//
// If an import is still not found, the code behind it can bring any two names together that the module can reach. Such
// a hole has only this end: see reachable.

// repository is what the go.mod files say, also of modules that Go does not load.
type repository struct {
	root, goroot, cache, version string
	mods                         map[string]*modfile.File // by the folder from the root, and nil if it cannot be read
	modules                      map[string][]string      // see reader
	hosts                        set                      // where the paths of modules start, such as `github.com`
}

// anyVersion keeps a go.mod readable whose version is a branch or belongs to another path. Nobody has such a version, and
// each other module that asks for one asks for a newer one.
func anyVersion(name, v string) (string, error) {
	_, major, _ := module.SplitPathVersion(name)
	if semver.IsValid(v) && module.CheckPathMajor(v, major) == nil {
		return v, nil
	}
	return cmp.Or(module.PathMajorPrefix(major), "v0") + ".0.0-0", nil
}

// goEnv asks Go for its settings. It does not take another version of Go for it, since the go.mod can ask for one that
// is not there.
func goEnv(dir string, names ...string) ([]string, error) {
	cmd := exec.Command("go", append([]string{"-C", dir, "env"}, names...)...)
	cmd.Env = append(os.Environ(), "GOTOOLCHAIN=local")
	out, err := cmd.Output()
	return strings.Split(string(out), "\n"), err
}

func readMod(file string) (*modfile.File, string) {
	src, err := os.ReadFile(file)
	if err != nil {
		return nil, ""
	}
	f, err := modfile.Parse(file, src, anyVersion)
	if err != nil || f.Module == nil {
		return nil, modfile.ModulePath(src)
	}
	return f, f.Module.Mod.Path
}

func newRepository(root string, mods []string) (*repository, error) {
	dirs, err := goEnv(root, "GOROOT", "GOMODCACHE", "GOVERSION")
	if err != nil {
		return nil, err
	}
	o := &repository{root: root, goroot: dirs[0], cache: dirs[1], version: dirs[2], mods: map[string]*modfile.File{}, modules: map[string][]string{}, hosts: set{}}
	for _, m := range mods {
		f, name := readMod(filepath.Join(root, m))
		o.mods[path.Dir(m)] = f
		if name != "" {
			o.modules[name] = append(o.modules[name], path.Dir(m))
			o.host(name)
		}
		if f != nil {
			for _, q := range f.Require {
				o.host(q.Mod.Path)
			}
			for _, q := range f.Replace {
				o.host(q.Old.Path)
			}
		}
		// It has the modules too that a go.mod of an old version does not list.
		sums, _ := os.ReadFile(filepath.Join(root, path.Dir(m), "go.sum"))
		for l := range strings.Lines(string(sums)) {
			o.host(l)
		}
	}
	return o, nil
}

func (o *repository) host(name string) {
	if fs := strings.FieldsFunc(name, func(c rune) bool { return c == '/' || c == ' ' || c == '\n' }); len(fs) > 0 {
		o.hosts[fs[0]] = true
	}
}

// inside gives a folder from the root, if it is in this repository.
func (o *repository) inside(dir string) (string, bool) {
	rel, err := filepath.Rel(o.root, dir)
	return filepath.ToSlash(rel), err == nil && rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator))
}

// repair is what is known about a module that Go does not load whole.
type repair struct {
	name    string            // empty if its go.mod cannot be read
	version string            // of Go
	folders map[string]string // where each module is that is surely the one that Go would take
	near    set               // the folders of modules of this repository that it can lead to
	known   bool              // near has all of them
}

// repair reads the go.mod of a module and the go.work that it is in.
func (o *repository) repair(dir string) repair {
	at := filepath.Join(o.root, dir)
	p := repair{folders: map[string]string{}, near: set{dir: true}, known: true}
	mod, name := readMod(filepath.Join(at, "go.mod"))
	if mod == nil {
		p.known = false
		return p
	}
	p.name = name
	lines, err := goEnv(at, "GOWORK", "GOFLAGS")
	if err != nil || strings.Contains(lines[1], "-modfile") {
		p.known = false
		return p
	}
	if mod.Go != nil {
		p.version = mod.Go.Version
	}
	type replace struct {
		*modfile.Replace
		from string // the folder of its file
	}
	mains, replaces := map[string]*modfile.File{at: mod}, []replace{}
	vendored := []string{at}
	if file := lines[0]; file != "" && file != "off" {
		src, err := os.ReadFile(file)
		if err != nil {
			p.known = false
			return p
		}
		work, err := modfile.ParseWork(file, src, anyVersion)
		if err != nil {
			p.known = false
			return p
		}
		in, uses := false, map[string]*modfile.File{}
		for _, u := range work.Use {
			d := filepath.FromSlash(u.Path)
			if !filepath.IsAbs(d) {
				d = filepath.Join(filepath.Dir(file), d)
			}
			in = in || d == at
			uses[d], _ = readMod(filepath.Join(d, "go.mod"))
			if rel, ok := o.inside(d); ok {
				p.near[rel] = true
			}
		}
		for _, q := range work.Replace {
			replaces = append(replaces, replace{q, filepath.Dir(file)})
		}
		if in {
			mains = uses
			vendored = append(vendored, filepath.Dir(file))
		} else {
			replaces = nil // Go only takes this module without the go.work
		}
	}

	// The version of each module. Go 1.17 is the first that writes down each one that is needed.
	exact, needs, skip := true, map[string]string{}, map[module.Version]bool{}
	double := set{} // paths with more than one folder
	put := func(name, dir string) {
		if d, ok := p.folders[name]; ok && d != dir {
			double[name] = true
		}
		p.folders[name] = dir
	}
	for d, m := range mains {
		if m == nil || m.Go == nil || version.Compare("go"+m.Go.Version, "go1.17") < 0 {
			exact = false
		}
		if m == nil {
			continue
		}
		if d != at {
			put(m.Module.Mod.Path, d)
		}
		for _, q := range m.Require {
			if v, ok := needs[q.Mod.Path]; !ok || semver.Compare(q.Mod.Version, v) > 0 {
				needs[q.Mod.Path] = q.Mod.Version
			}
		}
		for _, q := range m.Exclude {
			skip[q.Mod] = true
		}
		for _, q := range m.Replace {
			// A line of the go.work comes before this one.
			if !slices.ContainsFunc(replaces, func(w replace) bool { return w.Old.Path == q.Old.Path && !slices.Contains(m.Replace, w.Replace) }) {
				replaces = append(replaces, replace{q, d})
			}
		}
	}
	other := map[string]module.Version{} // what is replaced with a module that is not in a folder
	for _, q := range replaces {
		if q.New.Version == "" {
			d := filepath.FromSlash(q.New.Path)
			if !filepath.IsAbs(d) {
				d = filepath.Join(q.from, d)
			}
			if rel, ok := o.inside(d); ok {
				p.near[rel] = true
				if !slices.Contains(o.modules[q.Old.Path], rel) {
					o.modules[q.Old.Path] = append(o.modules[q.Old.Path], rel) // also if nothing is there
				}
			}
			if q.Old.Version == "" || q.Old.Version == needs[q.Old.Path] {
				put(q.Old.Path, d)
			}
		} else if q.Old.Version == "" || q.Old.Version == needs[q.Old.Path] {
			other[q.Old.Path] = q.New
		}
	}
	for name := range double {
		delete(p.folders, name)
	}

	// A module whose go.mod asks for more than is written down shows that the versions are not the last word.
	cached := map[string]string{}
	for name, v := range needs {
		if _, ok := p.folders[name]; ok || double[name] {
			continue
		}
		m := module.Version{Path: name, Version: v}
		if r, ok := other[name]; ok {
			m = r
		}
		file, folder := o.cachedAt(m)
		dep, _ := readMod(file)
		if dep == nil {
			continue // Nobody has fetched it. What is written down stays the best word.
		}
		for _, q := range dep.Require {
			if have, ok := needs[q.Mod.Path]; ok && !skip[q.Mod] && semver.Compare(q.Mod.Version, have) > 0 {
				exact = false
			}
		}
		cached[name] = folder
	}
	for name, d := range p.folders {
		if dep, _ := readMod(filepath.Join(d, "go.mod")); dep != nil {
			for _, q := range dep.Require {
				if have, ok := needs[q.Mod.Path]; ok && !skip[q.Mod] && p.folders[q.Mod.Path] == "" && semver.Compare(q.Mod.Version, have) > 0 {
					exact = false
				}
			}
		}
		if s, err := os.Stat(d); err != nil || !s.IsDir() {
			delete(p.folders, name)
		}
	}
	if exact {
		for name, d := range cached {
			if s, err := os.Stat(d); err == nil && s.IsDir() {
				p.folders[name] = d
			}
		}
	}
	for _, d := range vendored {
		if _, err := os.Stat(filepath.Join(d, "vendor", "modules.txt")); err == nil {
			// Go reads copies then, which have names of their own.
			p.folders = map[string]string{}
			if rel, ok := o.inside(filepath.Join(d, "vendor")); ok {
				p.near[rel] = true
			}
		}
	}
	return p
}

// looks says whether Go looks for a package in a folder of this repository.
func (p repair) looks(o *repository, name string) bool {
	in := func(m string) bool { return m != "" && strings.HasPrefix(name+"/", m+"/") }
	for m, d := range p.folders {
		if _, ok := o.inside(d); ok && in(m) {
			return true
		}
	}
	return in(p.name)
}

// cachedAt gives the go.mod and the folder of a module in the cache of Go.
func (o *repository) cachedAt(m module.Version) (file, dir string) {
	name, err1 := module.EscapePath(m.Path)
	v, err2 := module.EscapeVersion(m.Version)
	if err1 != nil || err2 != nil {
		return "", ""
	}
	return filepath.Join(o.cache, "cache", "download", name, "@v", v+".mod"), filepath.Join(o.cache, name+"@"+v)
}

// config loads a module with a go.mod that is made from what is known.
func (o *repository) config(p repair, at string) packages.Config {
	// It says that a folder of the cache has no other go.mod, and Go only lets it if this is not its cache.
	env := append(os.Environ(), "GOWORK=off", "GOPROXY=off", "GOTOOLCHAIN=local", "GOMODCACHE="+filepath.Join(o.goroot, "none"))
	here := strings.Fields(o.version)[0]
	lang := func(v string) string {
		if v == "" {
			return "1.16" // what Go takes
		}
		if version.Compare("go"+v, here) > 0 {
			return strings.TrimPrefix(here, "go")
		}
		return v
	}
	files := map[string][]byte{}
	top, main := lang(p.version), &strings.Builder{}
	if p.version == "" {
		top = lang(strings.TrimPrefix(version.Lang(here), "go"))
	}
	for _, name := range slices.Sorted(maps.Keys(p.folders)) {
		v := ""
		if f, _ := readMod(filepath.Join(p.folders[name], "go.mod")); f != nil && f.Go != nil {
			v = f.Go.Version
		}
		v = lang(v)
		if version.Compare("go"+v, "go"+top) > 0 {
			top = v
		}
		files[filepath.Join(p.folders[name], "go.mod")] = fmt.Appendf(nil, "module %s\ngo %s\n", modfile.AutoQuote(name), v)
		_, major, _ := module.SplitPathVersion(name)
		fmt.Fprintf(main, "require %s %s\nreplace %[1]s => %[3]s\n", modfile.AutoQuote(name), cmp.Or(module.PathMajorPrefix(major), "v0")+".0.0", modfile.AutoQuote(p.folders[name]))
	}
	files[filepath.Join(at, "go.mod")] = fmt.Appendf(nil, "module %s\ngo %s\n%s", modfile.AutoQuote(p.name), top, main)
	return packages.Config{Env: env, BuildFlags: []string{"-mod=readonly"}, Overlay: files}
}

// reachable gives the start of each name that code of a module can lead to, or nil if that is not known.
//
// A name of this repository starts with a folder, and only a line `replace` or a go.work leads Go to a folder. That holds
// for code from outside too: if it imports a module of this repository in another way, Go reads a copy from the cache,
// and its names start with the path. A module that is only required counts as well, since the line can be what is missing.
func (o *repository) reachable(p repair, imports []string) []string {
	if !p.known {
		return nil
	}
	near, todo := maps.Clone(p.near), slices.Sorted(maps.Keys(p.near))
	add := func(name string) {
		for _, d := range o.modules[name] {
			if !near[d] {
				near[d] = true
				todo = append(todo, d)
			}
		}
	}
	for _, i := range imports {
		for m := range o.modules {
			if i == m || strings.HasPrefix(i, m+"/") {
				add(m)
			}
		}
	}
	all := []string{"error", "any", "given"}
	for len(todo) > 0 {
		d := todo[0]
		todo = todo[1:]
		m, isModule := o.mods[d]
		if isModule && m == nil {
			return nil
		}
		if m != nil {
			for _, q := range m.Require {
				add(q.Mod.Path)
			}
		}
		all = append(all, o.tops(d)...)
	}
	hosts := maps.Clone(o.hosts)
	for _, i := range imports {
		hosts[strings.Split(i, "/")[0]] = true
	}
	all = slices.AppendSeq(all, maps.Keys(hosts))
	for _, d := range []string{"", "internal"} { // the standard library
		es, err := os.ReadDir(filepath.Join(o.goroot, "src", d))
		if err != nil {
			return nil
		}
		for _, e := range es {
			if e.IsDir() && !slices.Contains([]string{"internal", "cmd", "vendor", "testdata"}, e.Name()) {
				all = append(all, path.Join(d, e.Name()))
			}
		}
	}
	return all
}

// tops gives the start of each name of a module, by its folder. A module inside of it is another one.
func (o *repository) tops(dir string) []string {
	at := filepath.Join(o.root, dir)
	es, err := os.ReadDir(at)
	if err != nil {
		return []string{dir}
	}
	var all []string
	for _, e := range es {
		if _, other := o.mods[path.Join(dir, e.Name())]; e.IsDir() && !other {
			all = append(all, path.Join(dir, e.Name()))
		} else if dir != "." && strings.HasSuffix(e.Name(), ".go") {
			return []string{dir}
		}
	}
	if dir == "." {
		for name, ds := range o.modules {
			if slices.Contains(ds, dir) {
				all = append(all, path.Base(name))
			}
		}
	}
	return all
}

// imports gives what the files of a module write as imports, also those that a build tag leaves out. It is false if one
// of them cannot be parsed.
func (o *repository) imports(dir string) ([]string, bool) {
	all, known := set{}, true
	at := filepath.Join(o.root, dir)
	err := filepath.WalkDir(at, func(file string, e os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if e.IsDir() {
			rel, _ := o.inside(file)
			if _, other := o.mods[rel]; file != at && (other || e.Name() == "testdata" || e.Name()[0] == '.' || e.Name()[0] == '_') {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(file, ".go") || strings.HasSuffix(file, "_test.go") {
			return nil
		}
		f, err := parser.ParseFile(token.NewFileSet(), file, nil, parser.ImportsOnly)
		if err != nil {
			known = false
		}
		if f != nil {
			for _, i := range f.Imports {
				if name, err := strconv.Unquote(i.Path.Value); err == nil {
					all[name] = true
				}
			}
		}
		return nil
	})
	return slices.Sorted(maps.Keys(all)), known && err == nil
}

// unloaded reads a module that Go does not load whole. It says where links can be missing, if some can.
func (r *reader) unloaded(o *repository, p repair, dir string, why string) {
	imports, known := o.imports(dir)
	p.known = p.known && known
	near := o.reachable(p, imports)
	gone := "" // what is still not found
	if p.name != "" {
		if err := r.module(dir, o.config(p, filepath.Join(r.root, dir)), func(string) bool { return false }); err == nil {
			for q := range r.broken {
				if missing(q) && (gone == "" || q.PkgPath < gone) {
					gone = q.PkgPath
				}
			}
			if gone == "" {
				r.bound(near)
				return
			}
			if !strings.Contains(why, gone+" is not found") {
				why += ". So " + gone + " is not found"
			}
		}
	}
	r.lines = slices.DeleteFunc(r.lines, func(l line) bool { return l.Hole != "" || l.Group != "" })
	for _, rel := range relations {
		r.hole(rel, "", "", why)
	}
	for _, w := range r.wants {
		r.lostCall(w, why)
	}
	r.bound(near)
}

// bound keeps the holes of a module inside of what it can lead to. A link that its code brings about is between two such
// names, but an operation is no name of code, and a group with that end stays as it is.
func (r *reader) bound(near []string) {
	if near == nil {
		return
	}
	operations, used := set{}, false
	for _, l := range r.lines {
		if l.Rel == "sends" || l.Rel == "serves" {
			operations[l.Among] = true
		}
	}
	all := "what " + r.unit + " can lead to"
	for i := range r.lines {
		l := &r.lines[i]
		if l.Group != "" && l.Under == nil && !operations[l.Group] {
			l.Under = near
		}
		if l.Hole == "" || l.Call {
			continue
		}
		if l.From == "" && l.FromAmong == "" {
			l.FromAmong, used = all, true
		}
		if l.To == "" && l.Among == "" && l.Rel != "sends" && l.Rel != "serves" {
			l.Among, used = all, true
		}
	}
	if used {
		r.group(all, near, nil)
	}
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
	const kept, called = "kept", "only called"
	write := func(l any) {
		if err := enc.Encode(l); err != nil {
			panic(err)
		}
	}
	stored, plain, narrow := map[string]bool{}, map[string]string{}, false
	mods := slices.DeleteFunc(strings.Split(string(out), "\x00"), func(m string) bool {
		_, err := os.Stat(filepath.Join(root, m)) // Git lists one too that was deleted and not yet committed
		return m == "" || strings.Contains("/"+m, "/testdata/") || os.IsNotExist(err)
	})
	repo, err := newRepository(root, mods)
	if err != nil {
		panic(err)
	}
	for _, m := range mods {
		dir := path.Dir(m)
		r := &reader{root: root, deps: deps, folders: folders, wants: os.Args[2:], unit: "Go module " + dir, fset: token.NewFileSet(), dirs: map[*types.Package]string{},
			out: map[link]bool{}, dynamic: map[*types.Func]bool{}, bodies: map[*types.Func]body{}, broken: map[*packages.Package]*broken{}, modules: repo.modules, passes: map[string]map[*service]bool{},
			lits: map[*ast.FuncLit]literal{}, kept: map[*ast.FuncLit]bool{}, led: map[*types.Func]bool{}, count: map[string]int{}, stored: stored, sent: map[ast.Node][]line{}}
		repair := sync.OnceValue(func() repair { return repo.repair(dir) })
		// Without a go.sum, or outside of the go.work around it, Go gives no error for the module. A package that is not
		// in a folder where Go looks for it is another case, since nothing can find that one.
		if err := r.module(dir, packages.Config{}, func(name string) bool { return !repair().looks(repo, name) }); err != nil {
			why, _, _ := strings.Cut(err.Error(), "; to add:\n") // what Go says next is a command, and often not the right one
			r.unloaded(repo, repair(), dir, m+" could not be loaded: "+strings.TrimSpace(why))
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
