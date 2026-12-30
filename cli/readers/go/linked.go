package main

import (
	"bufio"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// Code that the linker or another language joins, so that no expression of Go names it:
//
//   - `//go:linkname local pkg.name`: a function without a body has the one of the other name. Two variables are one.
//   - A function without a body in a package with assembly: what its text names there, also through other text.
//   - C: it can call each function that Go exports to it.

// linked links all of these.
func (v *values) linked() {
	paths := map[string][]*packages.Package{}
	for _, p := range v.r.all {
		if p.Types != nil {
			paths[p.PkgPath] = append(paths[p.PkgPath], p)
			if p.Name == "main" {
				paths["main"] = append(paths["main"], p)
			}
		}
	}
	join := func(from, to types.Object, at string) {
		v.r.stored[v.r.name(to)] = true
		if f, ok := from.(*types.Func); ok {
			if g, ok := to.(*types.Func); ok {
				v.methods(f, g) // their parameters and results are the same
			}
		}
		v.r.emit(line{Rel: "uses", From: v.r.name(from), To: v.r.name(to), At: at})
	}
	bodiless := func(o types.Object) bool {
		f, ok := o.(*types.Func)
		return ok && v.r.bodies[f].decl != nil && v.r.bodies[f].decl.Body == nil
	}
	for _, p := range v.r.pkgs {
		for _, f := range p.Syntax {
			for _, g := range f.Comments {
				for _, c := range g.List {
					words := strings.Fields(c.Text)
					if len(words) != 3 || words[0] != "//go:linkname" || strings.HasPrefix(strings.ToLower(words[1]), "_cgo") { // cgo writes some for itself
						continue
					}
					local := p.Types.Scope().Lookup(words[1])
					if local == nil {
						continue
					}
					for _, remote := range v.remoteNames(paths, p, words[2]) {
						if remote == local {
							continue
						}
						at := v.r.at(c.Pos())
						if a, ok := local.(*types.Var); ok {
							if b, ok := remote.(*types.Var); ok && v.holds(a.Type()) && v.holds(b.Type()) {
								v.both(v.variable(a), v.variable(b), c.Pos())
							}
							join(local, remote, at)
						} else if bodiless(local) {
							join(local, remote, at)
						} else if bodiless(remote) {
							join(remote, local, at)
						}
					}
				}
			}
		}
		for _, file := range p.OtherFiles {
			if strings.HasSuffix(file, ".s") {
				v.assembly(paths, p, file, join)
			}
		}
	}
	v.fromC(join)
}

// remoteNames finds what `a/p.name`, `a/p.T.name` or `a/p.(*T).name` is. A repository can have more than one `main`.
func (v *values) remoteNames(paths map[string][]*packages.Package, near *packages.Package, name string) (all []types.Object) {
	i := strings.LastIndexByte(name, '/') + 1
	path, rest, ok := strings.Cut(name[i:], ".")
	if !ok {
		return nil
	}
	path = strings.ReplaceAll(name[:i]+path, "%2e", ".")
	ps := paths[path]
	if near.Name == "main" && path == "main" {
		ps = []*packages.Package{near}
	}
	for _, p := range ps {
		of, method, isMethod := strings.Cut(rest, ".")
		o := p.Types.Scope().Lookup(strings.Trim(of, "(*)"))
		if o != nil && isMethod {
			m, _, _ := types.LookupFieldOrMethod(types.NewPointer(o.Type()), false, p.Types, method)
			o = m
		}
		switch o.(type) {
		case *types.Func, *types.Var:
			all = append(all, o)
		}
	}
	return all
}

// asmName is a name in assembly: `·target(SB)`, `a∕p·Do<ABIInternal>(SB)`, or `helper<>(SB)`, which is only for its file.
var asmName = regexp.MustCompile(`([\pL\pN_∕.%·-]+)(<\w*>)?[-+\d]*\(SB\)`)

// assembly reads which names the text of each function in a file has. A name with `<>` is only for this file.
func (v *values) assembly(paths map[string][]*packages.Package, p *packages.Package, file string, join func(from, to types.Object, at string)) {
	src, err := os.Open(file)
	if err != nil {
		return
	}
	defer src.Close()
	type mention struct {
		name string
		line int
	}
	names := map[string][]mention{} // of each function, and under "" what a macro has
	in, macro := "", false
	lines := bufio.NewScanner(src)
	lines.Buffer(nil, 1<<20)
	key := func(m []string) string {
		pkg, name, ok := strings.Cut(m[1], "·")
		if m[2] == "<>" {
			return m[1] + "<>(SB)"
		} else if !ok { // one of C
			return ""
		}
		if pkg = strings.ReplaceAll(pkg, "∕", "/"); pkg == "" {
			pkg = p.PkgPath
		}
		return pkg + "." + name
	}
	for n := 1; lines.Scan(); n++ {
		l, _, _ := strings.Cut(lines.Text(), "//")
		found := asmName.FindAllStringSubmatch(l, -1)
		if fs := strings.Fields(l); len(found) > 0 && !macro && slices.Contains([]string{"TEXT", "DATA", "GLOBL"}, fs[0]) {
			in = key(found[0])
		}
		macro = macro || strings.HasPrefix(strings.TrimSpace(l), "#define")
		at := in
		if macro {
			at = ""
		}
		for _, m := range found {
			if k := key(m); k != at && k != "" {
				names[at] = append(names[at], mention{k, n})
			}
		}
		macro = macro && strings.HasSuffix(strings.TrimSpace(l), `\`)
	}
	where := file
	if rel, ok := v.r.fromRoot(file); ok {
		where = rel
	}
	for from := range names {
		if from == "" || strings.HasSuffix(from, "(SB)") {
			continue
		}
		for _, o := range v.remoteNames(paths, p, from) {
			seen := map[string]bool{from: true}
			todo := append(slices.Clone(names[from]), names[""]...)
			for len(todo) > 0 {
				m := todo[len(todo)-1]
				todo = todo[:len(todo)-1]
				if seen[m.name] {
					continue
				}
				seen[m.name] = true
				if strings.HasSuffix(m.name, "(SB)") {
					todo = append(todo, names[m.name]...)
					continue
				}
				for _, to := range v.remoteNames(paths, p, m.name) {
					join(o, to, fmt.Sprintf("%s:%d", where, m.line))
				}
			}
		}
	}
}

// fromC leads from each function of C that Go calls to each function that Go exports. The body of C is not read.
func (v *values) fromC(join func(from, to types.Object, at string)) {
	var calls, exports []types.Object
	at := map[types.Object]token.Pos{}
	for f, b := range v.r.bodies {
		if f.Signature().Recv() != nil {
			continue
		}
		if name, ok := strings.CutPrefix(f.Name(), "_Cfunc_"); ok && !slices.Contains([]string{"CString", "CBytes", "GoString", "GoStringN", "GoBytes", "free", "malloc", "_CMalloc"}, name) {
			calls = append(calls, f)
		} else if strings.HasPrefix(f.Name(), "_cgoexp_") && b.decl.Body != nil {
			ast.Inspect(b.decl.Body, func(x ast.Node) bool {
				if c, ok := x.(*ast.CallExpr); ok {
					if g := function(b.pkg.TypesInfo, c.Fun); g != nil && v.r.bodies[g].decl != nil {
						exports = append(exports, g)
						at[g] = v.r.bodies[g].decl.Pos()
					}
				}
				return true
			})
		}
	}
	for _, c := range calls {
		for _, e := range exports {
			join(c, e, v.r.at(at[e]))
		}
	}
}

// fromRoot gives a file of the repository from its root.
func (r *reader) fromRoot(file string) (string, bool) {
	rel, err := filepath.Rel(r.root, file)
	return filepath.ToSlash(rel), err == nil && !strings.HasPrefix(rel, "..")
}
