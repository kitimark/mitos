package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
	"sync"

	"golang.org/x/tools/go/packages"
)

// What the code of a library does with a field that holds a function, such as `Run` of a `cobra.Command`: most only call it. Then the function does not come
// back from the library somewhere else, as the result of `HelpFunc()` that has the same type.
//
// The bodies of libraries are left out. So the names of the fields in each file are noted before that, and only a package with the name of the field is checked
// once more with its bodies, to see whether it is that field: `cmd.Run` can be a method of an `exec.Cmd` too.

type mentions struct {
	sync.Mutex
	files map[string]mentioned // by names
	exact map[*packages.Package]mentioned
}

// mentioned has fields by name, or by where they are declared.
type mentioned struct {
	out set // whose value goes on to something else
	in  set // that get a value
}

const noNames = "{" // some literal in the file names no fields

// note reads one file before its bodies are dropped.
func (m *mentions) note(name string, f *ast.File) {
	x := mentioned{set{}, set{}}
	x.read(f, func(id *ast.Ident) string { return strings.Clone(id.Name) }, func(*ast.CompositeLit) []string { return []string{noNames} })
	m.Lock()
	defer m.Unlock()
	if m.files == nil {
		m.files = map[string]mentioned{}
	}
	m.files[name] = x
}

// read adds what one file does. `field` gives what to write down for the name of a field, and `all` for a literal without names.
func (x mentioned) read(f *ast.File, field func(*ast.Ident) string, all func(*ast.CompositeLit) []string) {
	plain := map[*ast.SelectorExpr]bool{} // it is called, compared or filled
	is := func(e ast.Expr) *ast.SelectorExpr {
		s, ok := ast.Unparen(e).(*ast.SelectorExpr)
		if ok {
			plain[s] = true
		}
		return s
	}
	fill := func(e ast.Expr) {
		if s := is(e); s != nil {
			x.in[field(s.Sel)] = true
		}
	}
	ast.Inspect(f, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			is(n.Fun)
		case *ast.BinaryExpr:
			if n.Op == token.EQL || n.Op == token.NEQ { // a function can only be compared with nil
				is(n.X)
				is(n.Y)
			}
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				fill(l)
			}
		case *ast.RangeStmt:
			if n.Key != nil {
				fill(n.Key)
			}
			if n.Value != nil {
				fill(n.Value)
			}
		case *ast.CompositeLit:
			for _, e := range n.Elts {
				if kv, ok := e.(*ast.KeyValueExpr); !ok {
					if _, list := n.Type.(*ast.ArrayType); list {
						break
					}
					if _, plain := e.(*ast.BasicLit); plain {
						continue
					}
					for _, k := range all(n) {
						x.in[k] = true
					}
					break
				} else if k, ok := kv.Key.(*ast.Ident); ok {
					x.in[field(k)] = true
				}
			}
		case *ast.SelectorExpr:
			if !plain[n] {
				x.out[field(n.Sel)] = true
			}
		}
		return true
	})
}

// givesBack says whether some library takes the value of a field out, and whether one puts a value in.
func (v *values) givesBack(o *types.Var) (out, in bool) {
	if v.hasTwin(o) {
		return true, true
	}
	at := v.r.declared(o)
	for _, p := range v.canUse(o.Pkg()) {
		named := false // it can say something new
		for _, name := range p.CompiledGoFiles {
			f, ok := v.r.work.mentions.files[name]
			named = named || !ok || !out && f.out[o.Name()] || !in && (f.in[o.Name()] || f.in[noNames])
		}
		if !named {
			continue
		}
		x, ok := v.r.checked(p)
		if !ok {
			return true, true
		}
		out, in = out || x.out[at], in || x.in[at]
	}
	return out, in
}

func (r *reader) declared(o *types.Var) string { return r.fset.Position(o.Origin().Pos()).String() }

// checked reads a package with all of its bodies. The packages that it imports are there already.
func (r *reader) checked(p *packages.Package) (mentioned, bool) {
	if x, ok := r.work.mentions.exact[p]; ok {
		return x, x.out != nil
	}
	if r.work.mentions.exact == nil {
		r.work.mentions.exact = map[*packages.Package]mentioned{}
	}
	r.work.mentions.exact[p] = mentioned{}
	var files []*ast.File
	for _, name := range p.CompiledGoFiles {
		f, err := parser.ParseFile(r.fset, name, nil, parser.SkipObjectResolution)
		if err != nil {
			return mentioned{}, false
		}
		files = append(files, f)
	}
	info := &types.Info{Uses: map[*ast.Ident]types.Object{}, Types: map[ast.Expr]types.TypeAndValue{}}
	c := types.Config{Sizes: p.TypesSizes, Importer: loaded{p}}
	if p.Module != nil && p.Module.GoVersion != "" {
		c.GoVersion = "go" + p.Module.GoVersion
	}
	if _, err := c.Check(p.PkgPath, r.fset, files, info); err != nil {
		return mentioned{}, false
	}
	x := mentioned{set{}, set{}}
	for _, f := range files {
		x.read(f, func(id *ast.Ident) string {
			if o, ok := info.Uses[id].(*types.Var); ok && o.IsField() {
				return r.declared(o)
			}
			return ""
		}, func(l *ast.CompositeLit) (all []string) {
			t := info.Types[l].Type
			if p, ok := t.Underlying().(*types.Pointer); ok {
				t = p.Elem()
			}
			if s, ok := t.Underlying().(*types.Struct); ok {
				for f := range s.Fields() {
					all = append(all, r.declared(f))
				}
			}
			return all
		})
	}
	r.work.mentions.exact[p] = x
	return x, true
}

// loaded gives a package what it imports.
type loaded struct{ *packages.Package }

func (l loaded) Import(name string) (*types.Package, error) {
	if name == "unsafe" {
		return types.Unsafe, nil
	}
	if p := l.Imports[name]; p != nil && p.Types != nil {
		return p.Types, nil
	}
	return nil, fmt.Errorf("%s is not loaded", name)
}

// canUse gives a package and those that come to it through their imports, without the ones that are read. `other.Command().Run` needs no import of cobra.
func (v *values) canUse(to *types.Package) []*packages.Package {
	if at, ok := v.reach[to]; ok {
		return at
	}
	var at []*packages.Package
	seen := map[*packages.Package]bool{}
	var comes func(p *packages.Package) bool
	comes = func(p *packages.Package) bool {
		if yes, ok := seen[p]; ok {
			return yes
		}
		yes := p.Types == to
		for _, i := range p.Imports {
			yes = comes(i) || yes
		}
		if seen[p] = yes; yes && !v.read[p.Types] {
			at = append(at, p)
		}
		return yes
	}
	for _, p := range v.r.all {
		comes(p)
	}
	v.reach[to] = at
	return at
}

// hasTwin says whether another struct has the same fields as the one that a field is in. A library can convert a value of the one to the other, `B(a)`, and that
// takes out each field without its name.
func (v *values) hasTwin(o *types.Var) bool {
	if v.twins == nil {
		v.twins = map[*types.Var]bool{}
		alike := map[string][]*types.Struct{} // by the names of their fields
		var note func(st *types.Struct, open bool)
		note = func(st *types.Struct, open bool) {
			names := ""
			for f := range st.Fields() {
				names += f.Name() + " "
				if in, ok := f.Type().(*types.Struct); ok {
					note(in, open)
				}
			}
			for _, other := range alike[names] {
				if other != st && (open || types.IdenticalIgnoreTags(other, st)) {
					for i := range st.NumFields() {
						v.twins[st.Field(i)], v.twins[other.Field(i)] = true, true
					}
				}
			}
			alike[names] = append(alike[names], st)
		}
		for _, p := range v.r.all {
			for _, n := range p.Types.Scope().Names() {
				if t, ok := p.Types.Scope().Lookup(n).(*types.TypeName); ok && !t.IsAlias() {
					if st, ok := t.Type().Underlying().(*types.Struct); ok {
						n := named(t.Type())
						note(st, n != nil && n.TypeParams().Len() > 0) // the types of two generic ones are never identical
					}
				}
			}
		}
	}
	return v.twins[o.Origin()]
}
