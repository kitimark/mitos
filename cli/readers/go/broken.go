package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ast/astutil"
	"golang.org/x/tools/go/packages"
)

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
	// It is a version for tests.
	tests bool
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
		b := &broken{tests: p.ForTest != ""}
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
				b.why = p.ID + " does not compile: " + e.Msg + newerGo(e.Msg)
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
							b.why = p.ID + " uses code that does not compile: " + r.at(x.Pos())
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
	return r.elsewhere(p.Dir+string(filepath.Separator)) && !r.speaksGrpc(p.Dir)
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

var asksForGo = regexp.MustCompile(`requires newer Go version go([0-9.]+)`)

// newerGo says what to do if the type checker in this program is older than what a go.mod asks for. The program is built once, with the Go of that day.
func newerGo(msg string) string {
	m := asksForGo.FindStringSubmatch(msg)
	if m == nil {
		return ""
	}
	v := m[1]
	if strings.Count(v, ".") == 1 {
		v += ".0"
	}
	return ". Delete ~/.cache/mitos/go-* and .git/mitos-read, and ask once more with GOTOOLCHAIN=go" + v + " or with a newer Go"
}
