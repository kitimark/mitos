package main

import (
	"go/ast"
	"go/types"
	"path"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// What the code of a function names, sends and can call through an interface.

// name gives a function or a variable of a package a name that every module of the repository agrees on.
func (r *reader) name(o types.Object) string {
	pkg := ""
	if o.Pkg() != nil {
		pkg = o.Pkg().Path()
		if d, ok := r.dirs[o.Pkg().Path()]; ok {
			pkg = d
		}
		pkg += "."
	}
	f, ok := o.(*types.Func)
	if !ok {
		return pkg + o.Name()
	}
	f = f.Origin()
	recv := f.Signature().Recv()
	if recv == nil {
		return pkg + f.Name()
	}
	if n := named(recv.Type()); n != nil {
		return r.owner(n.Obj()) + "." + f.Name()
	}
	return pkg + "interface@" + r.at(f.Pos()) + "." + f.Name()
}

// owner gives the name of a type.
func (r *reader) owner(t *types.TypeName) string {
	n := r.name(t)
	if t.Parent() != nil && t.Pkg() != nil && t.Parent() != t.Pkg().Scope() {
		n += "@" + r.at(t.Pos()) // two functions can declare types with one name
	}
	return n
}

func (r *reader) wanted(name string) bool {
	return slices.ContainsFunc(r.wants, func(w string) bool {
		return name == w || strings.HasSuffix(name, "."+w) || strings.HasSuffix(name, "/"+w)
	})
}

// folder gives the start of the names of a package, as name does. For one that is not found it can be two.
func (r *reader) folder(p *packages.Package) []string {
	if d, ok := r.dirs[p.PkgPath]; ok {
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

// last is the last part of a name, as `words` of a group means it.
func last(name string) string {
	name = name[strings.LastIndexByte(name, '/')+1:]
	return name[strings.LastIndexByte(name, '.')+1:]
}

func object(info *types.Info, e ast.Expr) types.Object {
	switch e := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		return object(info, e.X)
	case *ast.Ident:
		return info.Uses[e]
	case *ast.SelectorExpr:
		return info.Uses[e.Sel]
	}
	return nil
}

// folderOf gives the package that a name starts with.
func folderOf(name string) string {
	for _, place := range []string{"any", "given"} { // the rest of these names is a type
		if strings.HasPrefix(name, place+".(") || strings.HasPrefix(name, place+"/") {
			return place
		}
	}
	i := strings.LastIndexByte(name, '/') + 1
	if j := strings.IndexByte(name[i:], '.'); j >= 0 {
		return name[:i+j]
	}
	return name
}
