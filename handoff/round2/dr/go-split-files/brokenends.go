package main

import (
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// files gives the Go files in the folder of a package, without tests. It has those too that Go leaves out.
func files(p *packages.Package) []string {
	if p.Dir == "" {
		return nil
	}
	all, _ := filepath.Glob(filepath.Join(strings.NewReplacer(`\`, `\\`, `*`, `\*`, `?`, `\?`, `[`, `\[`).Replace(p.Dir), "*.go"))
	return slices.DeleteFunc(all, func(f string) bool { return strings.HasSuffix(f, "_test.go") })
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

// describesService says whether code with these words can say which method serves an operation.
func describesService(words set) bool {
	return hasAny(words, "RegisterService", "ServiceName") || hasAny(words, connectHandlers...) ||
		hasAny(words, "SetUnknownHandler") || hasAny(words, "Method") && hasAny(words, "connectrpc")
}
