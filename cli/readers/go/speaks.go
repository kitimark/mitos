package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"maps"
	"runtime"
	"slices"
	"strconv"
	"sync"

	"golang.org/x/tools/go/packages"
)

// speaking knows the libraries that use one of the packages of a protocol, by themselves or through others, and are not read. A call into one can send something, and its code
// is not among the steps. Which of its functions can do that comes from the names that they mention: nothing is type checked, so a name stands for everything that has it.
type speaking struct {
	through []string
	libs    map[string]*speaker // by path
	once    sync.Once
}

type speaker struct {
	files   []string
	imports map[string]*packages.Package // by the path in the file
	reach   map[string]bool              // the others that it can get to, and itself
	says    map[string]bool              // a name of the package, or "." and the one of a method or a field: can it get to the protocol?
}

// mention is a name in the code of a library. Without a package, it is a method or a field of something.
type mention struct{ pkg, name string }

func (s *speaking) speaks(p *packages.Package) bool {
	if slices.Contains(s.through, p.PkgPath) {
		return true
	}
	if l, ok := s.libs[p.PkgPath]; ok {
		return l != nil
	}
	s.libs[p.PkgPath] = nil
	reach := map[string]bool{p.PkgPath: true}
	is := false
	for _, i := range p.Imports {
		if s.speaks(i) {
			is = true
			if l := s.libs[i.PkgPath]; l != nil {
				maps.Copy(reach, l.reach)
			}
		}
	}
	if is {
		s.libs[p.PkgPath] = &speaker{files: p.CompiledGoFiles, imports: p.Imports, reach: reach, says: map[string]bool{}}
	}
	return is
}

// solve follows the mentions back from the packages of the protocol.
func (s *speaking) solve() {
	type from struct {
		lib  *speaker
		name string
	}
	var lock sync.Mutex
	var todo []from
	exact, loose := map[mention][]from{}, map[string][]from{}
	var wait sync.WaitGroup
	room := make(chan bool, runtime.GOMAXPROCS(0))
	for path, l := range s.libs {
		if l == nil {
			continue
		}
		wait.Go(func() {
			room <- true
			defer func() { <-room }()
			for _, file := range l.files {
				f, err := parser.ParseFile(token.NewFileSet(), file, nil, parser.SkipObjectResolution)
				if f == nil || err != nil {
					continue
				}
				l.mentions(path, f, func(name string, m mention) {
					lock.Lock()
					defer lock.Unlock()
					at := from{l, name}
					if slices.Contains(s.through, m.pkg) {
						todo = append(todo, at)
					} else if m.pkg == "" {
						loose[m.name] = append(loose[m.name], at)
					} else if s.libs[m.pkg] != nil {
						exact[m] = append(exact[m], at)
					}
				})
			}
		})
	}
	wait.Wait()
	paths := map[*speaker]string{}
	for path, l := range s.libs {
		paths[l] = path
	}
	for len(todo) > 0 {
		at := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if at.lib.says[at.name] {
			continue
		}
		at.lib.says[at.name] = true
		path := paths[at.lib]
		todo = append(todo, exact[mention{path, at.name}]...)
		if at.name[0] == '.' {
			for _, x := range loose[at.name] {
				if x.lib.reach[path] {
					todo = append(todo, x)
				}
			}
		}
	}
}

// mentions tells for each name that a file declares what is written in its declaration.
func (l *speaker) mentions(path string, f *ast.File, tell func(string, mention)) {
	names := map[string]string{} // of the imports in this file
	for _, i := range f.Imports {
		p, _ := strconv.Unquote(i.Path.Value)
		if q := l.imports[p]; q != nil {
			if names[q.Name] = q.PkgPath; i.Name != nil {
				names[i.Name.Name] = q.PkgPath
			}
		}
	}
	var all func(name string, n ast.Node)
	all = func(name string, n ast.Node) {
		ast.Inspect(n, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.SelectorExpr:
				if x, ok := n.X.(*ast.Ident); ok && names[x.Name] != "" {
					tell(name, mention{names[x.Name], n.Sel.Name})
					return false
				}
				tell(name, mention{"", "." + n.Sel.Name})
				all(name, n.X)
				return false
			case *ast.Ident:
				tell(name, mention{path, n.Name})
			}
			return true
		})
	}
	for _, d := range f.Decls {
		switch d := d.(type) {
		case *ast.FuncDecl:
			name := d.Name.Name
			if d.Recv != nil {
				name = "." + name
			}
			all(name, d.Type)
			if d.Body != nil {
				all(name, d.Body)
			}
		case *ast.GenDecl:
			for _, sp := range d.Specs {
				switch sp := sp.(type) {
				case *ast.ValueSpec:
					for _, n := range sp.Names {
						all(n.Name, sp)
					}
				case *ast.TypeSpec:
					st, ok := sp.Type.(*ast.StructType)
					if !ok {
						all(sp.Name.Name, sp.Type)
						continue
					}
					for _, field := range st.Fields.List { // what a field can do counts where it is used
						for _, n := range field.Names {
							all("."+n.Name, field.Type)
						}
						if field.Names == nil { // its methods are those of the type
							all(sp.Name.Name, field.Type)
						}
					}
				}
			}
		}
	}
}

// spoken tells the names of this package that can get to a protocol in a library that is not read.
func (w *writer) spoken(s *speaking) {
	if s == nil {
		return
	}
	reach := map[string]bool{}
	for _, i := range w.src.Imports {
		if l := s.libs[i.PkgPath]; l != nil {
			maps.Copy(reach, l.reach)
		}
	}
	maps.DeleteFunc(reach, func(p string, _ bool) bool { return w.r.units[p] != nil })
	if len(reach) == 0 {
		return
	}
	s.once.Do(s.solve)
	names := map[string]bool{}
	for _, f := range w.src.Syntax {
		ast.Inspect(f, func(n ast.Node) bool {
			if i, ok := n.(*ast.Ident); ok {
				names[i.Name] = true
			}
			return true
		})
	}
	for _, p := range sorted(reach) {
		for _, n := range sorted(names) {
			if l := s.libs[p]; l.says[n] || l.says["."+n] {
				w.is(Name{w.unit.Name, "", w.unit.Name + " speaks"}, Val{IsVal: ValText, Text: p + " " + n})
			}
		}
	}
}
