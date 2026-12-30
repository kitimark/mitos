package main

import (
	"bufio"
	"encoding/gob"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"hash/fnv"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strings"
	"sync"
	"time"

	"golang.org/x/tools/go/gcexportdata"
	"golang.org/x/tools/go/packages"
)

// Meta is what the store knows of a package without its facts.
type Meta struct {
	Path, Name, Dir, Module, GoVersion string
	Files                              []string
	Imports                            map[string]string
	Read, Inside                       bool
	Src, Head                          uint64 // of its text, and of its imports
	Objs                               map[string]Obj
	Roots                              []string // the declarations of other packages that it names
}

// Obj is what others can see of one declaration: its hash, and the declarations that its type names.
type Obj struct {
	Hash uint64
	Refs []string
}
type Index struct {
	Metas map[string]*Meta
	Full  map[string]bool // type parameters that are a function somewhere
	Work  uint64          // each go.mod, go.sum and go.work
	Root  string
	Mod   string
	Names []string // the .go files of the repository
}

func hashOf(xs ...any) uint64 {
	h := fnv.New64a()
	for _, x := range xs {
		fmt.Fprint(h, x, "\x00")
	}
	return h.Sum64()
}

type stopwatch struct {
	t   time.Time
	out []string
}

func (s *stopwatch) lap(what string) {
	s.out = append(s.out, fmt.Sprintf("%s %.3f", what, time.Since(s.t).Seconds()))
	s.t = time.Now()
}

func parallel[T any](xs []T, f func(T)) {
	var w sync.WaitGroup
	c := make(chan T)
	for range runtime.GOMAXPROCS(0) {
		w.Go(func() {
			for x := range c {
				f(x)
			}
		})
	}
	for _, x := range xs {
		c <- x
	}
	close(c)
	w.Wait()
}
func must(err error) {
	if err != nil {
		panic(err)
	}
}

type store struct{ dir string }

func (s store) file(kind, pkg string) string {
	return filepath.Join(s.dir, fmt.Sprintf("%s-%016x", kind, hashOf(pkg)))
}
func (s store) put(kind, pkg string, x any) {
	f, err := os.Create(s.file(kind, pkg) + ".tmp")
	must(err)
	w := bufio.NewWriterSize(f, 1<<16)
	must(gob.NewEncoder(w).Encode(x))
	must(w.Flush())
	must(f.Close())
	must(os.Rename(f.Name(), s.file(kind, pkg)))
}
func (s store) get(kind, pkg string, x any) {
	f, err := os.Open(s.file(kind, pkg))
	must(err)
	defer f.Close()
	must(gob.NewDecoder(bufio.NewReaderSize(f, 1<<16)).Decode(x))
}

func hashFiles(files []string) (src, head uint64) {
	var a, b []any
	for _, f := range files {
		t, err := os.ReadFile(f)
		if err != nil {
			a = append(a, "gone "+f)
			continue
		}
		a = append(a, string(t))
		// All that can change which packages this one imports is before the first declaration.
		i := len(t)
		for _, w := range []string{"\nfunc ", "\ntype ", "\nvar ", "\nconst "} {
			if k := strings.Index(string(t), w); k >= 0 && k < i {
				i = k
			}
		}
		b = append(b, string(t[:i]))
	}
	return hashOf(a...), hashOf(b...)
}

func gitFiles(root string) (names []string, work uint64) {
	out, err := exec.Command("git", "-C", root, "ls-files", "-z", "-co", "--exclude-standard", "--", "*.go", "*go.mod", "*go.sum", "*go.work", "*go.work.sum").Output()
	must(err)
	var ws []any
	for _, f := range strings.Split(strings.TrimSuffix(string(out), "\x00"), "\x00") {
		if strings.HasSuffix(f, ".go") {
			if !strings.HasSuffix(f, "_test.go") {
				if _, err := os.Lstat(filepath.Join(root, f)); err == nil {
					names = append(names, f)
				}
			}
		} else {
			t, _ := os.ReadFile(filepath.Join(root, f))
			ws = append(ws, f, string(t))
		}
	}
	slices.Sort(names)
	return slices.Compact(names), hashOf(ws...)
}

func (w *world) goVersion(p *packages.Package) string {
	if p.Module != nil && p.Module.GoVersion != "" {
		return "go" + p.Module.GoVersion
	}
	return ""
}

// api writes down all that another package can see of this one, or that a name in its facts can come from. A change of a body, or
// of the lines of the file, does not change it.
func (w *world) api(p *types.Package) map[string]Obj {
	out := map[string]Obj{}
	o := w.out("")
	var b strings.Builder
	key := func(t types.Type) string {
		var b strings.Builder
		o.term(t).write(&b)
		return b.String()
	}
	names := func(s *types.Signature) {
		for _, l := range []*types.Tuple{s.Params(), s.Results()} {
			for v := range l.Variables() {
				b.WriteString(v.Name() + ",")
			}
		}
		o.term(s).write(&b)
		for i := range s.TypeParams().Len() {
			b.WriteString(key(s.TypeParams().At(i).Constraint()))
		}
	}
	// A struct or an interface without a name has the place of its fields and methods in their names.
	var places func(t types.Type, top bool, depth int)
	places = func(t types.Type, top bool, depth int) {
		if depth > 8 {
			return
		}
		switch t := types.Unalias(t).(type) {
		case *types.Struct:
			for f := range t.Fields() {
				if !top {
					b.WriteString(o.r.at(f.Pos()))
				}
				places(f.Type(), top, depth+1)
			}
		case *types.Interface:
			if !top {
				for m := range t.ExplicitMethods() {
					b.WriteString(o.r.at(m.Pos()))
				}
			}
		case *types.Map:
			places(t.Key(), top, depth+1)
			places(t.Elem(), top, depth+1)
		case *types.Signature:
			for _, l := range []*types.Tuple{t.Params(), t.Results()} {
				for v := range l.Variables() {
					places(v.Type(), false, depth+1)
				}
			}
		case interface{ Elem() types.Type }:
			places(t.Elem(), top, depth+1)
		}
	}
	for _, n := range p.Scope().Names() {
		b.Reset()
		o.refs = map[string]bool{}
		func() {
			switch x := p.Scope().Lookup(n).(type) {
			case *types.Const:
				b.WriteString(key(x.Type()) + "=" + x.Val().ExactString())
			case *types.Var:
				b.WriteString("var " + key(x.Type()))
				places(x.Type(), false, 0)
			case *types.Func:
				names(x.Signature())
				places(x.Signature(), false, 0)
			case *types.TypeName:
				if x.IsAlias() {
					b.WriteString("= " + key(x.Type()))
					return
				}
				o.term(x.Type().Underlying()).write(&b)
				places(x.Type().Underlying(), true, 0)
				if t, ok := x.Type().(*types.Named); ok {
					for i := range t.TypeParams().Len() {
						b.WriteString(key(t.TypeParams().At(i).Constraint()))
					}
					var ms []*types.Func
					ms = slices.AppendSeq(ms, t.Methods())
					if it, ok := t.Underlying().(*types.Interface); ok {
						ms = slices.AppendSeq(ms, it.ExplicitMethods())
					}
					slices.SortFunc(ms, func(a, b *types.Func) int { return strings.Compare(a.Id(), b.Id()) })
					for _, m := range ms {
						b.WriteString("\n ." + m.Name() + " " + key(types.NewTuple(m.Signature().Recv())))
						names(m.Signature())
					}
				}
			}
		}()
		out[p.Path()+"."+n] = Obj{hashOf(b.String()), slices.Sorted(maps.Keys(o.refs))}
	}
	return out
}

// roots gives the declarations of other packages that the code of a package names. What these name in turn is in their refs.
func (w *world) roots(p *packages.Package) []string {
	out := map[string]bool{}
	for _, o := range p.TypesInfo.Uses {
		if o.Pkg() == nil || o.Pkg() == p.Types || !w.read[o.Pkg().Path()] {
			continue
		}
		if o.Parent() == o.Pkg().Scope() {
			out[o.Pkg().Path()+"."+o.Name()] = true
		} else if f, ok := o.(*types.Func); ok && f.Signature().Recv() != nil {
			if n := named(f.Origin().Signature().Recv().Type()); n != nil {
				out[o.Pkg().Path()+"."+n.Obj().Name()] = true
			}
		}
	}
	return slices.Sorted(maps.Keys(out))
}

func (ix *Index) world() *world {
	w := &world{root: ix.Root, fset: token.NewFileSet(), dirs: pkgDirs{}, read: map[string]bool{}, modules: map[string]string{}, full: map[string]bool{},
		tkeys: &tparams{name: map[*types.TypeParam]string{}, done: map[*types.Package]bool{}}}
	for _, m := range ix.Metas {
		if m.Inside {
			w.dirs[m.Path] = m.Dir
		}
		if m.Read {
			w.read[m.Path] = true
		}
		if m.Module != "" {
			w.modules[m.Path] = m.Module
		}
	}
	return w
}

func main() {
	cmd, root, mod, dir := os.Args[1], os.Args[2], os.Args[3], os.Args[4]
	s := store{dir}
	if cmd == "init" {
		must(os.MkdirAll(dir, 0o755))
		initial(s, root, mod)
		return
	}
	update(s, root, mod)
}

func finish(fs []*Facts, sw *stopwatch) {
	j := joined(fs)
	sw.lap("load")
	j.implementations()
	j.strangers()
	sw.lap("fit")
	if d := os.Getenv("DUMP"); d != "" {
		j.dumpFit(d + ".fit")
	}
	j.solve()
	sw.lap("solve")
	if d := os.Getenv("DUMP"); d != "" {
		j.dumpFlow(d + ".flow")
	}
	j.links()
	sw.lap("links")
	if out := os.Getenv("OUT"); out != "" {
		must(os.WriteFile(out, []byte(strings.Join(j.lines(), "\n")+"\n"), 0o644))
		sw.lap("print")
	}
}

func initial(s store, root, mod string) {
	sw := &stopwatch{t: time.Now()}
	ix := &Index{Metas: map[string]*Meta{}, Root: root, Mod: mod}
	ix.Names, ix.Work = gitFiles(root)
	fset := token.NewFileSet()
	deps, err := dependencies(root)
	must(err)
	r := &reader{root: root, deps: deps, folders: &sync.Map{}, dirs: pkgDirs{}}
	pkgs, err := packages.Load(&packages.Config{Dir: filepath.Join(root, mod), Fset: fset, Mode: packages.LoadAllSyntax | packages.NeedModule, ParseFile: r.parse}, "./...")
	must(err)
	sw.lap("types")
	var all, read []*packages.Package
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		all = append(all, p)
		m := &Meta{Path: p.PkgPath, Name: p.Name, Files: p.CompiledGoFiles, Imports: map[string]string{}}
		for i, q := range p.Imports {
			m.Imports[i] = q.PkgPath
		}
		if p.Module != nil {
			m.Module, m.GoVersion = p.Module.Path, "go"+p.Module.GoVersion
		}
		if len(p.GoFiles) > 0 {
			if rel, err := filepath.Rel(root, filepath.Dir(p.GoFiles[0])); err == nil && !strings.HasPrefix(rel, "..") {
				if m.Inside, m.Dir = true, rel; rel == "." {
					m.Dir = filepath.Base(p.PkgPath)
				}
			}
		}
		if m.Read = m.Inside || generated(p) || usesConnect(p); m.Read {
			read = append(read, p)
			m.Src, m.Head = hashFiles(m.Files)
			if len(p.Errors) > 0 {
				fmt.Fprintln(os.Stderr, "does not compile:", p.PkgPath, p.Errors[0])
			}
		}
		ix.Metas[p.PkgPath] = m
	})
	w := ix.world()
	w.fset = fset
	inst := make([]*Facts, len(read))
	idx := make([]int, len(read))
	for i := range idx {
		idx[i] = i
	}
	parallel(idx, func(i int) { inst[i] = w.instancesOf(read[i]) })
	w.full = fullOf(inst)
	ix.Full = w.full
	fs := make([]*Facts, len(read)+1)
	parallel(idx, func(i int) {
		fs[i] = w.extract(read[i])
		m := ix.Metas[read[i].PkgPath]
		m.Objs, m.Roots = w.api(read[i].Types), w.roots(read[i])
	})
	fs[len(read)] = w.outside(all)
	sw.lap("facts")
	need := map[string]*types.Package{}
	for _, p := range read {
		need[p.PkgPath] = p.Types
		for _, q := range p.Imports {
			need[q.PkgPath] = q.Types
		}
	}
	delete(need, "unsafe")
	parallel(slices.Collect(maps.Keys(need)), func(n string) { s.export(fset, need[n]) })
	sw.lap("export")
	parallel(fs, func(f *Facts) { s.put("facts", f.Pkg, f) })
	s.put("index", "", ix)
	sw.lap("store")
	finish(fs, sw)
	fmt.Println("packages", len(read), "of", len(all), "|", strings.Join(sw.out, " | "))
}

func (s store) export(fset *token.FileSet, p *types.Package) {
	f, err := os.Create(s.file("export", p.Path()) + ".tmp")
	must(err)
	w := bufio.NewWriterSize(f, 1<<16)
	must(gcexportdata.Write(w, fset, p))
	must(w.Flush())
	must(f.Close())
	must(os.Rename(f.Name(), s.file("export", p.Path())))
}

type importer struct {
	s    store
	w    *world
	pkgs map[string]*types.Package
	n    int
	dir  string
}

func (i *importer) get(p string) (*types.Package, error) {
	if p == "unsafe" {
		return types.Unsafe, nil
	}
	if q := i.pkgs[p]; q != nil && q.Complete() {
		return q, nil
	}
	f, err := os.ReadFile(i.s.file("export", p))
	if err != nil { // a package from outside that nobody here imported before
		fset := token.NewFileSet()
		ps, err2 := packages.Load(&packages.Config{Dir: i.dir, Fset: fset, Mode: packages.LoadAllSyntax}, p)
		if err2 != nil || len(ps) != 1 || len(ps[0].Errors) > 0 {
			return nil, err
		}
		i.s.export(fset, ps[0].Types)
		if f, err = os.ReadFile(i.s.file("export", p)); err != nil {
			return nil, err
		}
	}
	i.n++
	return gcexportdata.Read(strings.NewReader(string(f)), i.w.fset, i.pkgs, p)
}

type through func(string) (*types.Package, error)

func (f through) Import(p string) (*types.Package, error) { return f(p) }

func update(s store, root, mod string) {
	sw := &stopwatch{t: time.Now()}
	ix := &Index{}
	s.get("index", "", ix)
	sw.lap("index")
	names, work := gitFiles(root)
	if work != ix.Work {
		fmt.Println("go.mod changed: all is read again")
		initial(s, root, mod)
		return
	}
	var ms []*Meta
	for _, m := range ix.Metas {
		if m.Inside {
			ms = append(ms, m)
		}
	}
	var mu sync.Mutex
	changed, heads := map[string]bool{}, !slices.Equal(names, ix.Names)
	parallel(ms, func(m *Meta) {
		src, head := hashFiles(m.Files)
		mu.Lock()
		defer mu.Unlock()
		if src != m.Src {
			changed[m.Path] = true
			heads = heads || head != m.Head
		}
		m.Src, m.Head = src, head
	})
	sw.lap("hash")
	listed := "no list"
	if heads {
		listed = "listed"
		if !ix.list(changed) {
			fmt.Println("other packages from outside: all is read again")
			initial(s, root, mod)
			return
		}
		sw.lap("list")
	}
	ix.Names = names
	w := ix.world()
	// What is not changed is read from the store. It says too which type parameters are a function.
	var paths []string
	for _, m := range ix.Metas {
		if m.Read {
			paths = append(paths, m.Path)
		}
	}
	sort.Strings(paths)
	facts := map[string]*Facts{}
	parallel(append(paths, "outside"), func(p string) {
		if !changed[p] {
			f := &Facts{}
			s.get("facts", p, f)
			mu.Lock()
			facts[p] = f
			mu.Unlock()
		}
	})
	sw.lap("decode")
	imp := &importer{s, w, map[string]*types.Package{}, 0, filepath.Join(root, mod)}
	loaded := map[string]*packages.Package{}
	apiChanged := map[string]bool{}
	order, seen := []string{}, map[string]bool{}
	var visit func(string)
	visit = func(p string) {
		m := ix.Metas[p]
		if m == nil || seen[p] || !m.Read {
			return
		}
		seen[p] = true
		for _, d := range slices.Sorted(maps.Values(m.Imports)) {
			visit(d)
		}
		order = append(order, p)
	}
	for _, p := range paths {
		visit(p)
	}
	broken := ""
	read := func(p string) {
		q, err := w.check(ix.Metas[p], imp)
		if err != nil {
			broken = err.Error()
		}
		loaded[p] = q
	}
	affected := map[string]bool{} // declarations that changed, or that name one that did
	below, direct, deep := map[string]bool{}, 0, 0
	for _, p := range order {
		m := ix.Metas[p]
		one, any := false, false
		for _, d := range m.Imports {
			any, one = any || below[d], one || apiChanged[d]
		}
		if one {
			direct++
		}
		if any {
			deep++
			below[p] = true
		}
		if changed[p] || len(affected) > 0 && slices.ContainsFunc(m.Roots, func(r string) bool { return affected[r] }) {
			read(p)
			if broken != "" {
				fmt.Println("does not compile:", broken)
				os.Exit(3)
			}
			objs := w.api(loaded[p].Types)
			for n, o := range objs {
				if m.Objs[n].Hash != o.Hash {
					affected[n], apiChanged[p], below[p] = true, true, true
				}
			}
			for n := range m.Objs {
				if _, ok := objs[n]; !ok {
					affected[n], apiChanged[p], below[p] = true, true, true
				}
			}
			m.Objs, m.Roots = objs, w.roots(loaded[p])
			s.export(w.fset, loaded[p].Types)
		}
		for news := len(affected) > 0; news; {
			news = false
			for n, o := range m.Objs {
				if !affected[n] && slices.ContainsFunc(o.Refs, func(r string) bool { return affected[r] }) {
					affected[n], news = true, true
				}
			}
		}
	}
	sw.lap("types")
	var inst []*Facts
	for p, q := range loaded {
		inst = append(inst, w.instancesOf(q))
		delete(facts, p)
	}
	for _, f := range facts {
		inst = append(inst, f)
	}
	w.full = fullOf(inst)
	again := 0
	for _, p := range order { // one of its type parameters is a function now, or is none any more
		if f := facts[p]; f != nil && slices.ContainsFunc(f.Asked, func(n S) bool { return w.full[f.Strs[n]] != ix.Full[f.Strs[n]] }) {
			read(p)
			again++
		}
	}
	ix.Full = w.full
	parallel(slices.Collect(maps.Values(loaded)), func(q *packages.Package) {
		f := w.extract(q)
		s.put("facts", q.PkgPath, f)
		mu.Lock()
		facts[q.PkgPath] = f
		mu.Unlock()
	})
	sw.lap("facts")
	s.put("index", "", ix)
	sw.lap("store")
	var fs []*Facts
	for _, p := range append(order, "outside") {
		fs = append(fs, facts[p])
	}
	if os.Getenv("NOJOIN") == "" {
		finish(fs, sw)
	}
	fmt.Println("changed", len(changed), "types-changed", len(apiChanged), "importers", direct, "all-above", deep, "affected", len(affected), "again", again, "read", len(loaded), "of", len(paths), "exports", imp.n, listed, "|", strings.Join(sw.out, " | "))
}

// list asks Go again which packages there are. It is false if one from outside is new.
func (ix *Index) list(changed map[string]bool) bool {
	c := exec.Command("go", "list", "-e", "-deps", "-json=ImportPath,Name,Dir,GoFiles,CgoFiles,Imports,ImportMap,Module,Standard,Error", "./...")
	c.Dir = filepath.Join(ix.Root, ix.Mod)
	out, err := c.StdoutPipe()
	must(err)
	must(c.Start())
	d := json.NewDecoder(out)
	seen := map[string]bool{}
	for {
		var p struct {
			ImportPath, Name, Dir string
			GoFiles, Imports      []string
			ImportMap             map[string]string
			Module                *struct{ Path, GoVersion string }
		}
		if err := d.Decode(&p); err == io.EOF {
			break
		} else {
			must(err)
		}
		seen[p.ImportPath] = true
		m := ix.Metas[p.ImportPath]
		rel, err := filepath.Rel(ix.Root, p.Dir)
		inside := err == nil && !strings.HasPrefix(rel, "..")
		if !inside {
			if m == nil {
				io.Copy(io.Discard, out)
				c.Wait()
				return false
			}
			continue
		}
		var files []string
		for _, f := range p.GoFiles {
			files = append(files, filepath.Join(p.Dir, f))
		}
		if m == nil {
			m = &Meta{Path: p.ImportPath, Name: p.Name, Dir: rel, Inside: true, Read: true}
			ix.Metas[p.ImportPath] = m
			changed[p.ImportPath] = true
		}
		if !slices.Equal(files, m.Files) {
			changed[p.ImportPath] = true
			m.Files = files
			m.Src, m.Head = hashFiles(files)
		}
		if p.Module != nil {
			m.Module, m.GoVersion = p.Module.Path, "go"+p.Module.GoVersion
		}
		m.Imports = map[string]string{}
		for _, i := range p.Imports {
			if i != "C" {
				m.Imports[i] = i
			}
		}
		for i, q := range p.ImportMap {
			delete(m.Imports, q)
			m.Imports[i] = q
		}
	}
	c.Wait()
	for p, m := range ix.Metas {
		if m.Inside && !seen[p] {
			delete(ix.Metas, p)
			delete(changed, p)
		}
	}
	// A package that is imported now for the first time from inside has no export data.
	return true
}

// check gives the types of one package from its text, and those of the others from the store.
func (w *world) check(m *Meta, imp *importer) (*packages.Package, error) {
	p := &packages.Package{PkgPath: m.Path, Name: m.Name, CompiledGoFiles: m.Files, GoFiles: m.Files, Fset: w.fset}
	for _, f := range m.Files {
		t, err := parser.ParseFile(w.fset, f, nil, parser.SkipObjectResolution|parser.ParseComments)
		if err != nil {
			return nil, err
		}
		p.Syntax = append(p.Syntax, t)
	}
	p.TypesInfo = &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Implicits: map[ast.Node]types.Object{},
		Instances: map[*ast.Ident]types.Instance{}, Scopes: map[ast.Node]*types.Scope{}, Selections: map[*ast.SelectorExpr]*types.Selection{}, FileVersions: map[*ast.File]string{}}
	var first error
	c := &types.Config{GoVersion: m.GoVersion, Sizes: types.SizesFor("gc", runtime.GOARCH), Error: func(err error) {
		if first == nil {
			first = err
		}
	}, Importer: through(func(i string) (*types.Package, error) {
		q, ok := m.Imports[i]
		if !ok && i != "unsafe" {
			return nil, fmt.Errorf("%s is not known", i)
		} else if i == "unsafe" {
			q = i
		}
		return imp.get(q)
	})}
	p.Types = types.NewPackage(m.Path, m.Name)
	imp.pkgs[m.Path] = p.Types
	types.NewChecker(c, w.fset, p.Types, p.TypesInfo).Files(p.Syntax)
	return p, first
}
