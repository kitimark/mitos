// The C reader of the trial. Clang says what each file does, in LLVM's text form, and this program says it in the steps of the contract.
// A unit is a .c file, or a .ll file that another compiler made.
package main

import (
	"bufio"
	"encoding/binary"
	"errors"
	"fmt"
	"hash/fnv"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode"
)

type reader struct {
	root     string
	mods     map[string]*module
	defs     map[string][]def        // who defines a symbol that others can name
	moves    bool                    // somewhere bytes go from one object to another one
	main     bool                    // one of the files has the start of a program
	slots    map[string]map[int]bool // which places of which class somebody calls. -1 is a place that only a run knows
	classes  map[string]bool         // classes with virtual functions
	local    map[string]bool         // classes whose table is in this program
	taken    map[string]bool         // functions that somebody uses as a value
	steps    int                     // how many were sent
	hand     map[*fun]bool
	views    map[string]*view
	word     string   // what all units rest on together
	folders  []string // where a new file would be a unit
	recipes  []string // the files that say how to build
	looked   []Question
	guess    string            // why the flags may be wrong
	after    func()            // takes away what was made for this
	owner    map[string]string // which unit says something of a header that more than one unit has
	text     map[string][]token
	known    map[string][]thing // what each word of the project can stand for
	told     map[string][]int   // at which lines the compiler says what a word is, by the function
	macros   map[string][]use   // the words in the text of each macro
	library  map[string]bool    // functions of a library that the compiled code names
	holes    []Gap
	extra    []Decl // what only the text has
	spans    map[string][]span
	objects  map[string]string
	lookers  map[*fun]*writer
	holds    map[Name][]value_
	exposed  map[Name]bool
	sites    map[Name][]site_
	says_    map[string]*module // a file with the notes of each struct
	helpOnce sync.Once
	help     []string  // flags that show Clang the headers of a compiler
	bare     bool      // and nobody here has them
	failed   []*module // the files that do not compile
	first    bool
	bodiless map[string]string          // the names of virtual methods, by their symbol
	places   map[string]map[string]bool // where each name is declared
	words    map[string]map[string]bool
}

type def struct {
	unit  string
	weak  bool
	isFun bool
	to    string // the symbol that this one is another name of
}

func main() {
	if os.Args[1] == "--version" {
		b, err := exec.Command(clangOf(), "--version").Output()
		if err != nil {
			fmt.Fprintln(os.Stderr, err, "(this needs Clang: install it, or name it in CLANG)")
			os.Exit(1)
		}
		os.Stdout.Write(b)
		return
	}
	root, err := filepath.Abs(os.Args[1])
	if err != nil {
		panic(err)
	}
	r := &reader{root: root, words: map[string]map[string]bool{}}
	in, out := bufio.NewReader(os.Stdin), bufio.NewWriter(os.Stdout)
	t0, size := time.Now(), 0
	debug.SetGCPercent(40) // a large program has gigabytes of text, and little of it stays
	for {
		q, err := receive(in)
		if err != nil || q.IsAsk == AskStop {
			break
		}
		b := r.answer(q)
		size += len(b)
		out.Write(binary.AppendUvarint(nil, uint64(len(b))))
		out.Write(b)
		out.Flush()
	}
	if os.Getenv("IR_SIZE") != "" {
		fmt.Fprintf(os.Stderr, "size: %d bytes, %d units, %d steps, %v\n", size, len(r.mods), r.steps, time.Since(t0).Round(time.Millisecond))
	}
}

func (r *reader) answer(q Ask) []byte {
	failed := func(why string) []byte { return encode(Say{IsSay: SayFailed, Failed: why}) }
	switch q.IsAsk {
	case AskIndex:
		us, err := r.index()
		if err != nil {
			return failed(err.Error())
		}
		return encode(Say{IsSay: SayUnits, Units: Index{Names: us, Asked: r.askedByIndex()}})
	case AskHaving:
		rows := []Row{}
		for _, u := range sorted(r.mods) {
			var has []string
			for _, w := range q.Having {
				if strings.HasPrefix(w, objects(u)) {
					if w == r.leads(u) {
						has = append(has, w)
					}
				} else if strings.HasPrefix(w, rests) && w == r.around() || !strings.HasPrefix(w, rests) && r.wordsOf(u)[w] {
					has = append(has, w)
				}
			}
			if has != nil {
				rows = append(rows, Row{u, has})
			}
		}
		return encode(Say{IsSay: SayHaving, Having: rows})
	}
	for _, u := range q.Read {
		if r.mods[u] == nil {
			return failed("no unit " + u)
		}
	}
	return encodeUnits(q.Read, r.unit)
}

// index compiles every file: only that says which file has the function that another one calls.
func (r *reader) index() ([]string, error) {
	if r.mods != nil {
		return sorted(r.mods), nil
	}
	cs, err := r.commands()
	if err != nil {
		return nil, err
	}
	cs = append(cs, r.goFiles()...)
	if r.after != nil {
		defer r.after()
	}
	// A file that is compiled more than once with the same flags is one unit. With other flags it is another one.
	built := map[string]map[string]bool{}
	cs = slices.DeleteFunc(cs, func(c command) bool {
		n, f := r.nameOf(c), strings.Join(flagsOf(c), " ")
		if built[n] == nil {
			built[n] = map[string]bool{}
		}
		again := built[n][f]
		built[n][f] = true
		return again
	})
	seen, first := map[string]int{}, map[string]*module{}
	r.mods = map[string]*module{}
	same := map[string]*module{}
	var mu sync.Mutex
	var wg sync.WaitGroup
	slots := make(chan bool, min(8, runtime.NumCPU()))
	for _, c := range cs {
		file := r.nameOf(c)
		name := file
		if seen[name]++; seen[name] > 1 {
			name = fmt.Sprintf("%s (%d)", name, seen[name])
		}
		wg.Add(1)
		go func() {
			defer wg.Done()
			slots <- true
			defer func() { <-slots }()
			m, err := r.compile(c, name)
			if err == nil {
				m.own = func(id string) bool { f := r.path(m, id); return f == "" || f == "." || own(f) }
				m.looks = r.looks(c, flagsOf(c), m.deps)
			}
			mu.Lock()
			defer mu.Unlock()
			if err != nil { // the unit is there, and says that it was not read
				m = newModule(name)
				m.failed = r.why(err.Error())
				m.dir, m.cpp, m.inGo = c.Directory, filepath.Ext(r.fileOf(c)) != ".c", c.Go != ""
				m.deps = r.headers(c)
				m.looks = r.looks(c, flagsOf(c), m.deps)
				if b, err := os.ReadFile(r.fileOf(c)); err == nil {
					m.words = wordsIn(string(b))
				}
			}
			if m.hash != "" { // the flags are other ones, and Clang makes the same of it, as for a library that is there shared and static
				k := file + "\n" + m.hash
				if old := same[k]; old != nil && old.name < m.name {
					return
				} else if old != nil {
					delete(r.mods, old.name)
				}
				same[k] = m
			}
			r.mods[m.name] = m
			for n, f := range m.funcs { // a function that each file has is read from the first one, and the code of the others goes at once
				if !f.odr || !f.body {
					continue
				}
				if old := first[n]; old == nil || name < old.name {
					if old != nil {
						old.funcs[n].code, old.funcs[n].slots = nil, nil
					}
					first[n] = m
				} else {
					f.code, f.slots = nil, nil
				}
			}
		}()
	}
	wg.Wait()
	r.defs = map[string][]def{}
	for _, u := range sorted(r.mods) {
		if r.mods[u].failed != "" {
			r.failed = append(r.failed, r.mods[u])
		}
	}
	starts := 0
	for _, u := range sorted(r.mods) {
		m := r.mods[u]
		r.moves = r.moves || m.moves()
		for n, f := range m.funcs {
			if f.body && !f.local {
				if !f.odr || r.defs[n] == nil {
					r.defs[n] = append(r.defs[n], def{unit: u, weak: f.weak, isFun: true})
				}
				if n == "main" {
					starts++
				}
			}
		}
		for n, g := range m.globals {
			if g.defined && !g.local && (!g.odr || r.defs[n] == nil) {
				r.defs[n] = append(r.defs[n], def{unit: u, weak: g.weak})
			}
		}
		for n, a := range m.alias {
			if !a.local && (!a.odr || r.defs[n] == nil) {
				r.defs[n] = append(r.defs[n], def{unit: u, weak: a.weak, isFun: a.isFun, to: n})
			}
		}
	}
	r.main = starts > 0
	if starts == 1 { // one program: a strong definition is the only one
		for n, ds := range r.defs {
			var strong []def
			for _, d := range ds {
				if !d.weak {
					strong = append(strong, d)
				}
			}
			if len(strong) == 1 {
				r.defs[n] = strong
			}
		}
	}
	r.classesOf()
	r.owns()
	r.first = true // what the whole program does with each type, before anything is written
	for _, u := range sorted(r.mods) {
		r.write(r.mods[u])
	}
	r.first = false
	if os.Getenv("IR_VIEWS") != "" {
		for f, h := range r.hand {
			fmt.Fprintln(os.Stderr, "HANDS", f.name, h)
		}
		for _, k := range sorted(r.views) {
			if v := r.views[k]; v.used {
				fmt.Fprintln(os.Stderr, "VIEW", k, v.made)
			}
		}
	}
	return sorted(r.mods), nil
}

// classesOf looks at all files for what is called through a table of virtual functions, and for what is used as a value.
func (r *reader) classesOf() {
	r.slots, r.classes, r.local, r.taken = map[string]map[int]bool{}, map[string]bool{}, map[string]bool{}, map[string]bool{}
	for _, m := range r.mods {
		var see func(v value)
		see = func(v value) {
			if v.kind == 'g' && m.funcs[v.name] != nil {
				r.taken[v.name] = true
			} else if v.kind == 'g' && m.alias[v.name].isFun {
				r.taken[v.name], r.taken[m.alias[v.name].to] = true, true
			}
			for _, s := range v.sub {
				see(s)
			}
		}
		for n, g := range m.globals {
			if g.init != nil {
				see(*g.init)
			}
			for _, f := range m.fitsOf(g) {
				r.classes[f.class] = true
				if strings.HasPrefix(n, "_ZTV") && f.class == "_ZTS"+n[4:] || strings.HasPrefix(f.class, m.name+" ") {
					r.local[f.class] = true
				}
			}
		}
		m.index()
		for _, t := range m.info { // a method without code: who asks for it means those that stand behind it
			if t.kind != "structure_type" || t.id == "" || !own(r.path(m, t.file)) {
				continue
			}
			for _, e := range m.info[t.base].list {
				if f := m.info[e]; r.codeless(f) {
					if r.slots[t.id] == nil {
						r.slots[t.id] = map[int]bool{}
					}
					r.slots[t.id][8*f.virtual] = true
				}
			}
		}
		for _, f := range m.funcs {
			for i := range f.code {
				for _, a := range f.code[i].args {
					see(a)
				}
			}
			for _, v := range m.virtuals(f) {
				if v.slot == "" {
					continue
				}
				if r.slots[v.class] == nil {
					r.slots[v.class] = map[int]bool{}
				}
				r.classes[v.class] = true
				if s := strings.TrimPrefix(v.slot, v.class+"+"); s == v.slot {
					r.slots[v.class][-1] = true
				} else {
					n, _ := strconv.Atoi(s)
					r.slots[v.class][n] = true
				}
			}
		}
	}
}

// codeless says that this is a virtual method that has no code in the project.
func (r *reader) codeless(f note) bool {
	return f.kind == "subprogram" && f.virtual >= 0 && f.link != "" && len(r.defs[f.link]) == 0
}

func (r *reader) fileOf(c command) string {
	if filepath.IsAbs(c.File) {
		return c.File
	}
	return filepath.Join(c.Directory, c.File)
}

func (r *reader) nameOf(c command) string {
	if c.Go != "" {
		return c.Go + " (its C)"
	}
	return r.sourceOf(c)
}

// sourceOf gives the file that a person knows.
func (r *reader) sourceOf(c command) string {
	if c.Go != "" {
		return c.Go
	}
	file := r.fileOf(c)
	if s, err := filepath.Rel(r.root, file); err == nil && !strings.HasPrefix(s, "..") {
		return s
	}
	return file
}

// flagsOf gives the flags that say what the code means, and not where the result goes or how fast it is.
func flagsOf(c command) []string {
	args := c.Arguments
	if args == nil {
		args = slices.Concat(parts(c.Command)...)
	}
	var keep []string
	for i := 1; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "-o" || a == "-MF" || a == "-MT" || a == "-MQ":
			i++
		case a == "-c" || a == "-S" || strings.HasPrefix(a, "-M") || strings.HasPrefix(a, "-O") || strings.HasPrefix(a, "-g") || a == c.File || a == "-fPIC" || a == "-fpic" || a == "-fPIE" || a == "-fpie":
		default:
			keep = append(keep, a)
		}
	}
	return keep
}

func wordsIn(s string) map[string]bool {
	out := map[string]bool{}
	for _, w := range strings.FieldsFunc(s, func(r rune) bool { return r != '_' && !unicode.IsLetter(r) && !unicode.IsDigit(r) }) {
		out[w] = true
	}
	return out
}

// compile leaves out a flag that this Clang does not know, such as one of GCC, and tries again.
func (r *reader) compile(c command, name string) (*module, error) {
	flags := flagsOf(c)
	for range 12 {
		m, err := r.compileWith(c, name, flags)
		if err == nil {
			return m, nil
		}
		_, a, ok := strings.Cut(err.Error(), "unknown argument")
		_, a, _ = strings.Cut(a, "'")
		a, _, _ = strings.Cut(a, "'")
		i := slices.Index(flags, a)
		if !ok || i < 0 {
			return nil, err
		}
		flags = slices.Delete(slices.Clone(flags), i, i+1)
	}
	return nil, errors.New("too many flags that Clang does not know")
}

func (r *reader) compileWith(c command, name string, flags []string) (*module, error) {
	file := r.fileOf(c)
	if strings.HasSuffix(file, ".ll") {
		f, err := os.Open(file)
		if err != nil {
			return nil, err
		}
		defer f.Close()
		return parse(name, f)
	}
	keep := append(slices.Concat(flags, r.helped()), "-O0", "-g", "-S", "-emit-llvm", "-w", "-flto", "-fwhole-program-vtables", "-Xclang", "-disable-llvm-passes", "-o", "-", file)
	deps, err := os.CreateTemp("", "mitos-c")
	if err != nil {
		return nil, err
	}
	deps.Close()
	defer os.Remove(deps.Name())
	keep = append(keep, "-MMD", "-MF", deps.Name())
	x := exec.Command(clangOf(), keep...)
	x.Dir = c.Directory
	var errs strings.Builder
	x.Stderr = &errs
	p, err := x.StdoutPipe()
	if err != nil {
		return nil, err
	}
	if err := x.Start(); err != nil {
		return nil, err
	}
	text := fnv.New128a()
	m, err := parse(name, io.TeeReader(p, text))
	if m != nil {
		m.hash = string(text.Sum(nil))
		m.dir, m.inGo = c.Directory, c.Go != ""
	}
	defer func() {
		if b, err := os.ReadFile(deps.Name()); err == nil && m != nil {
			m.deps = []string{}
			for _, f := range madeOf(string(b)) {
				if f = m.at_(f); f == file && c.Go != "" {
					f = filepath.Join(r.root, c.Go)
				} else if c.Go != "" && filepath.Dir(f) == filepath.Dir(file) {
					continue // it is made for this
				}
				m.deps = append(m.deps, r.rel(f))
			}
		}
	}()
	if e := x.Wait(); e != nil {
		for _, l := range strings.Split(errs.String(), "\n") {
			if strings.Contains(l, "error:") {
				return nil, errors.New(strings.TrimPrefix(l, file+":"))
			}
		}
		return nil, fmt.Errorf("%w: %s", e, errs.String())
	}
	return m, err
}

// headers gives the source and the headers of a file that does not compile. One that is missing stays away.
func (r *reader) headers(c command) []string {
	x := exec.Command(clangOf(), append(slices.Concat(flagsOf(c), r.helped()), "-w", "-MM", "-MG", r.fileOf(c))...)
	x.Dir = c.Directory
	b, _ := x.Output()
	out := []string{r.sourceOf(c)}
	for _, f := range madeOf(string(b)) {
		if !filepath.IsAbs(f) {
			f = filepath.Join(c.Directory, f)
		}
		if _, err := os.Stat(f); err == nil && !(c.Go != "" && filepath.Dir(f) == filepath.Dir(c.File)) && !slices.Contains(out, r.rel(f)) {
			out = append(out, r.rel(f))
		}
	}
	return out
}

// wordsOf gives the words of all places that a unit speaks of. So "who writes it has its word" holds by how it is made.
func (r *reader) wordsOf(u string) map[string]bool {
	if r.words[u] == nil {
		ws := map[string]bool{}
		add := func(ns ...Name) {
			for _, n := range ns {
				if n.Word != "" {
					ws[n.Word] = true
				}
			}
		}
		for _, s := range r.unit(u).Steps {
			switch s.IsStep {
			case StepCopy:
				add(s.Copy.D)
			case StepIs:
				add(s.Is.D, s.Is.V.Func)
			case StepLoad:
				add(s.Load.D)
			case StepJoin:
				add(s.Join.D)
			case StepCall:
				add(s.Call.Callee.Known)
				add(s.Call.Outs...)
			}
		}
		r.words[u] = ws
	}
	return r.words[u]
}

func (r *reader) unit(u string) *Unit {
	x := r.write(r.mods[u])
	r.steps += len(x.Steps)
	return x
}

func sorted[V any](m map[string]V) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

// owns gives each header and each type in one to the first unit that has it.
func (r *reader) owns() {
	r.owner = map[string]string{}
	for _, u := range sorted(r.mods) {
		m := r.mods[u]
		m.index()
		take := func(k string) {
			if r.owner[k] == "" {
				r.owner[k] = u
			}
		}
		for _, f := range m.deps {
			take("file " + f)
		}
		for id, n := range m.info {
			if n.type_() && n.line > 0 && (n.full || n.kind == "typedef") {
				if t, _ := r.typeAt(m, id); t.Text != "" {
					take("type " + t.Text)
				}
			}
		}
	}
}

// madeOf reads the files that a rule for make has: `a.o: a.c b.h \\` and so on.
func madeOf(s string) []string {
	_, s, _ = strings.Cut(s, ": ")
	s = strings.ReplaceAll(strings.ReplaceAll(s, "\\\n", " "), "\\ ", "\x00")
	out := strings.Fields(s)
	for i := range out {
		out[i] = strings.ReplaceAll(strings.ReplaceAll(out[i], "\x00", " "), "$$", "$")
	}
	return out
}
