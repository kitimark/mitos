// The C reader of the trial. Clang says what each file does, in LLVM's text form, and this program says it in the steps of the contract.
// A unit is a .c file, or a .ll file that another compiler made.
package main

import (
	"bufio"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode"
)

type reader struct {
	root    string
	mods    map[string]*module
	defs    map[string][]def        // who defines a symbol that others can name
	moves   bool                    // somewhere bytes go from one object to another one
	main    bool                    // one of the files has the start of a program
	slots   map[string]map[int]bool // which places of which class somebody calls. -1 is a place that only a run knows
	classes map[string]bool         // classes with virtual functions
	local   map[string]bool         // classes whose table is in this program
	taken   map[string]bool         // functions that somebody uses as a value
	units   map[string]*Unit
	hand    map[*fun]bool
	views   map[string]*view
	failed  []*module // the files that do not compile
	first   bool
	places  map[string]map[string]bool // where each name is declared
	words   map[string]map[string]bool
}

type def struct {
	unit  string
	weak  bool
	isFun bool
	to    string // the symbol that this one is another name of
}

func main() {
	root, err := filepath.Abs(os.Args[1])
	if err != nil {
		panic(err)
	}
	r := &reader{root: root, units: map[string]*Unit{}, words: map[string]map[string]bool{}}
	in, out := bufio.NewReader(os.Stdin), bufio.NewWriter(os.Stdout)
	t0, size := time.Now(), 0
	for {
		q, err := receive(in)
		if err != nil || q.IsAsk == AskStop {
			break
		}
		a, err := r.answer(q)
		if err != nil {
			a = Say{IsSay: SayFailed, Failed: err.Error()}
		}
		b := encode(a)
		size += len(b)
		out.Write(binary.AppendUvarint(nil, uint64(len(b))))
		out.Write(b)
		out.Flush()
	}
	if os.Getenv("IR_SIZE") != "" {
		steps, dark, bad := 0, 0, map[string]int{}
		for _, u := range r.units {
			steps += len(u.Steps)
			for _, s := range u.Steps {
				if s.IsStep == StepIs && s.Is.V.IsVal == ValAny {
					dark++
				}
			}
		}
		for _, m := range r.mods {
			for k := range m.odd {
				bad[k]++
			}
		}
		fmt.Fprintf(os.Stderr, "size: %d bytes, %d units, %d steps, %d any, %v, no rule: %v\n", size, len(r.units), steps, dark, time.Since(t0).Round(time.Millisecond), bad)
	}
}

func (r *reader) answer(q Ask) (Say, error) {
	switch q.IsAsk {
	case AskIndex:
		us, err := r.index()
		return Say{IsSay: SayUnits, Units: Index{Names: us}}, err
	case AskHaving:
		rows := []Row{}
		for _, u := range sorted(r.mods) {
			ws := r.wordsOf(u)
			var has []string
			for _, w := range q.Having {
				if ws[w] {
					has = append(has, w)
				}
			}
			if has != nil {
				rows = append(rows, Row{u, has})
			}
		}
		return Say{IsSay: SayHaving, Having: rows}, nil
	default:
		var us []Unit
		for _, u := range q.Read {
			if r.mods[u] == nil {
				return Say{}, fmt.Errorf("no unit %s", u)
			}
			us = append(us, *r.unit(u))
		}
		return Say{IsSay: SayRead, Read: us}, nil
	}
}

type command struct {
	Directory, File, Command string
	Arguments                []string
}

// sources has the files that Clang takes as C and C++.
var sources = map[string]bool{".c": true, ".cc": true, ".cpp": true, ".cxx": true, ".c++": true, ".C": true}

// plainFlags reads the flags of a project without a database: one in each line of compile_flags.txt, as clangd has it.
func plainFlags(root string) ([]string, error) {
	b, err := os.ReadFile(filepath.Join(root, "compile_flags.txt"))
	if errors.Is(err, fs.ErrNotExist) {
		return nil, nil
	}
	return strings.Fields(string(b)), err
}

// index compiles every file: only that says which file has the function that another one calls.
func (r *reader) index() ([]string, error) {
	var cs []command
	if b, err := os.ReadFile(filepath.Join(r.root, "compile_commands.json")); err == nil {
		if err := json.Unmarshal(b, &cs); err != nil {
			return nil, err
		}
	} else if flags, err := plainFlags(r.root); err != nil {
		return nil, err
	} else if err := filepath.WalkDir(r.root, func(p string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() && (sources[filepath.Ext(p)] || strings.HasSuffix(p, ".ll")) {
			cs = append(cs, command{Directory: r.root, File: p, Arguments: append([]string{"clang"}, flags...)})
		}
		return err
	}); err != nil {
		return nil, err
	}
	if len(cs) == 0 {
		return nil, fmt.Errorf("no C file is in %s", r.root)
	}
	r.mods = map[string]*module{}
	var mu sync.Mutex
	var wg sync.WaitGroup
	slots := make(chan bool, min(4, runtime.NumCPU()))
	for _, c := range cs {
		wg.Add(1)
		go func() {
			defer wg.Done()
			slots <- true
			defer func() { <-slots }()
			m, err := r.compile(c)
			mu.Lock()
			defer mu.Unlock()
			if err != nil { // the unit is there, and says that it was not read
				m = newModule(r.nameOf(c))
				m.failed = err.Error()
				if b, err := os.ReadFile(r.fileOf(c)); err == nil {
					m.words = wordsIn(string(b))
				}
			}
			r.mods[m.name] = m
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

func (r *reader) fileOf(c command) string {
	if filepath.IsAbs(c.File) {
		return c.File
	}
	return filepath.Join(c.Directory, c.File)
}

func (r *reader) nameOf(c command) string {
	file := r.fileOf(c)
	if s, err := filepath.Rel(r.root, file); err == nil && !strings.HasPrefix(s, "..") {
		return s
	}
	return file
}

func wordsIn(s string) map[string]bool {
	out := map[string]bool{}
	for _, w := range strings.FieldsFunc(s, func(r rune) bool { return r != '_' && !unicode.IsLetter(r) && !unicode.IsDigit(r) }) {
		out[w] = true
	}
	return out
}

func (r *reader) compile(c command) (*module, error) {
	file, name := r.fileOf(c), r.nameOf(c)
	if strings.HasSuffix(file, ".ll") {
		f, err := os.Open(file)
		if err != nil {
			return nil, err
		}
		defer f.Close()
		return parse(name, f)
	}
	args := c.Arguments
	if args == nil {
		args = strings.Fields(c.Command)
	}
	var keep []string
	for i := 1; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "-o" || a == "-MF" || a == "-MT" || a == "-MQ":
			i++
		case a == "-c" || a == "-S" || strings.HasPrefix(a, "-M") || strings.HasPrefix(a, "-O") || strings.HasPrefix(a, "-g") || a == c.File:
		default:
			keep = append(keep, a)
		}
	}
	keep = append(keep, "-O0", "-g", "-S", "-emit-llvm", "-w", "-flto", "-fwhole-program-vtables", "-Xclang", "-disable-llvm-passes", "-o", "-", file)
	clang := os.Getenv("CLANG")
	if clang == "" {
		clang = "clang"
	}
	x := exec.Command(clang, keep...)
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
	m, err := parse(name, p)
	if m != nil {
		m.dir = c.Directory
	}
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
	if r.units[u] == nil {
		r.units[u] = r.write(r.mods[u])
	}
	return r.units[u]
}

func sorted[V any](m map[string]V) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}
