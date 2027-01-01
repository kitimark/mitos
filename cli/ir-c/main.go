// The C reader of the trial. Clang says what each file does, in LLVM's text form, and this program says it in the steps of the contract.
// A unit is a .c file, or a .ll file that another compiler made.
package main

import (
	"bufio"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
	"time"
)

type reader struct {
	root  string
	mods  map[string]*module
	defs  map[string][]def // who defines a symbol that others can name
	moves bool             // somewhere bytes go from one object to another one
	main  bool             // one of the files has the start of a program
	units map[string]*Unit
	words map[string]map[string]bool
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
			for k, n := range m.odd {
				bad[k] += n
			}
		}
		fmt.Fprintf(os.Stderr, "size: %d bytes, %d units, %d steps, %d any, %v, no rule: %v\n", size, len(r.units), steps, dark, time.Since(t0).Round(time.Millisecond), bad)
	}
}

func (r *reader) answer(q Ask) (Say, error) {
	switch q.IsAsk {
	case AskIndex:
		us, err := r.index()
		return Say{IsSay: SayUnits, Units: us}, err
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

// index compiles every file: only that says which file has the function that another one calls.
func (r *reader) index() ([]string, error) {
	var cs []command
	if b, err := os.ReadFile(filepath.Join(r.root, "compile_commands.json")); err == nil {
		if err := json.Unmarshal(b, &cs); err != nil {
			return nil, err
		}
	} else if err := filepath.WalkDir(r.root, func(p string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() && (strings.HasSuffix(p, ".c") || strings.HasSuffix(p, ".ll")) {
			cs = append(cs, command{Directory: r.root, File: p})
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
	var first error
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
			if err != nil && first == nil {
				first = err
			} else if err == nil {
				r.mods[m.name] = m
			}
		}()
	}
	wg.Wait()
	if first != nil {
		return nil, first
	}
	r.defs = map[string][]def{}
	starts := 0
	for _, u := range sorted(r.mods) {
		m := r.mods[u]
		r.moves = r.moves || m.moves()
		for n, f := range m.funcs {
			if f.body && !f.local {
				r.defs[n] = append(r.defs[n], def{unit: u, weak: f.weak, isFun: true})
				if n == "main" {
					starts++
				}
			}
		}
		for n, g := range m.globals {
			if g.defined && !g.local {
				r.defs[n] = append(r.defs[n], def{unit: u, weak: g.weak})
			}
		}
		for n, a := range m.alias {
			if !a.local {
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
	return sorted(r.mods), nil
}

func (r *reader) compile(c command) (*module, error) {
	file := c.File
	if !filepath.IsAbs(file) {
		file = filepath.Join(c.Directory, file)
	}
	name := file
	if s, err := filepath.Rel(r.root, file); err == nil && !strings.HasPrefix(s, "..") {
		name = s
	}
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
	keep = append(keep, "-O0", "-g", "-S", "-emit-llvm", "-w", "-Xclang", "-disable-llvm-passes", "-o", "-", file)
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
	if e := x.Wait(); e != nil {
		return nil, fmt.Errorf("%s: %s", name, errs.String())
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
