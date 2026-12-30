// objreach <list of "path\tfile"> <start> <target>: whether start can come to target, from the object files alone, with the rules that the linker
// has for methods. YES: a way with values that are made on the way or in an init. OPEN: only with values that are made elsewhere. NO: neither.
package main

import (
	"bytes"
	"fmt"
	"obj/goobj"
	"obj/reloc"
	"os"
	"strconv"
	"strings"
)

type sig struct{ name, typ string }
type sym struct {
	name                  string
	text, isType, reflect bool
	to                    []string // named or called
	uses                  []string // types that become an interface
	imeth                 []imeth
	named                 []string
	indirect              int
	methods               []meth
	at                    map[int64]string // offset -> symbol, for types
}
type imeth struct {
	typ string
	off int64
}
type meth struct {
	sig sig
	fn  [2]string
}

func members(b []byte) (out [][]byte) {
	if !bytes.HasPrefix(b, []byte("!<arch>\n")) {
		return nil
	}
	for b = b[8:]; len(b) >= 60; {
		size, _ := strconv.Atoi(strings.TrimSpace(string(b[48:58])))
		out = append(out, b[60:60+size])
		b = b[min(len(b), 60+size+size&1):]
	}
	return
}

func load(list string) map[string]*sym {
	in, err := os.ReadFile(list)
	if err != nil {
		panic(err)
	}
	type file struct {
		r    *goobj.Reader
		refs map[goobj.SymRef]string
	}
	pkgs, files, all := map[string][]string{}, []file{}, map[string]*sym{}
	for l := range strings.Lines(string(in)) {
		p, f, _ := strings.Cut(strings.TrimSpace(l), "\t")
		if f == "" {
			continue
		}
		b, err := os.ReadFile(f)
		if err != nil {
			panic(err)
		}
		for _, m := range members(b) {
			i := bytes.Index(m, []byte("\n!\n\x00go120ld")) + 3
			if i < 3 || !bytes.HasPrefix(m, []byte("go object")) {
				continue
			}
			r := goobj.NewReaderFromBytes(m[i:], false)
			x := file{r, map[goobj.SymRef]string{}}
			for i := range r.NRefName() {
				n := r.RefName(i)
				x.refs[n.Sym()] = n.Name(r)
			}
			if !r.FromAssembly() {
				names := make([]string, r.NSym())
				for i := range names {
					names[i] = r.Sym(uint32(i)).Name(r)
				}
				pkgs[p] = names
			}
			files = append(files, x)
		}
	}
	for _, x := range files {
		r := x.r
		nd, n64, nh := uint32(r.NSym()), uint32(r.NHashed64def()), uint32(r.NHasheddef())
		anon := func(i uint32) string { // content-addressed symbols can have no name
			if n := r.Sym(i).Name(r); n != "" {
				return n
			}
			return fmt.Sprintf("?%p.%d", r, i)
		}
		name := func(s goobj.SymRef) string {
			switch s.PkgIdx {
			case goobj.PkgIdxNone:
				return anon(nd + n64 + nh + s.SymIdx)
			case goobj.PkgIdxHashed64:
				return anon(nd + s.SymIdx)
			case goobj.PkgIdxHashed:
				return anon(nd + n64 + s.SymIdx)
			case goobj.PkgIdxBuiltin:
				n, _ := goobj.BuiltinName(int(s.SymIdx))
				// The compiler adds these by itself. Of them only these run code of the program, which is named next to them, or print a value.
				if n != "runtime.gopanic" {
					return ""
				}
				return n
			case goobj.PkgIdxSelf:
				return anon(s.SymIdx)
			case goobj.PkgIdxInvalid:
				return ""
			}
			if ns := pkgs[r.Pkg(int(s.PkgIdx))]; int(s.SymIdx) < len(ns) {
				return ns[s.SymIdx]
			}
			return x.refs[s]
		}
		for i := range nd + n64 + nh + uint32(r.NNonpkgdef()) {
			s := r.Sym(i)
			n := anon(i)
			y := all[n]
			if y == nil {
				y = &sym{name: n}
				all[n] = y
			} else if len(y.to) > 0 && r.Sym(i).Dupok() {
				continue
			}
			y.text, y.isType, y.reflect = y.text || s.Type() == 1 || s.Type() == 2, s.IsGoType(), y.reflect || s.ReflectMethod()
			rs := r.Relocs(i)
			if y.isType {
				y.at = map[int64]string{}
				for j := range rs {
					y.at[int64(rs[j].Off())] = name(rs[j].Sym())
				}
			}
			for j := 0; j < len(rs); j++ {
				t := reloc.RelocType(rs[j].Type())
				if t&reloc.R_WEAK != 0 {
					continue
				}
				to := name(rs[j].Sym())
				switch t {
				case reloc.R_METHODOFF:
					y.methods = append(y.methods, meth{sig{y.at[int64(rs[j].Off())-4], to}, [2]string{name(rs[j+1].Sym()), name(rs[j+2].Sym())}})
					j += 2
				case reloc.R_USEIFACE:
					y.uses = append(y.uses, to)
				case reloc.R_USEIFACEMETHOD:
					y.imeth = append(y.imeth, imeth{to, rs[j].Add()})
				case reloc.R_USENAMEDMETHOD:
					x := rs[j].Sym()
					k := x.SymIdx
					switch x.PkgIdx {
					case goobj.PkgIdxNone:
						k += nd + n64 + nh
					case goobj.PkgIdxHashed64:
						k += nd
					case goobj.PkgIdxHashed:
						k += nd + n64
					}
					y.named = append(y.named, string(r.Data(k))) // the text itself, as the linker reads it
				case reloc.R_CALLIND:
					y.indirect++
				case reloc.R_INITORDER, reloc.R_USETYPE:
				default:
					if to != "" {
						y.to = append(y.to, to)
					}
				}
			}
		}
	}
	return all
}

type walk struct {
	all        map[string]*sym
	seen, used map[string]bool
	from       map[string]string
	sigs       map[sig]string // called interface methods, and who calls first
	names      map[string]string
	refl       string
	values     map[string]bool // functions that are named as a value
	indirect   string
	todo       []string
}

func newWalk(all map[string]*sym) *walk {
	return &walk{all: all, seen: map[string]bool{}, used: map[string]bool{}, from: map[string]string{}, sigs: map[sig]string{}, names: map[string]string{}, values: map[string]bool{}}
}

func (w *walk) mark(s, by string) {
	if s != "" && !w.seen[s] {
		w.seen[s] = true
		w.from[s] = by
		w.todo = append(w.todo, s)
	}
}

func (w *walk) use(t string) { // t, and what reflection can take out of it, becomes an interface
	if w.used[t] || w.all[t] == nil {
		return
	}
	w.used[t] = true
	if i := w.all[t]; !i.isType && strings.HasPrefix(t, "go:itab.") { // the type of that itab
		for _, x := range i.to {
			w.use(x)
		}
		return
	}
	for _, x := range w.all[t].to {
		if strings.HasPrefix(x, "type:") && w.all[x] != nil && w.all[x].isType {
			w.use(x)
		}
	}
	for _, m := range w.all[t].methods {
		w.use(m.sig.typ)
	}
}

// run walks until nothing is new. `pool` has the types that can be in an interface, and it is w itself if nil.
func (w *walk) run(pool *walk) {
	if pool == nil {
		pool = w
	}
	for {
		for len(w.todo) > 0 {
			n := w.todo[len(w.todo)-1]
			w.todo = w.todo[:len(w.todo)-1]
			s := w.all[n]
			if s == nil {
				continue
			}
			if strings.HasSuffix(n, "·f") {
				w.values[n] = true
			}
			if s.isType {
				continue
			}
			for _, t := range s.to {
				if x := w.all[t]; s.text && x != nil && x.text {
					w.values[t+"!"] = true
				}
				w.mark(t, n)
			}
			for _, t := range s.uses {
				w.use(t)
			}
			for _, m := range s.imeth {
				if t := w.all[m.typ]; t != nil {
					k := sig{t.at[m.off], t.at[m.off+4]}
					if _, ok := w.sigs[k]; !ok {
						w.sigs[k] = n
					}
				}
			}
			for _, m := range s.named {
				w.names[m] = n
			}
			if s.reflect {
				w.refl = n
			}
			if s.indirect > len(s.imeth)+len(s.named) {
				w.indirect = n
			}
		}
		for t := range pool.used {
			for _, m := range w.all[t].methods {
				by, ok := w.sigs[m.sig]
				if !ok {
					for n, b := range w.names { // go:string."Do" and type:.namedata.Do.
						if strings.HasPrefix(m.sig.name, "type:.namedata."+n+".") {
							by, ok = b, true
						}
					}
				}
				if !ok && w.refl != "" && !strings.Contains(m.sig.name, "-") {
					by, ok = w.refl, true
				}
				if ok {
					w.mark(m.fn[0], by)
					w.mark(m.fn[1], by)
				}
			}
		}
		if len(w.todo) == 0 {
			return
		}
	}
}

func (w *walk) way(t string) string {
	out := t
	for i := 0; w.from[t] != "" && i < 12; i++ {
		t = w.from[t]
		out = t + " > " + out
	}
	return out
}

func main() {
	all := load(os.Args[1])
	inits := func(w *walk) {
		for n := range all {
			if strings.HasSuffix(n, "..inittask") {
				w.mark(n, "")
			}
		}
	}
	// What can be made anywhere in the program: from main and each init.
	live := newWalk(all)
	inits(live)
	live.mark("main.main", "")
	live.mark("runtime.main", "")
	live.run(nil)
	if len(os.Args) == 4 && os.Args[2] == "-many" { // for each start in a file: the functions under YES, and those under OPEN
		in, _ := os.ReadFile(os.Args[3])
		for st := range strings.Lines(string(in)) {
			st = strings.TrimSpace(st)
			made := newWalk(all)
			inits(made)
			made.mark(st, "")
			made.run(nil)
			near := newWalk(all)
			near.mark(st, "")
			near.run(made)
			wide := newWalk(all)
			wide.mark(st, "")
			wide.run(live)
			text := func(w *walk) (out []string) {
				for n := range w.seen {
					if all[n] != nil && all[n].text {
						out = append(out, n)
					}
				}
				return
			}
			fmt.Printf("%s\t%s\t%s\t%s\n", st, strings.Join(text(near), "\x01"), strings.Join(text(wide), "\x01"), wide.indirect)
		}
		return
	}
	if len(os.Args) == 3 || len(os.Args) == 2 { // all that main keeps
		for n := range live.seen {
			if all[n] != nil && all[n].text {
				fmt.Println(n)
			}
		}
		return
	}
	start, target := os.Args[2], os.Args[3]
	made := newWalk(all) // values from start and each init
	inits(made)
	made.mark(start, "")
	made.run(nil)
	near := newWalk(all)
	near.mark(start, "")
	near.run(made)
	if start == "main.main" { // it runs each init first
		near = made
	}
	if near.seen[target] {
		fmt.Println("YES", near.way(target))
		return
	}
	// A function value that was put somewhere before can be called here.
	wide := newWalk(all)
	wide.mark(start, "")
	wide.run(live)
	if wide.indirect != "" {
		for v := range live.values {
			if f, ok := strings.CutSuffix(v, "·f"); ok {
				wide.mark(f, wide.indirect)
			}
		}
		for n := range live.seen { // a closure
			if x := all[n]; x != nil && x.text && strings.Contains(n, ".func") {
				wide.mark(n, wide.indirect)
			}
		}
		wide.run(live)
	}
	if wide.seen[target] {
		fmt.Println("OPEN", wide.way(target))
		return
	}
	fmt.Println("NO")
}
