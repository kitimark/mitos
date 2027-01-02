package main

import (
	"fmt"
	"go/token"
	"go/types"
	"os"
	"regexp"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Code that the linker or another language joins, so that no expression of Go names it: `//go:linkname`, assembly and C.

// elsewhere is for a function without a body. Its code is in assembly, or some package gives it with `//go:linkname`.
func (w *writer) elsewhere(f *ssa.Function, d Fn) {
	if strings.HasPrefix(strings.ToLower(f.Name()), "_cgo") {
		for _, o := range d.Outs {
			w.dark(o, "what C gives")
		}
		return // what the Go tool makes for C calls only the function of C that it gets, and symbol says which one that is
	}
	if s := w.pulls[f.Name()]; s != "" && f.Signature.Recv() == nil {
		w.calls(Call{Site: w.site(f.Pos()), Callee: Callee{IsCallee: CalleeKnown, Known: w.remote(s)}, Args: d.Params, Outs: d.Outs})
		return
	}
	a := w.asms()[f.Name()]
	if a == nil {
		s := w.unit.Name + "." + f.Name()
		w.calls(Call{Site: w.site(f.Pos()), Callee: Callee{IsCallee: CalleeKnown, Known: Name{"", s, s}}, Args: d.Params, Outs: d.Outs})
		w.unit.Needs = append(w.unit.Needs, s)
		return
	}
	for i, o := range d.Outs {
		w.unknown(o, f.Signature.Results().At(i).Type(), "what assembly gives")
	}
	any := w.fresh(nil)
	w.dark(any, "what assembly gives to a function")
	for _, m := range a.names {
		n := w.remote(m.name)
		w.uses(nameOf(f), n, m.at)
		args := make([]Name, 12)
		for i := range args {
			args[i] = any
		}
		w.calls(Call{Site: w.site(f.Pos()), Callee: Callee{IsCallee: CalleeKnown, Known: n}, Args: args})
	}
	if a.jumps {
		for i, p := range d.Params {
			if matters(f.Signature.Params().At(i).Type()) {
				w.calls(Call{Site: w.site(f.Pos()), Callee: Callee{IsCallee: CalleeValue, Value: p}, Args: []Name{any}})
			}
		}
		w.calls(Call{Site: w.site(f.Pos()), Callee: Callee{IsCallee: CalleeValue, Value: any}, Args: d.Params})
	}
}

// uses is for a place that names a function or a variable of the project, and that is no expression of Go.
func (w *writer) uses(from, to Name, at string) {
	if w.r.units[to.Unit] != nil {
		w.unit.Refs = append(w.unit.Refs, Ref{from, to, "uses", at})
	}
}

// remote is what `a/p.name` or `a/p.(*T).name` names.
func (w *writer) remote(s string) Name {
	i := strings.LastIndexByte(s, '/') + 1
	pkg, rest, _ := strings.Cut(s[i:], ".")
	pkg = strings.ReplaceAll(s[:i]+pkg, "%2e", ".")
	if pkg == "main" && w.src.Name == "main" { // the linker has no path for it
		pkg = w.unit.Name
	}
	if t, m, ok := strings.Cut(rest, "."); ok {
		if p, ok := strings.CutPrefix(strings.Trim(t, "()"), "*"); ok {
			return Name{pkg, m, fmt.Sprintf("(*%s.%s).%s", pkg, p, m)}
		}
		return Name{pkg, m, fmt.Sprintf("(%s.%s).%s", pkg, strings.Trim(t, "()"), m)}
	}
	return Name{pkg, rest, pkg + "." + rest}
}

type link struct {
	local, other string
	at           token.Pos
}

// linked reads each `//go:linkname local remote`. It gives a body to a function, here or there, or makes one variable of two.
func (w *writer) linked() {
	w.pulls = map[string]string{}
	for _, l := range linknames(w.src.Syntax) {
		local, other := l.local, l.other
		to := w.remote(other)
		switch o := w.src.Types.Scope().Lookup(local).(type) {
		case *types.Var:
			a, b := Name{w.unit.Name, local, w.unit.Name + "." + local}, to
			if w.r.units[b.Unit] == nil {
				w.dark(a, "a variable of a library, by go:linkname")
			} else {
				w.copy(a, b)
				w.copy(b, a)
				w.uses(a, b, w.at(l.at))
			}
		case *types.Func:
			if f := w.prog.FuncValue(o); f != nil && f.Syntax() != nil && f.Blocks != nil {
				w.unit.Symbols = append(w.unit.Symbols, Symbol{other, funcName(o)})
				w.uses(to, funcName(o), w.at(l.at))
			} else {
				w.pulls[local] = other
				w.uses(funcName(o), to, w.at(l.at))
			}
		}
	}
}

type asmUse struct{ name, at string }

// asm is a function in assembly.
type asm struct {
	names []asmUse // the functions that its text has
	jumps bool     // it calls what is in a register
}

var (
	asmName = regexp.MustCompile(`([\pL\pN_∕.%·-]+)(<\w*>)?[-+\d]*\(SB\)`)
	asmJump = regexp.MustCompile(`^\s*(CALL|JMP|BL|BR|B|JAL|JALR|RET)\s+([-+\d]*\()?([ABCD]X|[SD]I|[BS]P|[RX]\d+|RSP|LR|CTR|LINK|TMP)\)?\s*$`)
)

// asms reads the assembly of the package: which functions of Go the text of each one has, also by another text, and if it calls what it gets.
func (w *writer) asms() map[string]*asm {
	if w.assembly != nil {
		return w.assembly
	}
	w.assembly = map[string]*asm{}
	for _, file := range w.src.OtherFiles {
		src, err := os.ReadFile(file)
		if !strings.HasSuffix(file, ".s") || err != nil {
			continue
		}
		key := func(m []string) string {
			pkg, name, ok := strings.Cut(m[1], "·")
			if m[2] == "<>" {
				return m[1] + "<>(SB)" // only for this file
			} else if !ok { // one of C
				return ""
			}
			if pkg = strings.ReplaceAll(pkg, "∕", "/"); pkg == "" {
				pkg = w.unit.Name
			}
			return pkg + "." + name
		}
		texts, in, macro := map[string]*asm{"": {}}, "", false
		line := 0
		for l := range strings.Lines(string(src)) {
			line++
			l, _, _ = strings.Cut(strings.TrimRight(l, "\n"), "//")
			found := asmName.FindAllStringSubmatch(l, -1)
			if fs := strings.Fields(l); len(found) > 0 && !macro && slices.Contains([]string{"TEXT", "DATA", "GLOBL"}, fs[0]) {
				if in = key(found[0]); texts[in] == nil {
					texts[in] = &asm{}
				}
			}
			macro = macro || strings.HasPrefix(strings.TrimSpace(l), "#define")
			at := texts[in]
			if macro {
				at = texts[""]
			}
			for _, m := range found {
				if k := key(m); k != "" && k != in {
					at.names = append(at.names, asmUse{k, fmt.Sprintf("%s:%d", w.r.rel(file), line)})
				}
			}
			at.jumps = at.jumps || asmJump.MatchString(l)
			macro = macro && strings.HasSuffix(strings.TrimSpace(l), `\`)
		}
		for name := range texts {
			f, ok := strings.CutPrefix(name, w.unit.Name+".")
			if !ok {
				continue
			}
			all, seen := &asm{}, map[string]bool{name: true}
			todo := []*asm{texts[name], texts[""]}
			for len(todo) > 0 {
				a := todo[0]
				todo = todo[1:]
				all.jumps = all.jumps || a.jumps
				for _, n := range a.names {
					if seen[n.name] {
						continue
					}
					seen[n.name] = true
					if strings.HasSuffix(n.name, "(SB)") {
						if texts[n.name] != nil {
							todo = append(todo, texts[n.name])
						}
					} else {
						all.names = append(all.names, n)
					}
				}
			}
			w.assembly[f] = all
		}
	}
	return w.assembly
}

// symbol says which function of another language is meant, and by which name others call this one. These names are made by the Go tool itself.
func (w *writer) symbol(f *ssa.Function, d Fn) {
	if s, ok := strings.CutPrefix(f.Name(), "_Cfunc_"); ok {
		w.calls(Call{Site: Name{w.unit.Name, w.name.Text, d.Line}, Callee: Callee{Known: Name{"", s, s}}, Args: d.Params, Outs: d.Outs})
		w.unit.Needs = append(w.unit.Needs, s)
		for _, b := range f.Blocks { // and through the function that the tool makes: only that sees what is in the Go file
			for _, i := range b.Instrs {
				if u, ok := i.(*ssa.UnOp); ok {
					if g, ok := u.X.(*ssa.Global); ok && strings.HasSuffix(g.Name(), f.Name()) {
						w.calls(Call{Site: Name{w.unit.Name, w.name.Text, d.Line}, Callee: Callee{Known: Name{"", g.Name(), g.Name()}}})
					}
				}
			}
		}
	}
	if s, ok := strings.CutPrefix(f.Name(), "_cgoexp_"); ok {
		_, s, _ = strings.Cut(s, "_")
		for _, b := range f.Blocks {
			for _, i := range b.Instrs {
				if c, ok := i.(ssa.CallInstruction); ok && c.Common().StaticCallee() != nil {
					w.unit.Symbols = append(w.unit.Symbols, Symbol{s, nameOf(c.Common().StaticCallee())})
				}
			}
		}
	}
}
