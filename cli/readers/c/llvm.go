package main

import (
	"bufio"
	"fmt"
	"io"
	"slices"
	"strconv"
	"strings"
)

// The text form of LLVM: only what a step needs.

type typ struct {
	kind   byte // v void, i integer, f float, p pointer, a array or vector, s struct, o not known
	bits   int
	n      int
	elem   *typ
	fields []*typ
	packed bool
	name   string
	home   string // the file that a lambda is in
	size   int
	align  int
	offs   []int
	done   bool
}

type value struct {
	kind byte // r register, g global, c constant with no address, l list of parts, e address in another (gep), x cast, s text, a not known, m assembly
	name string
	op   string
	typ  *typ
	src  *typ // of a gep
	sub  []value
	num  int
	text string
}

type instr struct {
	out  string
	op   string
	typ  *typ
	args []value
	src  *typ
	fn   value
	vari bool
	dbg  string
}

type fun struct {
	name   string
	ret    *typ
	params []string
	ptypes []*typ
	body   bool
	local  bool
	hidden bool // only code that is linked with it can name it
	weak   bool
	odr    bool // each file that has it has the same one
	fresh  bool // what it gives is a new object that nobody else has
	attrs  string
	dbg    string
	slots  map[string]string // the note of each local variable
	alone  map[string]bool   // local variables whose address nobody takes
	code   []instr
	slot   map[string]virtual // functions that are read out of a table of virtual functions
	stores map[string][]value
	types  map[string]*typ // what an object without a type is used as
}
type global struct {
	section string // where the linker puts it
	name    string
	typ     *typ
	init    *value
	defined bool
	local   bool
	weak    bool
	odr     bool
	dbg     string
	fits    []string // the notes with the classes that an address in this table stands for
}
type alias struct {
	to                 string
	local, weak, isFun bool
	odr                bool
	lazy               bool // what it stands for is what this function gives
	typ                *typ
}
type module struct {
	own     func(file string) bool // whether the file with this note is one of the project
	strange map[string]bool        // structs of a library
	inGo    bool                   // it stands in a Go file, and Go calls its functions by their name, also the static ones
	looks   []string               // folders in which Clang looks for its headers
	hash    string                 // of the text of Clang
	name    string
	types   map[string]*typ
	funcs   map[string]*fun
	globals map[string]*global
	order   []string
	alias   map[string]alias
	lines   map[string]string
	spots   map[string]where // of each instruction
	info    map[string]note
	paths   map[string]string   // of the notes of files
	ids     []string            // of info, in order
	fields  map[string][]string // the notes of each place in a struct
	structs map[string][]string // the notes of each struct
	odd     map[string]string   // what has no rule, and where
	named   map[string][]*typ
	makes   map[string]bool // attributes of a function that gives a new object
	bare    map[string]string
	said    map[string]string
	asm     bool
	version string
	methods map[string]string // the method of a class at each place of its table
	coded   map[string]string // the function of a note, for the ones with code
	vars    map[string]string // the variable of each note
	deps    []string          // the files of the project that it includes
	cpp     bool
	failed  string          // why there is nothing in it
	words   map[string]bool // of its source, if it failed
	dir     string
}

type cursor struct {
	s string
	i int
	m *module
}

func (c *cursor) skip() {
	for c.i < len(c.s) && (c.s[c.i] == ' ' || c.s[c.i] == '\t') {
		c.i++
	}
}
func (c *cursor) eof() bool { c.skip(); return c.i >= len(c.s) }
func (c *cursor) peek() byte {
	if c.eof() {
		return 0
	}
	return c.s[c.i]
}
func (c *cursor) eat(t string) bool {
	c.skip()
	if strings.HasPrefix(c.s[c.i:], t) {
		e := c.i + len(t)
		if wordy(t[len(t)-1]) && e < len(c.s) && wordy(c.s[e]) {
			return false
		}
		c.i = e
		return true
	}
	return false
}
func (c *cursor) need(t string) {
	if !c.eat(t) {
		panic(fmt.Sprintf("no %q at %q in %.200s", t, c.s[c.i:min(len(c.s), c.i+40)], c.s))
	}
}
func wordy(b byte) bool {
	return b == '_' || b == '.' || b == '$' || b == '-' || b >= '0' && b <= '9' || b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z'
}
func (c *cursor) word() string {
	c.skip()
	b := c.i
	for c.i < len(c.s) && wordy(c.s[c.i]) {
		c.i++
	}
	return c.s[b:c.i]
}
func (c *cursor) seeWord() string { i := c.i; w := c.word(); c.i = i; return w }

// quoted reads a text with \xx in it.
func (c *cursor) quoted() string {
	c.need(`"`)
	var b strings.Builder
	for c.i < len(c.s) && c.s[c.i] != '"' {
		if c.s[c.i] == '\\' && c.i+2 < len(c.s) {
			if c.s[c.i+1] == '\\' {
				b.WriteByte('\\')
				c.i += 2
				continue
			}
			n, _ := strconv.ParseUint(c.s[c.i+1:c.i+3], 16, 8)
			b.WriteByte(byte(n))
			c.i += 3
			continue
		}
		b.WriteByte(c.s[c.i])
		c.i++
	}
	c.i++
	return b.String()
}
func (c *cursor) ident() string { // after % or @
	if c.i < len(c.s) && c.s[c.i] == '"' {
		return c.quoted()
	}
	return c.word()
}

// group skips from an open bracket to the one that closes it.
func (c *cursor) group() {
	d := 0
	for c.i < len(c.s) {
		switch c.s[c.i] {
		case '"':
			c.quoted()
			continue
		case '(', '[', '{':
			d++
		case ')', ']', '}':
			d--
		}
		c.i++
		if d == 0 {
			return
		}
	}
}

var void = &typ{kind: 'v', done: true}
var pointer = &typ{kind: 'p', size: 8, align: 8, done: true}
var dark = &typ{kind: 'o', done: true}

func (c *cursor) typ() *typ {
	t := c.typ1()
	for c.peek() == '(' { // of a function
		c.group()
		t = &typ{kind: 'F', elem: t, done: true}
	}
	return t
}
func (c *cursor) typ1() *typ {
	switch c.peek() {
	case '%':
		c.i++
		n := c.ident()
		t := c.m.types[n]
		if t == nil {
			t = &typ{kind: 'o', name: n}
			c.m.types[n] = t
		}
		return t
	case '[', '<':
		if c.eat("<{") {
			c.i -= 1
			t := c.fields()
			t.packed = true
			c.need(">")
			return t
		}
		c.i++
		if c.eat("vscale") {
			c.need("x")
		}
		n, _ := strconv.Atoi(c.word())
		c.need("x")
		e := c.typ()
		if !c.eat("]") {
			c.need(">")
		}
		return &typ{kind: 'a', n: n, elem: e}
	case '{':
		return c.fields()
	}
	w := c.word()
	switch w {
	case "ptr":
		if c.eat("addrspace") {
			c.group()
		}
		return pointer
	case "void", "label", "metadata", "token":
		return void
	case "half", "bfloat":
		return &typ{kind: 'f', size: 2, align: 2, done: true}
	case "float":
		return &typ{kind: 'f', size: 4, align: 4, done: true}
	case "double":
		return &typ{kind: 'f', size: 8, align: 8, done: true}
	case "x86_fp80", "fp128", "ppc_fp128":
		return &typ{kind: 'f', size: 16, align: 16, done: true}
	case "opaque":
		return &typ{kind: 'o', done: true}
	}
	if n, err := strconv.Atoi(strings.TrimPrefix(w, "i")); err == nil && w[0] == 'i' {
		s := 1
		for s*8 < n && s < 16 {
			s *= 2
		}
		for s*8 < n {
			s += 16
		}
		return &typ{kind: 'i', bits: n, size: s, align: min(s, 16), done: true}
	}
	panic(fmt.Sprintf("no type %q in %.200s", w, c.s))
}
func (c *cursor) fields() *typ {
	c.need("{")
	t := &typ{kind: 's'}
	for !c.eat("}") {
		t.fields = append(t.fields, c.typ())
		c.eat(",")
	}
	return t
}

func (t *typ) lay() *typ {
	if t.done {
		return t
	}
	t.done = true
	switch t.kind {
	case 'a':
		e := t.elem.lay()
		t.align, t.size = max(e.align, 1), t.n*e.size
	case 's':
		t.align = 1
		for _, f := range t.fields {
			f.lay()
			a := max(f.align, 1)
			if t.packed {
				a = 1
			}
			t.size = (t.size + a - 1) / a * a
			t.offs = append(t.offs, t.size)
			t.size += f.size
			t.align = max(t.align, a)
		}
		t.size = (t.size + t.align - 1) / t.align * t.align
	}
	return t
}

var casts = map[string]bool{"bitcast": true, "addrspacecast": true, "ptrtoint": true, "inttoptr": true, "trunc": true, "zext": true, "sext": true, "freeze": true}

// value reads a value of this type. Attributes before it are skipped.
func (c *cursor) value(t *typ) value {
	for {
		switch b := c.peek(); {
		case b == '%':
			c.i++
			return value{kind: 'r', name: c.ident(), typ: t}
		case b == '@':
			c.i++
			return value{kind: 'g', name: c.ident(), typ: t}
		case b == '"': // an attribute
			c.quoted()
			if c.eat("=") {
				c.quoted()
			}
			continue
		case b == '!':
			if c.i+1 < len(c.s) && (c.s[c.i+1] == '{' || c.s[c.i+1] == '"') {
				c.i++
				if c.s[c.i] == '"' {
					return value{kind: 'c', typ: t, name: c.quoted()}
				}
				c.group()
			} else {
				c.i++
				n := "!" + c.word()
				if c.peek() == '(' {
					c.group()
				}
				return value{kind: 'c', typ: t, name: n}
			}
			return value{kind: 'c', typ: t}
		case b == '[' || b == '{' || b == '<':
			v := value{kind: 'l', typ: t}
			open := b
			c.i++
			if open == '<' && c.eat("{") {
				open = '('
			}
			for !c.eat("]") && !c.eat("}") && !c.eat(">") {
				v.sub = append(v.sub, c.value(c.typ()))
				c.eat(",")
			}
			if open == '(' {
				c.need(">")
			}
			return v
		case b == 0 || b == ',' || b == ')':
			return value{kind: 'a', typ: t}
		}
		w := c.word()
		switch {
		case w == "c" && c.i < len(c.s) && c.s[c.i] == '"':
			return value{kind: 's', text: c.quoted(), typ: t}
		case w == "null" || w == "undef" || w == "poison" || w == "true" || w == "false" || w == "zeroinitializer" || w == "none":
			n := 0
			if w == "true" {
				n = 1
			}
			return value{kind: 'c', typ: t, num: n}
		case w == "getelementptr":
			for c.peek() != '(' {
				c.word()
				if c.seeWord() == "" && c.peek() == '(' && strings.HasSuffix(strings.TrimSpace(c.s[:c.i]), "inrange") {
					c.group()
				}
			}
			c.need("(")
			v := value{kind: 'e', typ: t}
			v.src = c.typ()
			for c.eat(",") {
				c.eat("inrange")
				v.sub = append(v.sub, c.value(c.typ()))
			}
			c.need(")")
			return v
		case casts[w]:
			c.need("(")
			v := value{kind: 'x', op: w, typ: t, sub: []value{c.value(c.typ())}}
			c.need("to")
			c.typ()
			c.need(")")
			return v
		case w == "asm":
			v := value{kind: 'm', typ: t}
			for c.peek() != '"' {
				c.word()
			}
			v.text = c.quoted()
			c.need(",")
			c.quoted()
			return v
		case w == "dso_local_equivalent" || w == "no_cfi":
			continue
		case w == "":
			panic(fmt.Sprintf("no value at %q in %.300s", c.s[c.i:min(len(c.s), c.i+40)], c.s))
		case w[0] >= '0' && w[0] <= '9' || w[0] == '-':
			n, err := strconv.Atoi(w)
			if err != nil {
				n = 0
			}
			if c.i < len(c.s) && c.s[c.i] == '+' { // 1.0e+00
				c.i++
				c.word()
			}
			return value{kind: 'c', typ: t, num: n}
		case t.kind == 'i' || t.kind == 'f' || w == "blockaddress" || w == "sub" || w == "add" || w == "xor" || w == "select": // a number that is made of others
			if c.peek() == '(' {
				i := c.i
				c.group()
				v := value{kind: 'a', typ: t}
				if t.kind != 'p' && !strings.Contains(c.s[i:c.i], "ptrtoint") {
					v.kind = 'c'
				}
				return v
			}
		}
		if c.peek() == '(' { // align(8), byval(..)
			c.group()
		} else if w == "align" {
			c.word()
		}
	}
}

func parse(name string, r io.Reader) (m *module, err error) {
	defer func() {
		if x := recover(); x != nil {
			if s, ok := x.(string); ok {
				m, err = nil, fmt.Errorf("%s: %s", name, s)
				io.Copy(io.Discard, r)
				return
			}
			panic(x)
		}
	}()
	m = newModule(name)
	in := bufio.NewReaderSize(r, 1<<20)
	var f *fun
	for {
		s, e := in.ReadString('\n')
		s = strings.TrimRight(s, "\n")
		if s != "" {
			c := &cursor{s: s, m: m}
			switch {
			case f != nil:
				if s == "}" {
					f = nil
				} else {
					m.instr(c, f)
				}
			case s[0] == '%':
				c.i++
				n := c.ident()
				c.need("=")
				c.need("type")
				t := c.typ()
				o := m.types[n]
				if o == nil {
					o = &typ{}
					m.types[n] = o
				}
				*o = *t
				o.name, o.done = n, t.kind == 'o'
				if strings.HasPrefix(n, "class.anon") {
					o.home = name + " "
				}
			case s[0] == '@':
				m.global(c)
			case strings.HasPrefix(s, "define "), strings.HasPrefix(s, "declare "):
				g := m.head(c)
				if g.body {
					f = g
				}
			case s[0] == '!':
				m.line(s)
			case strings.HasPrefix(s, "attributes #"):
				k, v, _ := strings.Cut(s[len("attributes "):], " = ")
				if strings.Contains(v, " allocsize(") {
					m.makes[k] = true
				}
			case strings.HasPrefix(s, "module asm"):
				c.i = len("module asm")
				// `.globl name` and the like only say something of a symbol. `<iostream>` has one.
				for _, l := range strings.FieldsFunc(c.quoted(), func(r rune) bool { return r == '\n' || r == ';' }) {
					w, _, _ := strings.Cut(strings.TrimSpace(l), " ")
					m.asm = m.asm || w != "" && !slices.Contains([]string{".globl", ".global", ".weak", ".hidden", ".protected", ".local", ".symver", ".type", ".size", ".ident", ".file"}, strings.Fields(w)[0])
				}
			}
		}
		if e == io.EOF {
			return m, nil
		} else if e != nil {
			return nil, e
		}
	}
}

func linkage(c *cursor) (local, weak, odr, outside bool) {
	for {
		w := c.seeWord()
		switch w {
		case "internal", "private":
			local = true
		case "weak", "weak_odr", "linkonce", "linkonce_odr", "common":
			weak, odr = true, strings.HasSuffix(w, "_odr") || w == "common"
		case "external", "extern_weak", "available_externally":
			outside = true
		case "dso_local", "dso_preemptable", "hidden", "protected", "default", "unnamed_addr", "local_unnamed_addr", "thread_local", "addrspace", "appending", "externally_initialized", "dllimport", "dllexport", "fastcc", "ccc", "coldcc":
		default:
			return
		}
		c.word()
		if c.peek() == '(' {
			c.group()
		}
	}
}

func (m *module) global(c *cursor) {
	c.i++
	n := c.ident()
	c.need("=")
	local, weak, odr, outside := linkage(c)
	switch w := c.word(); w {
	case "alias", "ifunc":
		t := c.typ()
		c.need(",")
		v := c.value(c.typ())
		for v.kind == 'x' || v.kind == 'e' {
			v = v.sub[0]
		}
		m.alias[n] = alias{to: v.name, local: local, weak: weak, odr: odr, isFun: t.kind == 'F' || w == "ifunc", lazy: w == "ifunc", typ: t}
	case "global", "constant":
		g := &global{name: n, local: local, weak: weak, odr: odr, defined: !outside, typ: c.typ()}
		if !outside {
			v := c.value(g.typ)
			g.init = &v
		}
		if _, d, ok := strings.Cut(c.s, ", section \""); ok {
			g.section, _, _ = strings.Cut(d, "\"")
		}
		if _, d, ok := strings.Cut(c.s, ", !dbg "); ok {
			g.dbg = strings.Trim(strings.Fields(d)[0], ",")
			m.vars[g.dbg] = n
		}
		for r := c.s; ; {
			var ok bool
			if _, r, ok = strings.Cut(r, ", !type "); !ok {
				break
			}
			g.fits = append(g.fits, strings.Trim(strings.Fields(r)[0], ","))
		}
		m.globals[n] = g
		m.order = append(m.order, n)
	}
}

func typeWord(w string) bool {
	switch w {
	case "ptr", "void", "float", "double", "half", "bfloat", "x86_fp80", "fp128", "token":
		return true
	}
	return len(w) > 1 && w[0] == 'i' && w[1] >= '0' && w[1] <= '9'
}

func (m *module) head(c *cursor) *fun {
	f := &fun{body: c.word() == "define"}
	var out bool
	from := c.i
	f.local, f.weak, f.odr, out = linkage(c)
	f.hidden = slices.Contains(strings.Fields(c.s[from:c.i]), "hidden")
	// attributes, and then the type
	for {
		w := c.seeWord()
		if w == "" || typeWord(w) {
			break
		}
		f.fresh = f.fresh || w == "noalias"
		c.word()
		if c.peek() == '(' {
			c.group()
		} else if w == "align" {
			c.word()
		}
	}
	f.ret = c.typ()
	c.need("@")
	f.name = c.ident()
	c.need("(")
	for k := 0; !c.eat(")"); k++ {
		if c.eat("...") {
			continue
		}
		t := c.typ()
		v := c.value(t)
		if f.body {
			n := v.name
			if v.kind != 'r' {
				n = strconv.Itoa(k)
			}
			f.params, f.ptypes = append(f.params, n), append(f.ptypes, t)
		}
		c.eat(",")
	}
	if _, d, ok := strings.Cut(c.s[c.i:], "!dbg "); ok {
		f.dbg = strings.Fields(d)[0]
	}
	if _, d, ok := strings.Cut(c.s[c.i:], " #"); ok {
		f.attrs = "#" + strings.Fields(d)[0]
	}
	if out {
		f.body = f.body && false
	}
	m.funcs[f.name] = f
	if out {
		return &fun{body: true} // its lines are read and nobody keeps them
	}
	return f
}

var plain = map[string]bool{}

func init() {
	for _, w := range strings.Fields("add sub mul udiv sdiv urem srem shl lshr ashr and or xor fneg fadd fsub fmul fdiv frem icmp fcmp trunc zext sext fptrunc fpext fptoui fptosi uitofp sitofp") {
		plain[w] = true
	}
}

func (m *module) instr(c *cursor, f *fun) {
	if strings.HasPrefix(c.s, "    #dbg_declare(") { // from Clang 19 on
		c.i = len("    #dbg_declare(")
		v := c.value(c.typ())
		c.need(",")
		c.skip()
		c.i++
		f.local_(v.name, "!"+c.word())
		return
	}
	if strings.HasPrefix(c.s, "          to label") && len(f.code) > 0 { // the rest of an invoke
		if _, d, ok := strings.Cut(c.s, "!dbg "); ok {
			f.code[len(f.code)-1].dbg = strings.TrimRight(strings.Fields(d)[0], ",")
		}
		return
	}
	if c.s[0] != ' ' || strings.HasPrefix(c.s, "    ") || strings.HasPrefix(c.s, "  ]") {
		return // a label, or the cases of a switch
	}
	var x instr
	if c.peek() == '%' {
		c.i++
		x.out = c.ident()
		c.need("=")
	}
	x.op = c.word()
	if x.op == "tail" || x.op == "musttail" || x.op == "notail" {
		x.op = c.word()
	}
	args := func() {
		for c.eat(",") && c.peek() != '!' && c.seeWord() != "align" && c.seeWord() != "syncscope" {
			x.args = append(x.args, c.value(c.typ()))
		}
	}
	flags := func(ws ...string) {
		for _, w := range ws {
			c.eat(w)
		}
	}
	if k := strings.LastIndex(c.s, "!dbg "); k > 0 {
		x.dbg = strings.TrimRight(strings.Fields(c.s[k+5:])[0], ",")
	}
	switch x.op {
	case "br", "switch", "unreachable", "fence", "indirectbr", "resume":
		return
	case "alloca":
		flags("inalloca", "swifterror")
		x.typ = c.typ()
		args()
	case "load":
		flags("atomic", "volatile")
		x.typ = c.typ()
		args()
	case "store":
		flags("atomic", "volatile")
		x.typ = c.typ()
		x.args = append(x.args, c.value(x.typ))
		args()
	case "getelementptr":
		flags("inbounds", "nusw", "nuw")
		x.src, x.typ = c.typ(), pointer
		args()
	case "ret":
		x.typ = c.typ()
		if x.typ.kind != 'v' {
			x.args = append(x.args, c.value(x.typ))
		}
	case "phi":
		flags("fast", "nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc")
		x.typ = c.typ()
		for c.eat("[") {
			x.args = append(x.args, c.value(x.typ))
			for !c.eat("]") {
				c.i++
			}
			c.eat(",")
		}
	case "select":
		flags("fast", "nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc")
		c.value(c.typ())
		args()
		x.typ = x.args[0].typ
	case "bitcast", "addrspacecast", "inttoptr", "ptrtoint", "freeze":
		x.args = []value{c.value(c.typ())}
		x.typ = x.args[0].typ
		if c.eat("to") {
			x.typ = c.typ()
		}
	case "landingpad":
		x.typ = c.typ()
	case "extractvalue", "insertvalue", "extractelement", "insertelement":
		x.args = []value{c.value(c.typ())}
		x.typ = x.args[0].typ
		if x.op == "insertvalue" || x.op == "insertelement" {
			c.need(",")
			x.args = append(x.args, c.value(c.typ()))
		}
	case "atomicrmw", "cmpxchg":
		flags("weak", "volatile")
		if x.op == "atomicrmw" {
			c.word()
		}
		x.args = []value{c.value(c.typ())}
		args()
		x.typ = x.args[1].typ
	case "call", "invoke":
		x.op = "call"
		for { // attributes of what it gives
			w := c.seeWord()
			if w == "" || typeWord(w) {
				break
			}
			c.word()
			if c.peek() == '(' {
				c.group()
			} else if w == "align" {
				c.word()
			}
		}
		b := c.i
		t := c.typ()
		if t.kind == 'F' {
			x.vari = strings.Contains(c.s[b:c.i], "...")
			t = t.elem
		}
		x.typ = t
		x.fn = c.value(pointer)
		c.need("(")
		for !c.eat(")") {
			x.args = append(x.args, c.value(c.typ()))
			c.eat(",")
		}
		if x.fn.name == "llvm.dbg.declare" {
			f.local_(x.args[0].name, x.args[1].name)
			return
		}
	case "va_arg":
		x.args = []value{c.value(c.typ())}
		c.need(",")
		x.typ = c.typ()
	default:
		if plain[x.op] {
			if x.op == "add" || x.op == "sub" || x.op == "and" || x.op == "or" || x.op == "xor" {
				flags("nuw", "nsw", "disjoint")
				x.typ = c.typ()
				x.args = []value{c.value(x.typ)}
				c.need(",")
				x.args = append(x.args, c.value(x.typ))
			} else {
				return
			}
		} else {
			m.odd[x.op] = f.name
			x.op = "?"
			if x.out == "" {
				return
			}
		}
	}
	f.code = append(f.code, x)
}

func (f *fun) local_(name, note string) {
	if f.slots == nil {
		f.slots = map[string]string{}
	}
	f.slots[name] = note
}

func newModule(name string) *module {
	return &module{name: name, types: map[string]*typ{}, funcs: map[string]*fun{}, globals: map[string]*global{}, alias: map[string]alias{}, lines: map[string]string{}, spots: map[string]where{}, info: map[string]note{}, vars: map[string]string{}, odd: map[string]string{}, makes: map[string]bool{}}
}
