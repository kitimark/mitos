package main

import (
	"bufio"
	"fmt"
	"io"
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
	weak   bool
	dbg    string
	slots  map[string]string // the note of each local variable
	code   []instr
}
type global struct {
	name    string
	typ     *typ
	init    *value
	defined bool
	local   bool
	weak    bool
	dbg     string
}
type alias struct {
	to                 string
	local, weak, isFun bool
	lazy               bool // what it stands for is what this function gives
	typ                *typ
}
type module struct {
	name    string
	types   map[string]*typ
	funcs   map[string]*fun
	globals map[string]*global
	order   []string
	alias   map[string]alias
	lines   map[string]string
	info    map[string]note
	fields  map[string]string // the note of each field
	odd     map[string]int    // what has no rule
	asm     bool
}

// note is what the debug information says of a type or a variable. LLVM's pointers have no type, so only this shows a cast.
type note struct {
	kind, name, base string
	off              int
	list             []string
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
					c.quoted()
				} else {
					c.group()
				}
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
	m = &module{name: name, types: map[string]*typ{}, funcs: map[string]*fun{}, globals: map[string]*global{}, alias: map[string]alias{}, lines: map[string]string{}, info: map[string]note{}, odd: map[string]int{}}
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
			case s[0] == '@':
				m.global(c)
			case strings.HasPrefix(s, "define "), strings.HasPrefix(s, "declare "):
				g := m.head(c)
				if g.body {
					f = g
				}
			case s[0] == '!':
				m.line(s)
			case strings.HasPrefix(s, "module asm"):
				m.asm = true
			}
		}
		if e == io.EOF {
			return m, nil
		} else if e != nil {
			return nil, e
		}
	}
}

func (m *module) line(s string) {
	k, v, ok := strings.Cut(s, " = ")
	if !ok {
		return
	}
	get := func(f string) string {
		_, r, ok := strings.Cut(v, f)
		if !ok {
			return ""
		}
		e := strings.IndexAny(r, ",)")
		return r[:max(e, 0)]
	}
	num := func(f string) int { n, _ := strconv.Atoi(get(f)); return n }
	tag := strings.TrimPrefix(get("tag: "), "DW_TAG_")
	switch {
	case strings.HasPrefix(v, "!{"):
		m.info[k] = note{list: strings.Split(strings.Trim(v[1:], "{}"), ", ")}
	case strings.Contains(v, "!DIDerivedType("):
		m.info[k] = note{kind: tag, name: strings.Trim(get("name: "), `"`), base: get("baseType: "), off: num(" offset: ") / 8}
	case strings.Contains(v, "!DICompositeType("):
		m.info[k] = note{kind: tag, name: strings.Trim(get("name: "), `"`), base: get("elements: ")}
		if tag == "array_type" {
			m.info[k] = note{kind: tag, base: get("baseType: ")}
		}
	case strings.Contains(v, "!DISubroutineType("):
		m.info[k] = note{kind: "function", base: get("types: ")}
	case strings.Contains(v, "!DIGlobalVariableExpression("):
		m.info[k] = note{kind: "variable", base: get("var: ")}
	case strings.Contains(v, "!DIBasicType("):
		m.info[k] = note{kind: "number", name: strings.Trim(get("name: "), `"`)}
	case strings.Contains(v, "!DILocalVariable("), strings.Contains(v, "!DIGlobalVariable("):
		m.info[k] = note{kind: "variable", base: get(" type: ")}
	}
	switch {
	case strings.Contains(v, "!DILocation("):
		m.lines[k] = get("line: ")
	case strings.Contains(v, "!DISubprogram("):
		m.lines[k] = get("file: ") + ":" + get(" line: ")
		m.info[k] = note{kind: "subprogram", base: get(" type: ")}
	case strings.Contains(v, "!DIFile("):
		m.lines[k] = strings.Trim(get("filename: "), `"`)
	}
}

func linkage(c *cursor) (local, weak, outside bool) {
	for {
		w := c.seeWord()
		switch w {
		case "internal", "private":
			local = true
		case "weak", "weak_odr", "linkonce", "linkonce_odr", "common":
			weak = true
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
	local, weak, outside := linkage(c)
	switch w := c.word(); w {
	case "alias", "ifunc":
		t := c.typ()
		c.need(",")
		v := c.value(c.typ())
		for v.kind == 'x' || v.kind == 'e' {
			v = v.sub[0]
		}
		m.alias[n] = alias{to: v.name, local: local, weak: weak, isFun: t.kind == 'F' || w == "ifunc", lazy: w == "ifunc", typ: t}
	case "global", "constant":
		g := &global{name: n, local: local, weak: weak, defined: !outside, typ: c.typ()}
		if !outside {
			v := c.value(g.typ)
			g.init = &v
		}
		if _, d, ok := strings.Cut(c.s, ", !dbg "); ok {
			g.dbg = strings.Trim(strings.Fields(d)[0], ",")
		}
		m.globals[n] = g
		m.order = append(m.order, n)
	}
}

func (m *module) head(c *cursor) *fun {
	f := &fun{body: c.word() == "define"}
	var out bool
	f.local, f.weak, out = linkage(c)
	// attributes, and then the type
	for {
		w := c.seeWord()
		if w == "" || w == "ptr" || w == "void" || w == "float" || w == "double" || w == "half" || w == "x86_fp80" || w == "fp128" || len(w) > 1 && w[0] == 'i' && w[1] >= '0' && w[1] <= '9' {
			break
		}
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
		for { // attributes of what it gives
			w := c.seeWord()
			if w == "" || w == "ptr" || w == "void" || w == "float" || w == "double" || w == "half" || w == "x86_fp80" || w == "fp128" || len(w) > 1 && w[0] == 'i' && w[1] >= '0' && w[1] <= '9' {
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
			if f.slots == nil {
				f.slots = map[string]string{}
			}
			f.slots[x.args[0].name] = x.args[1].name
			return
		}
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
			m.odd[x.op]++
			x.op = "?"
			if x.out == "" {
				return
			}
		}
	}
	f.code = append(f.code, x)
}
