package main

import (
	"fmt"
	"path/filepath"
	"strconv"
	"strings"
)

// What the debug information says. LLVM's pointers have no type, so only this shows a cast, and only this has the names that a person types.

type note struct {
	kind, name, base string
	off              int
	list             []string
	tag              string // class, struct or union
	id               string // of a type that each file has: the name for the linker
	scope, file      string
	line             int
	size             int
	def              bool
	full             bool   // a type that is not only declared
	link             string // the name for the linker
	decl             string // where a class declares this variable
	virtual          int    // its place in the table of the class, or -1
}

// where is where an instruction comes from.
type where struct{ line, scope string }

// fields reads `a: 1, b: "x, y"`. A name can have a comma and a bracket in it.
func fields(s string, take func(k, v string)) {
	for s != "" {
		k, r, ok := strings.Cut(s, ": ")
		if !ok {
			return
		}
		if r != "" && r[0] == '"' {
			e := strings.IndexByte(r[1:], '"') + 1
			take(k, r[1:e])
			s = strings.TrimPrefix(r[e+1:], ", ")
			continue
		}
		v, rest, _ := strings.Cut(r, ", ")
		take(k, strings.TrimSuffix(v, ")"))
		s = rest
	}
}

func (m *module) line(s string) {
	k, v, ok := strings.Cut(s, " = ")
	if !ok {
		return
	}
	v = strings.TrimPrefix(v, "distinct ")
	if strings.HasPrefix(v, "!{") {
		n := note{kind: "list"}
		if len(v) > 3 {
			n.list = strings.Split(v[2:len(v)-1], ", ")
		}
		m.info[k] = n
		return
	}
	head, rest, ok := strings.Cut(v, "(")
	if !ok {
		return
	}
	n := note{virtual: -1}
	switch head {
	case "!DILocation":
		n := where{}
		fields(rest, func(f, v string) {
			if f == "line" {
				n.line = strings.Clone(v)
			} else if f == "scope" {
				n.scope = strings.Clone(v)
			}
		})
		m.spots[strings.Clone(k)] = n
		return
	case "!DIFile":
		name, dir := "", ""
		fields(rest, func(f, v string) {
			if f == "filename" {
				name = v
			} else if f == "directory" {
				dir = v
			}
		})
		if !filepath.IsAbs(name) && filepath.IsAbs(dir) {
			name = filepath.Join(dir, name)
		}
		m.lines[k] = name
		return
	case "!DICompileUnit":
		fields(rest, func(f, v string) {
			if f == "producer" {
				m.version = v
			} else if f == "language" {
				m.cpp = m.cpp || strings.Contains(v, "C_plus_plus")
			}
		})
		return
	case "!DIDerivedType", "!DICompositeType", "!DIBasicType":
		n.kind = "number"
	case "!DISubroutineType":
		n.kind = "function"
	case "!DIGlobalVariableExpression", "!DILocalVariable", "!DIGlobalVariable":
		n.kind = "variable"
	case "!DISubprogram":
		n.kind = "subprogram"
	case "!DINamespace":
		n.kind, n.name = "namespace", "(anonymous namespace)"
	case "!DILexicalBlock", "!DILexicalBlockFile":
		n.kind = "block"
	case "!DIEnumerator":
		n.kind = "enumerator"
	case "!DIMacro":
		n.kind = "macro"
	case "!DIMacroFile":
		n.kind = "macros"
	default:
		return
	}
	fwd := false
	num := func(v string) int { i, _ := strconv.Atoi(v); return i }
	fields(rest, func(f, v string) {
		switch f {
		case "tag":
			switch v {
			case "DW_TAG_class_type", "DW_TAG_structure_type", "DW_TAG_union_type":
				n.tag = map[byte]string{'c': "class", 's': "struct", 'u': "union"}[v[7]]
				n.kind = "structure_type"
				if n.tag == "union" {
					n.kind = "union_type"
				}
			case "DW_TAG_reference_type", "DW_TAG_rvalue_reference_type":
				n.kind = "pointer_type"
			default:
				n.kind = strings.TrimPrefix(v, "DW_TAG_")
			}
		case "name":
			n.name = v
		case "linkageName":
			n.link = v
		case "declaration":
			n.decl = strings.Clone(v)
		case "virtualIndex":
			n.virtual = num(v)
		case "baseType", "type", "types", "var", "elements", "nodes":
			if n.base == "" || f != "type" || head != "!DIMacro" {
				n.base = v
			}
			if f == "elements" && (head == "!DICompositeType") && n.kind == "array_type" {
				return
			}
		case "offset":
			n.off = num(v) / 8
		case "size":
			n.size = num(v) / 8
		case "scope":
			n.scope = v
		case "file":
			n.file = v
		case "line":
			n.line = num(v)
		case "identifier":
			n.id = v
		case "spFlags":
			n.def = strings.Contains(v, "DISPFlagDefinition")
		case "flags":
			fwd = strings.Contains(v, "DIFlagFwdDecl")
		case "isDefinition":
			n.def = v == "true"
		}
	})
	if n.kind == "array_type" { // `elements` has the bounds
		fields(rest, func(f, v string) {
			if f == "baseType" {
				n.base = v
			}
		})
	}
	if head == "!DISubprogram" {
		m.lines[k] = n.file + ":" + strconv.Itoa(n.line)
	}
	n.full = head == "!DICompositeType" && !fwd
	if n.kind == "subprogram" && !n.def && n.virtual < 0 {
		return // nobody asks for it: the headers of C++ have very many
	}
	n.name, n.id, n.link = strings.Clone(n.name), strings.Clone(n.id), strings.Clone(n.link)
	n.base, n.scope, n.file = strings.Clone(n.base), strings.Clone(n.scope), strings.Clone(n.file)
	m.info[strings.Clone(k)] = n
}

// strip goes through names and const.
func (m *module) strip(id string) (string, note) {
	for range 50 {
		n := m.info[id]
		switch n.kind {
		case "variable", "member", "typedef", "const_type", "volatile_type", "restrict_type", "atomic_type", "inheritance":
			id = n.base
			continue
		}
		return id, n
	}
	return "", note{}
}

// canon says a type in the same way in each file.
func (m *module) canon(id string, deep int) string {
	id, n := m.strip(id)
	switch n.kind {
	case "function":
		s := "fn("
		for _, t := range m.info[n.base].list {
			if deep < 4 {
				s += m.canon(t, deep+2) + " "
			}
		}
		return s + ")"
	case "pointer_type":
		if deep > 5 {
			return "?"
		}
		return m.canon(n.base, deep+1) + "*"
	case "structure_type", "union_type":
		if n.id != "" {
			return n.id
		} else if n.name == "" {
			return fmt.Sprintf("struct@%s:%d", m.lines[n.file], n.line)
		}
		return n.name
	case "number", "enumeration_type", "base_type", "ptr_to_member_type":
		return "number"
	case "array_type":
		return m.canon(n.base, deep+1)
	}
	if id == "" || id == "null" {
		return "void"
	}
	return "?"
}

// leads gives the key of a place that holds a pointer, from the note of the place.
func (m *module) leads(id string) string {
	_, n := m.strip(id)
	for n.kind == "array_type" {
		_, n = m.strip(n.base)
	}
	switch n.kind {
	case "pointer_type":
		return "*" + m.canon(n.base, 0)
	case "number", "ptr_to_member_type":
		if n.size >= 8 || n.kind != "number" {
			return "*long"
		} else if n.size == 1 {
			return "*byte"
		}
		return "*small"
	case "enumeration_type", "base_type":
		return "*small"
	}
	return blank
}

// behind gives the key of what an address of this type leads to.
func (m *module) behind(id string) string {
	if _, n := m.strip(id); n.kind == "pointer_type" {
		if k := m.leads(n.base); k != blank && k != "*byte" { // bytes can be those of anything
			return k
		}
	}
	return wild
}

// plainName takes the arguments of a template away from the end: LLVM's name of the type does not have them.
func plainName(s string) string {
	if !strings.HasSuffix(s, ">") || strings.HasPrefix(s, "operator") {
		return s
	}
	d := 0
	for i := len(s) - 1; i >= 0; i-- {
		switch s[i] {
		case '>':
			d++
		case '<':
			if d--; d == 0 {
				return s[:i]
			}
		}
	}
	return s
}

// typeName gives LLVM's name of a struct.
func (m *module) typeName(id string) string {
	if s, ok := m.bare[id]; ok {
		return s
	}
	n := m.info[id]
	s := plainName(n.name)
	for k, deep := n.scope, 0; k != "" && deep < 20; deep++ {
		o := m.info[k]
		if o.kind == "namespace" || o.kind == "structure_type" || o.kind == "union_type" {
			s = o.name + "::" + s
		} else {
			break
		}
		k = o.scope
	}
	s = n.tag + "." + strings.ReplaceAll(s, "> >", ">>")
	m.bare[id] = s
	return s
}

// index makes the tables from a name of the debug information to a type of LLVM and back.
func (m *module) index() {
	if m.named != nil {
		return
	}
	m.named, m.bare, m.said, m.fields, m.structs = map[string][]*typ{}, map[string]string{}, map[string]string{}, map[string][]string{}, map[string][]string{}
	for _, n := range sorted(m.types) {
		t := m.types[n]
		k := strings.ReplaceAll(t.key(), "> >", ">>")
		if strings.HasSuffix(strings.TrimRight(n, "0123456789."), ".base") {
			m.named[k] = append(m.named[k], t)
		} else {
			m.named[k] = append([]*typ{t}, m.named[k]...)
		}
	}
	for _, k := range sorted(m.vars) { // the note of the variable itself, and not of where it is
		m.vars[m.info[k].base] = m.vars[k]
	}
	// A struct with no name has the one of its typedef.
	for _, n := range m.info {
		if b := m.info[n.base]; n.kind == "typedef" && (b.kind == "structure_type" || b.kind == "union_type") && b.name == "" {
			if _, ok := m.bare[n.base]; !ok || b.tag+"."+n.name < m.bare[n.base] {
				m.bare[n.base] = b.tag + "." + n.name
			}
		}
	}
	m.ids = sorted(m.info)
	for _, id := range m.ids {
		n := m.info[id]
		if n.kind != "structure_type" && n.kind != "union_type" {
			continue
		}
		s := m.typeName(id)
		if n.id != "" && (m.said[s] == "" || n.id < m.said[s]) {
			m.said[s] = n.id
		}
		m.structs[s] = append(m.structs[s], id)
	}
}

// at gives the notes of what is at this place in a type: a field, or an element of a list in one. A union has more than one.
func (m *module) at(id string, off, deep int, out []string) []string {
	id, n := m.strip(id)
	if deep > 20 {
		return out
	}
	switch n.kind {
	case "structure_type", "union_type":
		for _, f := range m.info[n.base].list {
			b := m.info[f]
			if _, t := m.strip(f); b.kind == "inheritance" {
				b.size = t.size
			}
			if b.kind != "member" && b.kind != "inheritance" || off < b.off || off > b.off && off >= b.off+b.size {
				continue
			}
			_, t := m.strip(f)
			if t.kind == "structure_type" || t.kind == "union_type" || t.kind == "array_type" {
				out = m.at(f, off-b.off, deep+1, out)
			} else if off == b.off {
				out = append(out, f)
			}
		}
	case "array_type":
		if _, e := m.strip(n.base); e.size > 0 {
			return m.at(n.base, off%e.size, deep+1, out)
		}
	default:
		if off == 0 && id != "" {
			out = append(out, id)
		}
	}
	return out
}

// members gives the notes of a place in a struct. If nobody knows them, it gives one that is empty.
func (m *module) members(key string) []string {
	m.index()
	key = strings.ReplaceAll(key, "> >", ">>")
	if f, ok := m.fields[key]; ok {
		return f
	}
	i := strings.LastIndexByte(key, '@')
	if i < 0 {
		return []string{""}
	}
	off, _ := strconv.Atoi(key[i+1:])
	var out []string
	said, small := map[string]bool{}, ""
	for _, id := range m.structs[key[:i]] { // each instance of a template
		for _, f := range m.at(id, off, 0, nil) {
			if _, t := m.strip(f); t.kind == "number" && t.size < 8 {
				small = f // the bytes of what is there, if something else is
				continue
			}
			if k := m.leads(f); !said[k] {
				said[k] = true
				out = append(out, f)
			}
		}
	}
	if out == nil {
		out = []string{small}
	}
	m.fields[key] = out
	return out
}

// member gives the note of a place in a struct, if there is only one.
func (m *module) member(key string) string {
	if f := m.members(key); len(f) == 1 {
		return f[0]
	}
	return ""
}

// structOf gives the type of LLVM for a struct of the source.
func (m *module) structOf(id string) *typ {
	id, n := m.strip(id)
	if n.kind != "structure_type" && n.kind != "union_type" {
		return nil
	}
	m.index()
	ts := m.named[m.typeName(id)]
	for _, t := range ts {
		if t.lay().size == n.size {
			return t
		}
	}
	if len(ts) > 0 {
		return ts[0]
	}
	return nil
}

// called gives the type of a variable with the names that the source has. From Clang 19 on a variable with a value has a type without one, and with the room
// between its fields: `{ i32, [4 x i8], ptr }`.
func (m *module) called(t *typ, id string, deep int) *typ {
	id, n := m.strip(id)
	t.lay()
	if deep > 20 || t.name != "" {
		return t
	}
	switch {
	case t.kind == 'a' && n.kind == "array_type":
		if e := m.called(t.elem, n.base, deep+1); e != t.elem {
			return (&typ{kind: 'a', n: t.n, elem: e}).lay()
		}
	case t.kind == 's' && n.kind == "array_type": // elements of different forms, such as those of a union
		_, e := m.strip(n.base)
		if e.size == 0 || t.size%e.size != 0 {
			return t
		}
		u := *t
		u.fields = nil
		for i, f := range t.fields {
			if t.offs[i]%e.size == 0 && f.lay().size == e.size {
				f = m.called(f, n.base, deep+1)
			}
			u.fields = append(u.fields, f)
		}
		return &u
	case t.kind == 's' && n.kind == "structure_type":
		u := *t
		m.index()
		u.name = m.typeName(id)
		u.fields = nil
		for i, f := range t.fields {
			for _, k := range m.info[n.base].list {
				if b := m.info[k]; (b.kind == "member" || b.kind == "inheritance") && b.off == t.offs[i] && f.kind != 'p' {
					f = m.called(f, k, deep+1)
					break
				}
			}
			u.fields = append(u.fields, f)
		}
		return &u
	}
	return t
}

// object gives the struct that a pointer of this type leads to, as the source says it.
func (m *module) object(id string) *typ {
	_, n := m.strip(id)
	if n.kind == "array_type" {
		_, n = m.strip(n.base)
	}
	if n.kind != "pointer_type" {
		return nil
	}
	return m.structOf(n.base)
}

// foreign says that a struct comes from the header of a library in C. Code of the library or of another language can have made what stands behind a pointer to
// it, as with `lean_object`, so the pointer has to carry its value too, as `void *` does.
func (m *module) foreign(t *typ) bool {
	k := t.key()
	if x, ok := m.strange[k]; ok {
		return x
	}
	m.index()
	if m.strange == nil {
		m.strange = map[string]bool{}
	}
	ids := m.structs[k]
	x := m.own != nil && len(ids) > 0 && !strings.ContainsAny(k, ":<")
	for _, id := range ids {
		x = x && !m.own(m.info[id].file)
	}
	m.strange[k] = x
	return x
}

// plain says that the type of this place leaves nothing open: a pointer to a struct that has a name, or to numbers.
func (m *module) plain(id string) bool {
	_, n := m.strip(id)
	if n.kind != "pointer_type" {
		return false
	}
	_, b := m.strip(n.base)
	return b.kind == "number" || b.kind == "enumeration_type" || m.structOf(n.base) != nil
}

// vague says that a pointer of this type can lead to anything: `void *`, `char *`, and a number that holds one.
func (m *module) vague(id string) bool {
	_, n := m.strip(id)
	if n.kind == "pointer_type" {
		b, n := m.strip(n.base)
		return b == "" || b == "null" || n.kind == "number" && n.size <= 1 || n.kind == "base_type" && n.size <= 1
	}
	return n.kind == "number" || n.kind == "base_type"
}

// shown gives the name that a person types, without the folder.
func (m *module) shown(id string) string {
	n := m.info[id]
	if d := m.info[n.decl]; n.kind == "variable" && d.scope != "" {
		n.scope = d.scope
	}
	s := plainName(n.name)
	if s == "" && n.tag != "" && m.bare != nil && !strings.HasSuffix(m.bare[id], "::") && m.bare[id] != n.tag+"." {
		s = strings.TrimPrefix(m.bare[id], n.tag+".")
	}
	if s == "operator()" && m.info[n.scope].name == "" && m.info[n.scope].kind == "structure_type" { // a lambda
		s = fmt.Sprintf("func@%d", n.line)
		n = m.info[n.scope]
	}
	if s == "" {
		return "" // it has no name, and the one around it has its fields
	}
	for k, deep := n.scope, 0; k != "" && deep < 20; deep++ {
		o := m.info[k]
		switch o.kind {
		case "structure_type", "union_type", "enumeration_type":
			if o.name == "" {
				break
			}
			s = plainName(o.name) + "." + s
		case "namespace":
			if o.name[0] != '(' && o.name != "__cxx11" && o.name != "__1" {
				s = o.name + "." + s
			}
		case "subprogram":
			return m.shown(k) + "." + s
		}
		k = o.scope
	}
	return s
}

// notes gives all notes, always in the same order.
func (m *module) notes() []string {
	m.index()
	return m.ids
}
