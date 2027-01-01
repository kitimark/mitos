package main

import (
	"fmt"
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
}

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
	n := note{}
	linked := false
	switch head {
	case "!DILocation":
		fields(rest, func(f, v string) {
			if f == "line" {
				m.lines[k] = v
			}
		})
		return
	case "!DIFile":
		fields(rest, func(f, v string) {
			if f == "filename" {
				m.lines[k] = v
			}
		})
		return
	case "!DICompileUnit":
		fields(rest, func(f, v string) {
			if f == "producer" {
				m.version = v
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
			linked = true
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
	_ = linked
	m.info[k] = n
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
		return "fn"
	case "pointer_type":
		if deep > 5 {
			return "?"
		}
		return m.canon(n.base, deep+1) + "*"
	case "structure_type", "union_type":
		if n.id != "" {
			return n.id
		} else if n.name == "" {
			return "struct"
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
	if n.kind != "pointer_type" {
		return blank
	}
	return "*" + m.canon(n.base, 0)
}

// behind gives the key of what an address of this type leads to.
func (m *module) behind(id string) string {
	if _, n := m.strip(id); n.kind == "pointer_type" {
		if k := m.leads(n.base); k != blank {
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
	m.named, m.bare, m.said, m.fields = map[string][]*typ{}, map[string]string{}, map[string]string{}, map[string]string{}
	for _, n := range sorted(m.types) {
		t := m.types[n]
		k := strings.ReplaceAll(t.key(), "> >", ">>")
		if strings.HasSuffix(strings.TrimRight(n, "0123456789."), ".base") {
			m.named[k] = append(m.named[k], t)
		} else {
			m.named[k] = append([]*typ{t}, m.named[k]...)
		}
	}
	// A struct with no name has the one of its typedef.
	for _, n := range m.info {
		if b := m.info[n.base]; n.kind == "typedef" && (b.kind == "structure_type" || b.kind == "union_type") && b.name == "" {
			if _, ok := m.bare[n.base]; !ok || b.tag+"."+n.name < m.bare[n.base] {
				m.bare[n.base] = b.tag + "." + n.name
			}
		}
	}
	for id, n := range m.info {
		if n.kind != "structure_type" && n.kind != "union_type" {
			continue
		}
		s := m.typeName(id)
		if n.id != "" && (m.said[s] == "" || n.id < m.said[s]) {
			m.said[s] = n.id
		}
		for _, f := range m.info[n.base].list {
			if m.info[f].kind != "member" {
				continue
			}
			k := fmt.Sprintf("%s@%d", s, m.info[f].off)
			if o, ok := m.fields[k]; ok && m.leads(o) != m.leads(f) {
				f = "" // two instances of a template have another type there
			}
			m.fields[k] = f
		}
	}
}

// member gives the note of a field.
func (m *module) member(key string) string {
	m.index()
	return m.fields[strings.ReplaceAll(key, "> >", ">>")]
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
	s := plainName(n.name)
	if s == "operator()" && m.info[n.scope].name == "" && m.info[n.scope].kind == "structure_type" { // a lambda
		s = fmt.Sprintf("func@%d", n.line)
		n = m.info[n.scope]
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
			if o.name[0] != '(' {
				s = o.name + "." + s
			}
		case "subprogram":
			return m.shown(k) + "." + s
		}
		k = o.scope
	}
	return s
}
