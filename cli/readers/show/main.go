// Prints where each declaration of some Go files is, for `mitos show`. It only parses, so the code need not compile.
//
//	reader <root of the repository> [<word>] < the files, with a zero byte between them
//
// A line of the answer is: kind, name, the number of the file in the input, first line, last line, and the line of the first syntax error if the place
// can be wrong because of it. With a word it leaves out each name that does not end with it. `../README.md` says what the kinds are.
package main

import (
	"bufio"
	"fmt"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"io"
	"os"
	"path"
	"regexp"
	"strings"
)

type file struct {
	out    *bufio.Writer
	name   string // from the root
	index  int    // its place in the input
	prefix string // what its names start with
	fset   *token.FileSet
	shift  int // lines before a part that is parsed alone
	broken int // the line of the first error of the file, if this can be wrong because of it
}

var word string

func main() {
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	if len(os.Args) > 2 {
		word = os.Args[2]
	}
	root := os.Args[1]
	top := ""
	if mod, err := os.ReadFile(path.Join(root, "go.mod")); err == nil {
		if m := regexp.MustCompile(`(?m)^module\s+"?([^\s"]+)`).FindSubmatch(mod); m != nil {
			top = path.Base(string(m[1]))
		}
	}
	names, err := io.ReadAll(os.Stdin)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	for i, name := range strings.Split(string(names), "\x00") {
		text, err := os.ReadFile(path.Join(root, name))
		if err != nil {
			fmt.Fprintf(out, "unread\t\t%d\t0\t0\t\n", i)
			continue
		}
		(&file{out: out, name: name, index: i}).read(string(text), top)
	}
}

// lineComment gives what comes after it other lines, and the parser of Go 1.24 then takes no comment right above a declaration for its own.
var lineComment = regexp.MustCompile(`(//|/\*)line `)

func (f *file) read(text, top string) {
	text = lineComment.ReplaceAllString(text, "${1}_ine ") // as long as before, and only places are read from it
	f.fset = token.NewFileSet()
	tree, err := parser.ParseFile(f.fset, "", text, parser.ParseComments|parser.SkipObjectResolution|parser.AllErrors)
	f.prefix = path.Dir(f.name)
	if f.prefix == "." {
		if f.prefix = top; top == "" && tree != nil && tree.Name != nil {
			f.prefix = strings.TrimSuffix(tree.Name.Name, "_test")
		}
	}
	if tree != nil && tree.Name != nil && strings.HasSuffix(f.name, "_test.go") && strings.HasSuffix(tree.Name.Name, "_test") {
		f.prefix += "_test" // a package of its own beside the one that it tests
	}
	if err == nil {
		for _, d := range tree.Decls {
			f.decl(d)
		}
		return
	}
	broken := 1
	if errs, ok := err.(scanner.ErrorList); ok {
		errs.Sort()
		broken = max(1, errs[0].Pos.Line)
	}
	f.byForm(text, broken)
}

var (
	starts = regexp.MustCompile(`^(func|type|var|const|import)\b`)
	fun    = regexp.MustCompile(`^func\s+(?:\((?:\w+\s+)?\*?(\w+)[^)]*\)\s*)?(\w+)`)
	other  = regexp.MustCompile(`^(?:type|var|const)\s+(\w+)`)
)

// A sign is a word, a text or a comment, with its lines.
type sign struct {
	first, last int
	margin      bool // it starts at the margin
	kind        token.Token
	hides       bool // a line in it looks like the start of a declaration
}

// signs cuts a text as Go does, whatever the syntax is. lost is the line of a comment or a text without an end.
func signs(text string, lines []string) (all []sign, lost int) {
	set := token.NewFileSet()
	f := set.AddFile("", -1, len(text))
	var sc scanner.Scanner
	sc.Init(f, []byte(text), func(p token.Position, why string) {
		if lost == 0 && (strings.HasPrefix(why, "comment not") || strings.HasPrefix(why, "raw string literal not")) {
			lost = p.Line
		}
	}, scanner.ScanComments)
	for {
		p, kind, lit := sc.Scan()
		if kind == token.EOF {
			return all, lost
		}
		if kind == token.SEMICOLON && lit != ";" {
			continue
		}
		at := f.PositionFor(p, false)
		x := sign{first: at.Line, last: at.Line, margin: at.Column == 1, kind: kind}
		if kind == token.COMMENT || kind == token.STRING {
			x.last += strings.Count(lit, "\n")
			for _, l := range lines[x.first:x.last] {
				x.hides = x.hides || starts.MatchString(l)
			}
		}
		all = append(all, x)
	}
}

// byForm reads a file with an error: each declaration alone, from its first word at the margin up to the next one. So the error stays in the declaration
// that has it. The parser cannot say that for a whole file: without a `}` it takes the next functions for code of this one, and without a `{` it
// takes the rest for the error.
//
// A part is sure if it has no error, no part with an error touches it, and the comment above it has no declaration in it, which can be one that lost its end.
func (f *file) byForm(text string, broken int) {
	lines := strings.Split(text, "\n")
	all, lost := signs(text, lines)
	if lost > 0 {
		// Nobody knows where it ends, so from there each line counts by its look, and nothing is sure.
		n := 0
		for n < len(all) && all[n].last < lost {
			n++
		}
		all = all[:n]
		for i := lost; i <= len(lines); i++ {
			l := lines[i-1]
			switch m := starts.FindString(l); {
			case m != "":
				all = append(all, sign{first: i, last: i, margin: true, kind: token.Lookup(m)})
			case strings.HasPrefix(l, "//"):
				all = append(all, sign{first: i, last: i, kind: token.COMMENT})
			case strings.TrimSpace(l) != "":
				all = append(all, sign{first: i, last: i, kind: token.ILLEGAL})
			}
		}
	}
	touched := 0
	for k := 0; k < len(all); {
		start := func(x sign) bool {
			return x.margin && (x.kind == token.FUNC || x.kind == token.TYPE || x.kind == token.VAR || x.kind == token.CONST || x.kind == token.IMPORT)
		}
		if !start(all[k]) {
			if all[k].kind != token.COMMENT {
				touched = all[k].last // such as the line with the package, or a rest that belongs to nothing
			}
			k++
			continue
		}
		first, unsure := all[k].first, false
		for j := k - 1; j >= 0 && all[j].kind == token.COMMENT && all[j].last == first-1; j-- {
			alone := j == 0 || all[j-1].last < all[j].first
			// One that goes over a start can have lost its own end, and one behind something else its own line.
			unsure = unsure || all[j].hides || !alone && all[j].last > all[j].first
			if !alone {
				break
			}
			first = all[j].first
		}
		n, end := k, 0
		for ; n < len(all) && (n == k || !start(all[n])); n++ {
			if all[n].kind != token.COMMENT {
				end = all[n].last
				// A text that ends where something starts can have lost its own end.
				unsure = unsure || all[n].last > all[n].first && starts.MatchString(lines[all[n].last-1])
			}
		}
		part := &file{out: f.out, name: f.name, index: f.index, prefix: f.prefix, fset: token.NewFileSet(), shift: first - 2}
		if unsure || touched == first-1 || lost > 0 && end >= lost {
			part.broken = broken
		}
		tree, err := parser.ParseFile(part.fset, "", "package p\n"+strings.Join(lines[first-1:end], "\n"), parser.ParseComments|parser.SkipObjectResolution)
		if err == nil {
			for _, d := range tree.Decls {
				part.decl(d)
			}
			touched = 0
		} else {
			part.byName(lines[all[k].first-1], first, end, broken)
			touched = end
		}
		k = n
	}
}

// byName names a declaration that has an error by its first line.
func (f *file) byName(l string, first, last, broken int) {
	f.shift, f.broken = 0, broken
	if m := fun.FindStringSubmatch(l); m != nil {
		name := m[2]
		if m[1] != "" {
			name = m[1] + "." + name
		}
		f.put("named", name, first, last)
	} else if m := other.FindStringSubmatch(l); m != nil {
		f.put("named", m[1], first, last)
	} else {
		f.put("unnamed", strings.TrimSpace(l), first, last)
	}
}

// line is where this is in the file itself, whatever a `//line` comment says.
func (f *file) line(p token.Pos) int { return f.fset.PositionFor(p, false).Line }

// from is the first line of a declaration with its comment.
func (f *file) from(doc *ast.CommentGroup, n ast.Node) int {
	if doc != nil {
		return f.line(doc.Pos())
	}
	return f.line(n.Pos())
}

func (f *file) put(kind, name string, first, last int) {
	if kind != "unnamed" {
		name = f.prefix + "." + name
	}
	broken := ""
	if f.broken == 0 && !strings.HasSuffix(placed.ReplaceAllString(name, ""), word) {
		return
	}
	if f.broken > 0 {
		broken = fmt.Sprint(f.broken)
	}
	fmt.Fprintf(f.out, "%s\t%s\t%d\t%d\t%d\t%s\n", kind, strings.Join(strings.Fields(name), " "), f.index, first+f.shift, last+f.shift, broken)
}

// placed is the end of the name of a function inside of another.
var placed = regexp.MustCompile(`@\d+:\d+$`)

// inner puts the functions inside of one that a variable holds: `help := func() {}`.
func (f *file) inner(owner string, d *ast.FuncDecl) {
	put := func(name *ast.Ident, value ast.Expr, whole ast.Node) {
		if code, ok := value.(*ast.FuncLit); ok && name.Name != "_" {
			at := f.fset.PositionFor(code.Pos(), false)
			f.put("inner", fmt.Sprintf("%s.%s@%d:%d", owner, name.Name, at.Line+f.shift, at.Column), f.line(whole.Pos()), f.line(whole.End()))
		}
	}
	ast.Inspect(d, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				if name, ok := l.(*ast.Ident); ok && len(n.Lhs) == len(n.Rhs) {
					put(name, n.Rhs[i], n)
				}
			}
		case *ast.ValueSpec:
			for i, name := range n.Names {
				if len(n.Names) == len(n.Values) {
					put(name, n.Values[i], n)
				}
			}
		}
		return true
	})
}

func (f *file) decl(d ast.Decl) {
	switch d := d.(type) {
	case *ast.FuncDecl:
		name := d.Name.Name
		if d.Recv != nil && len(d.Recv.List) > 0 {
			if t := typeName(d.Recv.List[0].Type); t != "" {
				name = t + "." + name
			}
		}
		f.put("named", name, f.from(d.Doc, d), f.line(d.End()))
		f.inner(name, d)
	case *ast.GenDecl:
		first, last := f.from(d.Doc, d), f.line(d.End())
		if d.Lparen.IsValid() {
			f.put("unnamed", d.Tok.String()+" (…)", first, last)
		}
		counts := d.Tok == token.CONST && counted(d)
		for _, s := range d.Specs {
			if d.Lparen.IsValid() && !counts {
				first, last = f.from(docOf(s), s), f.line(s.End())
			}
			switch s := s.(type) {
			case *ast.ImportSpec:
				if !d.Lparen.IsValid() {
					f.put("unnamed", "import "+s.Path.Value, first, last)
				}
			case *ast.TypeSpec:
				f.put("named", s.Name.Name, first, last)
				f.parts(s.Name.Name, s.Type)
			case *ast.ValueSpec:
				for _, n := range s.Names {
					if n.Name == "_" {
						f.put("unnamed", d.Tok.String()+" _", first, last)
					} else {
						f.put("named", n.Name, first, last)
					}
				}
			}
		}
	}
}

// parts are the fields of a type and the methods of an interface. Only a question with their name means them. One without a name of its own has the
// name of its type, and who asks for that means the type.
func (f *file) parts(owner string, t ast.Expr) {
	var fields *ast.FieldList
	switch t := t.(type) {
	case *ast.StructType:
		fields = t.Fields
	case *ast.InterfaceType:
		fields = t.Methods
	}
	if fields == nil {
		return
	}
	for _, x := range fields.List {
		names := []string{}
		for _, n := range x.Names {
			names = append(names, n.Name)
		}
		for _, n := range names {
			f.put("part", owner+"."+n, f.from(x.Doc, x), f.line(x.End()))
		}
	}
}

func docOf(s ast.Spec) *ast.CommentGroup {
	switch s := s.(type) {
	case *ast.TypeSpec:
		return s.Doc
	case *ast.ValueSpec:
		return s.Doc
	}
	return nil
}

// counted says whether a value of these constants depends on its place in the list, so that one alone says nothing.
func counted(d *ast.GenDecl) bool {
	found := false
	for _, s := range d.Specs {
		v, ok := s.(*ast.ValueSpec)
		if !ok {
			continue
		}
		found = found || len(v.Values) == 0
		for _, e := range v.Values {
			ast.Inspect(e, func(n ast.Node) bool {
				id, ok := n.(*ast.Ident)
				found = found || ok && id.Name == "iota"
				return true
			})
		}
	}
	return found
}

// typeName is the name of a type without its package, its star and its arguments.
func typeName(e ast.Expr) string {
	switch e := e.(type) {
	case *ast.Ident:
		return e.Name
	case *ast.StarExpr:
		return typeName(e.X)
	case *ast.ParenExpr:
		return typeName(e.X)
	case *ast.IndexExpr:
		return typeName(e.X)
	case *ast.IndexListExpr:
		return typeName(e.X)
	case *ast.SelectorExpr:
		return e.Sel.Name
	}
	return ""
}
