// Prints where each declaration of some Go files is, for `mitos show`. It only parses, so the code need not compile.
//
//	reader <root of the repository> [<word>] < the files, one a line
//
// A line of the answer is: kind, name, file, first line, last line, and the line of the first syntax error if the place was found by the form of the
// text and not by the parser. With a word it leaves out each name that does not end with it. `../README.md` says what the kinds are.
package main

import (
	"bufio"
	"fmt"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"os"
	"path"
	"regexp"
	"strings"
)

type file struct {
	out    *bufio.Writer
	name   string // from the root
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
	for in := bufio.NewScanner(os.Stdin); in.Scan(); {
		name := in.Text()
		text, err := os.ReadFile(path.Join(root, name))
		if err != nil {
			fmt.Fprintf(out, "unread\t\t%s\t0\t0\t\n", name)
			continue
		}
		(&file{out: out, name: name}).read(string(text), top)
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
	f.byForm(strings.Split(text, "\n"), broken)
}

var (
	starts = regexp.MustCompile(`^(func|type|var|const|import)\b`)
	fun    = regexp.MustCompile(`^func\s+(?:\((?:\w+\s+)?\*?(\w+)[^)]*\)\s*)?(\w+)`)
	other  = regexp.MustCompile(`^(?:type|var|const)\s+(\w+)`)
)

// byForm reads a file with an error: each declaration alone, from its first word at the margin up to the next one. So the error stays in the declaration
// that has it. The parser cannot say that for a whole file: without a `}` it takes the next functions for code of this one, and without a `{` it
// takes the rest for the error.
func (f *file) byForm(lines []string, broken int) {
	// A line in backquotes starts nothing, if the file has as many as it needs.
	quotes, paired := 0, strings.Count(strings.Join(lines, "\n"), "`")%2 == 0
	var at []int
	for i := range lines {
		if starts.MatchString(lines[i]) && !(paired && quotes%2 == 1) {
			at = append(at, i)
		}
		quotes += strings.Count(lines[i], "`")
	}
	// How many lines of comment end right before a line.
	above := func(i int) int {
		n := 0
		for n < i {
			switch l := lines[i-n-1]; {
			case strings.HasPrefix(l, "//"):
				n++
			case strings.HasSuffix(strings.TrimSpace(l), "*/"):
				k := i - n - 1
				for k > 0 && !strings.HasPrefix(lines[k], "/*") {
					k--
				}
				if !strings.HasPrefix(lines[k], "/*") {
					return n
				}
				n = i - k
			default:
				return n
			}
		}
		return n
	}
	for k, i := range at {
		end := len(lines)
		if k+1 < len(at) {
			end = at[k+1]
		}
		for end > i+1 && (strings.TrimSpace(lines[end-1]) == "" || above(end) > 0) {
			end = max(i+1, end-max(1, above(end)))
		}
		first := i - above(i)
		part := &file{out: f.out, name: f.name, prefix: f.prefix, fset: token.NewFileSet(), shift: first - 1}
		if !paired {
			part.broken = broken // it can be a line in backquotes
		}
		tree, err := parser.ParseFile(part.fset, "", "package p\n"+strings.Join(lines[first:end], "\n"), parser.ParseComments|parser.SkipObjectResolution)
		if err == nil {
			for _, d := range tree.Decls {
				part.decl(d)
			}
			continue
		}
		part.shift, part.broken = 0, broken
		if m := fun.FindStringSubmatch(lines[i]); m != nil {
			name := m[2]
			if m[1] != "" {
				name = m[1] + "." + name
			}
			part.put("named", name, first+1, end)
		} else if m := other.FindStringSubmatch(lines[i]); m != nil {
			part.put("named", m[1], first+1, end)
		} else {
			part.put("unnamed", strings.TrimSpace(lines[i]), first+1, end)
		}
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
	if f.broken == 0 && !strings.HasSuffix(name, word) {
		return
	}
	if f.broken > 0 {
		broken = fmt.Sprint(f.broken)
	}
	fmt.Fprintf(f.out, "%s\t%s\t%s\t%d\t%d\t%s\n", kind, name, f.name, first+f.shift, last+f.shift, broken)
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

// parts are the fields of a type and the methods of an interface. Only a question with their name means them.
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
		if n := typeName(x.Type); len(names) == 0 && n != "" {
			names = append(names, n)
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
