package leandecl

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

var kindOf = map[string]byte{"binder": code, "reference": code, "other": code, "quoted": code, "module": code, "comment": comment, "doc": doc}

var stringRoles = []string{"plain", "notation", "obligation", "program", "diagnostic", "module-list"}

// checkUse compares one use with the bytes around it. The constant that a name means, and the role of a
// string, are readings of the source. Here a constant must end with the name as written. A reference may
// differ from it before the last part, because an export can move a name.
func (l *labels) checkUse(u use, src string, kinds []byte) error {
	want, ok := kindOf[u.class]
	if role, isString := strings.CutPrefix(u.class, "string:"); isString {
		want, ok = text, slices.Contains(stringRoles, role)
	}
	if !ok || kinds[u.name.at] != want {
		return fmt.Errorf("byte %d is of kind %c, not %s", u.name.at, kinds[u.name.at], u.class)
	}
	constant, known := l.decl(u.constant)
	needs := slices.Contains([]string{"binder", "reference", "quoted", "string:obligation", "string:program"}, u.class)
	if !known && (u.constant != "-" || needs && !strings.HasSuffix(u.name.text, "Resolve")) || known && !needs {
		return fmt.Errorf("a %s cannot have the constant %s", u.class, u.constant)
	}
	last := func(s string) string { return s[strings.LastIndex(s, ".")+1:] }
	if known && last(plain(u.name.text)) != last(constant.qualified) {
		if u.class != "reference" || !regexp.MustCompile(`(→ |")`+regexp.QuoteMeta(u.name.text)+`\b`).MatchString(src) {
			return fmt.Errorf("%s cannot mean %s", u.name.text, constant.qualified)
		}
	}
	if written := strings.TrimPrefix(plain(u.name.text), "_root_."); known && u.class != "reference" && !strings.HasSuffix("."+constant.qualified, "."+written) {
		return fmt.Errorf("%s cannot mean %s", u.name.text, constant.qualified)
	}
	if (u.class == "quoted") != (want == code && strings.HasSuffix(src[:u.name.at], "`")) {
		return fmt.Errorf("a backtick and the class %s", u.class)
	}
	line := src[strings.LastIndexByte(src[:u.name.at], '\n')+1:]
	if want == code && (u.class == "module") != importLine.MatchString(line[:strings.IndexByte(line, '\n')]) {
		return fmt.Errorf("an import and the class %s", u.class)
	}
	if u.class == "binder" {
		if constant.file != u.file || constant.name != u.name || u.declaration != u.constant || u.part != "-" {
			return fmt.Errorf("the binder of another declaration")
		}
		return nil
	}
	if want != code || u.class == "module" {
		if u.declaration != "-" || u.part != "-" {
			return fmt.Errorf("text has no declaration")
		}
		return nil
	}
	return l.checkPart(u, src, kinds)
}

// checkPart finds the command around a use, the last labelled name in it before the use, and whether
// the use stands before or after the body starts.
func (l *labels) checkPart(u use, src string, kinds []byte) error {
	keyword, start, from := segment(src, kinds, u.name.at)
	holder, at := declaration{}, start
	for _, d := range l.decls {
		if d.file == u.file && d.name.present() && d.name.at >= from && d.name.at < u.name.at && d.name.at >= at {
			holder, at = d, d.name.at+len(d.name.text)
		}
	}
	declares := slices.Contains([]string{"def", "abbrev", "theorem", "axiom", "opaque", "structure", "inductive", "instance"}, keyword)
	if holder.id == "" && declares {
		d, _ := l.decl(u.declaration)
		if d.name.present() || d.file != u.file || (keyword == "instance") != (d.kind == "instance") || (keyword == "structure") != (d.kind == "field") {
			return fmt.Errorf("the declaration around it has no label")
		}
		holder = d
	}
	part := map[string]string{"example": "example", "variable": "variable"}[keyword]
	switch {
	case declares && !inBody(src, kinds, at, u.name.at):
		part = "type"
	case declares && holder.kind == "theorem":
		part = "proof"
	case declares:
		part = "definition"
	case part == "":
		part = "command"
	}
	id := holder.id
	if id == "" {
		id = "-"
	}
	if id != u.declaration || part != u.part {
		return fmt.Errorf("it is in the %s of %s, not the %s of %s", part, id, u.part, u.declaration)
	}
	return nil
}

// checkDependencies ties each row to its uses. A use in a file that fails to build needs no row, because
// Lean gives it no term.
func (l *labels) checkDependencies() []error {
	var errs []error
	covered := map[string]bool{}
	seen := map[string]bool{}
	for _, r := range l.rows["dependencies.tsv"] {
		id, uses := strings.Join(r[:4], " "), list(r[4])
		_, holder := l.decl(r[0])
		_, constant := l.decl(r[2])
		if seen[strings.Join(r[:3], " ")+fmt.Sprint(r[3] == "helper")] || !holder || !constant || (r[1] != "type" && r[1] != "value") {
			errs = append(errs, fmt.Errorf("%s: a repeated row, or no such declaration, part or constant", id))
		}
		seen[strings.Join(r[:3], " ")+fmt.Sprint(r[3] == "helper")] = true
		if ok := map[string]bool{"spelled": len(uses) > 0, "unkept": len(uses) > 0, "implicit": len(uses) == 0, "helper": true, "shared": len(uses) > 0}[r[3]]; !ok {
			errs = append(errs, fmt.Errorf("%s: %s and the uses %s", id, r[3], r[4]))
		}
		for _, name := range uses {
			i := slices.IndexFunc(l.uses, func(u use) bool { return u.id == name })
			if i < 0 || covered[name] || l.uses[i].class != "reference" || l.uses[i].declaration != r[0] ||
				l.uses[i].constant != r[2] || (l.uses[i].part == "type") != (r[1] == "type") {
				errs = append(errs, fmt.Errorf("%s: %s is no use of it, or stands in another row", id, name))
			}
			covered[name] = true
		}
	}
	for _, u := range l.uses {
		if u.class == "reference" && u.declaration != "-" && !covered[u.id] && !l.fails(u.file) {
			errs = append(errs, fmt.Errorf("%s: no dependency row", u.id))
		}
	}
	return errs
}

func (l *labels) fails(file string) bool {
	return slices.ContainsFunc(l.envs, func(e environment) bool { return e.fails[file] })
}

func (l *labels) neverBuilds(file string) bool {
	return !slices.ContainsFunc(l.envs, func(e environment) bool { return slices.Contains(e.members, file) && !e.fails[file] })
}

// closure lists the files of an environment, and of those it sees, that a file imports.
func (l *labels) closure(e environment, start string) ([]string, error) {
	members := slices.Clone(e.members)
	for _, name := range e.sees {
		other, _ := l.env(name)
		members = append(members, other.members...)
	}
	todo, out := []string{start}, []string{}
	for len(todo) > 0 {
		src, err := l.read(todo[0])
		if err != nil {
			return nil, err
		}
		todo = todo[1:]
		for _, module := range importsOf(src) {
			for _, m := range members {
				if f, _ := l.file(m); f.module == module && !slices.Contains(out, m) {
					out, todo = append(out, m), append(todo, m)
				}
			}
		}
	}
	return out, nil
}

// built gives the bytes that a module had in the build of a record: its environment picks the
// repository, and the old tree lays the files of <fixture>/old over it. A module that the environment
// does not list had the bytes of own.
func (l *labels) built(e environment, tree, module, own string) (string, error) {
	for _, m := range e.members {
		if f, _ := l.file(m); f.module == module {
			if tree == "old" {
				if data, err := os.ReadFile(filepath.Join(l.dir, "old", m)); err == nil {
					return string(data), nil
				}
			}
			return l.read(m)
		}
	}
	return l.read(own)
}

// exposed finds what makes Lean keep the bodies of definitions in an exported artifact.
var exposed = regexp.MustCompile(`@\[expose\]|(?m)^(public +)?(abbrev|instance)\b`)

func exposes(src string) bool {
	kinds := lex(src)
	return slices.ContainsFunc(exposed.FindAllStringIndex(src, -1), func(m []int) bool { return kinds[m[0]] == code })
}

// verdict derives why the metadata of a record cannot be used for a file in an environment.
func (l *labels) verdict(r []string) (string, error) {
	e, _ := l.env(r[1])
	b, ok := l.env(r[4])
	_, asked := l.env(r[1])
	ok = ok && asked && strings.HasPrefix(r[6], "leanprover/lean4:v") && (r[7] == "intact" || r[7] == "altered")
	f, tracked := l.file(r[2] + "/" + r[3])
	if src, err := l.read(f.name); tracked && (err != nil || r[8] == "exported" && (!strings.HasPrefix(src, "module\n") || exposes(src))) {
		return "", fmt.Errorf("an exported artifact of %s can hold bodies: %v", f.name, err)
	}
	if !ok || !slices.Contains([]string{"now", "old"}, r[5]) || !slices.Contains([]string{"private", "exported"}, r[8]) {
		return "", fmt.Errorf("no such build or level")
	}
	if !tracked {
		_, err := os.Stat(filepath.Join(l.dir, "old", r[2], r[3]))
		return "no-source", err
	}
	var why []string
	if e.name != b.name {
		why = append(why, "other-environment")
	}
	if e.toolchain != r[6] {
		why = append(why, "other-toolchain")
	}
	changed := func(module, own string) (bool, error) {
		now, err := l.built(e, "now", module, own)
		if err != nil {
			return false, err
		}
		then, err := l.built(b, r[5], module, own)
		return now != then, err
	}
	if c, err := changed(f.module, f.name); err != nil {
		return "", err
	} else if c {
		why = append(why, "source-changed")
	} else {
		imports, err := l.closure(e, f.name)
		if err != nil {
			return "", err
		}
		for _, m := range imports {
			g, _ := l.file(m)
			c, err := changed(g.module, m)
			if err != nil {
				return "", err
			}
			if c {
				why = append(why, "import-changed")
				break
			}
		}
	}
	if r[7] != "intact" {
		why = append(why, "artifact-changed")
	}
	if len(why) == 0 {
		return "bound", nil
	}
	return strings.Join(why, ","), nil
}

// unexamined derives, for a set of records, every Lean file whose metadata cannot be used.
func (l *labels) unexamined(set string) []string {
	var out []string
	member := map[string]bool{}
	for _, e := range l.envs {
		for _, m := range e.members {
			member[m] = true
			reason := "no-metadata"
			if r := l.record(set, e.name, m); r != nil {
				reason = r[9]
			}
			if e.fails[m] {
				reason = "does-not-build"
			}
			if reason != "bound" {
				out = append(out, set+" "+e.name+" "+m+" "+reason)
			}
		}
	}
	for _, f := range l.files {
		if strings.HasSuffix(f.name, ".lean") && !member[f.name] {
			out = append(out, set+" - "+f.name+" no-environment")
		}
	}
	return out
}

func (l *labels) record(set, env, file string) []string {
	for _, r := range l.rows["records.tsv"] {
		if r[0] == set && r[1] == env && r[2]+"/"+r[3] == file {
			return r
		}
	}
	return nil
}

// holds says whether a part of a declaration itself holds a constant, not only a generated helper.
func (l *labels) holds(declaration, part, constant string) bool {
	return slices.ContainsFunc(l.rows["dependencies.tsv"], func(r []string) bool {
		return r[0] == declaration && r[1] == part && r[2] == constant && (r[3] == "spelled" || r[3] == "implicit")
	})
}

// outcome answers a question from the bound records of its set. A support that ends in :helper is a
// declaration whose generated constants alone hold the constant.
func (l *labels) outcome(set, env, constant, relation string) []string {
	e, _ := l.env(env)
	bound := func(file string) []string {
		if r := l.record(set, env, file); r != nil && r[9] == "bound" {
			return r
		}
		return nil
	}
	var supports, reasons []string
	switch relation {
	case "references":
		for _, u := range l.uses {
			if u.class == "reference" && u.constant == constant && bound(u.file) != nil {
				supports = append(supports, u.id)
			}
		}
	case "dependencies":
		for _, r := range l.rows["dependencies.tsv"] {
			d, _ := l.decl(r[0])
			b := bound(d.file)
			if s := r[0] + "/" + r[1]; r[2] == constant && r[3] != "unkept" && b != nil && (r[1] == "type" || b[8] == "private") {
				if !l.holds(r[0], r[1], constant) {
					s += ":helper"
				}
				if !slices.Contains(supports, s) {
					supports = append(supports, s)
				}
			}
		}
		for _, h := range l.rows["helpers.tsv"] {
			if h[0] == env && h[4] == constant && bound(h[1]+"/"+h[2]) != nil {
				supports = append(supports, h[3]+"/"+h[5])
			}
		}
		if slices.ContainsFunc(e.members, func(m string) bool { b := bound(m); return b != nil && b[8] == "exported" }) {
			reasons = append(reasons, "no-bodies")
		}
	}
	if !e.complete {
		reasons = append(reasons, "partial-inventory")
	}
	if slices.ContainsFunc(e.members, func(m string) bool { return bound(m) == nil }) {
		reasons = append(reasons, "unexamined")
	}
	state, examined := "found", "all"
	if len(supports) == 0 {
		state = "none-found"
	}
	if len(reasons) > 0 {
		examined = "part"
	}
	join := func(s []string) string {
		if len(s) == 0 {
			return "-"
		}
		return strings.Join(s, ",")
	}
	return []string{state, examined, join(reasons), join(supports)}
}

var generated = regexp.MustCompile(`^(/-!|--|/-) Generated by `)

func roleOf(path, src string) string {
	under := func(dirs ...string) bool {
		return slices.ContainsFunc(dirs, func(d string) bool { return strings.HasPrefix(path, d) })
	}
	switch {
	case !strings.HasSuffix(path, ".lean"):
		return "config"
	case under("eval/cheats/", "eval/mutants/cases/", "Demo/Refute."):
		return "cheat"
	case under("run/RunTest", "gate-test/", "tests/"):
		return "test"
	case generated.MatchString(src):
		return "generated"
	}
	return "source"
}

// visible says whether an environment holds a declaration, in its own files or in those it sees.
func (l *labels) visible(e environment, d declaration) bool {
	if slices.Contains(e.members, d.file) && !e.fails[d.file] {
		return true
	}
	return slices.ContainsFunc(e.sees, func(name string) bool {
		other, _ := l.env(name)
		return slices.Contains(other.members, d.file)
	})
}

// seen says whether a file and a declaration share an environment. A file that nothing builds is read
// by hand, and a declaration with no pinned file has nothing to compare.
func (l *labels) seen(file string, d declaration) bool {
	if _, pinned := l.file(d.file); !pinned || l.neverBuilds(file) || file == d.file {
		return true
	}
	return slices.ContainsFunc(l.envs, func(e environment) bool { return slices.Contains(e.members, file) && l.visible(e, d) })
}

var scope = regexp.MustCompile(`(?m)^(?:(?:@\[expose\] +)?(?:public +)?(namespace|section)(?: +([^\s]+))?|(end)\b.*)$`)

// checkDeclaration compares a name with its bytes, its command and the namespaces around it.
func checkDeclaration(d declaration, src string) error {
	kinds := lex(src)
	if d.name.at >= len(src) || !strings.HasPrefix(src[d.name.at:], d.name.text) || kinds[d.name.at] != code {
		return fmt.Errorf("its name is not at %d", d.name.at)
	}
	keyword, start, from := segment(src, kinds, d.name.at)
	if keyword != d.kind {
		return fmt.Errorf("a %s, labelled %s", keyword, d.kind)
	}
	var open []string
	for _, m := range scope.FindAllStringSubmatchIndex(src[:d.name.at], -1) {
		switch {
		case kinds[m[0]] != code:
		case m[6] >= 0:
			open = open[:len(open)-1]
		case src[m[2]:m[3]] == "section":
			open = append(open, "")
		default:
			open = append(open, plain(src[m[4]:m[5]])+".")
		}
	}
	namespace := strings.Join(open, "")
	got := namespace + plain(d.name.text)
	if first := strings.TrimSpace(src[start+len(keyword) : d.name.at]); first != "" { // a where helper
		outer := plain(strings.Fields(first)[0])
		got = namespace + outer + "." + plain(d.name.text)
	}
	f, _ := strings.CutSuffix(d.file[strings.Index(d.file, "/")+1:], ".lean")
	if strings.Contains(src[from:start], "private ") {
		module := strings.ReplaceAll(f, "/", ".")
		if i := strings.Index(d.qualified, ".0."); i > 0 && strings.HasSuffix("."+module, "."+strings.TrimPrefix(d.qualified[:i], "_private.")) {
			got = d.qualified[:i] + ".0." + got
		}
	}
	if got != d.qualified {
		return fmt.Errorf("it is %s, labelled %s", got, d.qualified)
	}
	return nil
}

var attribute = regexp.MustCompile(`\b(csimp|implemented_by|extern)\b`)

// checkSubstitutions finds every substituting attribute whose line names a constant with labelled uses,
// and reads its operands.
func (l *labels) checkSubstitutions() error {
	left := map[string]bool{}
	for _, f := range l.files {
		src, err := l.read(f.name)
		if err != nil {
			return err
		}
		kinds := lex(src)
		for _, m := range attribute.FindAllStringIndex(src, -1) {
			line, _, _ := strings.Cut(src[m[1]:], "\n")
			watched := slices.ContainsFunc(l.uses, func(u use) bool {
				d, ok := l.decl(u.constant)
				return ok && u.class == "reference" && regexp.MustCompile(`\b`+base(d.qualified)+`\b`).MatchString(line)
			})
			if kinds[m[0]] == code && watched {
				left[fmt.Sprintf("%s %d:%s", f.name, m[0], src[m[0]:m[1]])] = true
			}
		}
	}
	for _, r := range l.rows["substitutions.tsv"] {
		file := r[1] + "/" + r[2]
		if at := file + " " + r[3]; !left[at] {
			return fmt.Errorf("%s: no attribute at %s", r[0], at)
		} else {
			delete(left, at)
		}
		attr, err := parseToken(r[3])
		if err != nil {
			return err
		}
		src, err := l.read(file)
		if err != nil {
			return err
		}
		from, _ := l.decl(r[5])
		to, ok := l.decl(r[6])
		next, _ := l.decl(r[7])
		want := `\] theorem ` + regexp.QuoteMeta(next.name.text) + ` : @?(\S+\.)?` + base(from.qualified) + ` = @?(\S+\.)?` + base(to.qualified) + `\s`
		if r[4] == "implemented_by" {
			next = from
			want = ` (\S+\.)?` + base(to.qualified) + `\]( |\n)def ` + regexp.QuoteMeta(from.name.text) + `\s`
		}
		if !ok || r[4] != attr.text || next.file != file || !regexp.MustCompile("^"+want).MatchString(src[attr.at+len(attr.text):]) {
			return fmt.Errorf("%s: the source at %s does not put %s for %s", r[0], r[3], r[6], r[5])
		}
	}
	for at := range left {
		return fmt.Errorf("no substitution for %s", at)
	}
	return nil
}

func base(qualified string) string {
	return regexp.QuoteMeta(qualified[strings.LastIndex(qualified, ".")+1:])
}

// replacement gives the substitution that reaches a declaration: one of an imported module, or one
// written before it in its own file.
func (l *labels) replacement(e environment, d declaration, constant string) ([]string, error) {
	imports, err := l.closure(e, d.file)
	if err != nil {
		return nil, err
	}
	if slices.ContainsFunc(l.rows["substitutions.tsv"], func(r []string) bool { return r[4] == "implemented_by" && r[5] == d.id }) {
		return nil, nil // its own body is never compiled
	}
	for _, r := range l.rows["substitutions.tsv"] {
		at, err := parseToken(r[3])
		if err != nil {
			return nil, err
		}
		file := r[1] + "/" + r[2]
		if r[5] == constant && (slices.Contains(imports, file) || file == d.file && at.at < d.name.at) {
			return r, nil
		}
	}
	return nil, nil
}

// checkCompiled derives what compiled code calls in place of a constant. Every definition that holds a
// replaced constant needs a row. A row for a constant that nothing replaces is there for contrast.
func (l *labels) checkCompiled() error {
	rows := map[string]bool{}
	for _, r := range l.rows["compiled.tsv"] {
		e, ok := l.env(r[0])
		d, known := l.decl(r[1])
		if !ok || !known || d.kind != "def" || !slices.Contains(e.members, d.file) || !l.holds(r[1], "value", r[2]) {
			return fmt.Errorf("compiled.tsv: %q", r)
		}
		s, err := l.replacement(e, d, r[2])
		if err != nil {
			return err
		}
		runs, via := r[2], "-"
		if s != nil {
			runs, via = s[6], s[0]
		}
		if runs != r[3] || via != r[4] {
			return fmt.Errorf("%s in %s runs %s through %s, labelled %s through %s", r[1], r[0], runs, via, r[3], r[4])
		}
		rows[r[0]+" "+r[1]+" "+r[2]] = true
	}
	for _, e := range l.envs {
		for _, r := range l.rows["dependencies.tsv"] {
			d, _ := l.decl(r[0])
			if r[1] != "value" || d.kind != "def" || !slices.Contains(e.members, d.file) {
				continue
			}
			s, err := l.replacement(e, d, r[2])
			if err != nil {
				return err
			}
			if s != nil && !rows[e.name+" "+r[0]+" "+r[2]] {
				return fmt.Errorf("%s in %s has no compiled.tsv row", r[0], e.name)
			}
		}
	}
	return nil
}
