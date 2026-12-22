package leanimport

import (
	"encoding/json"
	"fmt"
	"path"
	"slices"
	"strings"
)

// block is one [[lean_lib]] or [[lean_exe]] of a lakefile.toml: its values as written, with the
// byte of each. The pinned files write each value on one line.
type block struct {
	kind   string
	values map[string]token
}

func blocks(src string) []block {
	var out []block
	in, offset := false, 0
	for line := range strings.Lines(src) {
		text := strings.TrimSuffix(line, "\n")
		if strings.HasPrefix(text, "[") {
			kind, ok := strings.CutPrefix(text, "[[lean_")
			if in = ok; in {
				out = append(out, block{strings.TrimSuffix(kind, "]]"), map[string]token{}})
			}
		} else if key, value, ok := strings.Cut(text, " = "); ok && in {
			out[len(out)-1].values[key] = token{offset + len(key) + 3, value}
		}
		offset += len(line)
	}
	return out
}

func (t target) keys() []string {
	if t.kind == "exe" {
		return []string{"name", "srcDir", "root", "globs"}
	}
	return []string{"name", "srcDir", "roots", "globs"}
}

// list reads a TOML string or a list of strings.
func list(t token) []string {
	var one string
	var many []string
	if json.Unmarshal([]byte(t.text), &one) == nil {
		return []string{one}
	}
	if err := json.Unmarshal([]byte(t.text), &many); err != nil {
		return nil
	}
	return many
}

func (t target) name() string { return strings.Trim(t.tokens[0].text, `"`) }

func (t target) roots() []string {
	if t.tokens[2].present() {
		return list(t.tokens[2])
	}
	return []string{t.name()}
}

func isPrefix(root, module []string) bool {
	return len(root) <= len(module) && slices.Equal(root, module[:len(root)])
}

// globHolds follows Lake's Glob.matches: "A" is one module, "A.+" its submodules and "A.*" both.
func globHolds(glob string, module []string) bool {
	if base, ok := strings.CutSuffix(glob, ".+"); ok {
		root := components(base)
		return isPrefix(root, module) && len(root) < len(module)
	}
	if base, ok := strings.CutSuffix(glob, ".*"); ok {
		return isPrefix(components(base), module)
	}
	return slices.Equal(components(glob), module)
}

// holds follows Lake's LeanLibConfig.isBuildableModule for a library. An executable holds its root.
func (t target) holds(module []string) bool {
	if t.kind == "exe" {
		return slices.Equal(components(t.roots()[0]), module)
	}
	globs := t.roots()
	if t.tokens[3].present() {
		globs = list(t.tokens[3])
	}
	matches := func(m []string) bool {
		return slices.ContainsFunc(globs, func(g string) bool { return globHolds(g, m) })
	}
	return matches(module) || slices.ContainsFunc(t.roots(), func(r string) bool {
		root := components(r)
		return isPrefix(root, module) && matches(root)
	})
}

// source is the folder, as repository/path, below which the target finds its modules.
func (t target) source(p pkg) string {
	src := ""
	if t.tokens[1].present() {
		src = list(t.tokens[1])[0]
	}
	return path.Join(p.repo, p.dir, src)
}

func (l *labels) targetsOf(p pkg) []target {
	var out []target
	for _, t := range l.targets {
		if p.mapping != "unexamined" && t.config == path.Join(p.repo, p.dir, p.config) {
			out = append(out, t)
		}
	}
	return out
}

func row(cells ...string) string { return strings.Join(cells, "\t") }

func splitName(name string) string { return strings.Replace(name, "/", "\t", 1) }

// deriveModules names each file from its path and each target that maps it.
func (l *labels) deriveModules() []string {
	var out []string
	for _, c := range l.contexts {
		for _, p := range c.packages {
			for _, t := range l.targetsOf(p) {
				for _, f := range l.files {
					rel, ok := strings.CutPrefix(f.name, t.source(p)+"/")
					module := strings.Split(strings.TrimSuffix(rel, ".lean"), "/")
					if ok && t.holds(module) {
						out = append(out, row(c.name, t.id, splitName(f.name), strings.Join(module, "|")))
					}
				}
			}
		}
	}
	return out
}

// toolchain holds the module roots that Lean 4.37.1 ships in lib/lean and a library may import.
var toolchain = []string{"Init", "Lake", "Lean", "Std"}

func pathComponent(s string) bool {
	return s != "" && s != "." && s != ".." && !strings.ContainsAny(s, `/\`)
}

func unsupported(module []string) bool {
	return slices.ContainsFunc(module, func(s string) bool { return !pathComponent(s) })
}

func (l *labels) resolve(c context, o occurrence) (answers []string, outcome string) {
	var files, reasons, exes []string
	add := func(to *[]string, s string) {
		if !slices.Contains(*to, s) {
			*to = append(*to, s)
		}
	}
	mapped, complete := false, c.inventory == "complete"
	if unsupported(o.module) {
		return nil, row(c.name, o.id, "unresolved", "no", "unsupported-component")
	}
	for _, p := range c.packages {
		complete = complete && p.mapping == "toml"
		for _, t := range l.targetsOf(p) {
			if !t.holds(o.module) {
				continue
			}
			if t.kind == "exe" {
				add(&exes, "executable-root:"+t.id)
				continue
			}
			mapped = true
			name := t.source(p) + "/" + strings.Join(o.module, "/") + ".lean"
			switch {
			case slices.ContainsFunc(l.files, func(f file) bool { return f.name == name }):
				add(&files, name)
				answers = append(answers, row(c.name, o.id, t.id, splitName(name)))
			case c.inventory == "complete":
				add(&reasons, "no-file:"+name)
			default:
				add(&reasons, "not-pinned:"+name)
			}
		}
	}
	switch {
	case mapped:
	case exes != nil:
		reasons = exes
	case slices.Contains(toolchain, o.module[0]):
		reasons = []string{"toolchain"}
	default:
		reasons = []string{"no-target"}
	}
	outcome, unique := "conflict", "no"
	switch len(files) {
	case 0:
		outcome = "unresolved"
	case 1:
		outcome = "one"
		if reasons == nil && complete {
			unique = "yes"
		}
	}
	why := "-"
	if reasons != nil {
		why = strings.Join(reasons, ",")
	}
	return answers, row(c.name, o.id, outcome, unique, why)
}

type manifest struct {
	Name     string
	Packages []struct{ Type, Name, Dir, Rev, ConfigFile string }
}

// checkPackages compares the packages of a context with its manifest. commits gives the pinned
// commit of each fetched repository.
func (l *labels) checkPackages(c context, commits map[string]string) error {
	data, err := l.read(path.Join(c.repo, c.dir, "lake-manifest.json"))
	if err != nil {
		return err
	}
	var m manifest
	if err := json.Unmarshal([]byte(data), &m); err != nil {
		return err
	}
	bare := func(s string) string { return strings.Trim(s, "«»") }
	if len(c.packages) != len(m.Packages)+1 || c.packages[0].name != bare(m.Name) || c.packages[0].dir != c.dir || c.packages[0].repo != c.repo {
		return fmt.Errorf("%s: the packages are not the root and the manifest's", c.name)
	}
	for i, want := range m.Packages {
		p := c.packages[i+1]
		if p.name != bare(want.Name) || p.config != want.ConfigFile {
			return fmt.Errorf("%s: package %d is %s with %s in the manifest", c.name, i+1, want.Name, want.ConfigFile)
		}
		isCode := strings.HasSuffix(p.config, ".lean")
		switch {
		case p.mapping == "unexamined":
			if p.repo != "-" || p.dir != "-" {
				return fmt.Errorf("%s: %s is unexamined and has a folder", c.name, p.name)
			}
		case p.mapping != map[bool]string{true: "code", false: "toml"}[isCode]:
			return fmt.Errorf("%s: %s has mapping %s for %s", c.name, p.name, p.mapping, p.config)
		case want.Type == "path" && path.Join(p.repo, p.dir) != path.Join(c.repo, c.dir, want.Dir):
			return fmt.Errorf("%s: %s is at %s in the manifest", c.name, p.name, want.Dir)
		case want.Type == "git" && commits[p.repo] != want.Rev:
			return fmt.Errorf("%s: %s is pinned at %s, and the manifest has %s", c.name, p.name, commits[p.repo], want.Rev)
		}
	}
	return nil
}
