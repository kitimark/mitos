package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/parser"
	"go/token"
	"io"
	"maps"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"unicode/utf8"
)

// This file compares a saved scan of whole repositories with the oracles: what each of four extractors
// read in every file, which files they read and in which role, and the answers about dependencies.
// It shares no code with Mitos and takes only the pins and the clones as given. README.md, "Whole
// repositories", is the contract.

const pinsUsage = `usage: eval/oracle/refresh.sh --pins <repos.tsv> <clones> <snapshot.jsonl> [<response.json>...]
  Compares a scan with the oracles on every file of the pinned repositories, and each response of
  mitos providers, consumers, explain or graph --json on that scan with a join of what the oracles read.
  Exit 0 when nothing differs, 1 when something does, 2 for anything else.`

// maxBlob is the largest file that a scan reads.
const maxBlob = 1 << 20

// anywhere is the position of a reading whose oracle gives none.
const anywhere = -1

// occurrence is one observation of one file. text holds the fields as expected.tsv spells them.
type occurrence struct {
	repo, path, typ string
	at              int
	text            string
}

func (o occurrence) String() string {
	at := ""
	if o.at != anywhere {
		at = fmt.Sprintf(" byte %d", o.at)
	}
	return fmt.Sprintf("%s:%s%s %s %q", o.repo, o.path, at, o.typ, o.text)
}

// key is the name that a dependency goes by: the value of the first field that is not an alias.
func (o occurrence) key() string {
	for cell := range strings.SplitSeq(o.text, "\t") {
		if name, value, _ := strings.Cut(cell, "="); name != "alias" {
			return value
		}
	}
	return ""
}

func fieldText(fields []Field) string {
	var cells []string
	for _, f := range fields {
		cells = append(cells, f.Name+"="+f.Text)
	}
	return strings.Join(cells, "\t")
}

// pinnedFile is a file as one extractor should see it: its end is a role when it is read, and
// otherwise "excluded <why>" or "skipped <why>".
type pinnedFile struct{ extractor, repo, path string }

type pinned struct {
	files map[pinnedFile]string
	found []occurrence
	// partial has the files whose syntax the oracle's release refuses. It reads what it can of them.
	partial []string
}

// ---- The file policy, from the table in run/README.md

var testFolders = []string{"test", "tests", "testing", "testutil", "testutils", "mock", "mocks", "fake", "fakes"}

func goFileEnd(file string) string {
	folders := strings.Split(file, "/")
	name := folders[len(folders)-1]
	folders = folders[:len(folders)-1]
	in := func(names ...string) bool {
		return slices.ContainsFunc(folders, func(f string) bool { return slices.Contains(names, f) })
	}
	hidden := func(s string) bool { return strings.HasPrefix(s, "_") || strings.HasPrefix(s, ".") }
	switch {
	case in("vendor"):
		return "excluded vendored"
	case in("testdata"):
		return "excluded testdata"
	case hidden(name) || slices.ContainsFunc(folders, hidden):
		return "excluded ignored"
	case strings.HasSuffix(name, "_test.go"):
		return "test"
	case in("example", "examples"):
		return "example"
	case in(testFolders...):
		return "test"
	case strings.HasSuffix(name, ".pb.go"), strings.HasSuffix(name, ".pb.gw.go"),
		strings.HasPrefix(name, "zz_generated.") && strings.HasSuffix(name, ".go"):
		return "generated"
	}
	return "source"
}

// askedOf gives each extractor that is asked about the path, with the end that the path alone decides.
func askedOf(file string) map[string]string {
	folder, name := path.Split(file)
	switch {
	case name == "go.mod":
		return map[string]string{"GoMod": "source"}
	case strings.HasSuffix(name, ".go"):
		return map[string]string{"GoImport": goFileEnd(file), "GoEnv": goFileEnd(file)}
	case folder == ".github/workflows/" && (strings.HasSuffix(name, ".yml") || strings.HasSuffix(name, ".yaml")) &&
		name != ".yml" && name != ".yaml":
		return map[string]string{"GhaUses": "source"}
	}
	return nil
}

// ---- The pinned files

type repoPin struct{ name, url, commit string }

func readRepos(file string) ([]repoPin, error) {
	text, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	var repos []repoPin
	for line := range strings.Lines(string(text)) {
		cells := strings.Split(strings.TrimSuffix(line, "\n"), "\t")
		if strings.HasPrefix(line, "#") {
			continue
		}
		if len(cells) != 4 {
			return nil, fmt.Errorf("%s: %q is not a row of 4 cells", file, line)
		}
		repos = append(repos, repoPin{cells[0], cells[1], cells[2]})
	}
	if len(repos) == 0 {
		return nil, fmt.Errorf("%s names no repository", file)
	}
	return repos, nil
}

// reviewedTests reads the files that a person listed as test code, by URL, path and blob.
func reviewedTests(file string) (map[[3]string]bool, error) {
	text, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	rows := map[[3]string]bool{}
	for line := range strings.Lines(string(text)) {
		if cells := strings.Split(line, "\t"); len(cells) == 5 && !strings.HasPrefix(line, "#") {
			rows[[3]string{cells[0], cells[2], cells[3]}] = true
		}
	}
	return rows, nil
}

type treeEntry struct {
	mode, blob, path string
	text             []byte
}

// readTree gives each file of a commit that wanted holds of, with its bytes unless it is no regular file.
func readTree(clone, commit string, wanted func(string) bool) ([]treeEntry, error) {
	git := func(args ...string) *exec.Cmd { return exec.Command("git", append([]string{"-C", clone}, args...)...) }
	list, err := git("ls-tree", "-r", "-z", "--full-tree", commit).Output()
	if err != nil {
		return nil, fmt.Errorf("%s: git ls-tree %s: %w", clone, commit, err)
	}
	var entries []treeEntry
	var ask bytes.Buffer
	for row := range strings.SplitSeq(strings.TrimSuffix(string(list), "\x00"), "\x00") {
		meta, file, _ := strings.Cut(row, "\t")
		cells := strings.Fields(meta)
		if len(cells) != 3 {
			return nil, fmt.Errorf("%s: git ls-tree printed %q", clone, row)
		}
		if !wanted(file) {
			continue
		}
		entries = append(entries, treeEntry{mode: cells[0], blob: cells[2], path: file})
		if strings.HasPrefix(cells[0], "100") {
			fmt.Fprintln(&ask, cells[2])
		}
	}
	cat := git("cat-file", "--batch")
	cat.Stdin = &ask
	out, err := cat.StdoutPipe()
	if err != nil {
		return nil, err
	}
	if err := cat.Start(); err != nil {
		return nil, err
	}
	blobs := bufio.NewReader(out)
	for i, e := range entries {
		if !strings.HasPrefix(e.mode, "100") {
			continue
		}
		var oid, kind string
		var size int
		if _, err := fmt.Fscanf(blobs, "%s %s %d\n", &oid, &kind, &size); err != nil || oid != e.blob || kind != "blob" {
			return nil, fmt.Errorf("%s: git cat-file gave no blob %s", clone, e.blob)
		}
		text := make([]byte, size+1)
		if _, err := io.ReadFull(blobs, text); err != nil {
			return nil, err
		}
		entries[i].text = text[:size]
	}
	return entries, cat.Wait()
}

// endOf is how the file ends for an extractor that the path alone would let read it.
func endOf(e treeEntry, byPath string) string {
	switch {
	case strings.HasPrefix(byPath, "excluded "):
		return byPath
	case e.mode == "120000":
		return "skipped link"
	case e.mode == "160000":
		return "skipped submodule"
	case len(e.text) > maxBlob:
		return "skipped too_large"
	case !utf8.Valid(e.text):
		return "skipped not_utf8"
	}
	return byPath
}

// goOccurrences reads one Go file for both Go extractors. partial says that go/parser refused a part.
func goOccurrences(repo, file string, text []byte) (found []occurrence, partial bool, err error) {
	files := token.NewFileSet()
	f, refused := parser.ParseFile(files, "case", text, 0)
	if f == nil {
		return nil, true, nil
	}
	imports, importsAt, err := importsIn(f)
	if err != nil {
		return nil, false, err
	}
	reads, readsAt, err := envReadsIn(f)
	if err != nil {
		return nil, false, err
	}
	at := append(importsAt, readsAt...)
	for i, o := range append(imports, reads...) {
		// The site is the text between the quotes. No position is moved by a //line comment.
		found = append(found, occurrence{repo, file, o.Type, files.PositionFor(at[i], false).Offset + 1, fieldText(o.Fields)})
	}
	return found, refused != nil, nil
}

// goModOccurrences asks the go command, which gives no positions.
func goModOccurrences(repo, file string, text []byte) ([]occurrence, error) {
	dir, err := os.MkdirTemp("", "oracle-gomod-")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(dir)
	name := filepath.Join(dir, "go.mod")
	if err := os.WriteFile(name, text, 0o644); err != nil {
		return nil, err
	}
	out, err := exec.Command("go", "mod", "edit", "-json", name).Output()
	if err != nil {
		return nil, fmt.Errorf("%s:%s: go mod edit -json: %w", repo, file, err)
	}
	type module struct{ Path, Version string }
	var m struct {
		Module  *module
		Require []module
		Replace []struct{ Old, New module }
	}
	if err := json.Unmarshal(out, &m); err != nil {
		return nil, err
	}
	var found []occurrence
	add := func(typ string, fields ...Field) {
		found = append(found, occurrence{repo, file, typ, anywhere, fieldText(fields)})
	}
	if m.Module != nil {
		add("go.module", Field{"module", m.Module.Path})
	}
	for _, r := range m.Require {
		add("go.requirement", Field{"module", r.Path}, Field{"version", r.Version})
	}
	for _, r := range m.Replace {
		add("go.replace", Field{"module", r.Old.Path}, Field{"target", r.New.Path})
	}
	return found, nil
}

func workflowOccurrences(repo string, entries []treeEntry) ([]occurrence, error) {
	if len(entries) == 0 {
		return nil, nil
	}
	dir, err := os.MkdirTemp("", "oracle-gha-")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(dir)
	var files []string
	for i, e := range entries {
		files = append(files, filepath.Join(dir, strconv.Itoa(i)))
		if err := os.WriteFile(files[i], e.text, 0o644); err != nil {
			return nil, err
		}
	}
	readings, err := ghaUses(files)
	if err != nil {
		return nil, err
	}
	var found []occurrence
	for i, r := range readings {
		if r.err != nil {
			return nil, fmt.Errorf("%s:%s: %w", repo, entries[i].path, r.err)
		}
		for _, o := range r.observations {
			found = append(found, occurrence{repo, entries[i].path, o.Type, anywhere, fieldText(o.Fields)})
		}
	}
	return found, nil
}

// readPins reads every file of the pins that one of the four extractors is asked about. reviewed is the
// table of the files that a person listed as test code.
func readPins(repos []repoPin, clones, reviewed string) (*pinned, error) {
	tests, err := reviewedTests(reviewed)
	if err != nil {
		return nil, err
	}
	p := &pinned{files: map[pinnedFile]string{}}
	for _, r := range repos {
		entries, err := readTree(filepath.Join(clones, r.name+".git"), r.commit, func(f string) bool { return askedOf(f) != nil })
		if err != nil {
			return nil, err
		}
		var workflows []treeEntry
		var wait sync.WaitGroup
		var lock sync.Mutex
		var failed []error
		slots := make(chan struct{}, runtime.NumCPU())
		for _, e := range entries {
			read := map[string]bool{}
			for extractor, byPath := range askedOf(e.path) {
				end := endOf(e, byPath)
				if tests[[3]string{r.url, e.path, e.blob}] && !strings.Contains(end, " ") {
					end = "test"
				}
				p.files[pinnedFile{extractor, r.name, e.path}] = end
				read[extractor] = !strings.Contains(end, " ")
			}
			if read["GhaUses"] {
				workflows = append(workflows, e)
			}
			if !read["GoImport"] && !read["GoMod"] {
				continue
			}
			slots <- struct{}{}
			wait.Add(1)
			go func() {
				defer func() { <-slots; wait.Done() }()
				var found []occurrence
				var partial bool
				var err error
				if read["GoMod"] {
					found, err = goModOccurrences(r.name, e.path, e.text)
				} else {
					found, partial, err = goOccurrences(r.name, e.path, e.text)
				}
				lock.Lock()
				defer lock.Unlock()
				p.found = append(p.found, found...)
				failed = append(failed, err)
				if partial {
					p.partial = append(p.partial, r.name+":"+e.path)
				}
			}()
		}
		wait.Wait()
		if err := errors.Join(failed...); err != nil {
			return nil, err
		}
		found, err := workflowOccurrences(r.name, workflows)
		if err != nil {
			return nil, err
		}
		p.found = append(p.found, found...)
	}
	slices.Sort(p.partial)
	return p, nil
}

// ---- The snapshot

var compared = []string{"GoMod", "GoImport", "GoEnv", "GhaUses"}

// siteOf names the field whose first byte is the position of an observation, where the oracle has one.
var siteOf = map[string]string{"go.import": "package", "go.env-read": "key"}

type savedField struct {
	Name  string
	Start int
	Text  string
}

func saved(repo, file, typ string, fields []savedField) occurrence {
	o := occurrence{repo: repo, path: file, typ: typ, at: anywhere}
	var texts []Field
	for _, f := range fields {
		texts = append(texts, Field{f.Name, f.Text})
		if siteOf[typ] == f.Name {
			o.at = f.Start
		}
	}
	o.text = fieldText(texts)
	return o
}

func readScan(file string, repos []repoPin) (*pinned, error) {
	in, err := os.Open(file)
	if err != nil {
		return nil, err
	}
	defer in.Close()
	lines := json.NewDecoder(bufio.NewReaderSize(in, 1<<20))
	var manifest struct {
		Version int
		Repos   []struct{ Name, Url, Commit string }
	}
	if err := lines.Decode(&manifest); err != nil {
		return nil, fmt.Errorf("%s: %w", file, err)
	}
	if manifest.Version != 6 {
		return nil, fmt.Errorf("%s: this reads snapshots of version 6, and this one has version %d", file, manifest.Version)
	}
	var pins []repoPin
	for _, r := range manifest.Repos {
		pins = append(pins, repoPin{r.Name, r.Url, r.Commit})
	}
	if !slices.Equal(pins, repos) {
		return nil, fmt.Errorf("%s: the snapshot is of other pins", file)
	}
	p := &pinned{files: map[pinnedFile]string{}}
	for {
		var f struct {
			Extractor, Repo, Path, Role, End string
			Why                              json.RawMessage
			Found                            []struct {
				Type   string
				Fields []savedField
			}
		}
		if err := lines.Decode(&f); err == io.EOF {
			return p, nil
		} else if err != nil {
			return nil, fmt.Errorf("%s: %w", file, err)
		}
		if !slices.Contains(compared, f.Extractor) {
			continue
		}
		end := f.Role
		if f.End != "read" {
			end = f.End + " " + strings.Trim(string(f.Why), `"`)
		}
		p.files[pinnedFile{f.Extractor, f.Repo, f.Path}] = end
		for _, o := range f.Found {
			p.found = append(p.found, saved(f.Repo, f.Path, o.Type, o.Fields))
		}
	}
}

// ---- The comparison

type report struct {
	out         io.Writer
	differences int
}

const shown = 20

// differ prints what only one side has. Both are multisets.
func differ[T comparable](r *report, what string, oracle, mitos map[T]int) {
	n := 0
	say := func(line string) {
		if n++; n <= shown {
			fmt.Fprintf(r.out, "  %s\n", line)
		}
	}
	var lines []string
	for k, a := range oracle {
		if b := mitos[k]; a > b {
			lines = append(lines, fmt.Sprintf("only the oracle, %d time(s): %v", a-b, k))
		}
	}
	for k, b := range mitos {
		if a := oracle[k]; b > a {
			lines = append(lines, fmt.Sprintf("only Mitos, %d time(s): %v", b-a, k))
		}
	}
	slices.Sort(lines)
	fmt.Fprintf(r.out, "%s: %d by the oracle, %d by Mitos, %d different\n", what, total(oracle), total(mitos), len(lines))
	for _, l := range lines {
		say(l)
	}
	if n > shown {
		fmt.Fprintf(r.out, "  and %d more\n", n-shown)
	}
	r.differences += n
}

func total[T comparable](counts map[T]int) (n int) {
	for _, c := range counts {
		n += c
	}
	return n
}

func count[T comparable](xs []T) map[T]int {
	counts := map[T]int{}
	for _, x := range xs {
		counts[x]++
	}
	return counts
}

type fileEnd struct {
	pinnedFile
	end string
}

func compareScans(r *report, oracle, mitos *pinned) {
	ends := func(p *pinned, extractor string) map[fileEnd]int {
		counts := map[fileEnd]int{}
		for f, end := range p.files {
			if f.extractor == extractor {
				counts[fileEnd{f, end}]++
			}
		}
		return counts
	}
	for _, x := range compared {
		differ(r, "files of "+x+", with the role or why it was not read", ends(oracle, x), ends(mitos, x))
	}
	byType := func(p *pinned) map[string][]occurrence {
		types := map[string][]occurrence{}
		for _, o := range p.found {
			types[o.typ] = append(types[o.typ], o)
		}
		return types
	}
	a, b := byType(oracle), byType(mitos)
	for _, t := range slices.Sorted(maps.Keys(union(a, b))) {
		differ(r, t, count(a[t]), count(b[t]))
	}
	for _, f := range oracle.partial {
		fmt.Fprintf(r.out, "read in part, since %s refuses its syntax: %s\n", runtime.Version(), f)
	}
}

func union[V any](a, b map[string]V) map[string]bool {
	keys := map[string]bool{}
	for k := range a {
		keys[k] = true
	}
	for k := range b {
		keys[k] = true
	}
	return keys
}

// ---- The answers

// references has the types that a dependency query asks about, with the kind of their keys. A
// requirement and an import are answered by a declaration of their key, and the others by nothing.
var references = map[string]string{
	"go.requirement": "go-module", "go.import": "go-package", "go.env-read": "env", "gha.uses": "gha-uses",
}

var answerable = map[string]string{"go.requirement": "go.require", "go.import": "go.import-root"}

func scopeOf(typ, role string) string {
	switch {
	case role == "test":
		return "test"
	case role == "example":
		return "dev"
	case typ == "gha.uses":
		return "build"
	}
	return "runtime"
}

var extractorOf = map[string]string{
	"go.module": "GoMod", "go.requirement": "GoMod", "go.replace": "GoMod", "go.import": "GoImport",
	"go.env-read": "GoEnv", "gha.uses": "GhaUses",
}

// link is one answer of one reference. Without a provider it says that the reference has no answer.
type link struct {
	reference, provider occurrence
	scope, rule, status string
}

type responseJSON struct {
	Version int
	Result  *struct {
		Request struct {
			Query struct {
				Kind               string
				IdentKind          *string `json:"ident_kind"`
				Key                string
				Consumer, Provider string
			}
			Scopes []string
		}
		Answer struct {
			Providers []int
			Findings  []struct {
				Subject int
				Answers []struct {
					Value     struct{ Id int }
					Witnesses []struct {
						Key struct {
							Rule    string
							Support []int
						}
						Status string
					}
				}
				Reasons []struct{ Kind, Rule string }
			}
			Unlisted int
			Edges    []struct {
				Consumer, Provider, Scope string
				Ident                     struct{ Kind, Key string }
			}
		}
		Evidence []struct {
			Id               int
			Repo, Path, Type string
			Scope            string
			Fields           []savedField
		}
	}
}

type edge struct{ consumer, provider, kind, key, scope string }

// compareResponse checks one response against a join of what the oracles read.
func compareResponse(r *report, oracle *pinned, file string) error {
	text, err := os.ReadFile(file)
	if err != nil {
		return err
	}
	var response responseJSON
	if err := json.Unmarshal(text, &response); err != nil {
		return fmt.Errorf("%s: %w", file, err)
	}
	if response.Version != 1 || response.Result == nil {
		return fmt.Errorf("%s: this is no result of version 1", file)
	}
	for f, end := range oracle.files {
		if f.extractor == "GoMod" && strings.Contains(end, " ") {
			return fmt.Errorf("%s: %s:%s is not read, and this program does not say which answers that leaves open", file, f.repo, f.path)
		}
	}
	answer, query := response.Result.Answer, response.Result.Request.Query

	declared := map[string][]occurrence{}
	for _, o := range oracle.found {
		if o.typ == "go.module" {
			declared[o.key()] = append(declared[o.key()], o)
		}
	}
	named := func(o occurrence, kind string) bool {
		return o.key() == query.Key && (query.IdentKind == nil || *query.IdentKind == kind)
	}
	about := func(o occurrence) bool {
		switch query.Kind {
		case "consumers":
			return named(o, "go-module")
		case "explain":
			return o.repo == query.Provider
		}
		return true
	}

	var wantProviders []occurrence
	for _, ds := range declared {
		for _, d := range ds {
			if about(d) {
				wantProviders = append(wantProviders, d)
			}
		}
	}
	var wantLinks []link
	var wantEdges []edge
	wantUnlisted := 0
	for _, o := range oracle.found {
		kind, asked := references[o.typ]
		if !asked {
			continue
		}
		scope := scopeOf(o.typ, oracle.files[pinnedFile{extractorOf[o.typ], o.repo, o.path}])
		if !slices.Contains(response.Result.Request.Scopes, scope) {
			continue
		}
		rule := answerable[o.typ]
		var providers []occurrence
		if rule != "" {
			providers = declared[o.key()]
		}
		leads := slices.ContainsFunc(providers, about)
		var listed, counted bool
		switch query.Kind {
		case "graph":
			listed = true
		case "providers":
			listed, counted = leads, true
		case "consumers":
			listed = leads || len(providers) == 0 && named(o, kind)
		case "explain":
			listed, counted = leads && o.repo == query.Consumer, o.repo == query.Consumer
		default:
			return fmt.Errorf("%s: a query %q is not compared here", file, query.Kind)
		}
		if counted && len(providers) == 0 {
			wantUnlisted++
		}
		if !listed {
			continue
		}
		if len(providers) == 0 {
			wantLinks = append(wantLinks, link{reference: o, scope: scope, rule: rule})
		}
		status := "confirmed"
		if len(providers) > 1 {
			status = "inferred"
		}
		for _, d := range providers {
			wantLinks = append(wantLinks, link{o, d, scope, rule, status})
			wantEdges = append(wantEdges, edge{o.repo, d.repo, kind, o.key(), scope})
		}
	}

	type placed struct {
		occurrence
		scope string
	}
	evidence := map[int]placed{}
	for _, e := range response.Result.Evidence {
		evidence[e.Id] = placed{saved(e.Repo, e.Path, e.Type, e.Fields), e.Scope}
	}
	var providers []occurrence
	for _, id := range answer.Providers {
		providers = append(providers, evidence[id].occurrence)
	}
	var links []link
	for _, f := range answer.Findings {
		s := evidence[f.Subject]
		for _, reason := range f.Reasons {
			links = append(links, link{reference: s.occurrence, scope: s.scope, rule: reason.Rule})
		}
		for _, a := range f.Answers {
			for _, w := range a.Witnesses {
				l := link{s.occurrence, evidence[a.Value.Id].occurrence, s.scope, w.Key.Rule, w.Status}
				if !slices.Equal(w.Key.Support, []int{f.Subject, a.Value.Id}) {
					l.status += " by another support"
				}
				links = append(links, l)
			}
		}
	}

	name := query.Kind
	switch query.Kind {
	case "consumers":
		name += " " + query.Key
	case "explain":
		name += " " + query.Consumer + " " + query.Provider
	}
	differ(r, name+", declarations", count(wantProviders), count(providers))
	differ(r, name+", answers and references without one", count(wantLinks), count(links))
	differ(r, name+", references only counted", map[string]int{"": wantUnlisted}, map[string]int{"": answer.Unlisted})
	if query.Kind == "graph" {
		var edges []edge
		for _, e := range answer.Edges {
			edges = append(edges, edge{e.Consumer, e.Provider, e.Ident.Kind, e.Ident.Key, e.Scope})
		}
		differ(r, name+", edges", count(wantEdges), count(edges))
		pairs := map[[2]string]bool{}
		for _, e := range wantEdges {
			pairs[[2]string{e.consumer, e.provider}] = true
		}
		unused := 0
		used := map[occurrence]bool{}
		for _, l := range wantLinks {
			used[l.provider] = true
		}
		for _, d := range wantProviders {
			if !used[d] {
				unused++
			}
		}
		fmt.Fprintf(r.out, "graph: %d pairs of repositories, %d of one repository with itself, %d declarations that nothing uses\n",
			len(pairs), len(slices.DeleteFunc(slices.Collect(maps.Keys(pairs)), func(p [2]string) bool { return p[0] != p[1] })), unused)
	}
	return nil
}

// comparePins runs the whole comparison and says whether something differed.
func comparePins(out io.Writer, reviewed string, args []string) (bool, error) {
	if len(args) < 3 {
		return false, errors.New(pinsUsage)
	}
	repos, err := readRepos(args[0])
	if err != nil {
		return false, err
	}
	mitos, err := readScan(args[2], repos)
	if err != nil {
		return false, err
	}
	oracle, err := readPins(repos, args[1], reviewed)
	if err != nil {
		return false, err
	}
	r := &report{out: out}
	compareScans(r, oracle, mitos)
	for _, file := range args[3:] {
		if err := compareResponse(r, oracle, file); err != nil {
			return false, err
		}
	}
	fmt.Fprintf(out, "%d repositories, %d occurrences, %d difference(s)\n", len(repos), len(oracle.found), r.differences)
	return r.differences > 0, nil
}
