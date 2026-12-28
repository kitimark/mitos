package leanimpact

import (
	"crypto/sha1"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
)

func each(t *testing.T, check func(*testing.T, *fixture)) {
	for _, name := range []string{"workspace", "mitos"} {
		t.Run(name, func(t *testing.T) {
			f, err := load(filepath.Join("testdata", name))
			if err != nil {
				t.Fatal(err)
			}
			check(t, f)
		})
	}
}

// same compares labels with what the check found, as sets of rows.
func same(t *testing.T, what string, labels, found []string) {
	t.Helper()
	for _, x := range found {
		if !slices.Contains(labels, x) {
			t.Errorf("%s: no label for %q", what, x)
		}
	}
	for _, x := range labels {
		if !slices.Contains(found, x) {
			t.Errorf("%s: the sources do not support the label %q", what, x)
		}
	}
	if len(labels) != len(found) {
		t.Errorf("%s: %d labels, %d rows", what, len(labels), len(found))
	}
}

func yes(b bool) string {
	if b {
		return "yes"
	}
	return "no"
}

// asked runs check once for each view, with the rows of outcomes.tsv that ask about it.
func asked(t *testing.T, f *fixture, check func(t *testing.T, g graph, context, view string, questions [][]string)) {
	for _, v := range f.rows["views"] {
		t.Run(v[0]+"/"+v[1], func(t *testing.T) {
			var questions [][]string
			for _, o := range f.rows["outcomes"] {
				if o[0] == v[0] && o[1] == v[1] {
					questions = append(questions, o)
				}
			}
			check(t, f.graph(v[0], list(v[2]), list(v[3])), v[0], v[1], questions)
		})
	}
}

// under gives the rows of a table that start with these cells, without them.
func under(rows [][]string, cells ...string) (out [][]string) {
	for _, r := range rows {
		if slices.Equal(r[:len(cells)], cells) {
			out = append(out, r[len(cells):])
		}
	}
	return
}

func found(unknown bool, rows int) string {
	switch {
	case unknown:
		return "unknown"
	case rows == 0:
		return "none"
	}
	return "yes"
}

func TestPins(t *testing.T) {
	rows, err := table("testdata/mitos", "pins")
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range rows {
		data, err := os.ReadFile(filepath.Join("testdata/mitos/repos", r[0], r[3]))
		if err != nil {
			t.Errorf("%v: run eval/oracle/trace/fetch-pins.sh eval/oracle/leanimpact/testdata/mitos", err)
		} else if got := fmt.Sprintf("%x", sha1.Sum(fmt.Appendf(nil, "blob %d\x00%s", len(data), data))); got != r[4] {
			t.Errorf("%s/%s has blob %s, not %s", r[0], r[3], got, r[4])
		}
	}
}

// TestLake compares the targets with the Lake files and the packages with the manifests.
func TestLake(t *testing.T) {
	each(t, func(t *testing.T, f *fixture) {
		configs := map[string][]string{}
		for _, r := range f.rows["targets"] {
			config := r[1] + "/" + r[2]
			configs[config] = append(configs[config], row(path.Base(r[0]), r[3], r[4], r[5]))
		}
		for config, labels := range configs {
			src, err := f.read(config)
			if err != nil {
				t.Error(err)
			} else if strings.HasSuffix(config, ".toml") {
				targets, err := lakeTargets(src)
				if err != nil {
					t.Error(err)
				}
				for i, x := range targets { // a source folder is relative to its Lake file
					cells := strings.Split(x, "\t")
					_, dir, _ := strings.Cut(path.Dir(config), "/")
					cells[2] = path.Join(dir, cells[2])
					targets[i] = row(cells...)
				}
				same(t, config, labels, targets)
			} else if !strings.Contains(src, "\nlean_lib Mathlib where") {
				t.Errorf("%s declares no library Mathlib", config)
			}
		}
		commits := map[string]string{}
		for _, r := range f.rows["pins"] {
			if old := commits[r[0]]; old != "" && old != r[2] {
				t.Errorf("two commits of %s", r[0])
			}
			commits[r[0]] = r[2]
		}
		for _, c := range f.rows["contexts"] {
			data, err := f.read(path.Join(c[1], c[2], "lake-manifest.json"))
			if err != nil {
				t.Error(err)
				continue
			}
			var m struct {
				Name     string
				Packages []struct{ Type, Name, Dir, Rev string }
			}
			if err := json.Unmarshal([]byte(data), &m); err != nil {
				t.Error(err)
			}
			bare := func(s string) string { return strings.Trim(s, "«»") }
			want := []string{row(bare(m.Name), path.Join(c[1], c[2]))}
			for _, p := range m.Packages {
				at := "-/-"
				if p.Type == "path" {
					at = path.Join(c[1], c[2], p.Dir)
				} else {
					for repo, commit := range commits {
						if commit == p.Rev {
							at = repo
						}
					}
				}
				want = append(want, row(bare(p.Name), at))
			}
			var labels []string
			for _, p := range under(f.rows["packages"], c[0]) {
				labels = append(labels, row(p[0], path.Join(p[1], p[2])))
				if (p[1] == "-") != (p[3] == "none") {
					t.Errorf("%s: %s has inventory %s", c[0], p[0], p[3])
				}
			}
			same(t, c[0]+" packages", labels, want)
		}
	})
}

// TestSteps requires every step that a question needs, or every step where contexts.tsv says "all".
func TestSteps(t *testing.T) {
	each(t, func(t *testing.T, f *fixture) {
		used := map[string]bool{}
		all := false
		for _, c := range f.rows["contexts"] {
			g := f.graph(c[0], nil, nil)
			needed := map[string]bool{} // files into which every step counts
			for _, r := range under(f.rows["outcomes"], c[0]) {
				needed[r[2]] = needed[r[2]] || r[1] == "impact"
			}
			for _, r := range under(f.rows["impact"], c[0]) {
				needed[r[2]+"/"+r[3]] = true
			}
			onPath := map[string]bool{}
			for _, r := range under(f.rows["paths"], c[0]) {
				for _, id := range list(r[3]) {
					onPath[id] = true
				}
			}
			var steps, labels []string
			for _, s := range g.steps {
				if c[3] == "all" || needed[s.to] || onPath[s.id] {
					steps = append(steps, row(s.id, strings.Replace(s.to, "/", "\t", 1), yes(s.unique)))
				}
			}
			for _, r := range under(f.rows["steps"], c[0]) {
				labels = append(labels, row(r...))
				used[r[0]] = true
			}
			same(t, c[0]+" steps", labels, steps)
			all = all || c[3] == "all"
		}
		var labels, read []string
		for _, r := range f.rows["imports"] {
			labels = append(labels, row(r...))
		}
		for _, file := range f.files {
			for _, o := range f.occ[file] {
				if all || used[o.id] {
					read = append(read, row(o.id, strings.Replace(o.file, "/", "\t", 1), o.flags, o.name))
				}
			}
		}
		same(t, "imports", labels, read)
	})
}

// questions counts the rows whose loss no other row would show, such as a case whose answer is none.
var questions = map[string][2]int{"workspace": {66, 7}, "mitos": {21, 4}} // outcomes and bounds

func TestViews(t *testing.T) {
	each(t, func(t *testing.T, f *fixture) {
		if got := [2]int{len(f.rows["outcomes"]), len(f.rows["bounds"])}; got != questions[filepath.Base(f.dir)] {
			t.Errorf("%v outcomes and bounds, wanted %v", got, questions[filepath.Base(f.dir)])
		}
		names := func(table string) (out []string) {
			for _, r := range f.rows[table] {
				if !slices.Contains(out, r[0]) {
					out = append(out, r[0])
				}
			}
			return
		}
		for _, table := range []string{"packages", "steps", "views", "outcomes"} {
			same(t, table+" contexts", names("contexts"), names(table))
		}
		for _, v := range f.rows["views"] {
			for _, id := range list(v[2]) {
				if !slices.ContainsFunc(f.rows["steps"], func(s []string) bool { return s[0] == v[0] && s[1] == id }) {
					t.Errorf("%s/%s withdraws %s, which is no step there", v[0], v[1], id)
				}
			}
			for _, u := range list(v[3]) {
				if !slices.ContainsFunc(f.files, func(x string) bool { return x == u || strings.HasPrefix(x, u+"/") }) {
					t.Errorf("%s/%s unpins %s, which is not pinned", v[0], v[1], u)
				}
			}
			if (v[1] == "base") != (v[2] == "-" && v[3] == "-") {
				t.Errorf("%s/%s: only base changes nothing", v[0], v[1])
			}
		}
		for _, o := range f.rows["outcomes"] {
			if (o[2] == "paths") != (o[4] != "-") {
				t.Errorf("outcomes: %q, and only a path question has a from", o)
			}
		}
		views := map[string]bool{}
		for _, v := range f.rows["views"] {
			views[row(v[0], v[1])] = true
		}
		// A row that no question owns would pass every other test.
		for name, width := range map[string]int{"impact": 1, "paths": 2, "bounds": 2, "repositories": 1, "outcomes": 0, "coverage": 0} {
			question := map[string]string{"impact": "impact", "paths": "paths", "bounds": "paths", "repositories": "repositories"}[name]
			for _, r := range f.rows[name] {
				owned := views[row(r[0], r[1])]
				if width > 0 {
					from := "-"
					if width == 2 {
						from = r[3]
					}
					owned = owned && len(under(f.rows["outcomes"], r[0], r[1], question, r[2], from)) == 1
				}
				if !owned {
					t.Errorf("%s: no question owns %q", name, r)
				}
			}
		}
		var labels, want []string
		for _, r := range f.rows["coverage"] {
			labels = append(labels, row(r...))
		}
		asked(t, f, func(t *testing.T, g graph, context, view string, _ [][]string) {
			if g.gaps == nil {
				want = append(want, row(context, view, "complete", "-"))
			} else {
				want = append(want, row(context, view, "partial", strings.Join(g.gaps, ",")))
			}
		})
		same(t, "coverage", labels, want)
	})
}

// TestImpact checks each answer as a certificate and computes no closure: every step into the answer
// starts in it, and each module is one step further than its nearest support, down to the subject.
func TestImpact(t *testing.T) {
	each(t, func(t *testing.T, f *fixture) {
		asked(t, f, func(t *testing.T, g graph, context, view string, questions [][]string) {
			for _, q := range questions {
				if q[2] != "impact" {
					continue
				}
				of, distance := q[3], map[string]int{}
				rows := under(f.rows["impact"], context, view, of)
				for _, r := range rows {
					n, err := strconv.Atoi(r[3])
					file := r[0] + "/" + r[1]
					if err != nil || n < 1 || distance[file] != 0 {
						t.Errorf("%s: %s has a bad or repeated distance %s", of, file, r[3])
					}
					distance[file] = n
				}
				if got := found(g.modules[of] == "", len(rows)); got != q[5] {
					t.Errorf("%s: found is %s, labelled %s", of, got, q[5])
				}
				supports, nearest := map[string][]string{}, map[string]int{}
				var sure [][2]string
				for _, s := range g.steps {
					if s.to != of && distance[s.to] == 0 {
						continue
					}
					if distance[s.from] == 0 {
						t.Errorf("%s: %s imports into the answer with %s and has no row", of, s.from, s.id)
					}
					if !slices.Contains(supports[s.from], s.id) {
						supports[s.from] = append(supports[s.from], s.id)
					}
					n := 1
					if s.to != of {
						n = distance[s.to] + 1
					}
					if nearest[s.from] == 0 || n < nearest[s.from] {
						nearest[s.from] = n
					}
					if s.unique {
						sure = append(sure, [2]string{s.from, s.to})
					}
				}
				sureFiles := grow(sure, of)
				for _, r := range rows {
					file := r[0] + "/" + r[1]
					want := row(g.modules[file], strconv.Itoa(nearest[file]), strings.Join(supports[file], ","), yes(sureFiles[file]))
					if got := row(r[2:]...); got != want {
						t.Errorf("%s: %s is labelled %q, and the steps give %q", of, file, got, want)
					}
				}
			}
		})
	})
}

func TestPaths(t *testing.T) {
	each(t, func(t *testing.T, f *fixture) {
		asked(t, f, func(t *testing.T, g graph, context, view string, questions [][]string) {
			for _, q := range questions {
				if q[2] != "paths" {
					continue
				}
				of, from := q[3], q[4]
				var labels []string
				for _, r := range under(f.rows["paths"], context, view, of, from) {
					labels = append(labels, r[0])
				}
				ways := routes(g.steps, from, of)
				same(t, from+" to "+of, labels, ways)
				if got := found(g.modules[of] == "" || g.modules[from] == "", len(ways)); got != q[5] {
					t.Errorf("%s to %s: found is %s, labelled %s", from, of, got, q[5])
				}
				for _, r := range under(f.rows["bounds"], context, view, of, from) {
					bound, err := strconv.Atoi(r[0])
					if err != nil {
						t.Error(err)
					}
					listed := 0
					for _, w := range ways {
						if len(list(w)) <= bound {
							listed++
						}
					}
					if r[1] != strconv.Itoa(listed) || r[2] != yes(listed < len(ways)) {
						t.Errorf("%s to %s within %d: %d of %d, labelled %v", from, of, bound, listed, len(ways), r[1:])
					}
				}
			}
		})
	})
}

func TestRepositories(t *testing.T) {
	each(t, func(t *testing.T, f *fixture) {
		asked(t, f, func(t *testing.T, g graph, context, view string, questions [][]string) {
			var pairs [][2]string
			held := map[string]bool{}
			for file := range g.modules {
				repo, _, _ := strings.Cut(file, "/")
				held[repo] = true
			}
			for _, s := range g.steps {
				if len(under(f.rows["steps"], context, s.id)) > 0 {
					from, _, _ := strings.Cut(s.from, "/")
					to, _, _ := strings.Cut(s.to, "/")
					pairs = append(pairs, [2]string{from, to})
				}
			}
			for _, q := range questions {
				if q[2] != "repositories" {
					continue
				}
				var labels, affected []string
				for _, r := range under(f.rows["repositories"], context, view, q[3]) {
					labels = append(labels, r[0])
				}
				for x := range grow(pairs, q[3]) {
					affected = append(affected, x)
				}
				same(t, "repositories of "+q[3], labels, affected)
				if got := found(!held[q[3]], len(affected)); got != q[5] {
					t.Errorf("%s: found is %s, labelled %s", q[3], got, q[5])
				}
			}
		})
	})
}

// TestLean compares every header read here with Lean's own parser. test.sh sets LEAN_COMPARE when
// lean is on PATH.
func TestLean(t *testing.T) {
	if os.Getenv("LEAN_COMPARE") == "" {
		t.Skip("LEAN_COMPARE is not set")
	}
	each(t, func(t *testing.T, f *fixture) {
		args := []string{"--run", "../leanimport/parse.lean"}
		root := filepath.Join(f.dir, "repos") + "/"
		var ours, lean, refused []string
		for _, file := range f.files {
			args = append(args, root+file)
			for _, o := range f.occ[file] {
				ours = append(ours, row(file, o.flags, o.name))
			}
		}
		out, err := exec.Command("lean", args...).Output()
		if err != nil {
			t.Fatal(err)
		}
		for line := range strings.Lines(string(out)) {
			cells := strings.Split(strings.TrimSuffix(line, "\n"), "\t")
			file := strings.TrimPrefix(cells[1], root)
			switch {
			case cells[0] == "file" && cells[2] == "invalid":
				refused = append(refused, file)
			case cells[0] == "import":
				var flags []string
				for i, flag := range map[int]string{2: "public", 3: "meta", 5: "all"} {
					if cells[i] != "-" {
						flags = append(flags, flag)
					}
				}
				slices.SortFunc(flags, func(a, b string) int {
					return strings.Index("public meta all", a) - strings.Index("public meta all", b)
				})
				if flags == nil {
					flags = []string{"-"}
				}
				lean = append(lean, row(file, strings.Join(flags, ","), cells[6]))
			}
		}
		same(t, "imports that Lean reads", ours, lean)
		same(t, "headers that Lean refuses", f.unreadable, refused)
	})
}
