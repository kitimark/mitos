package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"time"
)

// Which files a project compiles, and with which flags. The first of these that is there says it:
//   - compile_commands.json, in the root or in a folder of a build;
//   - CMake, asked for that file in a folder of our own;
//   - make, asked what it would do;
//   - nobody. Then each file is compiled alone, with the flags of compile_flags.txt, as clangd does it.

type command struct {
	Directory, File, Command string
	Arguments                []string
	Go                       string // the Go file that it stands in
}

const database = "compile_commands.json"

// sources has the files that Clang takes as C and C++.
var sources = map[string]bool{".c": true, ".cc": true, ".cpp": true, ".cxx": true, ".c++": true, ".C": true, ".ll": true}

var builds = []string{".", "build", "out", "Build", "build/Debug", "build/Release", "cmake-build-debug", "cmake-build-release", "builddir"}

func (r *reader) commands() ([]command, error) {
	for _, d := range builds {
		f := filepath.Join(d, database)
		r.looked = append(r.looked, file(f))
		if b, err := os.ReadFile(filepath.Join(r.root, f)); err == nil {
			return readDatabase(b)
		}
	}
	files, err := r.walk()
	if err != nil {
		return nil, err
	}
	for _, f := range []string{"CMakeLists.txt", "GNUmakefile", "makefile", "Makefile"} {
		r.looked = append(r.looked, file(f))
		if _, err := os.Stat(filepath.Join(r.root, f)); err != nil {
			continue
		}
		var cs []command
		if f == "CMakeLists.txt" {
			cs, err = r.cmake()
		} else {
			cs, err = r.make()
		}
		if len(cs) > 0 {
			for _, f := range r.recipes {
				r.looked = append(r.looked, file(f))
			}
			return cs, nil
		}
		r.guess = fmt.Sprintf("%s gave no commands (%v), so the flags are a guess. A %s says them", f, err, database)
	}
	r.looked = append(r.looked, file("compile_flags.txt"))
	b, err := os.ReadFile(filepath.Join(r.root, "compile_flags.txt"))
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return nil, err
	} else if err != nil && r.guess == "" {
		r.guess = "the flags are a guess. A " + database + " says them"
	}
	var cs []command
	for _, f := range files {
		cs = append(cs, command{Directory: r.root, File: filepath.Join(r.root, f), Arguments: append([]string{"clang"}, strings.Fields(string(b))...)})
	}
	return cs, nil
}

func readDatabase(b []byte) ([]command, error) {
	var cs []command
	if err := json.Unmarshal(b, &cs); err != nil {
		return nil, err
	}
	return slices.DeleteFunc(cs, func(c command) bool { return !sources[filepath.Ext(c.File)] }), nil // assembly is there too
}

// walk gives the sources of the project, and keeps the folders and what says how to build.
func (r *reader) walk() ([]string, error) {
	var out []string
	err := filepath.WalkDir(r.root, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		f := r.rel(p)
		switch {
		case d.IsDir() && f != "." && (strings.HasPrefix(d.Name(), ".") || d.Name() == "node_modules"):
			return filepath.SkipDir
		case d.IsDir():
			r.folders = append(r.folders, f)
		case sources[filepath.Ext(p)]:
			out = append(out, f)
		case d.Name() == "CMakeLists.txt" || strings.HasSuffix(f, ".cmake") || strings.HasSuffix(f, ".mk") || strings.HasPrefix(strings.ToLower(d.Name()), "makefile"):
			r.recipes = append(r.recipes, f)
		}
		return nil
	})
	return out, err
}

func run(dir string, name string, args ...string) (string, error) {
	c, stop := context.WithTimeout(context.Background(), 2*time.Minute)
	defer stop()
	x := exec.CommandContext(c, name, args...)
	x.Dir = dir
	var errs strings.Builder
	x.Stderr = &errs
	b, err := x.Output()
	if err != nil {
		for _, l := range strings.Split(errs.String(), "\n") {
			if strings.TrimSpace(l) != "" {
				return string(b), fmt.Errorf("%w: %s", err, strings.TrimSpace(l))
			}
		}
	}
	return string(b), err
}

func (r *reader) cmake() ([]command, error) {
	dir, err := os.MkdirTemp("", "mitos-cmake")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(dir)
	_, err = run(r.root, "cmake", "-S", r.root, "-B", dir, "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON")
	b, e := os.ReadFile(filepath.Join(dir, database))
	if e != nil {
		return nil, errors.Join(err, e)
	}
	// What CMake wrote while it ran, such as config.h, goes away with the folder. So it is kept beside the answer until the files are compiled.
	kept := dir + "-kept"
	if err := os.Rename(dir, kept); err != nil {
		return nil, err
	}
	r.after = func() { os.RemoveAll(kept) }
	return readDatabase([]byte(strings.ReplaceAll(string(b), dir, kept)))
}

// saved keeps the files that say how to build, and gives what puts them back. Make writes those that it includes also if it only has to say what it would do, such as
// the `Makefile.dep` of redis, and a question must not change the project.
func (r *reader) saved() func() {
	type old struct {
		text []byte
		at   time.Time
		mode fs.FileMode
	}
	was, folders := map[string]old{}, map[string]old{}
	for _, f := range r.recipes {
		p := filepath.Join(r.root, f)
		d := filepath.Dir(p)
		if i, err := os.Stat(d); err == nil {
			folders[d] = old{[]byte(within(d)), i.ModTime(), i.Mode()}
		}
		if i, err := os.Lstat(p); err == nil && i.Mode().IsRegular() {
			if b, err := os.ReadFile(p); err == nil {
				was[p] = old{b, i.ModTime(), i.Mode()}
			}
		}
	}
	return func() {
		for p, o := range was {
			if i, err := os.Stat(p); err == nil && i.ModTime().Equal(o.at) {
				continue
			}
			if os.WriteFile(p, o.text, o.mode) == nil {
				os.Chtimes(p, o.at, o.at)
			}
		}
		// A folder with the same names as before is as before.
		for d, o := range folders {
			if within(d) == string(o.text) {
				os.Chtimes(d, o.at, o.at)
			}
		}
	}
}

// within gives the names in a folder.
func within(dir string) string {
	es, _ := os.ReadDir(dir)
	var ns []string
	for _, e := range es {
		ns = append(ns, e.Name())
	}
	return strings.Join(ns, "\x00")
}

var compiler = regexp.MustCompile(`(^|/)([a-z0-9_]+-)*(cc|gcc|g\+\+|c\+\+|clang|clang\+\+)(-[0-9.]+)?$`)

// make reads what make would do. A line that compiles names a compiler and a source.
func (r *reader) make() ([]command, error) {
	back := r.saved()
	out, err := run(r.root, "make", "-nwBk")
	back()
	var cs []command
	dirs := []string{r.root}
	for _, l := range strings.Split(strings.ReplaceAll(out, "\\\n", " "), "\n") {
		if _, d, ok := strings.Cut(l, ": Entering directory "); ok {
			dirs = append(dirs, strings.Trim(d, "'`\""))
			continue
		} else if strings.Contains(l, ": Leaving directory ") && len(dirs) > 1 {
			dirs = dirs[:len(dirs)-1]
			continue
		}
		dir := dirs[len(dirs)-1]
		for _, part := range parts(l) {
			if len(part) == 2 && part[0] == "cd" {
				if dir = part[1]; !filepath.IsAbs(dir) {
					dir = filepath.Join(dirs[len(dirs)-1], dir)
				}
				continue
			}
			i := slices.IndexFunc(part, compiler.MatchString)
			if i < 0 || i > 3 {
				continue
			}
			for _, a := range part[i+1:] {
				if sources[filepath.Ext(a)] && !strings.HasPrefix(a, "-") {
					args := slices.DeleteFunc(slices.Clone(part[i:]), func(b string) bool { return sources[filepath.Ext(b)] && !strings.HasPrefix(b, "-") })
					cs = append(cs, command{Directory: dir, File: a, Arguments: args})
				}
			}
		}
	}
	return cs, err
}

// parts splits a line of a shell into commands, and each into words.
func parts(s string) [][]string {
	var out [][]string
	var words []string
	var b strings.Builder
	has := false
	word := func() {
		if has {
			words = append(words, b.String())
			b.Reset()
			has = false
		}
	}
	for i := 0; i < len(s); i++ {
		switch c := s[i]; c {
		case ' ', '\t', '\n':
			word()
		case ';', '&', '|', '(', ')':
			word()
			if words != nil {
				out, words = append(out, words), nil
			}
		case '\'':
			has = true
			for i++; i < len(s) && s[i] != '\''; i++ {
				b.WriteByte(s[i])
			}
		case '"':
			has = true
			for i++; i < len(s) && s[i] != '"'; i++ {
				if s[i] == '\\' && i+1 < len(s) && strings.IndexByte("\"\\$`", s[i+1]) >= 0 {
					i++
				}
				b.WriteByte(s[i])
			}
		case '\\':
			if i++; i < len(s) {
				has = true
				b.WriteByte(s[i])
			}
		default:
			has = true
			b.WriteByte(c)
		}
	}
	word()
	if words != nil {
		out = append(out, words)
	}
	return out
}
