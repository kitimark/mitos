package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
)

// Where Clang looks for a header. A header that is not there, or that stands in a later folder than another one that comes, changes what the code says. So each
// folder in which Clang can look is a question, and its answer is the names in it.

// clangOf is the Clang that reads. With no CLANG it is the first one on PATH that has its own headers: one without them is a part of something else, as in the
// toolchain of Lean, which `lake` puts first, and it does not find the C++ library.
var clangOf = sync.OnceValue(func() string {
	if s := os.Getenv("CLANG"); s != "" {
		return s
	}
	for _, d := range filepath.SplitList(os.Getenv("PATH")) {
		p := filepath.Join(d, "clang")
		if _, err := exec.LookPath(p); err != nil || d == "" {
			continue
		}
		if b, err := exec.Command(p, "-print-resource-dir").Output(); err == nil {
			if _, err := os.Stat(filepath.Join(strings.TrimSpace(string(b)), "include", "stddef.h")); err == nil {
				return p
			}
		}
	}
	return "clang"
})

// place is what Clang says for these flags.
type places struct {
	once sync.Once
	dirs []string // with those that are not there
}

var searched = struct {
	sync.Mutex
	by map[string]*places
}{by: map[string]*places{}}

// takesPath are the flags of which a search depends, and of these the next word is a part if nothing follows at once.
var takesPath = []string{"-I", "-isystem", "-iquote", "-idirafter", "-isysroot", "--sysroot", "-F", "-iprefix", "-iwithprefix", "-iwithprefixbefore", "-resource-dir"}

// searchOf gives the folders in which Clang looks for these flags.
func (r *reader) searchOf(c command, flags []string) []string {
	lang := "c"
	if e := filepath.Ext(r.fileOf(c)); e != ".c" {
		lang = "c++"
	}
	keep := []string{"-E", "-v", "-x", lang}
	for i := 0; i < len(flags); i++ {
		f := flags[i]
		if p := slices.IndexFunc(takesPath, func(p string) bool { return strings.HasPrefix(f, p) }); p >= 0 {
			keep = append(keep, f)
			if f == takesPath[p] && i+1 < len(flags) {
				i++
				keep = append(keep, flags[i])
			}
		} else if strings.HasPrefix(f, "-nostd") || strings.HasPrefix(f, "-nobuiltin") || strings.HasPrefix(f, "-stdlib") || strings.HasPrefix(f, "--target") || strings.HasPrefix(f, "-m") {
			keep = append(keep, f)
		}
	}
	k := c.Directory + "\n" + strings.Join(keep, "\n")
	searched.Lock()
	s := searched.by[k]
	if s == nil {
		s = &places{}
		searched.by[k] = s
	}
	searched.Unlock()
	s.once.Do(func() {
		x := exec.Command(clangOf(), append(keep, os.DevNull)...)
		x.Dir = c.Directory
		var errs strings.Builder
		x.Stderr = &errs
		x.Run()
		in := false
		for _, l := range strings.Split(errs.String(), "\n") {
			d := ""
			if _, q, ok := strings.Cut(l, "ignoring nonexistent directory \""); ok {
				d = strings.TrimSuffix(q, "\"")
			} else if strings.Contains(l, "search starts here:") {
				in = true
			} else if strings.HasPrefix(l, "End of search list") {
				in = false
			} else if in {
				d = strings.TrimSuffix(strings.TrimSpace(l), " (framework directory)")
			}
			if d == "" {
				continue
			} else if !filepath.IsAbs(d) {
				d = filepath.Join(c.Directory, d)
			}
			s.dirs = append(s.dirs, filepath.Clean(d))
		}
	})
	return s.dirs
}

// A line for the preprocessor that names a header in a folder.
var spelled = regexp.MustCompile(`["<]([^"<>\n]+)/[^"<>/\n]+[">]`)

// looks gives the folders in which a header of this file can be or come. If one is not there, the folder that it would be in says so.
func (r *reader) looks(c command, flags, deps []string) []string {
	abs := func(f string) string {
		if filepath.IsAbs(f) {
			return f
		}
		return filepath.Join(r.root, f)
	}
	var from []string
	subs, seen := map[string]bool{}, map[string]bool{}
	for _, f := range append([]string{r.sourceOf(c)}, deps...) {
		if d := filepath.Dir(abs(f)); !seen[d] {
			seen[d] = true
			from = append(from, d)
		}
		for _, s := range r.subsOf(abs(f)) {
			subs[s] = true
		}
	}
	for _, d := range r.searchOf(c, flags) {
		if !seen[d] && !(c.Go != "" && d == filepath.Dir(c.File)) {
			seen[d] = true
			from = append(from, d)
		}
	}
	out := map[string]bool{}
	for _, d := range from {
		out[r.rel(d)] = true
		for s := range subs {
			at := d
			for _, p := range strings.Split(s, "/") {
				at = filepath.Join(at, p)
				if !isFolder(at) {
					break // the one before has the names of its folders
				}
				out[r.rel(at)] = true
			}
		}
	}
	return sorted(out)
}

var folders, parts_ sync.Map

func isFolder(p string) bool {
	if x, ok := folders.Load(p); ok {
		return x.(bool)
	}
	s, err := os.Stat(p)
	folders.Store(p, err == nil && s.IsDir())
	return err == nil && s.IsDir()
}

// subsOf gives the folders in the names of headers that the text of a file has.
func (r *reader) subsOf(f string) []string {
	if x, ok := parts_.Load(f); ok {
		return x.([]string)
	}
	got := map[string]bool{}
	on := false
	for _, l := range strings.Split(textOf(f), "\n") {
		if on = on || strings.HasPrefix(strings.TrimSpace(l), "#"); on {
			for _, m := range spelled.FindAllStringSubmatch(l, -1) {
				got[m[1]] = true
			}
		}
		on = on && strings.HasSuffix(strings.TrimRight(l, "\r"), "\\")
	}
	out := sorted(got)
	parts_.Store(f, out)
	return out
}

// own headers. Clang has some of its own, such as stddef.h. Some packages have the program without them.

const noHeaders = "Clang is here without its own headers (stddef.h): install them, as with libclang-common-<version>-dev"

var ownHeaders = regexp.MustCompile(`'(stddef|stdarg|stdbool|stdint|float|limits|stdalign|stdatomic|stdnoreturn|iso646|[a-z0-9]*intrin|__stddef_[a-z_]*|__stdarg_[a-z_]*|cpuid|unwind|tgmath|inttypes)\.h' file not found`)

// helped gives the flags that show Clang such headers, if it has none and another compiler here has them.
func (r *reader) helped() []string {
	r.helpOnce.Do(func() {
		b, err := exec.Command(clangOf(), "-print-resource-dir").Output()
		own := filepath.Join(strings.TrimSpace(string(b)), "include")
		if err != nil {
			return // the first file says it
		}
		r.looked = append(r.looked, Question{IsQuestion: QuestionThere, There: own})
		has := func(d string) bool {
			_, err := os.Stat(filepath.Join(d, "stddef.h"))
			return err == nil
		}
		if has(own) {
			return
		}
		r.bare = true
		up := filepath.Dir(filepath.Dir(own)) // lib/clang/18/include
		var near []string
		for _, p := range []string{filepath.Join(up, "*", "include"), "/usr/lib/llvm-*/lib/clang/*/include", "/usr/lib/clang/*/include", "/usr/lib64/clang/*/include", "/usr/local/lib/clang/*/include"} {
			found, _ := filepath.Glob(p)
			slices.Reverse(found)
			near = append(near, found...)
		}
		// One of the same version fits best.
		v := filepath.Base(filepath.Dir(own))
		slices.SortStableFunc(near, func(a, b string) int {
			n := func(d string) int {
				if w := filepath.Base(filepath.Dir(d)); w == v || strings.HasPrefix(w, v+".") {
					return 0
				}
				return 1
			}
			return n(a) - n(b)
		})
		if b, err := exec.Command("gcc", "-print-file-name=include").Output(); err == nil {
			near = append(near, strings.TrimSpace(string(b)))
		}
		for _, d := range near {
			if has(d) {
				r.help, r.bare = []string{"-isystem", d}, false
				r.looked = append(r.looked, Question{IsQuestion: QuestionThere, There: filepath.Join(d, "stddef.h")})
				return
			}
		}
	})
	return r.help
}

// why says what is wrong with a file that does not compile.
func (r *reader) why(s string) string {
	if r.bare && ownHeaders.MatchString(s) {
		return noHeaders
	}
	return strings.ReplaceAll(s, r.root+"/", "")
}
