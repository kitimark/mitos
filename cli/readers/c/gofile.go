package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
)

// A Go file has its own C in the comment before `import "C"`. Go calls its functions by their name, also those that are static. Each such comment is a file
// for Clang, and its lines are those of the Go file.

var goHasC = []string{"git", "grep", "--untracked", "-l", "-E", `^import "C"`, "--", "*.go"}

var preamble = regexp.MustCompile(`(?ms)^(/\*(?:[^*]|\*[^/])*\*/|(?://[^\n]*\n)+)[ \t]*\n?import "C"`)
var cgoLine = regexp.MustCompile(`(?m)^[ \t]*#cgo([^:\n]*):([^\n]*)$`)
var cgoSays = regexp.MustCompile(`(?m)^[ \t]*#cgo[ \t]+(noescape|nocallback)[ \t][^\n]*$`) // a promise to Go, and no C

// inGo gives the C of a Go file, with an empty line for each line that is Go, and the flags that it asks for. Without code there is nothing to read.
func inGo(text, dir string) (c string, flags []string) {
	at := preamble.FindStringSubmatchIndex(text)
	if at == nil {
		return "", nil
	}
	s := text[at[2]:at[3]]
	if strings.HasPrefix(s, "/*") {
		s = "  " + s[2:len(s)-2]
	} else {
		s = regexp.MustCompile(`(?m)^//`).ReplaceAllString(s, "  ")
	}
	for _, m := range cgoLine.FindAllStringSubmatch(s, -1) {
		w := strings.Fields(m[1])
		if len(w) == 0 || !strings.HasSuffix(w[len(w)-1], "CFLAGS") && w[len(w)-1] != "CPPFLAGS" || len(w) > 1 && !strings.Contains(m[1], "linux") {
			continue
		}
		for _, p := range parts(strings.ReplaceAll(m[2], "${SRCDIR}", dir)) {
			flags = append(flags, p...)
		}
	}
	s = cgoSays.ReplaceAllString(cgoLine.ReplaceAllString(s, ""), "")
	if !strings.Contains(s, "{") {
		return "", nil
	}
	return strings.Repeat("\n", strings.Count(text[:at[2]], "\n")) + s, flags
}

// textOf reads a file as C.
func textOf(f string) string {
	b, _ := os.ReadFile(f)
	if filepath.Ext(f) != ".go" {
		return string(b)
	}
	c, _ := inGo(string(b), "")
	return c
}

type named struct {
	word string
	line int
}

var cName = regexp.MustCompile(`\bC\.(?:struct_|union_|enum_|sizeof_)?(\w+)`)

// cIn gives the names of C in the Go of a file.
func cIn(f string) []named {
	if filepath.Ext(f) != ".go" {
		return nil
	}
	b, _ := os.ReadFile(f)
	var out []named
	for i, l := range strings.Split(string(b), "\n") {
		for _, m := range cName.FindAllStringSubmatch(l, -1) {
			out = append(out, named{m[1], i + 1})
		}
	}
	return out
}

// goFiles gives what Clang has to read of the Go files here.
func (r *reader) goFiles() []command {
	r.looked = append(r.looked, Question{IsQuestion: QuestionCommand, Command: Command{goHasC, "."}})
	out, err := run(r.root, goHasC[0], goHasC[1:]...)
	if err != nil {
		return nil
	}
	var cs []command
	tmp := ""
	for _, f := range strings.Fields(out) {
		abs := filepath.Join(r.root, f)
		b, _ := os.ReadFile(abs)
		c, flags := inGo(string(b), filepath.Dir(abs))
		if c == "" || strings.HasPrefix(f, "vendor/") {
			continue
		}
		if tmp == "" {
			if tmp, err = os.MkdirTemp("", "mitos-cgo"); err != nil {
				return nil
			}
			os.WriteFile(filepath.Join(tmp, "_cgo_export.h"), nil, 0o644) // Go makes it, and its functions have a type only there
			after := r.after
			r.after = func() {
				os.RemoveAll(tmp)
				if after != nil {
					after()
				}
			}
		}
		at := filepath.Join(tmp, strings.ReplaceAll(f, "/", "_")+".c")
		os.WriteFile(at, []byte("#line 1 \""+abs+"\"\n"+c), 0o644)
		args := append([]string{"clang"}, flags...)
		cs = append(cs, command{Directory: filepath.Dir(abs), File: at, Arguments: append(args, "-I", filepath.Dir(abs), "-I", tmp, "-Wno-implicit-function-declaration", "-femit-all-decls"), Go: f})
	}
	return cs
}
