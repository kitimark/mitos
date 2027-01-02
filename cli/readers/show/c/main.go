// Prints where each declaration of some C and C++ files is, for `mitos show`. It asks no compiler, so the code need not compile.
//
//	reader <root of the repository> [<word>] < the files, with a zero byte between them
//
// The lines of the answer are those of `../main.go`. `text.go`, which finds the declarations, is the one of `../../c`.
package main

import (
	"bufio"
	"fmt"
	"io"
	"os"
	"path"
	"strings"
)

func main() {
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	word := ""
	if len(os.Args) > 2 {
		word = os.Args[2]
	}
	names, err := io.ReadAll(os.Stdin)
	if err != nil {
		panic(err)
	}
	for i, f := range strings.Split(string(names), "\x00") {
		if f == "" {
			continue
		}
		b, err := os.ReadFile(os.Args[1] + "/" + f)
		if err != nil {
			fmt.Fprintf(out, "unread\t\t%d\t\t\t\n", i)
			continue
		}
		text := string(b)
		lines, ts := strings.Split(text, "\n"), tokens(text)
		decls, open := shape(ts)
		broken := ""
		if open > 0 {
			broken = fmt.Sprint(open)
		}
		prefix := ""
		if d := path.Dir(f); d != "." {
			prefix = d + "."
		}
		put := func(kind, name string, first, last int) {
			if strings.HasSuffix(name, word) {
				fmt.Fprintf(out, "%s\t%s%s\t%d\t%d\t%d\t%s\n", kind, prefix, name, i, above(lines, first), last, broken)
			}
		}
		has := map[string]bool{}
		for _, d := range decls {
			if d.kind == "func" {
				has[strings.Join(d.path, ".")] = true
			}
		}
		header := strings.HasPrefix(path.Ext(f), ".h")
		for _, d := range decls {
			// What a header declares is there for a person. In another file it is only for the compiler, if it is not of a class.
			if d.kind == "proto" && (has[strings.Join(d.path, ".")] || !header && !d.inType) {
				continue
			}
			kind := "named"
			if d.kind == "field" || d.kind == "const" {
				kind = "part"
			}
			put(kind, strings.Join(d.path, "."), d.from, d.last)
		}
		for _, t := range ts {
			if t.name {
				last := t.line
				for last < len(lines) && strings.HasSuffix(strings.TrimRight(lines[last-1], "\r"), "\\") {
					last++
				}
				put("named", t.text, t.line, last)
			}
		}
	}
}

// above gives the first line of the comment that stands right before this line, and this line if there is none.
func above(lines []string, first int) int {
	at := func(l int) string { return strings.TrimSpace(lines[l-1]) }
	for l := first; l > 1; {
		switch s := at(l - 1); {
		case strings.HasPrefix(s, "//"):
			l--
		case strings.HasSuffix(s, "*/"):
			for l--; l > 1 && !strings.Contains(at(l), "/*"); l-- {
			}
			if !strings.HasPrefix(at(l), "/*") { // it stands behind code
				return first
			}
		default:
			return l
		}
		first = l
	}
	return first
}
