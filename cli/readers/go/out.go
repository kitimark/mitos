package main

import (
	"cmp"
	"fmt"
	"go/token"
	"maps"
	"path"
	"path/filepath"
	"slices"
	"strings"
)

var relations = []string{"uses", "can-be", "takes", "sends", "serves", "forwards"}

// line is what `mitos` reads: a link, a hole, a group of names or "I read all of this relation".
type line struct {
	Unit   string   `json:"unit,omitempty"`
	Rel    string   `json:"rel,omitempty"`
	Reader string   `json:"reader,omitempty"`
	From   string   `json:"from,omitempty"`
	To     string   `json:"to,omitempty"`
	At     string   `json:"at,omitempty"`
	Hole   string   `json:"hole,omitempty"`
	Name   string   `json:"name,omitempty"`  // it has been read, also if it uses nothing
	Files  []string `json:"files,omitempty"` // read whole
	// Where a name stands. The text is the one on the disk, so nobody has to compare it.
	File  string  `json:"file,omitempty"`
	First int     `json:"first,omitempty"`
	Last  int     `json:"last,omitempty"`
	Of    *string `json:"of,omitempty"`
	Read  bool    `json:"read,omitempty"`
	Call  bool    `json:"call,omitempty"`
	Path  string  `json:"path,omitempty"`
	Line  int     `json:"line,omitempty"`
	Args  []arg   `json:"args,omitempty"`
	// The ends of a hole that are a group, and a group. See `readers/README.md`.
	FromAmong string   `json:"from-among,omitempty"`
	Among     string   `json:"among,omitempty"`
	Group     string   `json:"group,omitempty"`
	Under     []string `json:"under,omitempty"`
	Words     []string `json:"words,omitzero"` // an empty one has nobody
	// A sentence, and the reasons of holes that it is for.
	Unless string   `json:"unless,omitempty"`
	Holes  []string `json:"holes,omitempty"`
	Direct bool     `json:"direct,omitempty"`
	Only   bool     `json:"only,omitempty"`
	// Who resolved all that is here, if an answer can say no more than that.
	Resolves string `json:"resolves,omitempty"`
	// A group has only names of Go.
	Own bool `json:"own,omitempty"`
}

// storable is the group of functions that a value can be. A function that is only ever called by its name is not in it.
const storable = "functions that are kept as values"

// arg is a constant text, the name of a function or a variable, or neither.
type arg struct {
	Text *string `json:"text,omitempty"`
	Name string  `json:"name,omitempty"`
}

// link is what makes a line another one. `at` is empty, unless each place of a use is asked for: then the place counts too.
type link struct{ rel, from, to, hole, name, fromAmong, among, group, at string }

func (l line) key() link {
	return link{l.Rel, l.From, l.To, l.Hole, l.Name, l.FromAmong, l.Among, l.Group, ""}
}

// key tells two lines apart. Without a question about direct uses, only the first place of a link is of interest.
func (r *reader) key(l line) link {
	k := l.key()
	if r.withTests && l.Rel == "uses" && l.To != "" {
		k.at = l.At
	}
	return k
}

func (r *reader) emit(l line) {
	if l.Group == "" {
		l.Unit = r.unit
	}
	// Each use in a function without a name is one of the function around it too, at the same place. For a person who edits it is one.
	if r.withTests && r.unnamed[l.From] && l.To != "" && (l.Rel == "uses" || l.Rel == "takes") {
		return
	}
	key := r.key(l)
	if i, ok := r.out[key]; !ok {
		r.out[key] = len(r.lines)
		r.lines = append(r.lines, l)
	} else if l.At != "" && comparePlaces(l.At, r.lines[i].At) < 0 {
		r.lines[i].At = l.At
	}
}

// comparePlaces is by file and line, and one that is not known comes last.
func comparePlaces(a, b string) int {
	i, j := strings.LastIndexByte(a, ':'), strings.LastIndexByte(b, ':')
	if i < 0 || j < 0 {
		return cmp.Compare(j, i)
	}
	return cmp.Or(strings.Compare(a[:i], b[:j]), cmp.Compare(len(a)-i, len(b)-j), strings.Compare(a[i:], b[j:]))
}

// before says that a place comes before another one, by the name of its file. What is read first changes from run to run.
func (r *reader) before(a, b token.Pos) bool {
	if !a.IsValid() || !b.IsValid() {
		return a.IsValid()
	}
	if f, g := r.fset.File(a), r.fset.File(b); f != g {
		return f.Name() < g.Name()
	}
	return a < b
}

func (r *reader) at(p token.Pos) string {
	at := r.fset.PositionFor(p, false)
	file := at.Filename
	rel, ok := r.fromRoot(file)
	if !ok { // what cgo makes of a file is elsewhere, and says which line it is from
		if from := r.fset.Position(p); from.Filename != file {
			if rel, ok = r.fromRoot(from.Filename); ok {
				at = from
			}
		}
	}
	if ok {
		file = rel
	} else if _, after, ok := strings.Cut(filepath.ToSlash(file), "/pkg/mod/"); ok {
		file = after
	}
	return fmt.Sprintf("%s:%d", file, at.Line)
}

func (r *reader) hole(rel, from, to, why string) {
	r.emit(line{Rel: rel, From: from, To: to, Hole: why})
}

// group prints a set of names: those in one of the folders `under`, whose last part is in words. Without one of the
// two, that does not matter. Without both it is every name, and the end of the hole stays open.
func (r *reader) group(name string, under []string, words set) string {
	return r.groupOf(name, under, words, true)
}

// operations prints a set of operations, which code of another language can have too.
func (r *reader) operations(name string, under []string, words set) string {
	return r.groupOf(name, under, words, false)
}

func (r *reader) groupOf(name string, under []string, words set, own bool) string {
	if under == nil && words == nil {
		return ""
	}
	l := line{Group: name, Own: own}
	if words != nil {
		l.Words = slices.AppendSeq([]string{}, maps.Keys(words))
		slices.Sort(l.Words)
	}
	under = slices.Clone(under) // the caller can have it in another group too
	slices.Sort(under)
	has := set{}
	for _, u := range slices.Compact(under) {
		// The folder above has it already.
		in := false
		for d := path.Dir(u); d != "." && d != "/"; d = path.Dir(d) {
			in = in || has[d]
		}
		if !in {
			has[u] = true
			l.Under = append(l.Under, u)
		}
	}
	r.emit(l)
	return name
}

// operation is one that code names, or only the last part of its name, or nothing.
type operation struct{ name, last string }

// end is the end of a hole at an operation.
func (r *reader) end(o operation) string {
	if o.last == "" {
		return ""
	}
	return r.operations("operations named "+o.last+" in "+r.unit, nil, set{o.last: true})
}
