package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"hash"
	"slices"
	"strings"
)

// What an answer rests on. The list of files rests on each folder, and on each file that was compiled: only that says who has the function that another one
// calls. A unit rests on its own files, and on what it takes from the others, which is one word with a digest of it.

func file(f string) Question { return Question{IsQuestion: QuestionFile, File: f} }

// names asks for all names in a folder.
func names(d string) Question {
	return Question{IsQuestion: QuestionFolder, Folder: Folder{d, []string{""}}}
}

// rests is the word of all units while the program around them is the same.
const rests = "the program around it is "

// objects is a word of one unit: to which objects its pointers lead. That depends on who calls its functions, also from other files.
func objects(u string) string { return "the pointers in " + u + " lead to " }

// leads gives this word with its digest.
func (r *reader) leads(u string) string {
	if r.objects[u] == "" {
		r.unit(u)
	}
	return r.objects[u]
}

func (w *writer) objects() string {
	h := sha256.Sum256([]byte(strings.Join(w.trails, "\n")))
	if w.r.objects == nil {
		w.r.objects = map[string]string{}
	}
	w.r.objects[w.m.name] = objects(w.m.name) + hex.EncodeToString(h[:])
	return w.r.objects[w.m.name]
}

func (r *reader) asked(u string) []Question {
	self, _, _ := strings.Cut(u, " (")
	out := append(slices.Clone(r.looked), file(self))
	for _, f := range r.mods[u].deps {
		if f != self {
			out = append(out, file(f))
		}
	}
	for _, d := range r.mods[u].looks {
		out = append(out, names(d))
	}
	return out
}

func (r *reader) askedByIndex() []Question {
	out := append(slices.Clone(r.looked), Question{IsQuestion: QuestionVariable, Variable: "CLANG"})
	for _, d := range r.folders {
		out = append(out, Question{IsQuestion: QuestionFolder, Folder: Folder{d, sorted(sources)}})
	}
	seen := map[string]bool{}
	for _, u := range sorted(r.mods) {
		for _, f := range append([]string{u}, r.mods[u].deps...) {
			if !seen[f] {
				seen[f] = true
				out = append(out, file(f))
			}
		}
		for _, d := range r.mods[u].looks {
			if !seen["in "+d] {
				seen["in "+d] = true
				out = append(out, names(d))
			}
		}
	}
	return out
}

// around makes the word. All that a unit asks of the reader and not of its own file is in it.
func (r *reader) around() string {
	if r.word != "" {
		return r.word
	}
	h := sha256.New()
	say := func(xs ...any) { fmt.Fprintln(h, xs...) }
	say(r.main, r.moves)
	for _, n := range sorted(r.defs) {
		say(n, r.defs[n])
	}
	each(h, "slot", r.slots)
	each(h, "class", r.classes)
	each(h, "local", r.local)
	each(h, "taken", r.taken)
	each(h, "owner", r.owner)
	for _, k := range sorted(r.views) {
		v := r.views[k]
		say(k, v.at, v.made, v.given, v.used, v.from.name, v.fn, v.plain)
	}
	for _, m := range r.failed {
		each(h, m.name, m.words)
	}
	r.texts()
	each(h, "known", r.known)
	each(h, "told", r.told)
	each(h, "span", r.spans)
	r.place_()
	each(h, "place", r.places)
	r.word = rests + hex.EncodeToString(h.Sum(nil))
	return r.word
}

func each[V any](h hash.Hash, what string, m map[string]V) {
	for _, k := range sorted(m) {
		fmt.Fprintln(h, what, k, m[k])
	}
}
