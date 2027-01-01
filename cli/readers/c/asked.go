package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"hash"
	"path/filepath"
	"strings"
)

// What an answer rests on. The list of files rests on each folder, and on each file that was compiled: only that says who has the function that another one
// calls. A unit rests on its own files, and on what it takes from the others, which is one word with a digest of it.

func file(f string) Question { return Question{IsQuestion: QuestionFile, File: f} }

// rests is the word of all units while the program around them is the same.
const rests = "the program around it is "

func (r *reader) asked(u string) []Question {
	out := []Question{file("compile_commands.json"), file("compile_flags.txt"), file(strings.Split(u, " (")[0])}
	for _, f := range r.mods[u].deps {
		if f != u {
			out = append(out, file(f))
		}
	}
	return out
}

func (r *reader) askedByIndex() []Question {
	out := []Question{file("compile_commands.json"), file("compile_flags.txt"), {IsQuestion: QuestionVariable, Variable: "CLANG"}}
	for _, d := range r.folders {
		var ends []string
		for _, e := range sorted(sources) {
			ends = append(ends, e)
		}
		out = append(out, Question{IsQuestion: QuestionFolder, Folder: Folder{d, append(ends, ".ll")}})
	}
	seen := map[string]bool{}
	for _, u := range sorted(r.mods) {
		for _, f := range append([]string{u}, r.mods[u].deps...) {
			if !seen[f] {
				seen[f] = true
				out = append(out, file(f))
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
	each(h, "macro", r.macros)
	each(h, "enum", r.enums)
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

// inside says if a folder is one that no source of the project is in.
func skipped(d string) bool {
	return d != "." && strings.HasPrefix(filepath.Base(d), ".") || filepath.Base(d) == "node_modules"
}
