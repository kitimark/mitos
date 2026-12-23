package main

import (
	"fmt"
	"slices"
	"strings"
	"unicode/utf8"
)

// Field is a named field of an observation, with the value that the tool reads.
type Field struct {
	Name string
	Text string
}

// Observation is one thing that a tool reads in a file: its type, and its fields in the order in
// which the model declares them.
type Observation struct {
	Type   string
	Fields []Field
}

const header = "# case\ttype\tfield=text..."

// mayBeEmpty names each field that is a place and not a value: a header ends before the next
// character, and an error can be at the end of the file.
var mayBeEmpty = map[[2]string]bool{
	{"lean.header", "end"}:        true,
	{"lean.header-invalid", "at"}: true,
}

func checkFields(observations []Observation) error {
	for _, o := range observations {
		for _, f := range o.Fields {
			if f.Text == "" && !mayBeEmpty[[2]string{o.Type, f.Name}] {
				return fmt.Errorf("an empty %s", f.Name)
			}
			if !utf8.ValidString(f.Text) {
				return fmt.Errorf("a %s that is not UTF-8: %q", f.Name, f.Text)
			}
			for _, r := range f.Text {
				if r < 0x20 || r == 0x7f {
					return fmt.Errorf("a %s with a control character: %q", f.Name, f.Text)
				}
			}
		}
	}
	return nil
}

func row(c string, o Observation) string {
	cells := []string{c, o.Type}
	for _, f := range o.Fields {
		cells = append(cells, f.Name+"="+f.Text)
	}
	return strings.Join(cells, "\t")
}

func render(observations map[string][]Observation) []byte {
	var rows []string
	for c, found := range observations {
		for _, o := range found {
			rows = append(rows, row(c, o))
		}
	}
	slices.Sort(rows)
	rows = slices.Compact(rows)
	var b strings.Builder
	b.WriteString(header + "\n")
	for _, r := range rows {
		b.WriteString(r + "\n")
	}
	return []byte(b.String())
}
