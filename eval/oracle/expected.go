package main

import (
	"fmt"
	"slices"
	"strings"
	"unicode/utf8"
)

type FactKind string

const (
	Provides FactKind = "provides"
	Requires FactKind = "requires"
)

type Fact struct {
	Kind FactKind
	Key  string
}

const header = "# case\tfact kind\tidentity kind\tkey"

func checkKeys(facts []Fact) error {
	for _, f := range facts {
		if f.Key == "" {
			return fmt.Errorf("an empty key")
		}
		if !utf8.ValidString(f.Key) {
			return fmt.Errorf("a key that is not UTF-8: %q", f.Key)
		}
		for _, r := range f.Key {
			if r < 0x20 || r == 0x7f {
				return fmt.Errorf("a key with a control character: %q", f.Key)
			}
		}
	}
	return nil
}

func render(identity string, facts map[string][]Fact) []byte {
	var rows []string
	for c, fs := range facts {
		for _, f := range fs {
			rows = append(rows, strings.Join([]string{c, string(f.Kind), identity, f.Key}, "\t"))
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
