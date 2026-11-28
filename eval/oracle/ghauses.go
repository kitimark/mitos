package main

import (
	"bytes"
	_ "embed"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os/exec"
	"strings"
	"unicode/utf8"
)

//go:embed ghauses.py
var ghaUsesSource string

func runGhaUses(arg string) ([]byte, error) {
	out, err := exec.Command("python3", "-I", "-c", ghaUsesSource, arg).Output()
	if exit := (*exec.ExitError)(nil); errors.As(err, &exit) {
		return nil, fmt.Errorf("ghauses.py refuses it: %s", strings.TrimSpace(string(exit.Stderr)))
	}
	return out, err
}

func ghaUsesTool() (string, error) {
	out, err := runGhaUses("--version")
	return strings.TrimSpace(string(out)), err
}

func ghaUses(file string) ([]Fact, error) {
	out, err := runGhaUses(file)
	if err != nil {
		return nil, err
	}
	if !utf8.Valid(out) {
		return nil, fmt.Errorf("ghauses.py printed bytes that are not UTF-8")
	}
	var facts []Fact
	dec := json.NewDecoder(bytes.NewReader(out))
	for {
		var pair []string
		if err := dec.Decode(&pair); err == io.EOF {
			return facts, nil
		} else if err != nil || len(pair) != 2 {
			return nil, fmt.Errorf("ghauses.py printed a line that is not [kind, key]: %v", err)
		}
		kind, err := parseFactKind(pair[0])
		if err != nil {
			return nil, err
		}
		facts = append(facts, Fact{kind, pair[1]})
	}
}
