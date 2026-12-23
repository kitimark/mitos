package main

import (
	"bytes"
	_ "embed"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
)

//go:embed ghauses.lean
var ghaUsesSource string

// inMitos runs a Lean program in the checkout that MITOS_ROOT names, so elan picks its toolchain.
func inMitos(stdin, name string, args ...string) (string, error) {
	root := os.Getenv("MITOS_ROOT")
	if !filepath.IsAbs(root) {
		return "", fmt.Errorf("MITOS_ROOT is not the absolute path of a Mitos checkout; refresh.sh and test.sh set it")
	}
	cmd := exec.Command(name, args...)
	cmd.Dir = root
	cmd.Env = append(os.Environ(), "LEAN_PATH="+filepath.Join(root, ".lake", "build", "lib", "lean"))
	cmd.Stdin = strings.NewReader(stdin)
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		// Lean and Lake print most errors on stdout.
		return "", fmt.Errorf("%s: %w: %s", name, err, strings.TrimSpace(string(out)+stderr.String()))
	}
	return string(out), nil
}

// l4yamlTool names the parser, and refuses one that is not built from the vendored sources.
var l4yamlTool = sync.OnceValues(func() (string, error) {
	if _, err := inMitos("", "lake", "build", "--no-build", "L4YAML.Parser.Composition"); err != nil {
		return "", fmt.Errorf("the vendored L4YAML is not built from its sources, run `lake build L4YAML.Parser.Composition`: %w", err)
	}
	lean, err := inMitos("", "lean", "--short-version")
	if err != nil {
		return "", err
	}
	pin, err := os.ReadFile(filepath.Join(os.Getenv("MITOS_ROOT"), "gate", "vendor", "l4yaml", "PIN"))
	if err != nil {
		return "", err
	}
	for line := range strings.Lines(string(pin)) {
		if rev, ok := strings.CutPrefix(line, "rev="); ok && len(rev) > 8 {
			return fmt.Sprintf("lean %s, L4YAML %s", strings.TrimSpace(lean), rev[:8]), nil
		}
	}
	return "", errors.New("gate/vendor/l4yaml/PIN has no rev")
})

// leanReadings gives all files to one process of a Lean program: a start of Lean takes about a second.
// The program prints one JSON line for each file, and observations reads a line that refuses nothing.
func leanReadings(program, source string, files []string, observations func(line []byte) ([]Observation, error)) ([]reading, error) {
	args := []string{"-DwarningAsError=true", "--stdin", "--run", program}
	for _, file := range files {
		abs, err := filepath.Abs(file)
		if err != nil {
			return nil, err
		}
		args = append(args, abs)
	}
	out, err := inMitos(source, "lean", args...)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", program, err)
	}
	var readings []reading
	for line := range strings.Lines(out) {
		var answer struct{ Refused *string }
		if err := json.Unmarshal([]byte(line), &answer); err != nil {
			return nil, fmt.Errorf("%s printed %q: %w", program, line, err)
		}
		if answer.Refused != nil {
			readings = append(readings, reading{err: fmt.Errorf("%s refuses it: %s", program, *answer.Refused)})
			continue
		}
		found, err := observations([]byte(line))
		if err != nil {
			return nil, fmt.Errorf("%s printed %q: %w", program, line, err)
		}
		readings = append(readings, reading{observations: found})
	}
	if len(readings) != len(files) {
		return nil, fmt.Errorf("%s printed %d lines for %d files", program, len(readings), len(files))
	}
	return readings, nil
}

func ghaUses(files []string) ([]reading, error) {
	return leanReadings("ghauses.lean", ghaUsesSource, files, func(line []byte) ([]Observation, error) {
		var answer struct{ Uses []string }
		if err := json.Unmarshal(line, &answer); err != nil {
			return nil, err
		}
		if answer.Uses == nil {
			return nil, errors.New("neither uses nor refused")
		}
		var observations []Observation
		for _, value := range answer.Uses {
			observations = append(observations, Observation{"gha.uses", []Field{{"value", value}}})
		}
		return observations, nil
	})
}
