package main

import (
	_ "embed"
	"encoding/json"
	"fmt"
	"path/filepath"
	"strings"
	"sync"
)

//go:embed leanheader.lean
var leanHeaderSource string

// leanHeaderTool names Lean. Its release holds both parsers, Lean's own and Lake's.
var leanHeaderTool = sync.OnceValues(func() (string, error) {
	lean, err := inMitos("", "lean", "--short-version")
	if err != nil {
		return "", err
	}
	return "lean " + strings.TrimSpace(lean), nil
})

// leanHeader reads all files in one process: a start of Lean takes about a second.
func leanHeader(files []string) ([]reading, error) {
	args := []string{"-DwarningAsError=true", "--stdin", "--run", "leanheader.lean"}
	for _, file := range files {
		abs, err := filepath.Abs(file)
		if err != nil {
			return nil, err
		}
		args = append(args, abs)
	}
	out, err := inMitos(leanHeaderSource, "lean", args...)
	if err != nil {
		return nil, fmt.Errorf("leanheader.lean: %w", err)
	}
	var readings []reading
	for line := range strings.Lines(out) {
		var answer struct {
			Observations []struct {
				Type   string
				Fields [][2]string
			}
			Refused *string
		}
		if err := json.Unmarshal([]byte(line), &answer); err != nil {
			return nil, fmt.Errorf("leanheader.lean printed %q: %w", line, err)
		}
		if answer.Refused != nil {
			readings = append(readings, reading{err: fmt.Errorf("leanheader.lean refuses it: %s", *answer.Refused)})
			continue
		}
		// Each file has a header or a gap, so no observation is an error of the program.
		if len(answer.Observations) == 0 {
			return nil, fmt.Errorf("leanheader.lean printed neither observations nor refused: %q", line)
		}
		var observations []Observation
		for _, o := range answer.Observations {
			var fields []Field
			for _, f := range o.Fields {
				fields = append(fields, Field{f[0], f[1]})
			}
			observations = append(observations, Observation{o.Type, fields})
		}
		readings = append(readings, reading{observations: observations})
	}
	if len(readings) != len(files) {
		return nil, fmt.Errorf("leanheader.lean printed %d lines for %d files", len(readings), len(files))
	}
	return readings, nil
}
