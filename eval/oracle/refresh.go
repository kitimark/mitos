package main

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

// reading is what an oracle says about one file.
type reading struct {
	observations []Observation
	err          error
}

type oracle struct {
	read func(files []string) ([]reading, error)
	tool func() (string, error)
}

var oracles = map[string]oracle{
	"GoImport":      {each(goImport), goTool},
	"GoEnv":         {each(goEnv), goTool},
	"GoGrpcStub":    {each(goGrpcStub), goTool},
	"GoGrpcClient":  {each(goGrpcClient), goTool},
	"GoGrpcServer":  {each(goGrpcServer), goTool},
	"GoGrpcConn":    {each(goGrpcConn), goTool},
	"GhaUses":       {ghaUses, l4yamlTool},
	"DeployBinding": {deployBinding, l4yamlTool},
	"LeanImport":    {leanHeader, leanHeaderTool},
}

func each(read func(file string) ([]Observation, error)) func([]string) ([]reading, error) {
	return func(files []string) ([]reading, error) {
		var readings []reading
		for _, file := range files {
			observations, err := read(file)
			readings = append(readings, reading{observations, err})
		}
		return readings, nil
	}
}

var notRefreshed = map[string]string{
	"GoMod":      "eval/diff --refresh writes it",
	"ProtoRpc":   "eval/oracle/protorpc writes it, with a parser that this module does not require",
	"ToyRequire": "its expected.tsv is written by hand",
}

const usage = `usage: eval/oracle/refresh.sh [--check] <corpus dir>...
       eval/oracle/refresh.sh --check
       eval/oracle/refresh.sh --pins <repos.tsv> <clones> <snapshot.jsonl> [<response.json>...]
  <corpus dir> is .../Models/<M>/Corpus. A run names at least one, except --check alone,
  which covers every examples/acme/Models/*/Corpus.
  Rewrites <corpus dir>/expected.tsv from the oracle of <M>, or writes nothing.
  --check writes nothing: it prints a unified diff of what would change.
  Exit 0 when every named corpus is written, unchanged or not refreshed by design, 1 when
  --check finds a corpus that differs, 2 for anything else (a refusal wins over a difference).
  --pins compares a scan of whole repositories instead (README.md, Whole repositories).`

func main() {
	if len(os.Args) > 1 && os.Args[1] == "--pins" {
		differs, err := comparePins(os.Stdout, filepath.Join(os.Getenv("MITOS_ROOT"), "run", "test-files-reviewed.tsv"), os.Args[2:])
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
		if differs {
			os.Exit(1)
		}
		return
	}
	check, dirs, ok := parseArgs(os.Args[1:])
	if !ok {
		fmt.Fprintln(os.Stderr, usage)
		os.Exit(2)
	}
	failed, differs := false, false
	for _, dir := range dirs {
		out, d, err := refresh(dir, check)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			failed = true
			continue
		}
		differs = differs || d
		fmt.Println(out)
	}
	if failed {
		os.Exit(2)
	}
	if differs {
		os.Exit(1)
	}
}

// parseArgs reads an optional leading --check and then at least one corpus directory. Any
// directory argument that starts with "-" is refused, so a flag in a later position is never
// taken as a corpus or ignored after the earlier corpora were written.
func parseArgs(args []string) (check bool, dirs []string, ok bool) {
	check = len(args) > 0 && args[0] == "--check"
	if check {
		args = args[1:]
	}
	if len(args) == 0 {
		return false, nil, false
	}
	for _, a := range args {
		if strings.HasPrefix(a, "-") {
			return false, nil, false
		}
	}
	return check, args, true
}

// notLinked refuses a path that exists and is a symbolic link or another kind than want, so a
// corpus is never read or written through a link to a file outside it.
func notLinked(path, name string, dir bool) error {
	fi, err := os.Lstat(path)
	if errors.Is(err, os.ErrNotExist) {
		return nil
	}
	if err != nil {
		return err
	}
	if dir && !fi.IsDir() {
		return fmt.Errorf("%s is not a directory", name)
	}
	if !dir && !fi.Mode().IsRegular() {
		return fmt.Errorf("%s is not a regular file", name)
	}
	return nil
}

func refresh(dir string, check bool) (out string, differs bool, err error) {
	model, err := modelOf(dir)
	if err != nil {
		return "", false, err
	}
	if reason, ok := notRefreshed[model]; ok {
		return fmt.Sprintf("%s: not refreshed, %s", model, reason), false, nil
	}
	o, ok := oracles[model]
	if !ok {
		return "", false, fmt.Errorf("%s: no oracle for model %s, and it is not listed as not refreshed", dir, model)
	}
	if err := errors.Join(
		notLinked(dir, "the corpus directory", true),
		notLinked(filepath.Join(dir, "cases"), "cases", true),
		notLinked(filepath.Join(dir, "pins.tsv"), "pins.tsv", false),
		notLinked(filepath.Join(dir, "expected.tsv"), "expected.tsv", false),
	); err != nil {
		return "", false, fmt.Errorf("%s: %w", model, err)
	}
	tool, err := o.tool()
	if err != nil {
		return "", false, fmt.Errorf("%s: %w", model, err)
	}
	cases, err := readCases(dir)
	if err != nil {
		return "", false, fmt.Errorf("%s: %w", model, err)
	}
	files := make([]string, len(cases))
	for i, c := range cases {
		files[i] = filepath.Join(dir, "cases", c)
	}
	readings, err := o.read(files)
	if err != nil {
		return "", false, fmt.Errorf("%s: %w", model, err)
	}
	observations := map[string][]Observation{}
	var refused []error
	for i, c := range cases {
		found, err := readings[i].observations, readings[i].err
		if err == nil {
			err = checkFields(found)
		}
		if err != nil {
			refused = append(refused, fmt.Errorf("%s/%s: %w", model, c, err))
			continue
		}
		observations[c] = found
	}
	if len(refused) > 0 {
		return "", false, errors.Join(append(refused, fmt.Errorf("%s: expected.tsv not written", model))...)
	}
	want := render(observations)
	path := filepath.Join(dir, "expected.tsv")
	have, readErr := os.ReadFile(path)
	if readErr != nil && !errors.Is(readErr, os.ErrNotExist) {
		return "", false, readErr
	}
	state := "unchanged"
	if readErr != nil || !bytes.Equal(have, want) {
		state = "written"
		if check {
			state = "differs"
		}
	}
	out = fmt.Sprintf("%s: %d cases, %d rows, %s (%s)", model, len(cases), bytes.Count(want, []byte("\n"))-1, state, tool)
	switch state {
	case "written":
		if err := os.WriteFile(path, want, 0o644); err != nil {
			return "", false, err
		}
	case "differs":
		d, err := unifiedDiff(path, have, want)
		if err != nil {
			return "", false, err
		}
		out += "\n" + d
	}
	return out, state == "differs", nil
}

func unifiedDiff(path string, have, want []byte) (string, error) {
	scratch, err := os.MkdirTemp("", "oracle-diff-")
	if err != nil {
		return "", err
	}
	defer os.RemoveAll(scratch)
	a, b := filepath.Join(scratch, "a"), filepath.Join(scratch, "b")
	if err := errors.Join(os.WriteFile(a, have, 0o644), os.WriteFile(b, want, 0o644)); err != nil {
		return "", err
	}
	out, err := exec.Command("diff", "-u", "--label", path, "--label", path+" (oracle)", a, b).Output()
	if exit := (*exec.ExitError)(nil); errors.As(err, &exit) && exit.ExitCode() == 1 {
		err = nil
	}
	return strings.TrimSuffix(string(out), "\n"), err
}

func modelOf(dir string) (string, error) {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return "", err
	}
	if filepath.Base(abs) != "Corpus" {
		return "", fmt.Errorf("%s: a corpus directory is .../Models/<M>/Corpus", dir)
	}
	return filepath.Base(filepath.Dir(abs)), nil
}

var caseName = regexp.MustCompile(`^[A-Za-z0-9_-][A-Za-z0-9._-]*$`)

func readCases(dir string) ([]string, error) {
	pins, err := os.ReadFile(filepath.Join(dir, "pins.tsv"))
	if err != nil {
		return nil, err
	}
	var pinned []string
	for n, line := range strings.Split(string(pins), "\n") {
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		c, _, _ := strings.Cut(line, "\t")
		if !caseName.MatchString(c) {
			return nil, fmt.Errorf("pins.tsv:%d: %q is not a case name", n+1, c)
		}
		if slices.Contains(pinned, c) {
			return nil, fmt.Errorf("pins.tsv:%d: case %s is listed twice", n+1, c)
		}
		pinned = append(pinned, c)
	}
	if len(pinned) == 0 {
		return nil, fmt.Errorf("pins.tsv lists no case")
	}
	entries, err := os.ReadDir(filepath.Join(dir, "cases"))
	if err != nil {
		return nil, err
	}
	var files []string
	for _, e := range entries {
		if strings.HasPrefix(e.Name(), ".") {
			continue
		}
		if !e.Type().IsRegular() {
			return nil, fmt.Errorf("cases/%s is not a regular file", e.Name())
		}
		files = append(files, e.Name())
	}
	slices.Sort(pinned)
	if !slices.Equal(files, pinned) {
		return nil, fmt.Errorf("cases/ holds %v, pins.tsv lists %v", files, pinned)
	}
	return pinned, nil
}
