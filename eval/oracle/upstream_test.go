package main

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// upstream holds one fixture for each model whose oracle is checked on upstream files:
// testdata/upstream/<M>/pins.tsv names each file at its commit and blob, and want.tsv lists the rows
// that the oracle of <M> reads, with the file's repository/path as the case. No upstream file is
// committed here: trace/fetch-pins.sh puts them in testdata/upstream/<M>/repos/, which Git ignores.
const upstream = "testdata/upstream"

// readHere lists the models of upstream/ whose oracle is in this module. ProtoRpc's is in protorpc/,
// whose TestUpstream reads testdata/upstream/ProtoRpc, and GoMod's is eval/diff, whose lake test
// reads testdata/upstream/GoMod.
var readHere = []string{"DeployBinding", "GhaUses", "GoEnv", "GoGrpcClient", "GoGrpcConn", "GoGrpcServer", "GoGrpcStub", "GoImport", "LeanImport"}

// upstreamFiles gives each file of a fixture's pins.tsv as repository/path, and fails, and does not
// skip, when one is not fetched, so that a run without the files is never a pass.
func upstreamFiles(t *testing.T, dir string) []string {
	t.Helper()
	pins, err := os.ReadFile(filepath.Join(dir, "pins.tsv"))
	if err != nil {
		t.Fatal(err)
	}
	var files []string
	for line := range strings.Lines(string(pins)) {
		if strings.HasPrefix(line, "#") {
			continue
		}
		cells := strings.Split(strings.TrimSuffix(line, "\n"), "\t")
		if len(cells) != 6 {
			t.Fatalf("%s/pins.tsv: %q has %d cells, want 6", dir, line, len(cells))
		}
		file := cells[0] + "/" + cells[3]
		if _, err := os.Stat(filepath.Join(dir, "repos", file)); err != nil {
			t.Fatalf("%v: run eval/oracle/trace/fetch-pins.sh eval/oracle/%s first, which needs the network", err, dir)
		}
		files = append(files, file)
	}
	if len(files) == 0 {
		t.Fatalf("%s/pins.tsv names no file", dir)
	}
	return files
}

// TestUpstreamFixtures says that each fixture of upstream/ is read by a test.
func TestUpstreamFixtures(t *testing.T) {
	entries, err := os.ReadDir(upstream)
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, e := range entries {
		names = append(names, e.Name())
	}
	want := append(slices.Clone(readHere), "GoMod", "ProtoRpc")
	slices.Sort(want)
	if !slices.Equal(names, want) {
		t.Fatalf("%s holds %v, and the tests read %v", upstream, names, want)
	}
}

// TestUpstream reads each fixture's files with the oracle of its model, which refresh.go names, and
// compares the rows with the fixture's want.tsv.
func TestUpstream(t *testing.T) {
	for _, model := range readHere {
		t.Run(model, func(t *testing.T) {
			dir := filepath.Join(upstream, model)
			files := upstreamFiles(t, dir)
			var paths []string
			for _, file := range files {
				paths = append(paths, filepath.Join(dir, "repos", file))
			}
			readings, err := oracles[model].read(paths)
			if err != nil {
				t.Fatal(err)
			}
			if len(readings) != len(files) {
				t.Fatalf("%d readings for %d files", len(readings), len(files))
			}
			observations := map[string][]Observation{}
			for i, r := range readings {
				if r.err != nil {
					t.Fatalf("%s: %v", files[i], r.err)
				}
				if err := checkFields(r.observations); err != nil {
					t.Fatalf("%s: %v", files[i], err)
				}
				observations[files[i]] = r.observations
			}
			path := filepath.Join(dir, "want.tsv")
			want, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			if got := render(observations); string(got) != string(want) {
				diff, err := unifiedDiff(path, want, got)
				if err != nil {
					t.Fatal(err)
				}
				t.Fatalf("the oracle reads other rows than %s:\n%s", path, diff)
			}
		})
	}
}
