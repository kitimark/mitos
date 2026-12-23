package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// upstream is the fixture of the upstream gRPC stubs and .proto files that the GoGrpcStub and
// ProtoRpc oracles are checked on. pins.tsv names each file at its commit and blob, and no upstream
// file is committed here: trace/fetch-pins.sh puts them in testdata/upstream/repos/, which Git ignores.
const upstream = "testdata/upstream"

// upstreamFiles gives each pinned file whose path ends in suffix, as repository/path, and fails, and
// does not skip, when one is not fetched, so that a run without the files is never a pass.
func upstreamFiles(t *testing.T, suffix string) []string {
	t.Helper()
	pins, err := os.ReadFile(filepath.Join(upstream, "pins.tsv"))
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
			t.Fatalf("pins.tsv: %q has %d cells, want 6", line, len(cells))
		}
		if !strings.HasSuffix(cells[3], ".pb.go") && !strings.HasSuffix(cells[3], ".proto") {
			t.Fatalf("pins.tsv: %s is neither a .pb.go nor a .proto file, so no test reads it", cells[3])
		}
		if !strings.HasSuffix(cells[3], suffix) {
			continue
		}
		file := cells[0] + "/" + cells[3]
		if _, err := os.Stat(filepath.Join(upstream, "repos", file)); err != nil {
			t.Fatalf("%v: run eval/oracle/trace/fetch-pins.sh eval/oracle/testdata/upstream first, which needs the network", err)
		}
		files = append(files, file)
	}
	if len(files) == 0 {
		t.Fatalf("pins.tsv has no %s file", suffix)
	}
	return files
}

// TestUpstreamGoGrpcStub reads each pinned stub with the GoGrpcStub oracle and compares the rows
// with testdata/upstream/GoGrpcStub.tsv, whose case is the file's repository/path.
func TestUpstreamGoGrpcStub(t *testing.T) {
	observations := map[string][]Observation{}
	for _, file := range upstreamFiles(t, ".pb.go") {
		found, err := goGrpcStub(filepath.Join(upstream, "repos", file))
		if err != nil {
			t.Fatalf("%s: %v", file, err)
		}
		if err := checkFields(found); err != nil {
			t.Fatalf("%s: %v", file, err)
		}
		observations[file] = found
	}
	want, err := os.ReadFile(filepath.Join(upstream, "GoGrpcStub.tsv"))
	if err != nil {
		t.Fatal(err)
	}
	if got := render(observations); string(got) != string(want) {
		diff, err := unifiedDiff(filepath.Join(upstream, "GoGrpcStub.tsv"), want, got)
		if err != nil {
			t.Fatal(err)
		}
		t.Fatalf("the oracle reads other rows than testdata/upstream/GoGrpcStub.tsv:\n%s", diff)
	}
}
