package main

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestProtoRpc(t *testing.T) {
	const service = "service S { rpc Get(R) returns (stream R); rpc Put(R) returns (R) { option deprecated = true; } }\n"
	bare := []string{"proto.rpc\tservice=S\tmethod=Get", "proto.rpc\tservice=S\tmethod=Put"}
	packaged := []string{"proto.rpc\tpackage=a.b\tservice=S\tmethod=Get", "proto.rpc\tpackage=a.b\tservice=S\tmethod=Put"}
	gaps := []string{"proto.rpc-gap\tmethod=Get", "proto.rpc-gap\tmethod=Put"}
	for _, c := range []struct {
		name, src string
		want      []string
	}{
		{"no package", service, bare},
		{"package", "package a.b;\n" + service, packaged},
		{"package at the end", service + "package a.b;\n", packaged},
		{"comments around the package", "package/**/a.b /**/ ;\n" + service, packaged},
		{"form feed", "package\fa.b;\n" + service, packaged},
		{"space in the package", "package a. b;\n" + service, gaps},
		{"line end in the package", "package a\n.b;\n" + service, gaps},
		{"comment in the package", "package a/*.c*/.b;\n" + service, gaps},
		{"import that is not here", "import \"none.proto\";\npackage a.b;\n" + service, packaged},
		{"no rpc of a service", "package a . b;\nmessage service { optional string rpc = 1; }\nservice S {}\n// " + service, nil},
	} {
		t.Run(c.name, func(t *testing.T) {
			got, err := protoRpc([]byte(c.src))
			if err != nil || !slices.Equal(got, c.want) {
				t.Fatalf("got %q, %v; want %q", got, err, c.want)
			}
		})
	}
	for _, src := range []string{"service S {", "package a; package b;\n", "service S { rpc Get(R); }\n"} {
		if got, err := protoRpc([]byte(src)); err == nil {
			t.Errorf("%q gives %q, want a refusal", src, got)
		}
	}
}

func TestRefresh(t *testing.T) {
	dir := t.TempDir()
	write := func(name, text string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	expected := func() string {
		b, _ := os.ReadFile(filepath.Join(dir, "expected.tsv"))
		return string(b)
	}
	if err := os.Mkdir(filepath.Join(dir, "cases"), 0o755); err != nil {
		t.Fatal(err)
	}
	const header = "# case\ttype\tfield=text...\n"
	write("pins.tsv", "# case\tpath\nb\tb.proto\na\ta.proto\n")
	write("cases/a", "service S { rpc B(R) returns (R); rpc A(R) returns (R); }\n")
	write("cases/b", "message R {}\n")
	const want = header + "a\tproto.rpc\tservice=S\tmethod=A\na\tproto.rpc\tservice=S\tmethod=B\n"

	if _, err := refresh(dir, true); err == nil || expected() != "" {
		t.Fatalf("--check with no expected.tsv: %v, %q", err, expected())
	}
	if out, err := refresh(dir, false); err != nil || out != "ProtoRpc: 2 cases, 2 rows, written" || expected() != want {
		t.Fatalf("%q, %v, %q", out, err, expected())
	}
	if out, err := refresh(dir, true); err != nil || out != "ProtoRpc: 2 cases, 2 rows, unchanged" {
		t.Fatalf("%q, %v", out, err)
	}
	write("cases/b", "message R {\n")
	if _, err := refresh(dir, false); err == nil || !strings.Contains(err.Error(), "b: protocompile refuses it") || expected() != want {
		t.Fatalf("a refused case: %v, %q", err, expected())
	}
	write("cases/b", "message R {}\n")
	write("cases/stray", "message R {}\n")
	if _, err := refresh(dir, false); err == nil || !strings.Contains(err.Error(), "cases/ holds") {
		t.Fatalf("a case with no pin: %v", err)
	}
}

// TestUpstream reads each pinned .proto file of ../testdata/upstream with protoRpc and compares the rows with
// ../testdata/upstream/ProtoRpc.tsv, whose case is the file's repository/path. It fails, and does not skip,
// when a file is not fetched: run ../trace/fetch-pins.sh on ../testdata/upstream first.
func TestUpstream(t *testing.T) {
	const dir = "../testdata/upstream"
	pins, err := os.ReadFile(filepath.Join(dir, "pins.tsv"))
	if err != nil {
		t.Fatal(err)
	}
	var rows []string
	files := 0
	for line := range strings.Lines(string(pins)) {
		cells := strings.Split(strings.TrimSuffix(line, "\n"), "\t")
		if strings.HasPrefix(line, "#") || len(cells) < 4 || !strings.HasSuffix(cells[3], ".proto") {
			continue
		}
		file := cells[0] + "/" + cells[3]
		src, err := os.ReadFile(filepath.Join(dir, "repos", file))
		if err != nil {
			t.Fatalf("%v: run eval/oracle/trace/fetch-pins.sh eval/oracle/testdata/upstream first, which needs the network", err)
		}
		found, err := protoRpc(src)
		if err != nil {
			t.Fatalf("%s: protocompile refuses it: %v", file, err)
		}
		for _, r := range found {
			rows = append(rows, file+"\t"+r)
		}
		files++
	}
	if files == 0 {
		t.Fatal("../testdata/upstream/pins.tsv has no .proto file")
	}
	slices.Sort(rows)
	rows = slices.Compact(rows)
	got := strings.Join(append([]string{"# case\ttype\tfield=text..."}, rows...), "\n") + "\n"
	want, err := os.ReadFile(filepath.Join(dir, "ProtoRpc.tsv"))
	if err != nil {
		t.Fatal(err)
	}
	if got != string(want) {
		t.Fatalf("protocompile reads other rows than ../testdata/upstream/ProtoRpc.tsv:\n%s", got)
	}
}
