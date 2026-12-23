// Command protorpc writes the expected.tsv of the ProtoRpc corpus. protocompile parses each case to
// a FileDescriptorProto, and the rows are the methods of its services. It is a module of its own
// because eval/oracle has no requirements. See ../README.md.
package main

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/bufbuild/protocompile/ast"
	"github.com/bufbuild/protocompile/parser"
	"github.com/bufbuild/protocompile/reporter"
)

const usage = `usage: protorpc [--check] <corpus dir>
  Rewrites <corpus dir>/expected.tsv, or nothing when a case is refused.
  --check writes nothing, and fails when the file would change.`

func main() {
	args := os.Args[1:]
	check := len(args) > 0 && args[0] == "--check"
	if check {
		args = args[1:]
	}
	if len(args) != 1 || strings.HasPrefix(args[0], "-") {
		fmt.Fprintln(os.Stderr, usage)
		os.Exit(2)
	}
	out, err := refresh(args[0], check)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	fmt.Println(out)
}

func refresh(dir string, check bool) (string, error) {
	cases, err := readCases(dir)
	if err != nil {
		return "", err
	}
	var rows []string
	var refused []error
	for _, c := range cases {
		src, err := os.ReadFile(filepath.Join(dir, "cases", c))
		if err != nil {
			return "", err
		}
		found, err := protoRpc(src)
		if err != nil {
			refused = append(refused, fmt.Errorf("%s: protocompile refuses it: %w", c, err))
		}
		for _, r := range found {
			rows = append(rows, c+"\t"+r)
		}
	}
	if len(refused) > 0 {
		return "", errors.Join(append(refused, errors.New("expected.tsv not written"))...)
	}
	slices.Sort(rows)
	rows = slices.Compact(rows)
	want := []byte(strings.Join(append([]string{"# case\ttype\tfield=text..."}, rows...), "\n") + "\n")
	path := filepath.Join(dir, "expected.tsv")
	have, err := os.ReadFile(path)
	if err != nil && !errors.Is(err, os.ErrNotExist) {
		return "", err
	}
	state := "unchanged"
	if !bytes.Equal(have, want) {
		if check {
			return "", fmt.Errorf("%s differs from what protocompile reads", path)
		}
		if err := os.WriteFile(path, want, 0o644); err != nil {
			return "", err
		}
		state = "written"
	}
	return fmt.Sprintf("ProtoRpc: %d cases, %d rows, %s", len(cases), len(rows), state), nil
}

// readCases gives the cases of pins.tsv, which are exactly the files of cases/.
func readCases(dir string) ([]string, error) {
	pins, err := os.ReadFile(filepath.Join(dir, "pins.tsv"))
	if err != nil {
		return nil, err
	}
	var pinned []string
	for line := range strings.Lines(string(pins)) {
		if c, _, ok := strings.Cut(line, "\t"); ok && !strings.HasPrefix(line, "#") {
			pinned = append(pinned, c)
		}
	}
	slices.Sort(pinned)
	entries, err := os.ReadDir(filepath.Join(dir, "cases"))
	if err != nil {
		return nil, err
	}
	var files []string
	for _, e := range entries {
		files = append(files, e.Name())
	}
	if len(pinned) == 0 || !slices.Equal(files, pinned) {
		return nil, fmt.Errorf("cases/ holds %v, pins.tsv lists %v", files, pinned)
	}
	return pinned, nil
}

// protoRpc gives the rows of one file, without their case.
func protoRpc(src []byte) ([]string, error) {
	handler := reporter.NewHandler(nil)
	file, err := parser.Parse("case", bytes.NewReader(src), handler)
	if err != nil {
		return nil, err
	}
	parsed, err := parser.ResultFromAST(file, true, handler)
	if err != nil {
		return nil, err
	}
	descriptor := parsed.FileDescriptorProto()
	whole := packageIsWhole(file)
	var rows []string
	for _, service := range descriptor.GetService() {
		for _, method := range service.GetMethod() {
			switch {
			case !whole:
				rows = append(rows, "proto.rpc-gap\tmethod="+method.GetName())
			case descriptor.Package == nil:
				rows = append(rows, fmt.Sprintf("proto.rpc\tservice=%s\tmethod=%s", service.GetName(), method.GetName()))
			default:
				rows = append(rows, fmt.Sprintf("proto.rpc\tpackage=%s\tservice=%s\tmethod=%s",
					descriptor.GetPackage(), service.GetName(), method.GetName()))
			}
		}
	}
	return rows, nil
}

// packageIsWhole says that the source of the package's name is the name itself, or that there is no
// package. A name with whitespace or a comment between its parts has a longer source.
func packageIsWhole(file *ast.FileNode) bool {
	for _, decl := range file.Decls {
		if clause, ok := decl.(*ast.PackageNode); ok {
			return file.NodeInfo(clause.Name).RawText() == string(clause.Name.AsIdentifier())
		}
	}
	return true
}
