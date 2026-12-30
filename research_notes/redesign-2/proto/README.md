Prototypes, not for `main`.

- `objreach.go`: reads object files. It needs a copy of `cmd/internal/goobj` (without `funcinfo.go`, and with `BuiltinName` alone in
  `builtin.go`), `cmd/internal/bio` and `reloctype.go` of `cmd/internal/objabi`, as `obj/goobj`, `obj/bio` and `obj/reloc`.
  Its input: `go list -export -deps -gcflags=all=-l -f '{{.ImportPath}}<tab>{{.Export}}' <main package>`, with `main` as the path of the main package.
- `asks.go`: each interface that the standard library asks a value for and that another package declares, or none.
