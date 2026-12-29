package main

import (
	"cmp"
	"fmt"
	"go/version"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/mod/modfile"
	"golang.org/x/mod/module"
	"golang.org/x/tools/go/packages"
)

// config loads a module with a go.mod that is made from what is known.
func (o *repository) config(p repair, at string) packages.Config {
	// It says that a folder of the cache has no other go.mod, and Go only lets it if this is not its cache.
	env := append(os.Environ(), "GOWORK=off", "GOPROXY=off", "GOTOOLCHAIN=local", "GOMODCACHE="+filepath.Join(o.goroot, "none"))
	here := strings.Fields(o.version)[0]
	lang := func(v string) string {
		if v == "" {
			return "1.16" // what Go takes
		}
		if version.Compare("go"+v, here) > 0 {
			return strings.TrimPrefix(here, "go")
		}
		return v
	}
	files := map[string][]byte{}
	top, main := lang(p.version), &strings.Builder{}
	if p.version == "" {
		top = lang(strings.TrimPrefix(version.Lang(here), "go"))
	}
	for _, name := range slices.Sorted(maps.Keys(p.folders)) {
		v := ""
		if f, _ := readMod(filepath.Join(p.folders[name], "go.mod")); f != nil && f.Go != nil {
			v = f.Go.Version
		}
		v = lang(v)
		if version.Compare("go"+v, "go"+top) > 0 {
			top = v
		}
		files[filepath.Join(p.folders[name], "go.mod")] = fmt.Appendf(nil, "module %s\ngo %s\n", modfile.AutoQuote(name), v)
		_, major, _ := module.SplitPathVersion(name)
		fmt.Fprintf(main, "require %s %s\nreplace %[1]s => %[3]s\n", modfile.AutoQuote(name), cmp.Or(module.PathMajorPrefix(major), "v0")+".0.0", modfile.AutoQuote(p.folders[name]))
	}
	files[filepath.Join(at, "go.mod")] = fmt.Appendf(nil, "module %s\ngo %s\n%s", modfile.AutoQuote(p.name), top, main)
	return packages.Config{Env: env, BuildFlags: []string{"-mod=readonly"}, Overlay: files}
}
