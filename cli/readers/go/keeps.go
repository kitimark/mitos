package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Packages of Go that keep a value, and call it later from another function: `slog.SetDefault` and `slog.Info`, or a client of HTTP and its transport.
//
// No other code shows this, so it is a list. If the repository calls one of `gives`, or sets one of these variables, who calls one of `runs` leads to the
// methods of `it` of every value that became one.
type keeps struct {
	pkg       string
	gives     []string // the names in the package. Without any the repository does not have to do anything
	runs      []string // the same, and `DB.*` for each method of a type
	it        []string // interfaces, by their package and name
	methods   []string // only these methods of the interfaces, or all
	functions string   // it calls functions of this type that it got too
}

var (
	slogPrints   = []string{"Debug", "DebugContext", "Info", "InfoContext", "Warn", "WarnContext", "Error", "ErrorContext", "Log", "LogAttrs"}
	loggerPrints = []string{"Logger.Debug*", "Logger.Info*", "Logger.Warn*", "Logger.Error*", "Logger.Log*", "Logger.Enabled"}
	keepers      = []keeps{
		{pkg: "log/slog", gives: []string{"SetDefault"}, runs: slogPrints, it: []string{"log/slog.Handler"}, methods: []string{"Enabled", "Handle"}},
		{pkg: "log/slog", runs: loggerPrints, it: []string{"log/slog.Handler"}, methods: []string{"Enabled", "Handle"}},
		{pkg: "log/slog", runs: []string{"Logger.With", "Logger.WithGroup"}, it: []string{"log/slog.Handler"}, methods: []string{"WithAttrs", "WithGroup"}},
		{pkg: "flag", gives: []string{"Var", "Func", "BoolFunc", "TextVar", "FlagSet.Var", "FlagSet.Func", "FlagSet.BoolFunc", "FlagSet.TextVar"},
			runs: []string{"Parse", "FlagSet.Parse", "Set", "FlagSet.Set"}, it: []string{"flag.Value", "encoding.TextUnmarshaler"}, functions: "func(string) error"},
		{pkg: "database/sql", gives: []string{"Register"}, runs: []string{"Open", "DB.*", "Conn.*", "Tx.*", "Stmt.*", "Rows.*", "Row.*"}, it: []string{"database/sql/driver.*"}},
		{pkg: "net/http", gives: []string{"DefaultTransport"}, runs: []string{"Get", "Head", "Post", "PostForm"}, it: []string{"net/http.RoundTripper"}},
		{pkg: "net/http", runs: []string{"Client.Do", "Client.Get", "Client.Head", "Client.Post", "Client.PostForm"}, it: []string{"net/http.RoundTripper"}},
	}
	// `log` prints with the default of `log/slog`.
	logPrints = []string{"Print", "Printf", "Println", "Fatal", "Fatalf", "Fatalln", "Panic", "Panicf", "Panicln", "Output"}
)

type runner struct {
	by     []string
	keeper *keeps
	at     token.Pos
}

// inPackage gives the name of a function in its package: `Info` or `DB.Query`.
func inPackage(f *types.Func) string {
	if n := named(receiverType(f)); n != nil {
		return n.Obj().Name() + "." + f.Name()
	}
	return f.Name()
}

func listed(names []string, name string) bool {
	return slices.ContainsFunc(names, func(n string) bool {
		start, all := strings.CutSuffix(n, "*")
		return n == name || all && strings.HasPrefix(name, start)
	})
}

// callOfKeeper notes a call of a function in the list.
func (v *values) callOfKeeper(f *types.Func, at token.Pos) {
	if f.Pkg() == nil {
		return
	}
	path, name := f.Pkg().Path(), inPackage(f)
	for i := range keepers {
		k := &keepers[i]
		if path == k.pkg && listed(k.gives, name) {
			v.lib.keeping[k] = true
		}
		if path == k.pkg && listed(k.runs, name) || i == 0 && path == "log" && listed(logPrints, name) {
			v.lib.runners = append(v.lib.runners, runner{v.around, k, at})
		}
	}
}

// setOfKeeper notes that a variable in the list gets a value.
func (v *values) setOfKeeper(to ast.Expr) {
	o, ok := object(v.info, to).(*types.Var)
	if !ok || o.Pkg() == nil || o.Parent() != o.Pkg().Scope() {
		return
	}
	for i := range keepers {
		if k := &keepers[i]; o.Pkg().Path() == k.pkg && listed(k.gives, o.Name()) {
			v.lib.keeping[k] = true
		}
	}
}

// kept leads from who runs what a package keeps to what it got.
func (l *library) kept(link func(by []string, m *types.Func, at token.Pos, takes bool)) {
	for _, r := range l.runners {
		if len(r.keeper.gives) > 0 && !l.keeping[r.keeper] {
			continue
		}
		for name, ms := range l.gotten {
			if listed(r.keeper.it, name) {
				for m := range ms {
					if r.keeper.methods == nil || slices.Contains(r.keeper.methods, m.Name()) {
						link(r.by, m, r.at, false)
					}
				}
			}
		}
		if h := l.v.hubs[r.keeper.pkg]; h != nil && r.keeper.functions != "" {
			for _, d := range h.all {
				if types.TypeString(d.t, nil) == r.keeper.functions {
					l.v.uses = append(l.v.uses, use{r.by, d.s, r.at})
				}
			}
		}
	}
}
