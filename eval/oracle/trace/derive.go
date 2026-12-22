package trace

import (
	"path"
	"slices"
	"strings"
)

var questions = []string{"operation", "registrations", "definitions", "destination", "source"}

// view keeps the observations that a case admits, with their IDs unchanged.
func (l *labels) view(v variant) []observation {
	var out []observation
	for _, o := range l.observations {
		if (o.layer == "base" || slices.Contains(v.layers, o.layer)) && !slices.Contains(v.remove, o.file()) &&
			!slices.Contains(v.skip, o.file()) && !slices.Contains(v.withdraw, o.id) {
			out = append(out, o)
		}
	}
	return out
}

func (l *labels) gapsOf(v variant, question string) []string {
	var ids []string
	for _, g := range l.gaps {
		if g.variant == v.name && slices.Contains(g.questions, question) {
			ids = append(ids, g.id)
		}
	}
	return ids
}

type facts []observation

func (fs facts) pick(role, kind string, keep func(observation) bool) facts {
	var out facts
	for _, o := range fs {
		if o.kind == kind && (role == "" || o.role == role) && keep(o) {
			out = append(out, o)
		}
	}
	return out
}

func ids(os ...observation) []string {
	var out []string
	for _, o := range os {
		out = append(out, o.id)
	}
	return out
}

// link follows a qualified name such as statusv1.NewStatusClient through the import that its file
// declares and the go.mod of the module that holds the package.
type link struct {
	importing, requirement, module observation
	hasRequirement                 bool
	dir                            string
	name                           string
}

func (k link) support() []string {
	if k.hasRequirement {
		return ids(k.importing, k.requirement, k.module)
	}
	return ids(k.importing)
}

func (fs facts) resolve(from observation, qualified string) []link {
	qualifier, name, _ := strings.Cut(qualified, ".")
	var out []link
	for _, imp := range fs.pick("", "import", func(o observation) bool {
		alias := o.text("alias")
		if alias == "" {
			alias = path.Base(o.text("package"))
		}
		return o.file() == from.file() && alias == qualifier
	}) {
		for _, mod := range fs.pick("", "module", func(observation) bool { return true }) {
			dir, ok := strings.CutPrefix(imp.text("package"), mod.text("module")+"/")
			if !ok {
				continue
			}
			if mod.repo == from.repo {
				out = append(out, link{importing: imp, module: mod, dir: dir, name: name})
				continue
			}
			for _, req := range fs.pick("", "requirement", func(o observation) bool {
				return o.repo == from.repo && o.text("module") == mod.text("module")
			}) {
				out = append(out, link{imp, req, mod, true, dir, name})
			}
		}
	}
	return out
}

func (fs facts) program(o observation) (string, string, bool) {
	for _, mod := range fs.pick("", "module", func(m observation) bool { return m.repo == o.repo }) {
		return mod.text("module") + "/" + path.Dir(o.path), mod.id, true
	}
	return "", "", false
}

func join(parts ...[]string) []string {
	var out []string
	for _, p := range parts {
		for _, id := range p {
			if !slices.Contains(out, id) {
				out = append(out, id)
			}
		}
	}
	return out
}

func distinct(as []answer) []string {
	var out []string
	for _, a := range as {
		if !slices.Contains(out, a.value) {
			out = append(out, a.value)
		}
	}
	return out
}

// derive recomputes every answer about one call site from the labelled observations alone.
func (l *labels) derive(v variant, site, environment string) (map[string][]answer, map[string][]string) {
	fs := facts(l.view(v))
	got, reasons := map[string][]answer{}, map[string][]string{}
	add := func(q, value string, support []string) { got[q] = append(got[q], answer{q, value, support}) }
	at := slices.IndexFunc(fs, func(o observation) bool { return o.id == site })
	if at < 0 {
		return got, reasons
	}
	call := fs[at]
	sameFunction := func(o observation) bool {
		return o.file() == call.file() && o.text("function") == call.text("function")
	}
	start, connection := ids(call), call.text("receiver")
	if call.kind == "invoke" {
		reasons["operation"] = []string{"method-not-literal"}
	} else {
		for _, client := range fs.pick("", "client", func(o observation) bool {
			return sameFunction(o) && o.text("name") == call.text("receiver")
		}) {
			start, connection = ids(call, client), client.text("connection")
			for _, k := range fs.resolve(client, client.text("constructor")) {
				service := strings.TrimSuffix(strings.TrimPrefix(k.name, "New"), "Client")
				for _, wire := range fs.pick("generated", "wire", func(o observation) bool {
					return o.repo == k.module.repo && path.Dir(o.path) == k.dir &&
						o.text("name") == service+"_"+call.text("method")+"_FullMethodName"
				}) {
					operation := wire.text("operation")
					rpcs := fs.pick("", "rpc", func(o observation) bool {
						return "/"+o.text("package")+"."+o.text("service")+"/"+o.text("method") == operation
					})
					support := join(start, k.support(), ids(wire), ids(rpcs...))
					add("operation", operation, support)
					fs.servers(k, service, call.text("method"), support, add)
				}
			}
		}
		if got["operation"] == nil {
			reasons["operation"] = []string{"no-client-source"}
		}
	}
	unknown := got["operation"] == nil
	for _, q := range []string{"registrations", "definitions"} {
		if unknown {
			reasons[q] = []string{"unknown-operation"}
		} else if got[q] == nil {
			reasons[q] = []string{"no-registration"}
		}
	}

	any := func(observation) bool { return true }
	environments := fs.pick("production", "workload", any)
	for _, conn := range fs.pick("", "connection", func(o observation) bool {
		return sameFunction(o) && o.text("name") == connection
	}) {
		key := conn.text("key")
		if key == "" {
			reasons["destination"] = []string{"no-service-mapping"}
			break
		}
		program, module, _ := fs.program(call)
		for _, w := range environments {
			if w.text("environment") != environment || w.text("program") != program {
				continue
			}
			for _, b := range fs.pick("production", "binding", func(o observation) bool {
				return o.text("environment") == environment && o.text("workload") == w.text("workload") && o.text("key") == key
			}) {
				add("destination", environment+"/"+b.text("service"), join(start, ids(conn), []string{module, w.id, b.id}))
			}
		}
	}
	if got["destination"] == nil && reasons["destination"] == nil {
		switch {
		case environment == "-":
			reasons["destination"] = []string{"no-environment-selected"}
		case !slices.ContainsFunc(environments, func(o observation) bool { return o.text("environment") == environment }):
			reasons["destination"] = []string{"unknown-environment"}
		default:
			reasons["destination"] = []string{"no-binding"}
		}
	}

	if unknown {
		reasons["source"] = append(reasons["source"], "unknown-operation")
	}
	if got["destination"] == nil {
		reasons["source"] = append(reasons["source"], "no-destination")
	}
	if len(distinct(got["destination"])) > 1 {
		reasons["source"] = append(reasons["source"], "destination-conflict")
	}
	for _, target := range distinct(got["destination"]) {
		service, found := strings.TrimPrefix(target, environment+"/"), false
		for _, w := range environments {
			if w.text("environment") != environment || w.text("workload") != service {
				continue
			}
			for _, d := range got["definitions"] {
				reg := fs[slices.IndexFunc(fs, func(o observation) bool {
					return o.kind == "registration" && slices.Contains(d.support, o.id)
				})]
				if program, _, _ := fs.program(reg); program != w.text("program") {
					continue
				}
				found = true
				for _, t := range got["destination"] {
					if t.value == target {
						add("source", w.text("program")+" -> "+d.value, join(t.support, ids(w), d.support))
					}
				}
			}
		}
		if !found && !unknown {
			reasons["source"] = append(reasons["source"], "no-registration:"+service)
		}
	}
	return got, reasons
}

func (fs facts) servers(client link, service, method string, operation []string, add func(q, value string, support []string)) {
	for _, reg := range fs.pick("production", "registration", func(observation) bool { return true }) {
		for _, k := range fs.resolve(reg, reg.text("register")) {
			if k.name != "Register"+service+"Server" || k.module.id != client.module.id || k.dir != client.dir {
				continue
			}
			program, module, _ := fs.program(reg)
			support := join(operation, ids(reg), k.support(), []string{module})
			add("registrations", program, support)
			for _, h := range fs.resolve(reg, reg.text("handler")) {
				for _, def := range fs.pick("production", "handler", func(o observation) bool {
					return o.repo == h.module.repo && path.Dir(o.path) == h.dir &&
						o.text("receiver") == h.name && o.text("method") == method
				}) {
					add("definitions", h.importing.text("package")+"."+h.name+"."+method, join(support, h.support(), ids(def)))
				}
			}
		}
	}
}

func judge(question string, as []answer, reasons, gaps []string) outcome {
	o := outcome{"one", "no", reasons, gaps}
	switch n := len(distinct(as)); {
	case n == 0:
		o.outcome = "unresolved"
	case n > 1 && question == "registrations":
		o.outcome = "alternatives"
	case n > 1:
		o.outcome = "conflict"
	case len(reasons) == 0 && len(gaps) == 0:
		o.unique = "yes"
	}
	return o
}
