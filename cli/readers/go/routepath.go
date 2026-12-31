package main

import (
	"net/url"
	"slices"
	"strings"
)

// What the path of a route says, in the names that a client uses too: `GET /api/v1/rules`. In a path `{}` is one part whose text is not known,
// and `{**}` at the end is one part or more. The method is `*` if the router takes each one.

// anyPart and anyParts stand for the parameters of a path.
const anyPart, anyParts = "{}", "{**}"

// unknown stands in a text for any other text, also for one with a `/` in it.
const unknown = "\x00"

// another stands in front of a path that is not the one of the request, because something changed it on the way. Then its end says nothing either.
const another = unknown + unknown

// methods are those that a hole counts for, if the method is not known.
var methods = []string{"*", "GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS", "CONNECT", "TRACE", "QUERY"}

// taken is a path with its method. With `below` the route takes everything below the path too.
type taken struct {
	method, path string
	below        bool
}

// names gives the operations. They have no `/` at the end, so `/a/` is `/a`.
func (s taken) names() []string {
	all := []string{s.method + " " + s.path}
	if s.below {
		all = append(all, s.method+" "+strings.TrimSuffix(s.path, "/")+"/"+anyParts)
	}
	return all
}

// under puts a path below another one, which is a text without parameters.
func (s taken) under(prefix string) taken {
	if prefix = strings.TrimRight(prefix, "/"); prefix != "" {
		s.path = strings.TrimSuffix(prefix+s.path, "/")
	}
	return s
}

// muxPattern splits a pattern of `http.ServeMux`, `GET example.com/a/{id}`, into the method and the path. The host is left out.
func muxPattern(pattern string) (method, path string) {
	method, path, ok := strings.Cut(strings.ReplaceAll(pattern, "\t", " "), " ")
	if !ok {
		method, path = "*", pattern
	}
	path = strings.TrimLeft(path, " ")
	if i := strings.IndexByte(path, '/'); i >= 0 && !strings.Contains(path[:i], unknown) {
		path = path[i:]
	}
	return method, path
}

// muxPath reads such a path. It ends in `/` or in `{rest...}` if it takes everything below, and in `{$}` if it does not.
func muxPath(path string) taken {
	s := taken{}
	parts := strings.Split(strings.TrimPrefix(path, "/"), "/")
	last := parts[len(parts)-1]
	if last == "" || last == "{$}" || strings.HasSuffix(last, "...}") {
		s.below = last != "{$}"
		parts = parts[:len(parts)-1]
	}
	parts = slices.DeleteFunc(parts, func(p string) bool { return p == "" })
	for i, p := range parts {
		if strings.HasPrefix(p, "{") && strings.HasSuffix(p, "}") {
			parts[i] = anyPart
		} else if plain, err := url.PathUnescape(p); err == nil && plain != p { // the router compares what a request says without its signs
			if parts[i] = plain; strings.ContainsAny(plain, "/{}") {
				parts[i] = unknown
			}
		}
	}
	s.path = "/" + strings.Join(parts, "/")
	return s
}

// colonPath reads a path like `/label/:name/values`, and `/static/*file` for everything below.
func colonPath(path string) taken { return otherPath(path, true) }

// bracePath reads a path like `/label/{name}/values` or `/label/{name:[a-z]+}`, and `/static/*` for everything below.
func bracePath(path string) taken { return otherPath(path, false) }

func otherPath(path string, colon bool) taken {
	var parts []string
	for path = strings.TrimPrefix(path, "/"); path != ""; {
		end, depth := len(path), 0
		for i, c := range path { // the pattern of a parameter can have a `/`
			if c == '{' && !colon {
				depth++
			} else if c == '}' && !colon {
				depth--
			} else if c == '/' && depth <= 0 {
				end = i
				break
			}
		}
		part := path[:end]
		path = strings.TrimPrefix(path[end:], "/")
		_, pattern, _ := strings.Cut(part, ":")
		switch {
		case colon && strings.Contains(part, "*"), !colon && strings.HasPrefix(part, "*"),
			!colon && strings.Contains(part, "{") && (strings.Contains(pattern, ".*") || strings.Contains(pattern, ".+")): // this can have a `/` in it
			return taken{path: "/" + strings.Join(parts, "/"), below: true}
		case part == "": // two next to each other
		case strings.Contains(part, "{") && !colon, colon && strings.Contains(part, ":"):
			parts = append(parts, anyPart)
		default:
			parts = append(parts, part)
		}
	}
	return taken{path: "/" + strings.Join(parts, "/")}
}

// meets says that a route can get a request for another path, which can have parameters itself.
func (s taken) meets(path string) bool {
	a, b := strings.Split(strings.Trim(s.path, "/"), "/"), strings.Split(strings.Trim(path, "/"), "/")
	if s.path == "/" {
		a = nil
	}
	if path == "/" {
		b = nil
	}
	if len(a) > len(b) || len(a) < len(b) && !s.below {
		return false
	}
	for i := range a {
		if a[i] != b[i] && a[i] != anyPart && b[i] != anyPart {
			return false
		}
	}
	return true
}

// above says that this route is made for less than another one, so `http.ServeMux` prefers it. `takes` says which requests it gets for sure.
func (s taken) above(other taken) bool {
	parts := func(p string) int { return len(strings.FieldsFunc(p, func(c rune) bool { return c == '/' })) }
	return parts(s.path) > parts(other.path) || parts(s.path) == parts(other.path) && !s.below
}

// takes says that it gets each request for a path, which can have parameters.
func (s taken) takes(path string) bool {
	if !s.meets(path) {
		return false
	}
	a, b := strings.Split(strings.Trim(s.path, "/"), "/"), strings.Split(strings.Trim(path, "/"), "/")
	for i := range min(len(a), len(b)) {
		if b[i] == anyPart && a[i] != anyPart {
			return false
		}
	}
	return true
}

// both gives the method of a request that passes two routers, or nothing if there is none. `http.ServeMux` takes HEAD where it takes GET.
func both(outer, inner string) string {
	switch {
	case outer == "*" || outer == inner || outer == "GET" && inner == "HEAD":
		return inner
	case inner == "*":
		return outer
	case strings.Contains(outer+inner, unknown):
		return unknown
	}
	return ""
}

// tail gives what a computed path is known to end with: the last part, if nothing of it is unknown.
func tail(s taken) string {
	if strings.Contains(s.path, another) {
		return ""
	}
	i := strings.LastIndex(s.path, unknown)
	_, after, ok := strings.Cut(s.path[i+len(unknown):], "/")
	if after = last(after); s.below || !ok || after == "" || strings.HasSuffix(after, anyPart) {
		return ""
	}
	return after
}
