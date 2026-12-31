package main

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Which functions a value can be: a function that is kept in one place and called in another.
//
// The method is Andersen's analysis, for the values that hold a function and for nothing else.
//
//  1. Each variable that can hold a function is a place: a field, a variable of a package, a parameter, a result, a local one.
//     All values that it ever has are one set, whatever the order and whatever the struct. A slice, a map, a channel or a
//     pointer is the same place as what is in it.
//     A place for a field of each struct that is made, in place of one for its type, was measured and is not worth it: only two fields made answers much wider,
//     `Run` of cobra (see givesback.go) and `New` of `sync.Pool` (see pools.go). Each other field adds about 1% of the names at most.
//  2. Each assignment, argument, return and so on lets all that is in one place go on to another one.
//  3. A call of a value calls each function in that place. Its arguments go to the parameters of each, and their results come
//     back. This can put functions into more places, so it goes on until nothing is new (`solve`).
//
// A field, a variable of a package and a parameter have a name in the output, and so has a function without a name that is
// kept: `New.func1`. `can-be` leads from a place to what is put there. Results and local variables are left out, and what
// they pass on is linked at once. A function leads to its own parameter by `takes` if it only calls it (see `onlyCalled`).
//
// Two kinds of places stand for code that cannot be followed:
//
//   - `any.(T)`: what becomes an interface value with the type T, and all that an assertion `x.(T)` can give.
//   - `given/<module>.(T)`: the functions of type T that code outside of the repository was given. They can come back from it,
//     and it calls them with others of these.
//
// A call through reflection and a pointer from `unsafe` are holes. If a package does not compile, there are holes for each
// place that it can fill (see `lose`).
//
// Left out, and nothing says so in the output:
//
//   - When code outside of the repository calls what it was given. The function that hands it over has the link.
//   - A function that is given to one module and comes back from another one.
//   - A function in a field that a library copies by a conversion of the whole struct to a type without a name, or to one inside of a function.
//   - A function that is an argument of a call which an extension reads. The extension speaks for it.

// spot is a function or a place for functions.
type spot struct {
	name string // none for a result and a local variable
	// Only a function has these.
	fn        *types.Func
	expr      bool     // written as T.Method, so that the first argument is the receiver
	lit       ast.Node // its text, if it has no name: a function, or the body of a loop over one
	sig       *types.Signature
	unknown   string // why nobody knows what it is
	among     string // then the group of what it can be, if that is not each function that is a value
	in        []from
	out       []*spot
	has       map[*spot]bool // the functions that it can be
	calls     []*call
	byLibrary bool   // a method that code outside of the repository can call
	sent      []line // a method of a client of Connect that is kept: what it sends
	strange   bool   // code that does not compile can call it
	given     string // code outside of the repository, by its package or module, that can call it
}

type from struct {
	s  *spot
	at token.Pos
}

// call is a call of a value. An argument or a result that holds no function is nil.
type call struct {
	args, results []*spot
	site          *site     // where a value is called
	by            []string  // the functions around it, if each argument is in `vals`
	vals          [][]*spot // what is written for each argument
	at            token.Pos
	done          map[*spot]bool
}

func (v *values) add(to, s *spot, at token.Pos) {
	if to == nil || s == nil || to == s || to.has[to] {
		return
	}
	if i, ok := v.edges[[2]*spot{to, s}]; ok {
		if v.r.before(at, to.in[i].at) {
			to.in[i].at = at
		}
		return
	}
	v.edges[[2]*spot{to, s}] = len(to.in)
	to.in = append(to.in, from{s, at})
	s.out = append(s.out, to)
	for f := range s.has {
		v.todo = append(v.todo, [2]*spot{to, f})
	}
}

// both joins two names of one slice, map, channel or pointer: what is put into one is in the other.
func (v *values) both(a, b *spot, at token.Pos) {
	v.add(a, b, at)
	v.add(b, a, at)
}

func single(s *spot) *spot {
	s.has = map[*spot]bool{s: true}
	return s
}

func place(name string) *spot { return &spot{name: name, has: map[*spot]bool{}} }

// solve lets each function go on to all places that it can reach, and joins calls with what they call.
func (v *values) solve() {
	for len(v.todo) > 0 {
		to, f := v.todo[len(v.todo)-1][0], v.todo[len(v.todo)-1][1]
		v.todo = v.todo[:len(v.todo)-1]
		if to.has[f] {
			continue
		}
		to.has[f] = true
		for _, o := range to.out {
			v.todo = append(v.todo, [2]*spot{o, f})
		}
		for _, c := range to.calls {
			v.join(c, f)
		}
		if to.given != "" {
			v.give(to.given, f)
		}
		if to.strange {
			v.loseParams(f)
		}
	}
}

func (v *values) called(s *spot, c *call) {
	s.calls = append(s.calls, c)
	for f := range s.has {
		v.join(c, f)
	}
}

func one(s *spot) []*spot {
	if s == nil {
		return nil
	}
	return []*spot{s}
}

// empty says that nothing is put into a place. If some code does not compile, that is not known.
func (v *values) empty(s *spot) bool { return len(s.has) == 0 && (v.lost == nil || s.name == "") }
