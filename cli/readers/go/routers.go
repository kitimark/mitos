package main

import "go/types"

// The routers that are known, each with its rows. A row was written from the source of the package and compared with what a program does that asks the router
// (the suite `Routes`).

// router is a kind of router.
type router struct {
	pkg, name string
	rows      map[string]row
	path      func(path string) taken
}

// row says where the arguments of a method stand, counted from 1.
type row struct{ path, handler int }

var routers = []*router{
	{"net/http", "ServeMux", map[string]row{"Handle": {path: 1, handler: 2}, "HandleFunc": {path: 1, handler: 2}}, muxPath},
}

func routerOf(t types.Type) *router {
	for _, r := range routers {
		if isType(t, r.pkg, r.name) {
			return r
		}
	}
	return nil
}

// registers gives the router that a method belongs to, and its row. `http.HandleFunc` is a method of the default router.
func registers(f *types.Func) (*router, row, bool) {
	if f == nil || f.Pkg() == nil {
		return nil, row{}, false
	}
	for _, r := range routers {
		if x, ok := r.rows[f.Name()]; ok && f.Pkg().Path() == r.pkg && (f.Signature().Recv() == nil || isType(receiverType(f), r.pkg, r.name)) {
			return r, x, true
		}
	}
	return nil, row{}, false
}
