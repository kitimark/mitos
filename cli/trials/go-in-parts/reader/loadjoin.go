package main

// load puts the facts of one package into the join. After this, each S is a number in the strings of the join.
func (j *join) load(f *Facts) {
	m := make([]S, len(f.Strs))
	for i, x := range f.Strs {
		m[i] = j.s(x)
	}
	s := func(p *S) { *p = m[*p] }
	ss := func(xs []S) {
		for i := range xs {
			xs[i] = m[xs[i]]
		}
	}
	at := func(p *P) {
		if p.F >= 0 {
			p.F = m[p.F]
		}
	}
	lines := func(ls []RLine) {
		for i := range ls {
			l := &ls[i]
			s(&l.Rel)
			s(&l.From)
			s(&l.To)
			s(&l.Hole)
			s(&l.Name)
			at(&l.At)
		}
	}
	lines(f.Lines)
	for _, l := range f.Lines {
		j.emit(l.Rel, l.From, l.To, l.Hole, l.Name, l.At)
	}
	ss(f.Stored)
	for _, n := range f.Stored {
		j.stored[n] = true
	}
	for _, n := range f.Files {
		j.files[m[n]] = true
	}
	for i := range f.Lits {
		l := &f.Lits[i]
		s(&l.Name)
		lines(l.Lines)
		j.lits[l.Name] = l
	}
	for i := range f.Hubs {
		h := &f.Hubs[i]
		s(&h.Of)
		s(&h.Key)
		s(&h.Name)
	}
	ifaces := make([]*jiface, len(f.Ifaces))
	for i := range f.Ifaces {
		x := &f.Ifaces[i]
		s(&x.Key)
		if ifaces[i] = j.ifaces[x.Key]; ifaces[i] == nil {
			for k := range x.M {
				s(&x.M[k].ID)
				s(&x.M[k].Sig)
			}
			ifaces[i] = &jiface{RIface: x}
			j.ifaces[x.Key] = ifaces[i]
		}
	}
	spots := make([]*jspot, len(f.Spots))
	fns := make([]*jfn, len(f.Funcs))
	for i := range f.Funcs {
		x := &f.Funcs[i]
		s(&x.Name)
		s(&x.ID)
		s(&x.RecvKey)
		s(&x.File)
		s(&x.Who)
		at(&x.At)
		ss(x.PN)
		for _, ps := range [][]RParam{x.Ps, x.Rs, x.Recv} {
			for k := range ps {
				s(&ps[k].Key)
				s(&ps[k].Name)
				at(&ps[k].At)
			}
		}
		n := &jfn{RFunc: x, hubs: f.Hubs, spots: spots}
		if x.Iface >= 0 {
			n.iface = ifaces[x.Iface]
		}
		if x.ID == 0 { // it has no name of its own
			fns[i] = n
			continue
		}
		if old := j.fns[x.Name]; old != nil {
			old.Own = old.Own || x.Own
			fns[i] = old
		} else {
			fns[i] = n
			j.fns[x.Name] = n
		}
	}
	for i := range f.Spots {
		x := &f.Spots[i]
		s(&x.Key)
		s(&x.Name)
		s(&x.Unknown)
		s(&x.Given)
		ss(x.About)
		var y *jspot
		switch x.Kind {
		case 0:
			if x.Hub >= 0 {
				h := f.Hubs[x.Hub]
				y = j.hub(h.Of, h, h.Take)
			} else if x.Key != 0 {
				if y = j.keys[x.Key]; y == nil {
					y = &jspot{name: x.Name, has: map[*jspot]bool{}}
					j.keys[x.Key] = y
				}
				if x.Name != 0 {
					y.name = x.Name
				}
			} else {
				y = &jspot{name: x.Name, has: map[*jspot]bool{}}
			}
			if x.Given != 0 {
				y.given = x.Given
			}
		case 1:
			y = j.function(fns[x.Fn])
		case 2:
			g := fns[x.Fn]
			if y = j.exprs[g]; y == nil {
				y = &jspot{name: x.Name, fn: g, expr: true}
				y.has = map[*jspot]bool{y: true}
				j.exprs[g] = y
				if g.Outer {
					j.foreign(g.Who, g, true)
				}
			}
		case 3:
			y = &jspot{name: x.Name, fn: fns[x.Fn], lit: true, about: x.About}
			y.has = map[*jspot]bool{y: true}
			j.litSp = append(j.litSp, y)
		case 4:
			y = &jspot{unknown: x.Unknown}
			y.has = map[*jspot]bool{y: true}
		}
		y.written = y.written || x.Written
		y.outside = y.outside || x.Outside
		spots[i] = y
	}
	get := func(i int32) *jspot {
		if i < 0 {
			return nil
		}
		return spots[i]
	}
	many := func(is []int32) []*jspot {
		out := make([]*jspot, len(is))
		for k, i := range is {
			out[k] = get(i)
		}
		return out
	}
	for i := range f.Funcs {
		if f.Funcs[i].Own {
			g := fns[i]
			for k := range g.Ps {
				j.param(g, &g.Ps[k])
			}
		}
	}
	for _, d := range f.Dyn {
		j.dynamic[fns[d]] = true
	}
	for _, e := range f.Edges {
		at(&e.At)
		j.add(get(e.To), get(e.From), e.At)
	}
	for i := range f.Calls {
		x := &f.Calls[i]
		ss(x.By)
		at(&x.At)
		c := &jcall{args: many(x.Args), results: many(x.Results), by: x.By, at: x.At, done: map[*jspot]bool{}}
		for _, v := range x.Vals {
			c.vals = append(c.vals, many(v))
		}
		j.given = append(j.given, c)
		for _, o := range many(x.On) {
			if o == nil {
				continue
			}
			o.calls = append(o.calls, c)
			for g := range o.has {
				j.call(c, g)
			}
		}
	}
	for _, u := range f.Uses {
		ss(u.By)
		at(&u.At)
		j.uses = append(j.uses, juse{u.By, get(u.S), u.At})
	}
	for _, x := range f.Shapes {
		k := j.s("shape " + j.strs[m[x.Key]])
		for i, y := range many(x.Fields) {
			k2 := hubKey{k, S(i), 9}
			if o := j.hubs[k2]; o == nil {
				j.hubs[k2] = y
			} else {
				j.add(o, y, P{-1, 0, 0})
				j.add(y, o, P{-1, 0, 0})
			}
		}
	}
	meths := func(ms []RCandM) map[S]jmeth {
		out := make(map[S]jmeth, len(ms))
		for _, x := range ms {
			y := jmeth{sig: m[x.Sig], hub: get(x.Hub), fld: get(x.Fld)}
			if x.Fn >= 0 {
				y.fn = fns[x.Fn]
			}
			out[m[x.ID]] = y
		}
		return out
	}
	for _, x := range f.Cands {
		k := m[x.Key]
		if j.cands[k] != nil {
			continue
		}
		c := &jcand{key: k, generic: x.Generic, m: meths(x.M)}
		j.cands[k] = c
		for id := range c.m {
			j.having[id] = append(j.having[id], c)
		}
	}
	n := len(j.types)
	for i := range f.Types {
		t := &jtype{RType: &f.Types[i], m: meths(f.Types[i].M)}
		s(&t.Key)
		s(&t.NamedKey)
		if t.Iface >= 0 {
			t.iface = ifaces[t.Iface]
		}
		j.types = append(j.types, t)
	}
	for _, t := range j.types[n:] {
		for _, p := range t.Parts {
			t.parts = append(t.parts, j.types[n+int(p)])
		}
	}
	for _, l := range [][]RAny{f.Anys, f.Gives} {
		for i := range l {
			ss(l[i].By)
			s(&l[i].Who)
			at(&l[i].At)
		}
	}
	for i := range f.LibUse {
		ss(f.LibUse[i].By)
		at(&f.LibUse[i].At)
	}
	for _, x := range f.OutIfaces {
		it := ifaces[x.Iface]
		if x.Named && len(it.M) > 0 {
			j.outI[it.M[0].ID] = append(j.outI[it.M[0].ID], outIface{m[x.Who], it})
		}
		if x.Declare {
			j.outD = append(j.outD, outIface{m[x.Who], it})
		}
	}
	for _, x := range f.OutTypes {
		j.outT = append(j.outT, &jcand{who: m[x.Who], generic: x.Generic, m: meths(x.M)})
	}
	j.fx = append(j.fx, f)
}

func joined(fs []*Facts) *join {
	j := newJoin()
	for _, f := range fs {
		j.load(f)
	}
	return j
}

// fullOf gives the type parameters that are a function somewhere.
func fullOf(fs []*Facts) map[string]bool {
	is := map[string]bool{}
	via := map[string][]string{}
	var todo []string
	for _, f := range fs {
		for _, x := range f.Inst {
			p := f.Strs[x.P]
			if x.Direct {
				todo = append(todo, p)
			}
			for _, v := range x.Via {
				via[f.Strs[v]] = append(via[f.Strs[v]], p)
			}
		}
	}
	for len(todo) > 0 {
		p := todo[len(todo)-1]
		if todo = todo[:len(todo)-1]; !is[p] {
			is[p] = true
			todo = append(todo, via[p]...)
		}
	}
	return is
}
