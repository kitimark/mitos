package main

// Raw facts of one package. No type of Go is in them: a string stands for a name, a type or a signature, and two are the same if
// the strings are. `S` is a number in Strs. 0 is the empty string.

type S = int32

type P struct{ F, L, C int32 } // file, line, column

type Facts struct {
	Pkg       string
	Strs      []string
	Lines     []RLine // what is a link already
	Stored    []S
	Own       []S // functions without a receiver
	Dyn       []int32
	Files     []S // made by protoc
	Lits      []RLit
	Spots     []RSpot
	Edges     []REdge
	Calls     []RCall
	Uses      []RUse
	Shapes    []RShape
	Inst      []RInst
	Asked     []S // the type parameters that these facts depend on
	Hubs      []RHub
	Funcs     []RFunc
	Ifaces    []RIface
	Cands     []RCand // types with methods, that an interface can hold
	Types     []RType // types whose values become an interface
	Anys      []RAny
	Gives     []RAny
	LibUse    []RLibUse
	OutTypes  []RCand // of other code
	OutIfaces []ROut
}
type RLine struct {
	Rel, From, To, Hole, Name S
	At                        P
}
type RLit struct {
	Name  S
	Lines []RLine
}
type RSpot struct {
	Key, Name, Unknown, Given S // a key is the same in each package, and one without it is only here
	Fn, Hub                   int32
	Kind                      byte // 0 a place, 1 a function, 2 one written as T.Method, 3 one without a name, 4 a hole
	Written, Outside          bool
	About                     []S
}
type REdge struct {
	To, From int32
	At       P
}
type RCall struct {
	By            []S
	At            P
	Args, Results []int32
	Vals          [][]int32
	On            []int32
}
type RUse struct {
	By []S
	S  int32
	At P
}
type RShape struct {
	Key    S
	Fields []int32
}
type RInst struct {
	P      S
	Direct bool
	Via    []S
}
type Term struct {
	K byte
	N string
	A []Term
}
type RHub struct {
	Of, Key, Name S
	Open, Take    bool
	T             Term
}

// RParam is a parameter, a result or a receiver that holds a function. Core is the hub type in Hubs.
type RParam struct {
	I      int32
	Key    S // of the place, if the function has a name
	Name   S
	Spot   int32 // else the place
	Holder bool
	Core   int32
	At     P
}
type RFunc struct {
	Name, ID, RecvKey, File, Who S
	Outer, Own, Generic          bool
	Iface                        int32 // of the receiver
	NP, NR                       int32
	Ps, Rs                       []RParam
	Recv                         []RParam
	PN                           []S // the name of each parameter, for a method that is compared by its name only
	At                           P
}
type RMeth struct{ ID, Sig S }
type RIface struct {
	Key               S
	M                 []RMeth
	Vague, Constraint bool
}
type RCandM struct {
	ID, Sig  S
	Fn       int32
	Hub, Fld int32 // what `embedded` joins, or -1
}
type RCand struct {
	Key, Who S
	Generic  bool
	M        []RCandM
}
type RType struct {
	Key, NamedKey S
	Iface         int32
	None          bool // of other code, and no interface
	Parts         []int32
	M             []RCandM
}
type RAny struct {
	By             []S
	T              int32
	Who            S
	At             P
	Unknown, Loose bool
}
type RLibUse struct {
	By    []S
	Fn, T int32
	At    P
}
type ROut struct {
	Who     S
	Iface   int32
	Named   bool // a type without parameters, or another name for one
	Declare bool // it is declared here
}
