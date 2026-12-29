package main

import "google.golang.org/grpc"

type S interface{ F() }

type T struct{}

func (T) F() { panic(1) }

func h(x any) { x.(S).F() }

var d = grpc.ServiceDesc{ServiceName: "a.S", HandlerType: (*S)(nil), Methods: []grpc.MethodDesc{{MethodName: "F", Handler: h}}}

func main() {
	s := &grpc.Server{}
	r := s.RegisterService
	r(&d, T{})
	s.R()
}

func k(c *grpc.ClientConn) { c.Invoke(nil, "/a.S/F", nil, nil) }
