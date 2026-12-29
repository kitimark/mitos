package grpc

type MethodDesc struct {
	MethodName string
	Handler    func(x any)
}

type ServiceDesc struct {
	ServiceName string
	HandlerType any
	Methods     []MethodDesc
}

type Server struct{ f func() }

func (s *Server) RegisterService(d *ServiceDesc, x any) { s.f = func() { d.Methods[0].Handler(x) } }

func (s *Server) R() { s.f() }

type ClientConn struct{}

func (c *ClientConn) Invoke(x any, y string, z, w any) error { return nil }
