// Package connect has the names of connectrpc.com/connect/v2 that the generated code uses, and none of what they do.
package connect

import "context"

type (
	StreamType int
	Code       int
	Spec       struct {
		StreamType StreamType
		Schema     any
		Procedure  string
	}
	ClientStream interface {
		Receive(any) error
		Close() error
	}
	ServerStream interface {
		Receive(any) error
		SendHeaders() error
		Send(any) error
	}
	ServerFunc func(context.Context, Spec, ServerStream) error
	Method     struct {
		Spec    Spec
		Handler ServerFunc
	}
	Client struct{}
	Server struct{}
)

const (
	StreamTypeUnary StreamType = iota
	StreamTypeServer
	CodeUnimplemented Code = 12
)

func NewError(Code, string) error { return nil }
func NewClient() *Client          { return nil }
func NewServer() *Server          { return nil }

func (*Client) CallUnary(ctx context.Context, s Spec, req, res any) error { return nil }
func (*Client) CallServerStream(ctx context.Context, s Spec, req any) (ClientStream, error) {
	return nil, nil
}
func (*Server) Register(...Method)           {}
func (*Server) SetUnknownHandler(ServerFunc) {}
