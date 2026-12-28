// Package connect has the names of connectrpc.com/connect that the generated code uses, and none of what they do. So the
// test needs no download.
package connect

import (
	"context"
	"net/http"
)

const IsAtLeastVersion1_13_0 = true

type (
	HTTPClient interface {
		Do(*http.Request) (*http.Response, error)
	}
	ClientOption  interface{ client() }
	HandlerOption interface{ handler() }
	Option        interface {
		ClientOption
		HandlerOption
	}
	Request[T any]               struct{ Msg *T }
	Response[T any]              struct{ Msg *T }
	ServerStream[T any]          struct{}
	ServerStreamForClient[T any] struct{}
	Client[Req, Res any]         struct{}
	Handler                      struct{}
	Code                         int
	Error                        struct{}
)

const CodeUnimplemented Code = 12

func (*Error) Error() string                                  { return "" }
func NewError(Code, error) *Error                             { return nil }
func WithSchema(any) Option                                   { return nil }
func WithClientOptions(...ClientOption) ClientOption          { return nil }
func WithHandlerOptions(...HandlerOption) HandlerOption       { return nil }
func NewRequest[T any](m *T) *Request[T]                      { return nil }
func (*Handler) ServeHTTP(http.ResponseWriter, *http.Request) {}

func NewClient[Req, Res any](c HTTPClient, url string, o ...ClientOption) *Client[Req, Res] {
	return nil
}
func (*Client[Req, Res]) CallUnary(context.Context, *Request[Req]) (*Response[Res], error) {
	return nil, nil
}
func (*Client[Req, Res]) CallServerStream(context.Context, *Request[Req]) (*ServerStreamForClient[Res], error) {
	return nil, nil
}

func NewUnaryHandler[Req, Res any](procedure string, f func(context.Context, *Request[Req]) (*Response[Res], error), o ...HandlerOption) *Handler {
	return nil
}
func NewServerStreamHandler[Req, Res any](procedure string, f func(context.Context, *Request[Req], *ServerStream[Res]) error, o ...HandlerOption) *Handler {
	return nil
}
