// Two servers. The first one has an interceptor for unary calls and one for streams, and each of its operations has its own handler.
package main

import (
	"context"

	"google.golang.org/grpc"
)

type FeedServer interface {
	Get(any)
	Put(any)
	Watch(any)
	See(any)
}
type feed struct{}

func (feed) Get(any)   { got() }
func (feed) Put(any)   { put() }
func (feed) Watch(any) { watched() }
func (feed) See(any)   { saw() }
func got()             {}
func put()             {}
func watched()         {}
func saw()             {}
func seen()            {}
func streamed()        {}

func feedGet(srv any, ctx context.Context, _ func(any) error, i grpc.UnaryServerInterceptor) (any, error) {
	h := func(context.Context, any) (any, error) { srv.(FeedServer).Get(nil); return nil, nil }
	if i == nil {
		return h(ctx, nil)
	}
	return i(ctx, nil, nil, h)
}
func feedPut(srv any, ctx context.Context, _ func(any) error, i grpc.UnaryServerInterceptor) (any, error) {
	h := func(context.Context, any) (any, error) { srv.(FeedServer).Put(nil); return nil, nil }
	if i == nil {
		return h(ctx, nil)
	}
	return i(ctx, nil, nil, h)
}
func feedWatch(srv any, s grpc.ServerStream) error { srv.(FeedServer).Watch(s); return nil }
func feedSee(srv any, s grpc.ServerStream) error   { srv.(FeedServer).See(s); return nil }

var feedDesc = grpc.ServiceDesc{ServiceName: "f.Feed", HandlerType: (*FeedServer)(nil),
	Methods: []grpc.MethodDesc{{MethodName: "Get", Handler: feedGet}, {MethodName: "Put", Handler: feedPut}},
	Streams: []grpc.StreamDesc{{StreamName: "Watch", Handler: feedWatch, ServerStreams: true}, {StreamName: "See", Handler: feedSee, ServerStreams: true}}}

type OtherServer interface{ Do(any) }
type other struct{}

func (other) Do(any) { done() }
func done()          {}
func otherDo(srv any, ctx context.Context, _ func(any) error, i grpc.UnaryServerInterceptor) (any, error) {
	h := func(context.Context, any) (any, error) { srv.(OtherServer).Do(nil); return nil, nil }
	if i == nil {
		return h(ctx, nil)
	}
	return i(ctx, nil, nil, h)
}

var otherDesc = grpc.ServiceDesc{ServiceName: "o.Other", HandlerType: (*OtherServer)(nil), Methods: []grpc.MethodDesc{{MethodName: "Do", Handler: otherDo}}}

func logs(ctx context.Context, req any, _ *grpc.UnaryServerInfo, h grpc.UnaryHandler) (any, error) {
	seen()
	return h(ctx, req)
}
func logsStream(srv any, s grpc.ServerStream, _ *grpc.StreamServerInfo, h grpc.StreamHandler) error {
	streamed()
	return h(srv, s)
}

func main() {
	s := grpc.NewServer(grpc.UnaryInterceptor(logs), grpc.StreamInterceptor(logsStream))
	s.RegisterService(&feedDesc, feed{})
	s.Serve(nil)
	t := grpc.NewServer()
	t.RegisterService(&otherDesc, other{})
	t.Serve(nil)
}
