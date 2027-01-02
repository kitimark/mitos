// A real server and real clients of gRPC, with what runs around an operation. It prints what each client gets to. `web.py` asks the rows for the same.
package main

import (
	"context"
	"fmt"
	"net"
	"strings"
	"sync"
	"time"

	"go.opentelemetry.io/otel/exporters/otlp/otlptrace/otlptracegrpc"
	"go.opentelemetry.io/otel/sdk/trace/tracetest"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/keepalive"
	"google.golang.org/grpc/resolver"
	"google.golang.org/grpc/resolver/manual"
	"google.golang.org/grpc/stats"
	"google.golang.org/grpc/test/bufconn"
	"google.golang.org/protobuf/types/known/emptypb"
)

var lock sync.Mutex
var ran []string

func note(s string) {
	lock.Lock()
	defer lock.Unlock()
	for _, r := range ran {
		if r == s {
			return
		}
	}
	ran = append(ran, s)
}

// What a generator writes for a service.

type Shop interface {
	Get(context.Context, *emptypb.Empty) (*emptypb.Empty, error)
	Put(context.Context, *emptypb.Empty) (*emptypb.Empty, error)
	Watch(grpc.ServerStream) error
}

var shopDesc = grpc.ServiceDesc{
	ServiceName: "shop.Shop",
	HandlerType: (*Shop)(nil),
	Methods: []grpc.MethodDesc{
		{MethodName: "Get", Handler: handleGet},
		{MethodName: "Put", Handler: handlePut},
	},
	Streams: []grpc.StreamDesc{{StreamName: "Watch", Handler: handleWatch, ServerStreams: true}},
}

func handleGet(srv any, ctx context.Context, dec func(any) error, intercept grpc.UnaryServerInterceptor) (any, error) {
	in := new(emptypb.Empty)
	if err := dec(in); err != nil {
		return nil, err
	}
	if intercept == nil {
		return srv.(Shop).Get(ctx, in)
	}
	return intercept(ctx, in, &grpc.UnaryServerInfo{Server: srv, FullMethod: "/shop.Shop/Get"}, func(ctx context.Context, req any) (any, error) {
		return srv.(Shop).Get(ctx, req.(*emptypb.Empty))
	})
}

func handlePut(srv any, ctx context.Context, dec func(any) error, intercept grpc.UnaryServerInterceptor) (any, error) {
	in := new(emptypb.Empty)
	if err := dec(in); err != nil {
		return nil, err
	}
	if intercept == nil {
		return srv.(Shop).Put(ctx, in)
	}
	return intercept(ctx, in, &grpc.UnaryServerInfo{Server: srv, FullMethod: "/shop.Shop/Put"}, func(ctx context.Context, req any) (any, error) {
		return srv.(Shop).Put(ctx, req.(*emptypb.Empty))
	})
}

// The service that an exporter of OpenTelemetry sends to.
type Collector interface {
	Export(context.Context, *emptypb.Empty) (*emptypb.Empty, error)
}

var collectorDesc = grpc.ServiceDesc{
	ServiceName: "opentelemetry.proto.collector.trace.v1.TraceService",
	HandlerType: (*Collector)(nil),
	Methods:     []grpc.MethodDesc{{MethodName: "Export", Handler: handleExport}},
}

func handleExport(srv any, ctx context.Context, dec func(any) error, intercept grpc.UnaryServerInterceptor) (any, error) {
	in := new(emptypb.Empty)
	if err := dec(in); err != nil {
		return nil, err
	}
	return intercept(ctx, in, &grpc.UnaryServerInfo{Server: srv, FullMethod: "/opentelemetry.proto.collector.trace.v1.TraceService/Export"}, func(ctx context.Context, req any) (any, error) {
		return srv.(Collector).Export(ctx, req.(*emptypb.Empty))
	})
}

func handleWatch(srv any, s grpc.ServerStream) error { return srv.(Shop).Watch(s) }

// What a person writes.

type shop struct{}

func (shop) Get(context.Context, *emptypb.Empty) (*emptypb.Empty, error) {
	onGet()
	return &emptypb.Empty{}, nil
}
func (shop) Put(context.Context, *emptypb.Empty) (*emptypb.Empty, error) {
	onPut()
	return &emptypb.Empty{}, nil
}
func (shop) Watch(grpc.ServerStream) error { onWatch(); return nil }

type collector struct{}

func (collector) Export(context.Context, *emptypb.Empty) (*emptypb.Empty, error) {
	onExport()
	return &emptypb.Empty{}, nil
}

func onExport()      { note("onExport") }
func onGet()         { note("onGet") }
func onPut()         { note("onPut") }
func onWatch()       { note("onWatch") }
func serverUnary()   { note("serverUnary") }
func serverChained() { note("serverChained") }
func serverStream()  { note("serverStream") }
func serverStreams() { note("serverStreams") }
func serverStats()   { note("serverStats") }
func clientUnary()   { note("clientUnary") }
func clientChained() { note("clientChained") }
func clientStream()  { note("clientStream") }
func clientStreams() { note("clientStreams") }
func clientStats()   { note("clientStats") }

type watcher struct{ on func() }

func (w watcher) TagRPC(ctx context.Context, _ *stats.RPCTagInfo) context.Context { w.on(); return ctx }
func (w watcher) HandleRPC(context.Context, stats.RPCStats)                       {}
func (w watcher) TagConn(ctx context.Context, _ *stats.ConnTagInfo) context.Context {
	return ctx
}
func (w watcher) HandleConn(context.Context, stats.ConnStats) {}

func server() *grpc.Server {
	s := grpc.NewServer(
		grpc.UnaryInterceptor(func(ctx context.Context, req any, _ *grpc.UnaryServerInfo, next grpc.UnaryHandler) (any, error) {
			serverUnary()
			return next(ctx, req)
		}),
		grpc.ChainUnaryInterceptor(func(ctx context.Context, req any, _ *grpc.UnaryServerInfo, next grpc.UnaryHandler) (any, error) {
			serverChained()
			return next(ctx, req)
		}),
		grpc.StreamInterceptor(func(srv any, s grpc.ServerStream, _ *grpc.StreamServerInfo, next grpc.StreamHandler) error {
			serverStream()
			return next(srv, s)
		}),
		grpc.ChainStreamInterceptor(func(srv any, s grpc.ServerStream, _ *grpc.StreamServerInfo, next grpc.StreamHandler) error {
			serverStreams()
			return next(srv, s)
		}),
		grpc.StatsHandler(watcher{serverStats}),
		grpc.KeepaliveParams(keepalive.ServerParameters{}), grpc.KeepaliveEnforcementPolicy(keepalive.EnforcementPolicy{}), grpc.MaxConcurrentStreams(9), grpc.MaxRecvMsgSize(1<<20), grpc.MaxSendMsgSize(1<<20), grpc.Creds(insecure.NewCredentials()),
	)
	s.RegisterService(&shopDesc, shop{})
	s.RegisterService(&collectorDesc, collector{})
	return s
}

var line = bufconn.Listen(1 << 16)

func dial(more ...grpc.DialOption) *grpc.ClientConn {
	c, err := grpc.NewClient("passthrough:///shop", append(more, grpc.WithTransportCredentials(insecure.NewCredentials()), to())...)
	if err != nil {
		panic(err)
	}
	return c
}
func to() grpc.DialOption {
	return grpc.WithContextDialer(func(ctx context.Context, _ string) (net.Conn, error) { return line.DialContext(ctx) })
}

var watch = &grpc.StreamDesc{StreamName: "Watch", ServerStreams: true}

func drain(s grpc.ClientStream, err error) {
	if err != nil {
		panic(err)
	}
	s.CloseSend()
	s.RecvMsg(new(emptypb.Empty))
}
func must(err error) {
	if err != nil {
		panic(err)
	}
}

// The conn itself, and the interface that generated code has.
func askGet() {
	c := dial()
	defer c.Close()
	must(c.Invoke(context.Background(), "/shop.Shop/Get", new(emptypb.Empty), new(emptypb.Empty)))
}
func askPut() {
	c := dial()
	var i grpc.ClientConnInterface = c
	must(i.Invoke(context.Background(), "/shop.Shop/Put", new(emptypb.Empty), new(emptypb.Empty)))
	c.Target()
	c.GetState()
	c.Connect()
	c.Close()
}
func askWatch() {
	c := dial()
	defer c.Close()
	drain(c.NewStream(context.Background(), watch, "/shop.Shop/Watch"))
}
func askWatchBehind() {
	c := dial()
	defer c.Close()
	var i grpc.ClientConnInterface = c
	drain(i.NewStream(context.Background(), watch, "/shop.Shop/Watch"))
}

func askUnary() {
	c := dial(
		grpc.WithUnaryInterceptor(func(ctx context.Context, m string, req, out any, c *grpc.ClientConn, next grpc.UnaryInvoker, o ...grpc.CallOption) error {
			clientUnary()
			return next(ctx, m, req, out, c, o...)
		}),
		grpc.WithChainUnaryInterceptor(func(ctx context.Context, m string, req, out any, c *grpc.ClientConn, next grpc.UnaryInvoker, o ...grpc.CallOption) error {
			clientChained()
			return next(ctx, m, req, out, c, o...)
		}))
	defer c.Close()
	must(c.Invoke(context.Background(), "/shop.Shop/Get", new(emptypb.Empty), new(emptypb.Empty)))
}
func askStream() {
	c := dial(
		grpc.WithStreamInterceptor(func(ctx context.Context, d *grpc.StreamDesc, c *grpc.ClientConn, m string, next grpc.Streamer, o ...grpc.CallOption) (grpc.ClientStream, error) {
			clientStream()
			return next(ctx, d, c, m, o...)
		}),
		grpc.WithChainStreamInterceptor(func(ctx context.Context, d *grpc.StreamDesc, c *grpc.ClientConn, m string, next grpc.Streamer, o ...grpc.CallOption) (grpc.ClientStream, error) {
			clientStreams()
			return next(ctx, d, c, m, o...)
		}))
	defer c.Close()
	drain(c.NewStream(context.Background(), watch, "/shop.Shop/Watch"))
}
func askStats() {
	c := dial(grpc.WithStatsHandler(watcher{clientStats}), grpc.WithDefaultCallOptions(grpc.WaitForReady(true)), grpc.WithUserAgent("a"), grpc.WithKeepaliveParams(keepalive.ClientParameters{}))
	defer c.Close()
	must(c.Invoke(context.Background(), "/shop.Shop/Get", new(emptypb.Empty), new(emptypb.Empty)))
}
func askOld() {
	r := manual.NewBuilderWithScheme("old")
	r.InitialState(resolver.State{Addresses: []resolver.Address{{Addr: "shop"}}})
	ctx, stop := context.WithTimeout(context.Background(), 5*time.Second)
	defer stop()
	c, err := grpc.DialContext(ctx, "old:///shop", grpc.WithResolvers(r), grpc.WithInsecure(), grpc.WithBlock(), to())
	must(err)
	defer c.Close()
	must(c.Invoke(ctx, "/shop.Shop/Put", new(emptypb.Empty), new(emptypb.Empty)))
}

func export(o ...otlptracegrpc.Option) {
	ctx := context.Background()
	e, err := otlptracegrpc.New(ctx, append(o, otlptracegrpc.WithInsecure(), otlptracegrpc.WithEndpoint("passthrough:///shop"))...)
	must(err)
	must(e.ExportSpans(ctx, tracetest.SpanStubs{{Name: "a"}}.Snapshots()))
	must(e.Shutdown(ctx))
}
func askExport() {
	export(otlptracegrpc.WithDialOption(to(), grpc.WithStatsHandler(watcher{clientStats}), grpc.WithUnaryInterceptor(func(ctx context.Context, m string, req, out any, c *grpc.ClientConn, next grpc.UnaryInvoker, o ...grpc.CallOption) error {
		clientUnary()
		return next(ctx, m, req, out, c, o...)
	})))
}
func askExportBy() {
	c := dial(grpc.WithChainUnaryInterceptor(func(ctx context.Context, m string, req, out any, c *grpc.ClientConn, next grpc.UnaryInvoker, o ...grpc.CallOption) error {
		clientChained()
		return next(ctx, m, req, out, c, o...)
	}))
	defer c.Close()
	export(otlptracegrpc.WithGRPCConn(c))
}

func main() {
	s := server()
	go s.Serve(line)
	for _, t := range []struct {
		name string
		f    func()
	}{{"askGet", askGet}, {"askPut", askPut}, {"askWatch", askWatch}, {"askWatchBehind", askWatchBehind}, {"askUnary", askUnary}, {"askStream", askStream}, {"askStats", askStats}, {"askOld", askOld}, {"askExport", askExport}, {"askExportBy", askExportBy}} {
		ran = nil
		t.f()
		fmt.Printf("%s\t%s\n", t.name, strings.Join(ran, " "))
	}
	s.GetServiceInfo()
	s.GracefulStop()
	s.Stop()
}
