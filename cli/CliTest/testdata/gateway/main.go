// Command shop answers requests of HTTP through a gateway of gRPC. For each request in its arguments it writes the operation that the server got.
package main

import (
	"context"
	"fmt"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"

	"github.com/grpc-ecosystem/grpc-gateway/v2/runtime"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/health/grpc_health_v1"

	"shop/gen"
	"shop/twin"
)

var got string

type health struct {
	grpc_health_v1.UnimplementedHealthServer
}

func (health) Check(context.Context, *grpc_health_v1.HealthCheckRequest) (*grpc_health_v1.HealthCheckResponse, error) {
	got = "grpc.health.v1.Health/Check"
	return &grpc_health_v1.HealthCheckResponse{}, nil
}

func (health) List(context.Context, *grpc_health_v1.HealthListRequest) (*grpc_health_v1.HealthListResponse, error) {
	got = "grpc.health.v1.Health/List"
	return &grpc_health_v1.HealthListResponse{}, nil
}

func must(register func(context.Context, *runtime.ServeMux, *grpc.ClientConn) error, m *runtime.ServeMux, c *grpc.ClientConn) {
	if err := register(context.Background(), m, c); err != nil {
		panic(err)
	}
}

func version(http.ResponseWriter, *http.Request, map[string]string) { got = "shop.version" }

func handler(c *grpc.ClientConn) http.Handler {
	g := runtime.NewServeMux()
	must(gen.RegisterHealthHandler, g, c)
	must(twin.RegisterItemsHandler, g, c)
	must(twin.RegisterOrdersHandler, g, c)
	g.HandlePath("GET", "/v1/version/{of}", version)
	m := http.NewServeMux()
	m.Handle("/v1/", g)
	return m
}

func main() {
	s := grpc.NewServer(grpc.UnknownServiceHandler(func(_ any, s grpc.ServerStream) error { // those of `twin`
		method, _ := grpc.MethodFromServerStream(s)
		got = strings.TrimPrefix(method, "/")
		return nil
	}))
	grpc_health_v1.RegisterHealthServer(s, health{})
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		panic(err)
	}
	go s.Serve(l)
	c, err := grpc.NewClient(l.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		panic(err)
	}
	h := handler(c)
	for _, q := range os.Args[1:] {
		got = ""
		method, path, _ := strings.Cut(q, " ")
		h.ServeHTTP(httptest.NewRecorder(), httptest.NewRequest(method, path, nil))
		fmt.Printf("%s\t%s\n", q, got)
	}
}
