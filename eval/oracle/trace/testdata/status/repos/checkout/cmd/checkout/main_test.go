package main

import (
	"context"
	"net"
	"testing"

	"example.test/contracts/gen/statusv1"
	"google.golang.org/grpc"
)

type fakeStatus struct {
	statusv1.UnimplementedStatusServer
}

func (*fakeStatus) Check(context.Context, *statusv1.CheckRequest) (*statusv1.CheckResponse, error) {
	return &statusv1.CheckResponse{Ready: true}, nil
}

func TestReady(t *testing.T) {
	listener, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	server := grpc.NewServer()
	statusv1.RegisterStatusServer(server, &fakeStatus{})
	go server.Serve(listener)
	defer server.Stop()
	t.Setenv("STATUS_ADDR", listener.Addr().String())
	if err := ready(context.Background()); err != nil {
		t.Fatal(err)
	}
}
