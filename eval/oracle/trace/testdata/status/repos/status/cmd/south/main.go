package main

import (
	"log"
	"net"

	"example.test/contracts/gen/statusv1"
	"example.test/status/internal/handler"
	"google.golang.org/grpc"
)

func main() {
	listener, err := net.Listen("tcp", ":50051")
	if err != nil {
		log.Fatal(err)
	}
	server := grpc.NewServer()
	statusv1.RegisterStatusServer(server, &handler.Status{})
	log.Fatal(server.Serve(listener))
}
