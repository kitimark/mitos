package main

import (
	"log"
	"net"

	"google.golang.org/grpc"
	"shop.example/server/gen/ordersv1"
	"shop.example/server/orders"
)

func main() {
	l, err := net.Listen("tcp", "localhost:8080")
	if err != nil {
		log.Fatal(err)
	}
	s := grpc.NewServer()
	ordersv1.RegisterOrdersServer(s, &orders.Server{})
	log.Fatal(s.Serve(l))
}
