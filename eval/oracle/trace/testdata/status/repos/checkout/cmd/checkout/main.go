package main

import (
	"context"
	"log"
	"os"

	"example.test/contracts/gen/statusv1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
)

func main() {
	if err := ready(context.Background()); err != nil {
		log.Fatal(err)
	}
}

func ready(ctx context.Context) error {
	conn, err := grpc.NewClient(os.Getenv("STATUS_ADDR"), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		return err
	}
	defer conn.Close()
	client := statusv1.NewStatusClient(conn)
	orders, err := client.Check(ctx, &statusv1.CheckRequest{Component: "orders"})
	if err != nil {
		return err
	}
	payments, err := client.Check(ctx, &statusv1.CheckRequest{Component: "payments"})
	if err != nil {
		return err
	}
	log.Printf("orders %t, payments %t, basket %t", orders.GetReady(), payments.GetReady(), basket{}.Check(ctx))
	return nil
}
