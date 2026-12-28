package main

import (
	"context"
	"os"

	"example.test/contracts/gen/statusv1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
)

func dynamic(ctx context.Context, method string) error {
	conn, err := grpc.NewClient(os.Getenv("STATUS_ADDR"), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		return err
	}
	defer conn.Close()
	return conn.Invoke(ctx, method, &statusv1.CheckRequest{}, &statusv1.CheckResponse{})
}
