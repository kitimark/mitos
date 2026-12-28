package main

import (
	"context"
	"os"

	"example.test/contracts/gen/statusv1"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
)

func audit(ctx context.Context) error {
	primary, err := grpc.NewClient(os.Getenv("STATUS_ADDR"), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		return err
	}
	defer primary.Close()
	second, err := grpc.NewClient(os.Getenv("AUDIT_ADDR"), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		return err
	}
	defer second.Close()
	live := statusv1.NewStatusClient(primary)
	shadow := statusv1.NewStatusClient(second)
	if _, err := live.Check(ctx, &statusv1.CheckRequest{Component: "live"}); err != nil {
		return err
	}
	_, err = shadow.Check(ctx, &statusv1.CheckRequest{Component: "shadow"})
	return err
}
