package handler

import (
	"context"

	"example.test/contracts/gen/statusv1"
)

type Status struct {
	statusv1.UnimplementedStatusServer
}

func (s *Status) Check(ctx context.Context, request *statusv1.CheckRequest) (*statusv1.CheckResponse, error) {
	return &statusv1.CheckResponse{Ready: request.GetComponent() != ""}, ctx.Err()
}
