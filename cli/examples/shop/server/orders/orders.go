// Package orders serves the orders of the shop.
package orders

import (
	"context"

	"shop.example/server/gen/ordersv1"
	"shop.example/server/store"
)

type Server struct {
	ordersv1.UnimplementedOrdersServer
}

func (s *Server) Get(_ context.Context, r *ordersv1.GetRequest) (*ordersv1.GetResponse, error) {
	return &ordersv1.GetResponse{Title: store.Find(r.Id)}, nil
}

func (s *Server) Cancel(_ context.Context, r *ordersv1.CancelRequest) (*ordersv1.CancelResponse, error) {
	store.Remove(r.Id)
	return &ordersv1.CancelResponse{}, nil
}
