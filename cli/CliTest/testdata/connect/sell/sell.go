// Command sell serves orders with version 1.
package main

import (
	"context"
	"net/http"

	"connectrpc.com/connect"
	shopv1 "shop.test/gen/one/shop/v1"
	"shop.test/gen/one/shop/v1/shopv1connect"
)

type Orders struct {
	shopv1connect.UnimplementedOrdersHandler
}

// break
func (*Orders) Get(context.Context, *connect.Request[shopv1.Order]) (*connect.Response[shopv1.Order], error) {
	load()
	return nil, nil
}

func load() {}

func main() {
	mux := http.NewServeMux()
	mux.Handle(shopv1connect.NewOrdersHandler(&Orders{}))
}
