// Command stock serves the stock with version 2.
package main

import (
	"context"

	"connectrpc.com/connect/v2"
	shopv1 "shop.test/gen/two/shop/v1"
	"shop.test/gen/two/shop/v1/shopv1connect"
)

type Stock struct{}

func (*Stock) Take(context.Context, *shopv1.Order) (*shopv1.Order, error) { return count(), nil }

func count() *shopv1.Order { return nil }

func main() {
	shopv1connect.RegisterStockHandler(connect.NewServer(), &Stock{})
}
