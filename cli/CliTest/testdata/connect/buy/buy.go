// Package buy sends with both versions.
package buy

import (
	"context"

	"connectrpc.com/connect"
	connect2 "connectrpc.com/connect/v2"
	one "shop.test/gen/one/shop/v1"
	oneconnect "shop.test/gen/one/shop/v1/shopv1connect"
	two "shop.test/gen/two/shop/v1"
	twoconnect "shop.test/gen/two/shop/v1/shopv1connect"
)

func Take(ctx context.Context) {
	oneconnect.NewStockClient(nil, "http://stock").Take(ctx, connect.NewRequest(&one.Order{}))
}

func Order(ctx context.Context) {
	twoconnect.NewOrdersClient(connect2.NewClient()).Get(ctx, &two.Order{})
}

func Pay(ctx context.Context) {
	oneconnect.NewBankClient(nil, "http://bank").Pay(ctx, connect.NewRequest(&one.Order{}))
}
