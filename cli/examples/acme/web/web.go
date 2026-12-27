package web

import (
	"acme.example/shop/bus"
	"acme.example/shop/orders"
)

func Checkout(b *bus.Client) { orders.Create(b) }
func Refund(b *bus.Client, name string) { b.Publish("refund."+name, "1") }
