package orders

import "acme.example/shop/bus"

const Created = "order." + "created"

func Create(b *bus.Client) { b.Publish(Created, "1") }
