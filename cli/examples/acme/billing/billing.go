package billing

import "acme.example/shop/bus"

type Service struct{}

func (s *Service) Charge(body string) { save(body) }
func save(string)                     {}
func Start(b *bus.Client)             { b.Subscribe("order.created", (&Service{}).Charge) }
