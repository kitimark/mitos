package main

import "context"

type basket struct{}

func (basket) Check(ctx context.Context) bool {
	return ctx.Err() == nil
}
