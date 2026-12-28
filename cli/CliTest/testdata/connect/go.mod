module shop.test

go 1.25

require (
	connectrpc.com/connect v1.0.0
	connectrpc.com/connect/v2 v2.0.0
)

replace (
	connectrpc.com/connect => ./lib/connect
	connectrpc.com/connect/v2 => ./lib/connect2
)
