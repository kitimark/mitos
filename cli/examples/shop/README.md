# A web page in TypeScript, and its server in Go

The page calls the operation `shop.orders.v1.Orders/Get` with Connect, and the server registers it with gRPC. Copy this folder
to a Git repository of its own, name `go.mod.txt` there `go.mod`, run `npm ci --prefix web`, and ask:

    mitos ask OrderPage.open             # from the page to the Go method that serves it
    mitos ask store.Find --back          # from a function of the server back to the page

`web/gen` and `server/gen` are made from `proto/` by `buf generate`, with `protoc-gen-es` 2.17, `protoc-gen-go` 1.36.11 and
`protoc-gen-go-grpc` 1.6.0. `go.mod.txt` has this name because `go.mod` would make a Go module of this repository.
