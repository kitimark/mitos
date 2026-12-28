// Package shopv1 stands for what protoc-gen-go makes of shop.proto.
package shopv1

type Order struct{}

type file struct{}

func (f file) Services() file     { return f }
func (f file) ByName(string) file { return f }
func (f file) Methods() file      { return f }

var File_shop_v1_shop_proto file
