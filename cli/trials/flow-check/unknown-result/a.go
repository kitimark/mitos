package main

import "unsafe"

type s struct{ g func() }

func mk() func() { return target }

var keep = mk

func setup(p unsafe.Pointer) { cur.g = (*(*func() func())(p))() }

var cur s

func start()  { cur.g() }
func target() { println("HIT") }
func main()   { setup(unsafe.Pointer(&keep)); start() }
