package main

import "strings"

func hole(n int) int { return n }

func run(f func(string) bool, g func(string) bool) bool { return f("a") && g("b") }

func odd(s string) bool { return s == "" }

func even(s string) bool { return s != "" }

func user() bool { return run(odd, even) }

func fact(n int) int {
	if n == 0 {
		return 1
	}
	return n * fact(n-1)
}

func owner() string {
	hole(1)
	return strings.Map(func(r rune) rune {
		hole(2)
		return r
	}, "x")
}

func main() { user(); fact(3); owner() }
