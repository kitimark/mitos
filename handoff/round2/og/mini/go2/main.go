package main

func run(f func(string) bool) bool { return f("a") }

func odd(s string) bool { return s == "" }

func even(s string) bool { return s != "" }

func user() bool { return run(odd) && run(even) }

func main() { user() }
