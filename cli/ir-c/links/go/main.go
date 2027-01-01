package main

/*
#include "mix.h"
void goBack(void *);
static int twice(int n) { return mix_up(n); }
*/
import "C"

import "fmt"

func target() { fmt.Println("HIT target") }
func back()   { fmt.Println("HIT back") }

//export goSide
func goSide(n C.int) C.int { target(); return n + 1 }

//export goBack
func goBack(p *C.void) { back() }

func goToC()      { fmt.Println(C.mix_up(20)) }
func goToCInGo()  { fmt.Println(C.twice(20)) }
func goCallback() { C.each(C.op(C.goBack), nil) }
func goQuiet()    { C.quiet() }

func main() { goToC(); goToCInGo(); goCallback(); goQuiet() }
