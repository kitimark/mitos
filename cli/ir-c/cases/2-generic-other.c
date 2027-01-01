// no 
#include "head.h"
static void i(void) { target(); } static void d(void) {}
#define CALL(x) _Generic((x), int: i, double: d)()
void start(void) { CALL(1.0); }
void other(void) { CALL(1); }
