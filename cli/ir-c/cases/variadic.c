// yes
#include "head.h"
#include <stdarg.h>
typedef void (*fn)(void);
static void all(int n, ...) { va_list ap; va_start(ap, n); while (n--) { fn f = va_arg(ap, fn); f(); } va_end(ap); }
static void a(void) {}
void start(void) { all(2, a, target); }
