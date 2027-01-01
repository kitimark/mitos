// yes 
#include "head.h"
#include <stdarg.h>
typedef void (*fn)(void);
static void run(int n, va_list ap) { while (n--) va_arg(ap, fn)(); }
static void all(int n, ...) { va_list ap; va_start(ap, n); run(n, ap); va_end(ap); }
void start(void) { all(1, target); }
