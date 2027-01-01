// yes 
#include "head.h"
typedef void (*fn)(void); typedef fn *row;
static void a(void) {}
static fn r0[] = { a }, r1[] = { a, target }; static row rows[] = { r0, r1 };
void start(void) { for (int i = 0; i < 2; i++) for (int j = 0; j <= i; j++) rows[i][j](); }
