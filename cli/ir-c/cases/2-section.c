// yes 
#include "head.h"
typedef void (*fn)(void);
#define REGISTER(f) static const fn reg_##f __attribute__((used, section("hooks"))) = f
REGISTER(target);
extern const fn __start_hooks[], __stop_hooks[];
void start(void) { for (const fn *p = __start_hooks; p < __stop_hooks; p++) (*p)(); }
