// no
#include "head.h"
void (*hook)(void);
void set(void) { hook = target; }
void start(void) { if (hook) hook(); puts("x"); }
