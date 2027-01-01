// yes 
#include "head.h"
void set_hook(void (*f)(void)); void run_hook(void);
void start(void) { set_hook(target); run_hook(); }
//- b.c
static void (*hook)(void);
void set_hook(void (*f)(void)) { hook = f; }
void run_hook(void) { if (hook) hook(); }
