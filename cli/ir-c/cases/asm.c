// yes
#include "head.h"
void start(void) { void (*f)(void) = target; __asm__ volatile("sub $136, %%rsp\n call *%0\n add $136, %%rsp" : : "r"(f) : "memory", "cc", "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"); }
