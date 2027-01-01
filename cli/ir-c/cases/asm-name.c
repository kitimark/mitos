// yes
#include "head.h"
void start(void) { __asm__ volatile("sub $136, %%rsp\n call target\n add $136, %%rsp" : : : "memory", "cc", "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"); }
