/* bench/cata/c/list-mapc.c — see list-mapc.once */
static __attribute__((noinline)) long f(long x) { return (x * 3 + 1) % 1009 + (x * x + 7) % 13 * (x + 5); }
#define F(a) f(a)
#define OUT(a) f(a)
#include "list-map.c"
