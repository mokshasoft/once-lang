/* bench/cata/c/list-drop.c — see list-drop.once (the baseline: build + free, or build + sum) */
#include "list.h"
#ifdef OWNED
static long run(L *xs) { freeL(xs); return 0; }
#else
static long run(L *xs) { return sumL(xs); }
#endif
