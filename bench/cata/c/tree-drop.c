/* bench/cata/c/tree-drop.c — see tree-drop.once (the baseline: grow + free, or grow + sum) */
#include "tree.h"
#ifdef OWNED
static long run(T *t) { freeT(t); return 0; }
#else
static long run(T *t) { return sumT(t); }
#endif
