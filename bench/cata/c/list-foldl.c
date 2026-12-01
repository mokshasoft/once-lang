/* bench/cata/c/list-foldl.c — see list-foldl.once */
#include "list.h"
#define G(acc, a) (((acc) * (acc) + (a)) % 1009)
#ifdef REC
static long flO(L *l, long acc) { if (!l->tag) { pfree(l, 3); return acc; } L *n = l->next; long v = l->v; pfree(l, 3); return flO(n, G(acc, v)); }
static long flB(L *l, long acc) { return l->tag ? flB(l->next, G(acc, l->v)) : acc; }
#else
static long flO(L *l, long acc) { while (l->tag) { L *n = l->next; acc = G(acc, l->v); pfree(l, 3); l = n; } pfree(l, 3); return acc; }
static long flB(L *l, long acc) { for (; l->tag; l = l->next) acc = G(acc, l->v); return acc; }
#endif
#ifdef OWNED
static long run(L *xs) { return flO(xs, 0); }
#else
static long run(L *xs) { long a = flB(xs, 0); return a + 1000 * sumL(xs); }
#endif
