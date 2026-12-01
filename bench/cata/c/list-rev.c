/* bench/cata/c/list-rev.c — see list-rev.once */
#include "list.h"
#ifdef REC
/* the accumulator form a C programmer writes (gcc turns the tail call into a loop) */
static L *revO(L *l, L *acc) { if (!l->tag) { pfree(l, 3); return acc; } L *n = l->next; long v = l->v; pfree(l, 3); return revO(n, cons(v, acc)); }
static L *revB(L *l, L *acc) { return l->tag ? revB(l->next, cons(l->v, acc)) : acc; }
#else
/* owned: the links rewired in place; the input's nil freed, acc's nil the terminator */
static L *revO(L *l, L *acc) { while (l->tag) { L *n = l->next; l->next = acc; acc = l; l = n; } pfree(l, 3); return acc; }
static L *revB(L *l, L *acc) { for (; l->tag; l = l->next) acc = cons(l->v, acc); return acc; }
#endif
#ifdef OWNED
static long run(L *xs) { return chkL(revO(xs, nil())); }
#else
static long run(L *xs) { long a = chkL(revB(xs, nil())); return a + 1000 * sumL(xs); }
#endif
