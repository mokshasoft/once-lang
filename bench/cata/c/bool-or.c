/* bench/cata/c/bool-or.c — see bool-or.once: all-or over a list of Bool (the list N falses, element
 * BOOL_AT true, 0 = none). Owned: the plain loop, each cell freed. Borrowed: out at the first true
 * (REC: `||`, a tail call). */
#ifndef BOOL_AT
#define BOOL_AT 0
#endif
#define LIST_V(i) ((i) == BOOL_AT ? 1 : 0)
#include "list.h"
#ifdef REC
static long orL(L *l) {
  if (!ISC(l)) { PFREE(l); return 0; }
  long r = orL(l->next); long v = l->v; PFREE(l); return v | r;
}
static long orB(L *l) { return ISC(l) ? (l->v || orB(l->next)) : 0; }
#else
static long orL(L *l) { long a = 0; while (ISC(l)) { L *n = l->next; a |= l->v; PFREE(l); l = n; } PFREE(l); return a; }
static long orB(L *l) { for (; ISC(l); l = l->next) if (l->v) return 1; return 0; }
#endif
#ifdef OWNED
static long run(L *xs) { return orL(xs); }
#else
static long run(L *xs) { long a = orB(xs); return a + 2 * orL(xs); }
#endif
