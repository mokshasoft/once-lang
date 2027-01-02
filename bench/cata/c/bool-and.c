/* bench/cata/c/bool-and.c — see bool-and.once: all-and over a list of Bool (0 = false, 1 = true; the
 * list N trues, element BOOL_AT false, 0 = none). Owned: the plain loop, each cell freed. Borrowed:
 * out at the first false (REC: `&&`, a tail call). */
#ifndef BOOL_AT
#define BOOL_AT 0
#endif
#define LIST_V(i) ((i) == BOOL_AT ? 0 : 1)
#include "list.h"
#ifdef REC
static long andL(L *l) {
  if (!ISC(l)) { PFREE(l); return 1; }
  long r = andL(l->next); long v = l->v; PFREE(l); return v & r;
}
static long andB(L *l) { return ISC(l) ? (l->v && andB(l->next)) : 1; }
#else
static long andL(L *l) { long a = 1; while (ISC(l)) { L *n = l->next; a &= l->v; PFREE(l); l = n; } PFREE(l); return a; }
static long andB(L *l) { for (; ISC(l); l = l->next) if (!l->v) return 0; return 1; }
#endif
#ifdef OWNED
static long run(L *xs) { return andL(xs); }
#else
static long run(L *xs) { long a = andB(xs); return a + 2 * andL(xs); }
#endif
