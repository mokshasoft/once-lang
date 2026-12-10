/* bench/cata/c/list-count.c — see list-count.once: the length, `cons x acc = 1 + acc`. */
#include "list.h"
#ifdef REC
static long cntL(L *l) {
  if (!ISC(l)) { PFREE(l); return 0; }
  long r = cntL(l->next); PFREE(l); return 1 + r;
}
static long cntB(L *l) { return ISC(l) ? 1 + cntB(l->next) : 0; }
#else
static long cntL(L *l) { long n = 0; while (ISC(l)) { L *x = l->next; n++; PFREE(l); l = x; } PFREE(l); return n; }
static long cntB(L *l) { long n = 0; for (; ISC(l); l = l->next) n++; return n; }
#endif
#ifdef OWNED
static long run(L *xs) { return cntL(xs); }
#else
static long run(L *xs) { long a = cntB(xs); return a + 1000 * cntL(xs); }
#endif
