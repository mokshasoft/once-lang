/* bench/cata/c/list-general.c — see list-general.once */
#include "list.h"
#define G(r, a) (((r) * (r) + (a)) % 1009)
#ifdef REC
static long genO(L *l) { if (!ISC(l)) { PFREE(l); return 0; } long r = genO(l->next); long v = l->v; PFREE(l); return G(r, v); }
static long genB(L *l) { if (!ISC(l)) return 0; long r = genB(l->next); return G(r, l->v); }
#else
/* the backward pass: payloads on the traversal stack, folded on the way back */
static long genO(L *l) {
  long sp = 0, r = 0;
  while (ISC(l)) { L *n = l->next; TPUSH(sp, l->v); PFREE(l); l = n; }
  PFREE(l);
  while (sp) { long a = tstack[--sp]; r = G(r, a); }
  return r;
}
static long genB(L *l) {
  long sp = 0, r = 0;
  for (; ISC(l); l = l->next) TPUSH(sp, l->v);
  while (sp) { long a = tstack[--sp]; r = G(r, a); }
  return r;
}
#endif
#ifdef OWNED
static long run(L *xs) { return genO(xs); }
#else
static long run(L *xs) { long a = genB(xs); return a + 1000 * sumL(xs); }
#endif
