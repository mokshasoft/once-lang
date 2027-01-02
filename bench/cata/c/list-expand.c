/* bench/cata/c/list-expand.c — see list-expand.once */
#include "list.h"
#ifdef REC
static L *expO(L *l) { if (!ISC(l)) { PFREE(l); return nil(); } L *r = expO(l->next); long v = l->v; PFREE(l); return cons(v, cons(v + 1, r)); }
static L *expB(L *l) { return ISC(l) ? cons(l->v, cons(l->v + 1, expB(l->next))) : nil(); }
#else
/* owned: the input cell keeps a, a new cell for a + 1 is linked after it */
static L *expO(L *l) {
  for (L *c = l; ISC(c); ) { L *n = palloc(CW); MKC(n); n->v = c->v + 1; n->next = c->next; c->next = n; c = n->next; }
  return l;
}
static L *expB(L *l) {
  L *head, **hole = &head;
  for (; ISC(l); l = l->next) {
    L *a = palloc(CW), *b = palloc(CW);
    MKC(a); a->v = l->v; a->next = b; MKC(b); b->v = l->v + 1;
    *hole = a; hole = &b->next;
  }
  *hole = nil(); return head;
}
#endif
#ifdef OWNED
static long run(L *xs) { return chkL(expO(xs)); }
#else
static long run(L *xs) { long a = chkL(expB(xs)); return a + 1000 * sumL(xs); }
#endif
