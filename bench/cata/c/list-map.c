/* bench/cata/c/list-map.c — see list-map.once */
#ifndef CW
#include "list.h"
#endif
#ifndef F      /* (list-mapb, list-mapc, list-mapf: the same map at another element's function) */
#define F(a) ((a) * 3 + 1)
#endif
#ifndef OUT
#define OUT(a) (a)
#endif
#ifdef REC
static L *mapO(L *l) { if (!ISC(l)) { PFREE(l); return nil(); } L *r = mapO(l->next); long v = l->v; PFREE(l); return cons(F(v), r); }
static L *mapB(L *l) { return ISC(l) ? cons(F(l->v), mapB(l->next)) : nil(); }
#else
/* owned: in place, no allocation */
static L *mapO(L *l) { for (L *c = l; ISC(c); c = c->next) c->v = F(c->v); return l; }
/* borrowed: destination passing, the new cell's link the hole the loop fills next */
static L *mapB(L *l) {
  L *head, **hole = &head;
  for (; ISC(l); l = l->next) { L *n = palloc(CW); MKC(n); n->v = F(l->v); *hole = n; hole = &n->next; }
  *hole = nil(); return head;
}
#endif
#ifdef OWNED
static long run(L *xs) { return OUT(chkL(mapO(xs))); }
#else
static long run(L *xs) { long a = chkL(mapB(xs)); return OUT(a + 1000 * sumL(xs)); }
#endif
