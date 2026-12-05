/* bench/cata/c/list-filter.c — see list-filter.once */
#include "list.h"
#define KEEP(a) ((a) % 3 == 0)
#ifdef REC
static L *filtO(L *l) {
  if (!ISC(l)) { PFREE(l); return nil(); }
  L *r = filtO(l->next); long v = l->v; PFREE(l);
  return KEEP(v) ? cons(v, r) : r;
}
static L *filtB(L *l) { if (!ISC(l)) return nil(); L *r = filtB(l->next); return KEEP(l->v) ? cons(l->v, r) : r; }
#else
/* owned: kept cells relinked in place, dropped ones freed; the hole stays open over a drop */
static L *filtO(L *l) {
  L *head, **hole = &head;
  while (ISC(l)) { L *n = l->next; if (KEEP(l->v)) { *hole = l; hole = &l->next; } else PFREE(l); l = n; }
  *hole = l; return head;
}
static L *filtB(L *l) {
  L *head, **hole = &head;
  for (; ISC(l); l = l->next) if (KEEP(l->v)) { L *n = palloc(CW); MKC(n); n->v = l->v; *hole = n; hole = &n->next; }
  *hole = nil(); return head;
}
#endif
#ifdef OWNED
static long run(L *xs) { return chkL(filtO(xs)); }
#else
static long run(L *xs) { long a = chkL(filtB(xs)); return a + 1000 * sumL(xs); }
#endif
