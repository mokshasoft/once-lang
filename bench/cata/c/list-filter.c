/* bench/cata/c/list-filter.c — see list-filter.once */
#include "list.h"
#define KEEP(a) ((a) % 3 == 0)
#ifdef REC
static L *filtO(L *l) {
  if (!l->tag) { pfree(l, 3); return nil(); }
  L *r = filtO(l->next); long v = l->v; pfree(l, 3);
  return KEEP(v) ? cons(v, r) : r;
}
static L *filtB(L *l) { if (!l->tag) return nil(); L *r = filtB(l->next); return KEEP(l->v) ? cons(l->v, r) : r; }
#else
/* owned: kept cells relinked in place, dropped ones freed; the hole stays open over a drop */
static L *filtO(L *l) {
  L *head, **hole = &head;
  while (l->tag) { L *n = l->next; if (KEEP(l->v)) { *hole = l; hole = &l->next; } else pfree(l, 3); l = n; }
  *hole = l; return head;
}
static L *filtB(L *l) {
  L *head, **hole = &head;
  for (; l->tag; l = l->next) if (KEEP(l->v)) { L *n = palloc(3); n->tag = 1; n->v = l->v; *hole = n; hole = &n->next; }
  *hole = nil(); return head;
}
#endif
#ifdef OWNED
static long run(L *xs) { return chkL(filtO(xs)); }
#else
static long run(L *xs) { long a = chkL(filtB(xs)); return a + 1000 * sumL(xs); }
#endif
