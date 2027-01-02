/* bench/sort/c/sort-heap.c — leftist-heap sort: each element inserted (a melded singleton), then
 * the minimum popped n times onto the output's tail. Heap nodes (rank, v, l, r) are one allocation
 * per element; the list's cells are reused for the output. */
#include "sort.h"
typedef struct H { long rank, v; struct H *l, *r; } H;
static long rk(H *h) { return h ? h->rank : 0; }
static H *meld(H *a, H *b) {
  if (!a) return b; if (!b) return a;
  if (b->v < a->v) { H *t = a; a = b; b = t; }
  a->r = meld(a->r, b);
  if (rk(a->l) < rk(a->r)) { H *t = a->l; a->l = a->r; a->r = t; }
  a->rank = rk(a->r) + 1;
  return a;
}
static L *hsort(L *l) {
  H *h = 0; L *cells = 0, *end;
  while (ISC(l)) {
    L *n = l->next;
    H *s = palloc(4); s->rank = 1; s->v = l->v; s->l = s->r = 0;
    h = meld(h, s);
    l->next = cells; cells = l; l = n;           /* the cells kept for the output */
  }
  end = l;
  L *head, **hole = &head;
  while (h) {
    L *c = cells; cells = c->next;
    c->v = h->v; *hole = c; hole = &c->next;
    H *t = h; h = meld(h->l, h->r); pfree(t, 4);
  }
  *hole = end;
  return head;
}
#ifdef OWNED
SORT_RUN(hsort)
#else
SORT_RUN_B(hsort)
#endif
