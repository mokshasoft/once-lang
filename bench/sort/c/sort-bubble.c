/* bench/sort/c/sort-bubble.c — see sort-bubble.once: n passes, each floating the minimum of the
 * list to the front (payloads swapped in place), every pass over the whole list. */
#include "sort.h"
static L *bsort(L *l) {
  long n = 0, sp = 0;
  for (L *c = l; ISC(c); c = c->next) n++;
  for (long p = 0; p < n; p++) {
    for (L *c = l; ISC(c); c = c->next) TPUSH(sp, c);   /* from the back, as the fold */
    for (sp--; sp > 0; sp--) {
      L *b = (L *)tstack[sp], *a = (L *)tstack[sp - 1];
      if (b->v < a->v) { long t = a->v; a->v = b->v; b->v = t; }
    }
    sp = 0;
  }
  return l;
}
#ifdef OWNED
SORT_RUN(bsort)
#else
SORT_RUN_B(bsort)
#endif
