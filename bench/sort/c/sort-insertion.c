/* bench/sort/c/sort-insertion.c — see sort-insertion.once: each cell, from the last, relinked into
 * the sorted list by a pointer-to-pointer walk (x before the first y with x <= y). */
#include "sort.h"
static L *isort(L *l) {
  L *s = nil(), *end;
  long sp = 0;
  while (ISC(l)) { TPUSH(sp, l); l = l->next; }      /* the cata takes the last cell first */
  end = l;
  while (sp) {
    L *c = (L *)tstack[--sp], **h = &s;
    while (ISC(*h) && (*h)->v < c->v) h = &(*h)->next;
    c->next = *h; *h = c;
  }
  PFREE(end);
  return s;
}
#ifdef OWNED
SORT_RUN(isort)
#else
SORT_RUN_B(isort)
#endif
