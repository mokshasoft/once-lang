/* bench/sort/c/sort-merge.c — bottom-up merge sort over the cells (relinked, none allocated):
 * the binary-counter form, bin[k] a sorted run of 2^k cells; stable. */
#include "sort.h"
static L *merge2(L *a, L *b) {
  L *head, **h = &head;
  while (ISC(a) && ISC(b)) {
    if (b->v < a->v) { *h = b; h = &b->next; b = b->next; }
    else { *h = a; h = &a->next; a = a->next; }
  }
  if (ISC(a)) { *h = a; PFREE(b); } else { *h = b; PFREE(a); }
  return head;
}
static L *msort(L *l) {
  L *bin[64]; int top = 0;
  for (int k = 0; k < 64; k++) bin[k] = 0;
  while (ISC(l)) {
    L *c = l; l = l->next; c->next = nil();
    int k = 0;
    while (bin[k]) { c = merge2(bin[k], c); bin[k] = 0; k++; }
    bin[k] = c; if (k + 1 > top) top = k + 1;
  }
  L *r = l;                                     /* the input's nil */
  for (int k = 0; k < top; k++) if (bin[k]) r = merge2(bin[k], r);
  return r;
}
#ifdef OWNED
SORT_RUN(msort)
#else
SORT_RUN_B(msort)
#endif
