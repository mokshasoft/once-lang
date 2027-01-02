/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2025-2026 Jonas Claesson
 *
 * bench/sort/c/sort.h — the sort suite's C half: bench/cata's list (cells, pool, consumers) over a
 * pseudo-random input v_i = i * 7919 mod 10007, i = 1 .. LIST_N. A row defines sortO (owned: the
 * input's cells reused) and sortB (borrowed: the input kept); run checks the sorted list's chkL. */
#define LIST_V(i) ((i) * 7919 % 10007)
#include "../../cata/c/list.h"

/* a copy of a borrowed list (destination passing) */
static L *copyL(L *l) {
  L *head, **hole = &head;
  for (; ISC(l); l = l->next) { L *n = palloc(CW); MKC(n); n->v = l->v; *hole = n; hole = &n->next; }
  *hole = nil(); return head;
}
#define SORT_RUN(sortO)                                                   \
  static long run(L *xs) { return chkL(sortO(xs)); }
#define SORT_RUN_B(sortO)                                                 \
  static long run(L *xs) { long a = chkL(sortO(copyL(xs))); return a + 1000 * sumL(xs); }
