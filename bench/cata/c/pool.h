/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2025-2026 Jonas Claesson
 *
 * bench/cata/c/pool.h — an allocator like Once's: one 8 MiB region, a bump
 * pointer, a free list per size in words, no headers. The room check on the
 * bump path is the one Once also pays (an exhausted region aborts). */
#include <stdlib.h>

static char region[8 << 20] __attribute__((aligned(16)));
static long bump;
static void *freelist[8];

static inline void *palloc(long w) {
  void *p = freelist[w];
  if (p) { freelist[w] = *(void **)p; return p; }
  if (__builtin_expect(bump + w * 8 > (long)sizeof region, 0)) abort();
  p = region + bump; bump += w * 8;
  return p;
}
static inline void pfree(void *p, long w) { *(void **)p = freelist[w]; freelist[w] = p; }

/* the traversal region (D517 2.): an explicit stack reserved once, outside the
 * cells' region; a cata that would overflow it aborts here (the fallback, pointer
 * reversal, is not prototyped) */
static long tstack[1 << 20];
#define TPUSH(sp, x) do { if (__builtin_expect((sp) == (long)(sizeof tstack / sizeof *tstack), 0)) abort(); tstack[(sp)++] = (long)(x); } while (0)
