/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2025-2026 Jonas Claesson
 *
 * bench/audit/c/loop.c — the C equivalent of every loop row of bench/audit (README.md).
 * One driver, the row picked by -DR_<row> (a '-' in the row's name is a '_'). The loop is
 * the Once driver's: N rounds, i from N down to 1, acc := f(i, acc), exit acc % 256.
 * Each f is what a C programmer writes for the construct (gcc -O2 -fwrapv: Once's Int
 * wraps). gcc inlines and folds the plumbing, so most rows equal `iter`: that is the point
 * of the comparison. Closures are a code pointer and an environment, the ν stream a
 * struct with its coalgebra, the one-element list a cell from Once's allocator (pool.h). */
#include <stdint.h>
#include "../../cata/c/pool.h"

typedef int64_t I;

#if defined(R_closure)
typedef struct clo { I (*fn)(const struct clo *, I); I a; } clo;
static I adder_fn(const clo *c, I b) { return c->a + b; }
static clo adder(I a) { clo c = { adder_fn, a }; return c; }
static I app1(clo k, I x) { return k.fn(&k, x); }
#endif

#if defined(R_call)
static I mix(I i, I acc) { return acc * 31 + i; }
#endif

#if defined(R_in_cata_sum) || defined(R_in_cata_gen)
typedef struct cell { struct cell *next; I head; } cell;   /* null nil, link first (D633) */
static I fold1(cell *xs) {                                  /* owned: each cell freed */
  I r = 0;
  /* the one-element list: a recursive fold is one layer */
  while (xs) {
# if defined(R_in_cata_sum)
    r += xs->head;
# else
    r = r * 31 + xs->head;   /* the general fold on one element */
# endif
    cell *n = xs->next; pfree(xs, 2); xs = n;
  }
  return r;
}
#endif

#if defined(R_nu)
typedef struct { I seed; } nat_t;                          /* the coalgebra s -> (s, s + 1) */
static I nat_out(nat_t *s) { I h = s->seed; s->seed = s->seed + 1; return h; }
#endif

#if !defined(R_nu)
static I f(I i, I acc) {
#if defined(R_iter) || defined(R_iter_caseclo) || defined(R_id) || defined(R_compose) \
 || defined(R_pair) || defined(R_case_known) || defined(R_curry_apply) || defined(R_initial)
  return acc * 31 + i;
#elif defined(R_case_eq)
  return i == 7 ? acc * 31 + 1 : acc * 31 + i;
#elif defined(R_const)
  return acc * 31 + i + 12345;
#elif defined(R_terminal)
  return acc * 31 + i + 5;
#elif defined(R_add)
  return acc * 31 + i + i;
#elif defined(R_mul)
  return acc * 31 + i * i;
#elif defined(R_div_var)
  return acc * 31 + 1000003 / i;
#elif defined(R_div_lit)
  return acc * 31 + i / 7;
#elif defined(R_mod_var)
  return acc * 31 + 1000003 % i;
#elif defined(R_mod_lit)
  return acc * 31 + i % 7;
#elif defined(R_inline2)
  return (acc * 31 + i) * 31 + i;
#elif defined(R_call)
  return mix(i, mix(i, acc));
#elif defined(R_closure)
  return app1(adder(acc * 31), app1(adder(0), i));
#elif defined(R_in_cata_sum) || defined(R_in_cata_gen)
  cell *c = palloc(2); c->head = i; c->next = 0;
  return acc * 31 + fold1(c);
#else
# error "no row"
#endif
}
#endif

int main(void) {
  I acc = 0;
#if defined(R_nu)
  nat_t s = { 1 };
  for (I i = N; i != 0; i--) acc = acc * 31 + nat_out(&s);
#else
  for (I i = N; i != 0; i--) acc = f(i, acc);
#endif
  return (int)(acc % 256);
}
