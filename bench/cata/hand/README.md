# bench/cata/hand — the ideal code per cata row, written by hand first

Plan 0.159 (D620): codegen first, proof after. For each row of the cata suite (`../README.md`), we
write the best x86_64 we can by hand, measure it against Once and C, and list the transformations it
uses and the semantic fact each one rests on. The ideal code is designed from principles, not from
today's runtime: where today's allocator, cell layout or ABI forces slower code, a variant measures
the alternative. Only when **every** row has its ideal code do we change the compiler, once for the
whole set of shapes, and then decide what to prove.

## Build and measure

Each `.s` file is a whole program (`once_main`) against Once's runtime: `_start` sets `%r15` (the
heap, growing up) and `%rsp` (the stack, growing down) in one 8 MiB region; the exit stub takes the
status in `%rdi`. Link it with the host and syscall objects that `once build --save-temps` leaves:

```
as --defsym LIST_N=20000 [--defsym OWNED=1] list-map-A.s -o x.o
ld -o x.bin x.o <prog>.bin.Host.Linux.o <prog>.bin.Interpretations.Linux.Syscalls.o
./measure.sh x.bin        # exit, instructions:u, best-of-5 cycles:u, .text bytes
```

## list-map (2026-12-05, x86_64)

| N = 20000 | instructions | cycles | code |
|---|---|---|---|
| owned: Once `--vcode` | 23 902 781 | 10 249 778 | ~27 KB |
| owned: C recursive (`c-rec`) | 1 133 240 | 1 407 127 | |
| owned: C best shape (`c-best`) | 968 089 | 786 939 | |
| owned: **hand A** (today's layout) | **680 155** | **506 869** | 226 B |
| owned: **hand B** (ideal layout) | **660 105** | **447 198** | 168 B |
| borrowed: Once `--vcode` | 33 083 715 | 14 144 027 | ~31 KB |
| borrowed: C recursive | 1 613 400 | 2 059 630 | |
| borrowed: C best shape | 1 349 167 | 1 001 810 | |
| borrowed: **hand A** | **1 040 292** | **772 424** | 374 B |
| borrowed: **hand B** | **1 000 194** | **662 124** | 265 B |

At N = 50000 the ratios hold (owned: c-best 2.17 M / 1.57 M cycles; A 1.70 M / 1.29 M; B 1.65 M /
1.17 M. Borrowed: c-best 3.12 M / 2.09 M; A 2.60 M / 1.94 M; B 2.50 M / 1.59 M). All exits equal C's.

Once today, owned, N = 20000: **100 018 allocations and as many frees** (gdb counts): 40 002
three-word list cells (the build's, and the map's fresh cell per element — **no in-place reuse**)
and ~20 000 each of five-, six- and seven-word cells (the build loop's per-step closures). The
ideal: 20 001 allocations (the build), none in the map.

### What the ideal code does, and the fact each step rests on

1. **A cata over a list is a loop**, no call per layer. A store or associative-reduce algebra is a
   forward loop. A general algebra over an **owned** list reverses the links going down and folds
   coming back, so it needs no stack and no room checks (`chk`). *Fact:* the algebra's shape
   (store / reduce / read, README table), and ownership of the input.
2. **In place, for a linear cata whose output layer fits the consumed cell** (owned map
   `List Int → List Int`: load, `3v+1`, store, next; **0 alloc, 0 free, 0 copy**). A layer that
   does not fit (`List Int → List (Int × Int)`) allocates the new cell and frees the old one, still
   with no copying beyond the fields. *Fact:* linearity (the input cell is dead after the layer),
   and the output cell's size class ≤ the input's (Events' `r-cata-reuse`, A8, is the semantics).
3. **Destination passing for a borrowed store-cata**: one forward loop, the new cell's link the
   hole the next round fills. *Fact:* the algebra stores the tail's result in a field.
4. **Loop state in registers**: the cursor, the hole, the accumulator, the free-list head.
5. **Allocation inlined**: pop the size's free list (a register), else bump with the room check
   on that path only; free = push. *Fact:* the size class is known at compile time.
6. **The build loop (an `ana` server loop) fused**: no step closure per element.
7. **Layout B: nil is the null pointer, a cons cell 2 words** (payload, link; no tag word, no
   nil cell). Only 3–4 % fewer instructions, but 12–18 % fewer cycles and a third less memory.
   *Fact:* a μ type whose one constructor has no payload; the tag is known from the pointer.
   A compiler change (the layout of such μ types).

## Next

Every other row, owned and borrowed, before any compiler change: list-sum, list-foldl,
list-filter, list-expand, list-rev, list-general, list-scan, list-drop, then the tree rows; and a
linear list map whose layer does not fit (`List Int → List (Int × Int)`).
