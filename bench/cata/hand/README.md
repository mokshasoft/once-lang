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

## Every row (`run.sh`, results-2026-12-05.txt)

`list-common.s` and `tree-common.s` hold the shared half in the ideal layout: the build (the main's
`ana` loop fused; the tree grower with its copies, as C's), the consumers (`sumL`/`sumT` consume,
`sumB` reads, `chk*`), and inlined size-class allocation (free-list heads in `%r14`/`%r13`). Each
`<row>.s` defines `run`. `run.sh [ROW...]` builds each row owned and borrowed and checks that the
hand code and C agree on the exit code. It then measures the hand code against C's best shape in
the same layout (`c-null`: `../c/{list,tree}.h -DNULLNIL`, the layout a C programmer writes) and in
Once's layout today (`c-best`). The measures are whole-program instructions and cycles, plus **the
row alone**: the least of 15 TSC readings around `run`, from `TIMING` builds of both. Default C
builds are byte-identical to before both switches. Every hand row also agrees with C at
N / depth 0, 1, 2, 3 and 7.

| row | owned (linear) | borrowed |
|---|---|---|
| list sum, drop, foldl | forward loop; the list **spliced** onto the free list at the end | read loop |
| list map | **in place** (0 alloc / free / copy) | destination passing, 1 alloc/elem |
| list mapw (`Int → Int × Int`) | destination passing, 1 alloc of the larger cell/elem; the input spliced away | the same, input kept |
| list filter | kept cells relinked in place, dropped freed | destination passing, 1 alloc/kept |
| list expand | cell reused for x, 1 alloc for x+1 | 2 alloc/elem |
| list rev | links rewired in place, 0 alloc | 1 alloc/elem onto acc |
| list general, chk | links reversed down; fold up; reversed chain spliced | links reversed down; fold + **restore** up |
| list scan | reversed down; up: acc, payload rewritten, link restored | reversed down; up: a cell per element from the end |
| tree sum, drop | pre-order worklist (hardware stack, non-null right children only), free each | the same, read |
| tree height | worklist of (node, depth), non-null right children only (a null one's leaf never sets the max) | the same |
| tree general, chk | post-order recursion over non-null children only (the return address is the phase) | the same |
| tree map | in place over a worklist | destination passing, (source, hole) pairs for the right |
| tree mirror | links swapped in place | destination passing, holes swapped |
| tree prune | worklist of links; a cut node's subtrees freed, its link nulled | destination passing, cut subtrees skipped |
| tree flatten | reverse in-order down the right spine, consing; free each node | the same, read |

**Results.** Whole-program instructions: 0.60–0.85x of `c-null` in every case; cycles below
`c-null` in 35 of 36 (list-expand borrowed 1.07x, noisy). Against Once today (`--vcode`, registers):
lists 25–50x and trees ~17x fewer instructions. **The row alone** (TSC) is at or below C in every
row where the shape matters: lists 0.76–0.96, trees 0.56–0.90. Plain forward loops (list sum, drop,
foldl, filter) sit at 0.89–1.04: gcc already emits the same loop there, and the ideal is the
dependent-load chain (or the `% 1009` chain).

### Transformations found beyond list-map's, and the fact each rests on

8. **Null nil / null leaf** for every μ type with one payload-free constructor (lists and trees
   alike): no tag word, no nil cell. *Fact:* the tag is known from the pointer. Compiler change:
   the layout of such μ types.
9. **A borrowed list's links reversed for a backward pass and restored on the way back**, so no row
   needs a stack. *Fact:* nothing reads the list while the fold runs (single-threaded, the borrow's
   scope).
10. **Trees: a worklist on the hardware stack, the tree's height deep**, one room check per push
    (`%rsp` above the heap bump). Only non-null children are pushed. Post-order folds use recursion
    with null children skipped: the return-stack buffer predicts the phase. *Fact:* the algebra's
    shape. A pre-order worklist needs a store/reduce/read algebra, or a fold whose pending results
    are dropped (prune) or rewritable (height: max+1 → the deepest leaf's depth).
11. **Bottom-tested loops**, with a pop jumping straight into the body (pushed values are non-null).
    This alone moved tree-height owned from 1.17x to 0.68x of C (row). Instruction selection, no
    semantic fact.
12. **A consumed list is already a free chain**: the 2-word class links its free list through
    offset 8, where a cons cell keeps its link, so an owned consumer frees the whole list with one
    splice and stores nothing per cell. *Fact:* linearity (the list is dead after the fold). Use it
    only when nothing of that size is allocated meanwhile; otherwise free per cell, so the cells
    are reused. An allocator change: per size class, the free link at the type's link offset.
13. **A layer that does not fit** (list-mapw): destination passing into the larger size class. The
    old cells cannot be reused and are spliced away at the end; nothing is copied but the payload
    words. *Fact:* the output layer's size class is greater than the input's.
14. **A function carrier applied at once is fused** (foldl, rev, flatten): the carrier `X → R` becomes
    an accumulator, and there is no closure per layer. *Fact:* the cata's result is applied once,
    right away, to an argument known at the call.

**What the compiler must produce, then (one change for the whole set):** per cata, chosen by algebra
shape × functor × ownership:
- forward loop, link reversal or destination passing for lists;
- a worklist or skipping recursion for trees;
- in place where the layer fits; splice-free for owned consumers;
- the null-nil layout; inlined size-class alloc/free with free-list heads in registers;
- bottom-tested loops, with loop state in registers.

## Next

Every row has its ideal code. Next, per D620: decide the compiler change, once for all these
shapes (the shape selection, the null-nil layout, the size-class allocator with the free link at
the link offset). Then decide what to prove, and how R2b resumes against the new lowering.
