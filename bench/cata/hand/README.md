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
| list count; bool and, or (T3b, 2026-12-10) | forward loop, the op one instruction on the head word (count: `inc`, no load); spliced | read loop leaving at the zero, the op's flags the test (`../results-2026-12-10-monoid.txt`) |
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

**A tree freed without a stack** (`--defsym THREAD=1`, 2026-12-16): a node being freed is dead memory, so one whose
right child is not null can wait in a list through its own left field. 12.0 instructions per node against `freeT`'s
12.5, no stack and no room check at any depth, but 13–20 % more time at depths 8 to 16 (3.8 → 4.5 TSC ticks per node
at 14: a taken node's children are loaded again). So `freeT` stays the target (D517: speed first, an explicit
stack); this form is its fallback where the stack is full (D517's 3: a free never fails).

**A tree freed, the target** (`--defsym CHAIN=1`, 2026-12-16): 10.0 instructions per node against `freeT`'s 12.5, in two
registers. Four changes: a 0 pushed first ends the walk (a waiting subtree is never null), so the stack's base is
neither kept nor compared; the freed nodes are linked to each other as they are met and handed to the free list once,
the root (met first, waiting under the 0) the chain's end (the allocator's `vfreec`, as a consumed list's), so the loop
needs no free-list head in a register; the child that waits is the one whose word the link takes, so the other is
loaded straight into the node's register; and the waiting child is tested and pushed from memory, never loaded.
Time, user cycles, least of 150 interleaved runs, whole tree-drop per freed node, `freeT` / the target: 33.37 / 34.25
at depth 8, 24.14 / 23.94 at 11, 23.43 / 23.53 at 14, 27.01 / 26.78 at 16: the same. (Once's program: 37.55 before the
loop, 34.09 with it; the rest of the distance is the tree's copy and its allocation.) The
compiler's layout is part of it, the RIGHT child at the link's word: with the left one there the walk is right first,
against the order the trees were built in, and 50 % slower at depth 16.

**A tree summed, the target** (`--defsym CHAIN=1`, 2026-12-16): the same walk, the node's value added where it is met:
11.0 instructions per node owned (the tree freed in the same pass; 13.5 before), 9.0 borrowed (10.5). Time as before
or slightly less (47.26 against 47.90 cycles per element owned, 53.41 against 53.84 borrowed, whole row at depth 14).
Once emits 30.5 + 7.0 owned (a call per child, the free routine per node) and 28.5 + 16.0 borrowed.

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

## Variants: chunked lists, the affine consumer, fusion (results-2026-12-05-variants.txt)

Can a different representation beat D621's one element per cell? `run.sh` measures a variant with
`V=<suffix>` (the hand file `<row><suffix>.s`) and `ASX=<assembler flags>`. The row alone, TSC
ticks at N = 20000, owned / borrowed:

| row | D621 | chunked K=4 | chunked K=8 | K=8 + affine chk | fused (no list) |
|---|---|---|---|---|---|
| sum | 59.6k / 117k | 34.2k / 64.1k | **29.9k / 54.5k** | — | 13.3k / 26.6k |
| foldl | 192k / 250k | 198k / 222k | 205k / 224k | — | 192k / 212k |
| map | 189k / 425k | 115k / 288k | 115k / 258k | **58.7k / 204k** | 54.7k / 64.2k |
| filter | 150k / 228k | 109k / 202k | 113k / 156k | **87.1k / 154k** | 17.7k / 42.8k |
| general | 266k / 335k | 265k / 307k | **222k / 244k** | — | 192k / 212k |

With D621 and the affine chk alone: map 120k / 342k, filter 110k / 208k, expand 458k / 625k
(from 640k / 763k), rev 127k / 350k (from 198k / 421k), scan 198k / 459k (from 268k / 518k).

15. **Chunked lists** (`chunk-common.s`, `list-*.chunk.s`): a cell holds up to K elements,
    `[next | s | e | v0 .. v(K-1)]`, the live ones `v[s..e)`; nil null; cons fills the head chunk
    backward while it has room (the head is owned); the chunk's link is the free link (splice).
    *Gain:* one dependent load per K elements (sum 2x, map 1.6x at K=8), the full-chunk body
    unrolled, and 10 bytes per element instead of 16 (K=8, the list full). *Cost:* partial chunks
    (filter compacts in place: the write position never passes the read one; a borrowed copy keeps
    the occupancy), a cons copies nothing but needs the head's room check, and the cata code has an
    inner loop per chunk. *Fact:* linearity (the head chunk is written in place). A chain bound by
    arithmetic (foldl's `% 1009`) gains nothing: even fused it costs the same.
16. **An affine algebra is folded forward** (`AFFINE`): `r ↦ r*31 + v` from the end equals the
    forward sum of `vᵢ·31^(i-1)` (ring arithmetic, wrapping), so no backward pass, no link reversal,
    one walk. In a chunk, `t = Σ v_j·31^(j-s)` by Horner (independent per chunk) and
    `r += p·t, p *= 31^K`. *Fact:* the algebra is `r ↦ a·r + b(layer)` with `a` constant: affine
    maps compose (an associative monoid), so the fold can be reassociated. Recognisable in the
    algebra's body (the recursive result occurs once, times a constant, plus a term free of it).
17. **Fusion** (`list-*.fused.s`): where the `ana` producer meets the cata, there is no list at all.
    It is the lower bound, and a transformation, not a layout; real programs often keep the list.

**All list rows, with the affine fold where it applies** (the row alone, ticks, owned / borrowed;
results-2026-12-05-variants.txt):

| row | D621 | chunked K=8 | chunked K=16 | fused |
|---|---|---|---|---|
| drop | 59.3k / 59.6k | 22.3k / 28.0k | 15.6k / 17.5k | 0 / 12.5k |
| sum | 59.1k / 117k | 28.1k / 51.8k | 17.3k / 34.7k | 12.9k / 25.8k |
| foldl | 192k / 251k | 199k / 224k | 199k / 214k | 192k / 212k |
| map | 121k / 362k | 56.6k / 184k | 40.7k / 160k | 32.5k / 58.0k |
| mapw | 520k / 595k | 318k / 337k | 286k / 298k | 35.5k / 47.7k |
| filter | 110k / 228k | 84.2k / 145k | 68.9k / 131k | 13.3k / 26.5k |
| expand | 453k / 655k | 249k / 383k | 231k / 376k | 60.8k / 74.1k |
| rev | 127k / 355k | 51.5k / 226k | 41.0k / 215k | 30.9k / 44.3k |
| general | 274k / 332k | 223k / 253k | 216k / 237k | 198k / 212k |
| scan | 209k / 471k | 83.9k / 241k | 63.7k / 215k | 68.4k / 92.7k |

K=16 beats K=8 in every row but foldl, where the arithmetic chain is the bound. K=32 reaches the fused
bound on sum (13.1k) but loses on map borrowed (188k) and filter owned (93.7k), so K=16 is the sweet
spot here. Owned rows that keep their cells (map, rev, scan) come within 1.0–1.3x of fusion. The
rest of the gap is allocation (borrowed rows, expand, mapw) or the cells' walk.

*Memory:* K=16 costs 9 bytes per element in a full list, but a short list pays the whole chunk
(144 bytes for one element). For an embedded target that argues for chunks that grow (a small head
chunk, doubling), which is still to measure.

*Trees, AFFINE* (`tree-common.s`): `chkT`'s algebra `a·3 + v + b·7` is linear in both children, so
`chkT = Σ vₙ · 3^(left steps) · 7^(right steps)`, a pre-order worklist of (node, weight). It ties
with the leaf-skipping recursion (map 143k vs 139k), which was already as fast. tree-flatten gains
10% from its list consumer's forward fold (366k vs 409k).

*Trees, twigs* (`twig-common.s`, `tree-{sum,general,map}.twig.s`): a node whose children are both
leaves (half the nodes of a full tree) becomes a 1-word cell `[v]`, referred to by its address + 1;
every child reference is then null, a twig (odd) or a node. The bottom level shrinks from 24 to 8 bytes
a node (a third less memory) and loses its push/pop. The result is 20% fewer instructions overall,
but the row alone gains only 0–11%: sum 64.9k vs 62.9k (owned), general 107k vs 114k, map 124k vs
139k (owned) and 213k vs 239k (borrowed). The cost: a three-way test at every child reference,
in every tree consumer. *Fact:* none beyond the layout; the twig constructor shape is static.

## Next

Every row has its ideal code in D621's layout; the list variants show that chunks + the affine fold
beat it. Still to try before choosing the representation: growing chunks (memory for short lists) and
SIMD over full chunks (x86-64-v3); then one representation that
works with the ABI and everything else (the user, 2026-12-05), and the compiler change once.

## T4c rows 2 and 3 on all three arches (2026-12-10; ../results-2026-12-10-map-ana.txt)

`x86_32/` and `riscv64/` hold the same rows by hand for those arches: `list-common.s` (the build, `sumL`, `chk`, and
inlined size-class alloc with the free list in `%edi` / `s3`, Once's frontier `%esi` / `s2` as the bump), `list-map.s`,
and `build.s`. `run-arch.sh ARCH [ROW...]` runs them against C (`../c/freestanding/`: the rows built without a C library)
and against `once build --vcode` for that arch. x86_32 runs natively under perf. riscv64 runs under qemu, and its count
is the exact number of executed instructions, with no cycles. `build.s` (x86_64 and both others) is the `ana` row:
list.main.once's loop by hand, with `run` = `sumL`. `../c/build.c` is its C.

- **list-map** (`list-map-target.md`): owned in place, 6 instructions per element on x86_64 and x86_32 and 7 on
  riscv64 RV64I (6 with Zba). Borrowed destination passing: 16 / 15 / 13. Whole program, hand / `c-null`
  instructions: 0.67–0.88. Once `--vcode` today is 459 (x86_64), 529 (x86_32) and 685 (riscv64) per element owned.
- **build** (`build-target.md`): the round is 13 / 12 / 9, and 9 / 8 / 8 versioned on the free list (`SPLITFL`, the
  shape gcc gives the C). Once `--vcode` today spends 236 per round on x86_64, almost all of it in the step's two
  closure cells and the indirect call. The linear core runs each iteration as its own round (`build-target.md` §0,
  cited).
