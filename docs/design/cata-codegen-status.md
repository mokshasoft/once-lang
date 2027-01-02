# The catas against the hand assembly, loop by loop

State of 2026-12-16 (evening), branch `0.159-shape-tree-free` at e56c3b3d5; x86-64. Every count is read from the emitted
assembly beside the hand loop (`bench/cata/hand/`, the tree loops at `CHAIN`, the copy at `COPYLOOP`). They replace this
morning's tables of whole-program instructions per element, which also counted building the input and the checksum.

**How they are counted.** Instructions run for one element on the usual path: a cell comes from the free list, a tree node
has both children. A child that waits on the stack costs about three more when it is popped, in ours and the hand's. "6 + 8"
is a pass down the list and a pass back.

**Proved:** sum and count only. Every other loop here is emitted but not proved yet (P1-P11 of the plan).

## Lists

| Type | Owned: ours | hand | Borrowed: ours | hand |
|---|---|---|---|---|
| sum, count | 5 | 5 | 4 | 4 |
| map | 6 | 6 | (a) | |
| filter, cell kept | 14 | 15 | (a) | |
| filter, cell dropped | 15 | 15 | (a) | |
| expand | 13 | 14 | (a) | |
| scan | 6 + 8 | 6 + 8 | (a) | |
| mapw | 14 | 16 | (a) | |
| general | 6 + 15 | 6 + 16 | 6 + 17 (b) | 6 + 17 |
| foldl | 15 | 15 | 14 | 14 |
| rev | 6 | 6 | 11 | 12 |
| bool and/or | **6** | 5 | 5 | 5 |

(a) The benchmark's borrowed row reads the list first and then changes it in place, as its last use, so it runs the owned
loop. The hand's borrowed row makes a new list; the two are not the same work.

(b) It reverses the borrowed list's links on the way down and restores them on the way back. The user, 2026-12-16: whatever
makes the general case faster without changing the Spec. No Spec file changes; the whole benchmark takes 0.68 million
cycles for the recursive function's 1.20.

## Trees

| Type | Owned: ours | hand | Borrowed: ours | hand |
|---|---|---|---|---|
| drop | 11 | 11 | | |
| sum | 12 | 12 | 10 | 10 |
| height | 15 | 15 | 13 | 13 |
| map | 12 | 12 | (a) | |
| mirror | 12 | 12 | (a) | |
| prune, node kept | **19** | 18 | (a) | |
| prune, node cut | 11 | 11 | (a) | |
| flatten, down + back | 6 + 17 | 6 + 19 | 6 + 15 | 6 + 17 |
| general (a recursive function, the hand's too) | **35** | 34 | 32 | 32 |

## What the rows share

| Part | Ours | Hand |
|---|---|---|
| building a list | 9 | 10 |
| building a list of bools | 14 | 14 |
| list checksum | **6 + 7** | 6 + 6 |
| mapw's checksum | 6 + 10 | 6 + 12 |
| copying a tree | **20** | 19 |
| building the benchmark's tree, once for each LEVEL | **43 and 3 allocator calls** | 28 |

## Where ours is longer

| Where | By | Why |
|---|---|---|
| list checksum | 1 | the element is loaded, then added; the hand adds from memory |
| bool and/or, owned | 1 | the word is tested and then branched on; the hand computes `and`/`or` from memory into the answer |
| prune | 1 | the child is loaded and tested; the hand tests it in memory |
| copying a tree | 1 | one jump more in a round |
| tree general, owned | 1 | it calls itself, so the free list's head stays in memory, not in a register |
| building the benchmark's tree | 15 and the calls | a cata with no shape of its own, see below |

**A cata with no shape of its own** gets the general code: over a list a loop, over a tree a recursive function, with
the step's code inside. If the step calls nothing, its values stay in registers (the row "general"). If it calls
something, every value needed after the call is kept on the stack, since a called function may write every register, and
cells come from the allocator's function. The benchmark's tree builder is such a cata: `grow` folds a number into a
counter and two trees, and each step copies two trees, allocates two nodes and frees one cell. It runs once for each
level of the tree. The hand keeps its values in registers the called functions preserve. Doing the same would help every
such cata; it is no step of this plan yet.

One difference without a longer loop: a push's failed room check jumps to a `call exhausted`, where the hand jumps to
`once_exhausted` itself.

## The other architectures

Not counted here. On riscv64 and x86-32 only the build, sum and map have hand loops, and only those were compared. x86-32
has three registers for names, so:

- the list loops that hold four names or more keep one or two on the stack;
- the tree loops are emitted for the borrowed sum, map, the borrowed mirror, prune and general; the other tree folds
  keep the recursive function.

## The passes, and the loop that needs each

| Work | Kept? | Why |
|---|---|---|
| `TailCall`, `PeelCall`, `KnownBr`, the room checks' `dom` | **Deleted** (2026-12-16) | no fold's loop changes without them |
| `LiveFunctions` | Kept | changes no loop: the functions `main` does not reach are not emitted (program text smaller by 23 % on x86-64, 35 % on x86-32, 26 % on riscv64, over the 42 rows) |
| `SameOp`, `SameStore`, `ChainFree`, `Simplify`, `Sink`, `ZfJoin` | Kept | a loop needs each (below) |

Tested on 2026-12-16 by building the compiler without each pass and reading the loops of the 42 rows (x86-64):

| Without | What changes |
|---|---|
| `TailCall` | nothing, every row byte for byte the same |
| the room checks' `dom` | no loop; tree-flatten's two rows check the room twice more outside their loops |
| `PeelCall`, `KnownBr` | only code outside the folds' loops (a null child tested before a recursive call); the programs are smaller without them |
| `SameStore` | list-rev's reversal 8 instructions for 6 |
| `SameOp` | scan 10 for 8 (the sum computed twice) |
| `ChainFree` | foldl 18 for 15 (the cells linked one by one, not spliced) |
| `Simplify.reuseF` | a loop of list-rev's row frees and allocates the cell again (14 for 6) |
| `Simplify.coalF` | 38 of 42 rows |
| `Simplify.zfuseF` | only the building of the bool rows (a comparison negated twice) |
| `Sink` | 25 loops |

`ZfJoin` was not switched off: the hand's loops use the flags of `dec`, which is what it gives. The in-place filter and
expand arms (`Store.sfilter`, `sexpand`) stay too: 34 folds of the tests and the bench take them.

## Decisions

Decided by the user, 2026-12-16: one instruction more than the hand is fine for now; x86-64 is proved first, the other
arches after; the code may change after the freeze, which is then taken again.

1. A borrowed list's links may be reversed and restored during a fold (b): yes.
2. x86-32 as above: when the proofs reach it.
