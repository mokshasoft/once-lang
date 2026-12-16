# Why the catas are not at hand-assembly speed

State of 2026-12-16, branch `0.159-shape-tree-free`, x86-64. Written to decide the next steps of plan 0.159.

## Root cause

**Both, and the codegen comes first.**

1. **Codegen.** A type runs at hand speed only when the compiler has that type's loop. It has one for the plain list
   folds, and those loops are within a few instructions of the hand loops. It has none for trees (except, since today,
   freeing one), for folds over a borrowed list that are not plain sums, or for a list map that changes the cell's
   size. Those run the general recursive function. The last days' general passes made that function shorter; they
   cannot turn it into the hand loop.
2. **Proofs.** Nothing after 14 December is fully proved, so the compiler we can trust is still far behind (the column
   "proved"). The proofs follow the compiler pass by pass, so each change to the code breaks many of them, and
   repairing them has made the code worse in three places (below).

This is bottom-up work: general code improved and proved piece by piece, instead of the final loop first.

## The tables

Instructions per element (per inner node for trees), whole program. "Proved" is the last fully proved compiler (D802).
"15 Dec" is the prototype, unproved.

**Read these totals with care.** Every row also contains building the input, and a checksum where the result is a
list or a tree. They say little about the loop the row is named after. The sections below compare the emitted
assembly with the hand assembly, loop by loop.

### Owned input

| Benchmark | Proved | 15 Dec | Hand | C |
|---|---|---|---|---|
| list-map | 262 | 36 | 31 | 46 |
| list-filter | 231 | 39 | 32 | 38 |
| list-expand | 370 | 65 | 54 | 77 |
| list-scan | 261 | 46 | 39 | 54 |
| list-general | 173 | 34 | 35 | 47 |
| list-mapw | 228 | 78 | 50 | 64 |
| list-foldl | 280 | 33 (**today 144**) | 28 | 38 |
| list-rev | 331 | 37 (**today 133**) | 31 | 45 |
| bool-and/or | 177 | 35 | 22 | 26 |
| tree-sum | 362 | 142 | 88 | 140 |
| tree-height | 386 | 143 | 90 | 145 |
| tree-general | 393 | 153 | 109 | 174 |
| tree-drop | 366 | 129 (today 100) | 87 | 139 |
| tree-map | 468 | 200 | 110 | 183 |
| tree-mirror | 462 | 197 | 110 | 183 |
| tree-prune | 500 | 183 | 87 | 139 |
| tree-flatten | 597 | 273 | 117 | 171 |

### Borrowed input

| Benchmark | Proved | 15 Dec | Hand | C |
|---|---|---|---|---|
| list-foldl | 285 | 87 (**today 150**) | 32 | 42 |
| list-rev | 368 | 91 (**today 139**) | 45 | 59 |
| tree-sum | 494 | 187 | 99 | 156 |
| tree-map | 656 | 229 | 134 | 215 |
| tree-prune | 684 | 211 | 88 | 140 |
| tree-flatten | 784 | 301 | 128 | 188 |

## Where the proofs made the code worse

1. **`list-foldl` and `list-rev` lost their loop.** On 15 December the rule that turns them into a loop was proved. The
   proof showed the rule was unsound for some programs, so conditions were added. With them the rule no longer fires
   on our own two benchmarks, which are back to a closure per element. The compiler was not rebuilt until the next
   morning and the rows were not looked at again, so nobody saw it. Which condition refuses them is not yet known.
2. **The tree-free loop's room check.** See the next section.
3. **A compare with 0 after a subtraction** is made again (`sub ; test ; jne`, where the hand has `dec ; jne`), because
   the proof does not yet carry the flags. One instruction in every build loop.

## Why read the stack limit from memory instead of a register?

There is no good reason. The earlier claim, that a register would cost every function one, was wrong.

The data is not read from the stack. The question is only the check before a push: is there room?

```
hand:   cmp %r15, %rsp          the stack pointer against the heap pointer
ours:   cmp %rsp, L(%rip)       the stack pointer against a limit kept in memory
```

Our compiler already keeps the heap pointer in `%r15`. It compares with `L` because its machine model requires the
stack to stay above `L` at all times (D491): the heap may grow up to `L`. The tree-free loop allocates nothing, calls
nothing, and has popped everything when it ends, so comparing with `%r15` should be enough there, with no new
register. The model has to allow it. **The proof model chose this instruction, not the machine.** (From reading the
code; not built yet.)

## Each type: why not, and what would fix it

"Ours" and "hand" count the instructions in the emitted loop for one element.

### Shared by every row

| Part | Ours | Hand | Why | Fix |
|---|---|---|---|---|
| building the list | 8 + 9 in the allocator | 13 | the allocator is called; the zero test is made twice | inline allocation in loops (a size/speed choice, yours); carry the flags |
| list checksum | 13 | 12 | load and add are two instructions | add from memory |
| copying a tree | 36 + 9 in the allocator | 27 | the general recursive function: three stack slots, two room checks | a tree-copy shape: one check, allocate first, two pushed registers |
| freeing a tree | 13 in the loop | 13 in the loop | **at the hand loop** except the operand above | compare with `%r15` |

### Lists, owned

| Type | Ours | Hand | Why | Fix |
|---|---|---|---|---|
| sum, count | 5 | 5 | **at the hand loop, and proved** | none |
| map | 7 | 6 | `imul ; add` where the hand has one `lea` | pick `lea` for `3x+1` |
| filter | 15 kept, 21 dropped | 15, 15 | a dropped cell is freed by a call; `idiv` where the hand multiplies | free inline; divide by a constant with a multiply (deferred in D776) |
| expand | 13 + 9 in the allocator | 17 | the allocator call | inline allocation |
| scan | 17 | 14 | three extra register moves on the way back | better choice of registers in this one loop |
| general | 18 | 22 | fewer instructions, but with the slow `idiv` | multiply instead |
| mapw | 29 + 9 + 7 (allocate, free) | 19 | the result's cell is larger, so it falls back to two passes: reverse, then rebuild | one forward pass writing each new cell into the previous one's link |
| foldl | 17 on 15 Dec; today closures | 15 | the loop rule no longer fires; `idiv` | fix the rule's condition |
| rev | 7 on 15 Dec; today closures | 6 | the same | the same |
| bool and/or | 7 | 5 | the fold is close; the build computes `n == 0`, then negates it as a second test | one negated compare in the build; `and` from memory |

### Lists, borrowed

| Type | Why | Fix |
|---|---|---|
| map, filter, expand, scan | at or near the hand count: copied and changed while the list is built | none of their own |
| general | a recursive call per element, with a stack slot and a room check | reverse the links and restore them, as the hand does; needs your decision, since it writes to borrowed memory for a while |
| foldl, rev | a closure is built per element, then called | the owned loop without the free |
| mapw | as owned | as owned |

### Trees

Every tree type below runs the general recursive function. The hand code is a loop that pushes only the right child.

| Type | Now | Hand | Fix |
|---|---|---|---|
| drop | the free loop, after the copy | the same loop | the tree copy |
| sum | 34 + 7 in the free routine at a node with two children | 14 | the free loop, with the value added |
| height | as sum | a loop that pushes the depth too | the same loop with two pushed words |
| map, mirror | recursion that frees each node and allocates a new one | the same nodes changed in place | the loop writing in place |
| prune | as map; a subtree is computed before it is cut | cut going down, the subtree freed | the loop writing in place. The order changes, so the element function must be pure |
| flatten | as map, with a closure per node | right spine, node, left: one loop | the foldl rule extended to trees, on the same loop |
| general | recursion with a free per node | also recursion, but smaller | a recursive shape like the copy's |
| borrowed sum, height | recursion, reading only | the loop without the free | the owned loop without the free |
| borrowed map, mirror, prune, flatten | the input is copied, then the owned function runs | one pass that writes the new nodes | the loop writing into a hole |

**Trees need three shapes, not eight:** the forward walk (drop, sum, height, flatten), the forward walk that writes
(map, mirror, prune), and the recursion (copy, general).

## What is worth keeping from the last days

| Work | Keep? | Why |
|---|---|---|
| Hand loops and the tool comparing ours with them | **Keep** | they are the target |
| List loops: map, filter, expand, scan, general | **Keep** | within a few instructions of the hand; unproved |
| foldl/rev as a loop, with its law | **Keep, repair** | the loop was right; the condition is too strict |
| The tree-free loop, push and pop | **Keep** | the base of all tree loops |
| Immediates, compare-and-branch, allocating into a chosen register | **Keep** | every hand loop needs them |
| Borrowed reads through named functions (`imf-cl`), proved | **Keep** | removes real copies |
| Boolean select without a branch, proved | **Keep** | small and finished |
| `TailCall`, `PeelCall`, `KnownBr`, the room checks' `dom` | **Deleted** (2026-12-16) | tested by switching each off: no fold's loop changes |
| `LiveFunctions` (new) | **Keep** | changes no loop: the functions `main` does not reach are not emitted (38 to 73 % of the instructions of six rows looked at were in such; program text smaller by 23 % on x86-64, 35 % on x86-32, 26 % on riscv64, over the 42 rows) |
| `SameOp`, `SameStore`, `ChainFree`, `Simplify`, `Sink`, `ZfJoin` | **Keep** | a loop needs each (below) |
| Proof repairs for the passes we drop | Drop | |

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

## Proposed next steps

1. **No more proof repair** until the loops are right.
2. **Finish the code first, for every type**, judged by reading the emitted loop beside the hand loop:
   foldl/rev back; the `%r15` check; tree copy; the tree walk (sum, height, flatten); the walk that writes (map,
   mirror, prune); mapw; the borrowed folds.
3. **Remove the general passes** that no loop needs.
4. **Then prove each shape once**, as one loop invariant, as `list-sum` was. If a proof wants a different instruction,
   the proof model changes, not the loop.

## To decide

- All shapes' code first and then the proofs (proposed), or prove each shape before the next one's code?
- Allocation inline in loops by default? It is faster, but makes the program larger.
- May a borrowed list's links be reversed and restored during a fold?
