# `ana` targets: the unfold fused with its fold, and the ordered unfold (from the hand asm, 2026-12-23)

Sources: `bench/cata/hand/hylo-sum.s`, `bench/cata/hand/build-fwd.s` (x86_64), the same names under `hand/x86_32/` and
`hand/riscv64/`, `bench/cata/c/hylo-sum.c`, `bench/cata/c/build-fwd.c`. The program is `build-target.md`'s
(`list.main.once`: the `ana` loop, then `stop`'s owned `sumL`, `% 256`). Both new rows exit as `build.s` does (16 at
N = 20000), so the harness's check is unchanged. Every hand file and variant also exits as the C does at
N = 0, 1, 2, 3, 7 and 40000, on all three arches. No compiler change was made.

## 0. The two shapes

- **Fused (hylo-sum).** The loop's accumulator `acc` is used only by `In (inr (n, acc))` in the round and by `sumL` at
  the end. `sumL` is a fold: `sumL (In (inr (n, acc))) = n + sumL acc` and `sumL (In (inl unit)) = 0`. So the state
  `(n, acc)` can be carried as `(n, sumL acc)`: the cell's write becomes an add, the initial nil a 0. No cell, no
  allocation, no free. A round is `add; dec; jnz`.
- **Ordered (build-fwd).** The list `[1..N]` written first element first: the counter counts up, each round
  allocates a cell, writes its head and stores the cell into the hole (the previous cell's link; at first the result's
  head, a stack slot). The new cell's link is the next hole, and the last hole gets nil after the loop. It is the same
  list `build.s` makes (build.s conses `N` down to 1 onto nil), so the consumer is the same `sumL` and the exit is
  the same. The pattern is `list-map.s`'s borrowed loop, with the round's test the step's case instead of the input's
  null.

## 1. The loop per round (instructions; bump path, the free list empty)

| variant | x86_64 | x86_32 | riscv64 |
|---|---:|---:|---:|
| build.s (default, for reference) | 13 | 12 | 9 |
| build.s `SPLITFL` | 9 | 8 | 8 |
| **hylo-sum** (default): add, dec, branch | **3** | **3** | **3** |
| hylo-sum `UNROLL`: two rounds an iteration (gcc's shape) | 1.5 | 1.5 | 2.5 |
| **build-fwd** (default): alloc, 2 stores, the hole's step, i + 1, compare, branch | **14** | **13** | **9** |
| build-fwd `SPLITFL`: versioned on the free list, the bump-only loop | 10 | 9 | 8 |

build-fwd is one more than build.s on x86: the counter runs up to N, so the test needs a `cmp` that build.s's count
down to 0 gets from `dec`'s flags. On riscv64 the compare is in the branch (`bgeu`), so it costs nothing.

## 2. Whole program, per element

N = 20000 and 40000, the difference divided by 20000 (so the C library's start-up, about 140k instructions on x86_64,
drops out). Instructions: perf `instructions:u` (x86), qemu's exact count (riscv64). Cycles: `cycles:u`, the least of
41 interleaved runs (`hand/run.sh` and `run-arch.sh` give best of 5, which was noisy here: the machine was shared,
load ~4.5). Every row the loop plus `sumL`'s 5 (riscv64 5) per element, except hylo-sum, which has no `sumL`.

Instructions per element:

| | x86_64 | x86_32 | riscv64 |
|---|---:|---:|---:|
| build.s hand | 18.0 | 17.0 | 14.0 |
| build `c-null` | 18.0 | 18.0 | 18.0 |
| build `c-best` (Once's 3-word layout) | 19.0 | 20.0 | 20.0 |
| **hylo-sum hand** | **3.0** | **3.0** | **3.0** |
| hylo-sum hand `UNROLL` | 1.5 | 1.5 | 2.5 |
| hylo-sum C (`c-null` = `c-best`: no cells) | 1.5 | 1.5 | 3.0 |
| **build-fwd hand** | **19.0** | **18.0** | **14.0** |
| build-fwd hand `SPLITFL` | 15.0 | 15.0 | 13.0 |
| build-fwd `c-null` | 19.0 | 19.0 | 18.0 |
| build-fwd `c-best` | 20.0 | 21.0 | 20.0 |
| Once `--vcode` today, the build program (= hylo-sum's program, unfused) | 26.0 | | |

Cycles per element (x86):

| | x86_64 | x86_32 |
|---|---:|---:|
| build.s hand | 10.4 | 8.1 |
| build `c-null` | 11.1 | 11.5 |
| **hylo-sum hand** | **1.00** | **1.00** |
| hylo-sum hand `UNROLL` | 1.50 | 1.50 |
| hylo-sum C | 1.4–1.7 | 1.50 |
| **build-fwd hand** | **12.7** | **11.6** |
| build-fwd hand `SPLITFL` | 9.6 | 9.5 |
| build-fwd `c-null` | 11.0 | 11.9 |
| build-fwd `c-best` | 13.4 | 16.6 |
| Once `--vcode` today, the build program | 17.5 | |

Facts read from these:

- **The fusion is the row's gain**: 18 → 3 instructions and 10.4 → 1.0 cycles per element on x86_64, and no memory
  at all (build.s's list is 320 KiB at N = 20000). The loop runs at the add's latency, one cycle a round.
- **gcc unrolls the fused C by two** (x86: `lea -1(%rax,%rdi,2)`, `sub $2`, `jne`), so its instruction count is half
  the hand's. It is slower: the three-operand `lea` has a 3-cycle latency on this core (i5-10210U), 1.5 cycles an
  element against the plain loop's 1.0. The hand `UNROLL` variant is that shape and measures the same. So the default
  (3 a round) stays the target. With N visible gcc folds the whole C program to `return 16` (`hylo-sum.c` hides N
  behind an empty asm; `-DFOLD` lets gcc see it).
- **build-fwd default is slower than `c-null` in cycles** (12.7 against 11.0 on x86_64) at the same instruction
  count. Two causes, both measured: gcc versions the loop on the free list (its bump-only loop is the `SPLITFL` shape,
  9.6 cycles); and the hand loop's `ja once_exhausted` crosses a 32-byte boundary (this core's JCC erratum). Assembled
  with `-mbranches-within-32B-boundaries`, the default loop is 11.7 cycles (build.s the same way: 10.8).
- **The order costs about one instruction a round on x86** (build-fwd 14 vs build 13), and nothing on riscv64. In
  cycles the forward write is slower than the cons: 0.9 (both JCC-padded) to 2.3 on x86_64, 3.5 on x86_32.

## 3. What the compiler would need to emit each

- **hylo-sum: `cata alg ∘ ana coalg` fused, no cells.** Where the `ana` loop's accumulator is consumed only by a fold
  (`stop` applies `sumL` to it, and the round only conses onto it), replace the accumulator by the fold's value:
  `In (inr (n, acc))` becomes the algebra's `inr` case on `(n, sumL acc)` and `In (inl unit)` its `inl` case. The fact
  it rests on: the fold is a homomorphism from the list's constructors (`sumL ∘ In = alg ∘ F sumL`), and `acc` is
  linear (one use, by the fold). This is a core rewrite, before lowering. The loop it leaves is a counter loop with the
  state in registers, which the lowering already gives once the step's closures are gone (`build-target.md` §2,
  items 1–6). Here `sumL`'s algebra is associative and the cons puts `n` in front, so the order of the adds does not
  matter. A general algebra (not a monoid) over this accumulator does not fuse so: the fold runs from the list's
  end, which is the loop's first round.
- **build-fwd: the destination-passing write.** Once's lowering already has this loop for the lent list map:
  `freshF` in `formal/Once/LinCore/VCode/Compile/Lower.agda` (the list write's `plain`, block 0 the first cell and
  the answer, block 1 a later cell stored into the previous one's link, block 3 the last link nil). The unfold needs
  the same blocks with the round's test the step's case (`i > N`) instead of the input list's null, and the head
  word from the step instead of the element's work. `freshF` peels the first cell instead of using a stack slot for
  the first hole; that is the same count per round. The fact: the step's `inr` cell is written once, its link filled
  by the next round or by nil at `inl` (the trace's allocations stay in round order, as build.s's; the write into the
  previous cell is a store into a cell the loop owns and nothing reads before the end).
- Both get `SPLITFL`'s further step (−4 a round on x86, −1 on riscv64) only with the free-list versioning of
  `build-target.md` §2 item 7, which needs a codegen-layer change.

## 4. Open

- Once's 26.0 and 17.5 are from the worktree's built `once` (Dec 23 18:33), not rebuilt for this note.
- build-fwd has no Once program yet: `list.main.once` builds by consing. An ordered unfold needs a source program
  whose step emits `i` and goes on with `i + 1` into a forward-writing `ana` (the surface for it is a Spec question).
- `run-arch.sh` must be run from outside `bench/cata/hand/`: from there, gas finds `hand/list-common.s` (x86_64) for
  `.include "list-common.s"` before the `-I hand/<arch>` one, and every x86_32/riscv64 row fails to assemble
  (`Error: bad register name '%rcx'`). Not fixed here.
