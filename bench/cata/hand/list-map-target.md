# T4c row 2 target: `list-map`, destination passing (from the hand asm, 2026-12-10)

Sources: `bench/cata/hand/list-map.s` (x86_64, 2026-12-05), `bench/cata/hand/x86_32/list-map.s` and
`bench/cata/hand/riscv64/list-map.s` (new), `bench/cata/c/list-map.c`, `bench/cata/results-2026-12-10-map-ana.txt`.
Harnesses: `hand/run.sh` (x86_64) and `hand/run-arch.sh` (x86_32 natively; riscv64 under qemu, an exact count of
executed instructions). Plan 0.159 T4c steps 1–2 (hand asm, compare with C). No compiler change was made.

## 0. Measured facts the target rests on

- **The row.** `mapL = cata (case nilL mapCons)` with `mapCons p = In (inr (fst p * 3 + 1, snd p))`. The algebra
  stores the tail's result in a field of the cell it builds, so it is a *store* algebra (`cata-codegen-findings.md`).
  The layer `K Int * Id` fits the consumed cell (same size class), so the owned map runs in place.
- **Layout.** `List Int = μ(1 + Int ⊗ Id)` is `lay-null`: nil is the null pointer and a cons cell has 2 words. Today's
  cell order (D633) is [link @0, head @8]. The hand harnesses keep the mirror [head @0, link @8], which has the same
  instruction count.
- **The loops per element (hand, every arch's file).**

  | loop | x86_64 | x86_32 | riscv64 (RV64IM) | riscv64 + Zba |
  |---|---:|---:|---:|---:|
  | owned, in place: load, 3v+1, store, next, (test,) branch | **6** | **6** | **7** | 6 |
  | borrowed, destination passing (the bump path of the alloc) | 16 | 15 | 13 | 12 |

  x86 computes `3v+1` in one `lea 1(v,v,2)`. RV64I needs `slli, add, addi` (`sh1add, addi` with Zba). riscv64 needs no
  `test` because `bnez` compares. The borrowed loop is alloc + load + 3v+1 + store head + fill the hole + the next hole
  + next + branch. Its alloc pops the free list first, then bumps with the room check: 8 instructions on x86_64, 7 on
  x86_32, 4 on riscv64. The build leaves the free list empty, so the bump path is the one that runs.
- **Whole program, N = 20000, instructions per element (the build, the map, `chkL`, and the borrowed sum).**

  | | x86_64 | x86_32 | riscv64 |
  |---|---:|---:|---:|
  | owned: hand | **31.0** | **30.0** | **28.0** (Zba 27.0) |
  | owned: C best shape, null-nil layout (`c-null`) | 46.4 | 34.0 | 36.0 |
  | owned: C best shape, Once's 3-word layout (`c-best`) | 48.4 | 37.0 | 39.0 |
  | owned: Once `--vcode` today | 459.0 | 529.0 | 685.0 |
  | borrowed: hand | **46.0** | **44.0** | **39.0** (Zba 38.0) |
  | borrowed: `c-null` | 63.5 | 52.0 | 54.0 |
  | borrowed: `c-best` | 67.5 | 55.0 | 60.0 |
  | borrowed: Once `--vcode` today | 583.1 | 674.1 | 871.1 |

  Hand / `c-null`, instructions: x86_64 0.67 / 0.72, x86_32 0.88 / 0.85, riscv64 0.78 / 0.72 (owned / borrowed).
- **Time (x86_64, x86_32; riscv64 runs under qemu and has no cycle count).** Cycles:u for the whole program, hand /
  `c-null`: x86_64 0.63 owned and 0.68 borrowed, x86_32 0.90 and 0.80. The row alone (x86_64, least TSC of 15):
  0.76–0.77 owned and 0.87–0.94 borrowed (two runs). The owned loop is in place: there is no alloc, free or copy, and the loop is bound
  by the dependent link load.
- **Once today (x86_64, by qemu's per-instruction trace, `once_*` functions).** The ana loop that builds the list costs
  236 per element (see `build-target.md`). The map is the general list fold, D507: links reversed going down,
  algebra coming back. It costs about 124 per element: 73 in the loop's own code plus 2 alloc calls and 2 free calls
  per element. The owned map is **not in place**: each element allocates a new cell and frees the old one. `chkL`
  costs about 98 per element. `--inline-alloc` saves 48 per element owned and 64 borrowed (411 / 519). `--inline`
  changes nothing for owned.

## 1. The class (what a recogniser accepts)

`storeFold? F alg`. It accepts `F = Kone ⊕f (K A ⊗f Idf)` with an algebra whose nil arm builds nil and whose cons arm is
`In (inr (g x, r))`: the tail's result `r` (the tail variable, `sv-var 1`) is stored unchanged in the link field, and
`g` reads only the head. The fields are:

- `g`, the head's new value: an expression of the head alone (here `x*3+1`, inline arithmetic, D762);
- `fits`: the output layer's size class equals the input's (`K A ⊗f Idf` to `K B ⊗f Idf` with `wsz A ≡ wsz B`).
  This is D622's fit axis. When it holds and the input is owned, the fold runs in place. A layer that does not fit
  (mapw) is destination passing into the larger class, with the input spliced away.

Negative cases (each with a `--report` reason, T3c): the tail used other than as the stored link (`r` read, or
duplicated), the link stored elsewhere than the cons layer's link, the nil arm not nil, and `g` reading `r`.
filter (`store or pass`) and expand (two cells per element) are the same family with a different round. They come after
map, as rows of their own.

## 2. The loops (VCode; D627 layout, the loop falls through; cell order D633)

### 2a. Owned, in place (`fits` and the input owned)

```
head(cur)     : brt cur  done [] | body [cur]
body(cur)     : vld h cur consHead ; <g h ↦ h'> ; vst cur consHead h' ; vld cur cur cellLink ; brt cur done [] | body [cur]
done          : (the list's first cell, kept from the entry, is the result)
```

The entry keeps `first` (the input pointer), which is also the result. Emitted on x86_64 this is
`mov (c),v ; lea 1(v,v,2),v ; mov v,(c) ; mov 8(c),c ; test c,c ; jnz`, 6 instructions. Getting there needs two
things: `g` inline (D762's A1: `vop mul`, `vop add` in registers), and an x86 peephole that folds `v*3+1` into one
`lea`. Without the peephole it is `imul $3` + `add $1`, 7 instructions. riscv64 gets `slli/add/addi` (or `mul` by a
literal: the instruction selection picks). **No alloc, no free, no copy.** The semantics is Events' `r-cata-reuse`
(A8; the in-place exchange `xchg`, D505). A layer exchanged in place has no event, so the trace is empty and the
loop's order is free.

### 2b. Borrowed: destination passing, one forward loop

```
head(cur)            : brt cur  nil [] | first [cur]
first(cur)           : valloc c 2 ; <g (vld cur consHead) ↦ h'> ; vst c consHead h' ; vmov res c ; vmov prev c
                     ; vld cur cur cellLink ; brt cur close [prev, res] | body [cur, prev, res]
body(cur, prev, res) : valloc c 2 ; <g …> ; vst c consHead h' ; vst prev cellLink c   -- the hole filled
                     ; vmov prev c ; vld cur cur cellLink ; brt cur close [prev, res] | body [cur, prev, res]
close(prev, res)     : vlit z 0 ; vst prev cellLink z ; ret res                    -- the last hole: nil
nil                  : vlit z 0 ; ret z
```

With D633's link at offset 0, the hole is the previous cell itself, so it needs no `vaddr` and no frame word. The
first round is peeled, so the result is a register. The hand x86 code uses a frame word for the first hole instead,
at the same count per element. At most 5 names are live: `cur`, `prev`, `res`, the new cell, and the head value.
That is one more than D626's four registers. `res` is read only at `close`, so it goes to a frame word, outside the
loop (the hand code's choice too). The allocator's own state (bump, free-list head) is the runtime's. Code size: the
round appears twice (peeled), about 60 bytes on x86_64.

**The alloc in the loop** pops the free list or bumps with the room check. Inlining it (`--inline-alloc` today) is the
first gain. The second gain is the loop **versioned on the free list**: the round frees nothing, so once the free list
is empty it stays empty, and the rest runs a bump-only loop (alloc 4 on x86_64, 3 on riscv64). gcc does this to the C
build loop by itself. `build.s SPLITFL` measures it (-4 per element on x86, -1 on riscv64; `build-target.md` §2).

## 3. The proof shape (D632: a loop invariant over `LSeg`, as the sum arm)

- **Owned, in place.** The invariant at `body`: the input is `pre ++ ys`, the cursor is at `ys`, and the cells of
  `pre` hold `map g pre` with their links unchanged: `LSeg first … cur` over `map g pre`. At the exit, `cur` is null
  and the whole list is `map g xs` at the same cells. This equals the cata's meaning by `foldr`'s fusion for
  `map`: stdlib `Data.List.Properties.map` as a `foldr`, and the algebra's meaning is `In ∘ inr ∘ (g × id)`. The trace
  is empty (`r-cata-reuse` exchanges have no events), so it equals the semantics' trace.
- **Borrowed, destination passing.** The invariant: the output so far is an `LSeg res … prev` over `map g pre` whose
  last link is the open hole, and the input is unchanged (a lent read, D632's read-only segment). At `close` the hole
  gets nil, and the output is `map g xs`.
- **Open point for step 5 (for a D-entry, not needed for steps 1–4):** the borrowed loop **allocates in forward order**.
  The cata semantics of a lent fold (`r-cata`, `RunMapB`, `Events/Semantics.agda`) runs the tail's fold first and then
  the algebra's `In`, so its `alloc` events come last element first. The `alloc` events are in the trace
  (`Events/Semantics.agda` `m-alloc`, `step (alloc i)`). So the destination-passing loop's trace is the semantics'
  with the allocs reordered, not equal to it. The ways out:
  1. state VCodeCorrect up to a reordering of alloc events with fresh serials. They are invisible to the program and
     to `NoLeak`. This is the same family as plan 0.111 §5's `bisimS-to-eq` ("state the results up to
     bisimilarity");
  2. give a store algebra's lent fold a semantics rule that allocates top-down. This is a Spec-level change and is
     principled only if the Spec says nothing about allocation order;
  3. keep the bottom-up order: reverse the input's links going down and build coming back (the "list general,
     borrowed" shape: 2 passes, about 2x the instructions).

  The owned in-place loop has no such issue. This is a design choice for the user before the borrowed arm is proved
  (KEEP-GOING.md §1). Recommendation: (1). It changes no Spec and no codegen, and the runtime is (2)'s.

## 4. What the hand asm leaves open

- The x86 `lea` peephole for `x*k+c` with k ∈ {2,3,5,9}: 1 instruction instead of 2–3 per element. It is an arch
  instruction-selection fact, separate from the arm.
- Today the borrowed map runs as a **lent** fold (`bcata`), and `blockFun`'s schema choice sees only `kfold` (the
  same gap as T3b's borrowed target, `monoid-target.md` §4). The borrowed arm needs the schema at the lent fold too.
- `chkL` (the row's consumer) is the general fold: link reversal, about 12 per element by hand against about 98 today.
  That is T4c's later "generic walk" row, not this one. Measure the map alone as list-map − list-drop.
- `--report` lines: `store-fold(map, in place)`, `store-fold(map, destination passing)`, and refusals with the
  reason.
