## List-build family (list-map, -filter, -expand, -scan, -general, -mapw): codegen levers

Measured on the prototype binary (wt-0166, 8eecbed54), x86-64, default build (alloc called, not inlined), N=20000. I counted every instruction per address with `bench/cata/tools/stepcount` and mapped the counts to symbols, so each loop is attributed exactly. Hand counts come from `hand.txt`; mapw's hand count I measured by assembling `hand/list-mapw.s` (50.0 owned, 54.0 borrowed). Every number below is instructions per element, x86-64. Nothing in the repo was edited.

### 0. Three facts the designs rest on

1. **No row in the family gets an arm.** `--report` says `owned general(not an op of the head and the tail)`, or `(not a list of words)` for mapw. So every map, filter, expand, scan and general fold runs the D507 two-pass loop (`Image/Machine.agda:411-458`).
2. **Every "borrowed" row except list-general is a copy followed by an owned fold.** The core shows `(⊗ ρ⁻ (∘ swap dup))`: the D513 copy loop costs 11 plus an 11-instruction alloc, then the owned fold runs on the copy.
   - The cause is in the bridge. `rd?` reads only `fold(path)`: `fa?` needs a path (`Bridge/Expr/Translate.agda:755-764`). So `chkL (mapL xs)` is not a read, and the split copies `xs`.
   - list-general borrowed (`genL xs`) is lent, but the lent fold is `bfoldᴵ`: one call per node, a stack-room check per node, and the algebra called through its closure (`call *0x8(%r12)`). The stack is not constant.
3. **The consumers are general folds too, and they cost as much as the rows.**
   - `chkL` costs 66 per element (hand 12).
   - `chkW`, mapw's consumer, does not get the D507 loop at all. `LoopL` (`Core/Syntax.agda:633`) accepts only `Kb b ⊗f Idf`, so a list of pairs gets one call per node: 36 plus a 9-instruction free per node (45; hand 17).

Where the D507 loop's cost goes, read from the annotated proto list-map loop: the loop itself is 42 (21 down, 21 up), plus 2 alloc calls of 10 and 2 free calls of 9.
- **Heap traffic, 44.**
  - Down pass: free plus alloc of the same cell, 22. This is `xchgL lay-null`.
  - Up pass: free of the reversed node, 11.
  - Up pass: alloc of the output cell, 11.
- **Literal tags carried across joins, about 13.** These are `mov $1,r; mov r,r'; test r'; jcc` sequences, plus the extra `jmp` of loops that are not rotated.
- **Register shuffles, about 6.**
- **The second pass's own work, about 8.**
- **The real work, about 8.** g is `imul $3` plus `add` (2) where the hand uses one `lea`.

The alloc routine is 10 instructions on the pop path and 11 on the bump path, plus the `call`; free is 9 plus the `call`. The hand inlines them: bump 8, pop 5, free 2, or one splice per list.

### 1. Per row: today, hand, and what is extra

"Row" means the whole program minus the build loop (18 owned, 19 borrowed) and minus the consumer. Every whole-program total adds up from the attributed parts.

| row | whole program, proto / hand | row, proto / hand | what is extra in the row (count) |
|---|---|---|---|
| map owned | 164 / 31 | 80 / 6 | 2 passes where 1 in-place loop suffices; heap 44 (hand 0); tags/jmps 13; shuffles 6; imul+add vs lea +1 |
| map borrowed | 194 / 46 | copy 22 + 80 / 16 | the copy pass 22 (hand: none, it reads the lent list); then as owned |
| filter owned | 134 / 32 | 94 / 15 | heap 37 (22 + 11 + ⅓×11); `% 3` is a call to `arith$block` (27 vs DIV3+cmp 8, +19); tags 13; shuffles 6; second pass 8 |
| filter borrowed | 162.7 / 38.7 | 22 + 94 / 16.7 | the copy 22, then as owned |
| expand owned | 245 / 54 | 95 / 17 | heap 55 (down 22, free 11, 2 allocs 22; hand reuses the input cell plus 1 inline alloc of 8); tags 13. The consumer chk runs over 2N: 132 vs 24 |
| expand borrowed | 277 / 68 | 22 + 95 / 26 | the copy 22, then as owned |
| scan owned | 165 / 39 | 81 / 14 | heap 44 (the hand works in place on both passes, no alloc or free); tags 13; shuffles 6 |
| scan borrowed | 195 / 54 | 22 + 81 / 24 | the copy 22, then as owned |
| general owned | 110 / 35 | 92 / 22 | heap 33 (the hand splices the reversed chain once at the end); `% 1009` a call (27 vs 9, +18); tags 11; shuffles 6 |
| general borrowed | 107 / 41 | 83 / 23 | a call per node (call/ret/frame 4, stack-room check 10, spills 6), the algebra through a closure plus thunk (~12), `%` 27; stack not constant |
| mapw owned | 146 / 50 | 83 / ~20 | heap 45 (2-word realloc 22, free 11, 3-word alloc 12; hand: ALLOC3 inline plus one splice); tags 13; literal 1 not an immediate +2. chkW 45 vs 17 (no D507 loop for pair lists) |
| mapw borrowed | 174 / 54 | 22 + 83 / ~19 | the copy 22, then as owned |

### 2. The levers, in order

**L1. X: xchg in place.** This is generic-walk L2 and list-map design A; it is already proved on `0.159-xchg-inplace`.
- **Where:** `VCode/Compile/Lower.agda:487-492` `xchgL lay-null`. When both the old and the new node are cons, the code becomes `ldN p` then `stN p`, with no free and no alloc.
- **Rebase:** the prototype does not touch `Lower.agda` (its only shared file is `ImageAndFile`, MAlonzo), so the rebase is mechanical: regenerate MAlonzo.
- **Gain:** about −21 to −23 per general fold on the prototype; the branch measured −29 on the D801 base, where alloc cost 17. It applies to each row's own D507 fold and to each chk consumer (−44 for expand, whose chk runs over 2N).
- **Small add-on:** the cons-to-cons exchange stores the head word back unchanged. Skipping a store of the same name that was loaded from that slot saves −1 (the memory is unchanged, a trivial proof).
- **Proof:** done (`Sim/Exchange` OldCons cons-to-cons over `Frm [θ i]`). Risk: low.
- **Lasting effect** (once L2 replaces the other rows' loops): scan, general and every chk.

**L2. SA: the store arm, as a free-monoid arm.** This generalises list-map design B.
- **The principle:** `cata (nil ▽ λ(x,r). pre x ++ r)` is `foldr ((++) ∘ pre) [] = concatMap pre`, the homomorphism from the free monoid into `(List B, ++, [])`. So it is D768's forward-monoid loop with the accumulator held as an open segment `(first, hole)`.
- **What the recogniser accepts:** a nil arm that is nil, and a cons arm that is a prefix tree:
  - a leaf is k cons cells (heads are pure expressions of the head), with `r` exactly once, as the last link: k=0 is filter's drop, k=1 map or keep, k=2 expand;
  - a node is a case on a pure test of the head (filter).
- **Where:**
  - `CoreOpt/Normalise` gains `sv-in` and a `step lIn` clause.
  - New `CoreOpt/Recognise/Store.agda` and `StoreInversion.agda`.
  - `Recognise/Verdict` gains `store-fold`, with the monoid recogniser tried first.
  - `VCode/Compile/Lower.agda` gains `storeFoldFun` next to `monoidFoldFun`, plus `armOr`/`lentArmOr` clauses and a `pick-store` lemma.
- **Modes, by ownership and fit:**
  - in place, when every leaf is one cell and the cell fits: map, 6 instructions, no hole;
  - reuse the input cell plus alloc the extras: expand;
  - hole-filling, with dropped cells chained locally and spliced once at the end: filter;
  - no fit: destination passing into the larger class, and the input spliced whole once at the end (D633 `vfreec`): mapw;
  - lent: alloc every cell (needs L7).
  - The first round is peeled, so the result stays in a register (list-map-target §2b).
- **Gain, owned rows, call alloc** (hand in brackets):
  - map 80 → 7 [6], or 6 with the lea peephole;
  - filter 94 → about 35 [15], and about 16 once `%` is inline;
  - expand 95 → about 21 [17];
  - mapw 83 → about 23 [20].
- **Borrowed rows gain at once**, because their fold is the owned fold on the copy:
  - map 102 → 29;
  - filter 116 → about 57 (about 38 after inline `%`);
  - expand 116 → 43;
  - mapw 105 → 45.
- **Proof:**
  - The arm's meaning: stdlib `foldr`/`concatMap` fusion, with the free monoid's laws (`++-assoc`, identity).
  - Loop invariants: the monoid arm's `LSeg`/`LSegG` (D768, D798), `Segment.cells-at`, the `own-call`/`own-step` cores, and a new `LSegH` for a segment with an open hole.
  - In place: xchg's `Frm [θ i]`.
  - Alloc order: forward instead of bottom-up, which is invisible because VCodeCorrect's log is IO events only (`evsOf`); θ′ is chosen at the landing (designs/list-map.md §1, confirmed by its review).
  - The TrP obligation comes from the monoid arm's tr-* combinators.
- **Risk:** medium.
  - `sv-in` touches every full match on `SV`.
  - Generalising `FOut`/`pathOf` rechecks the monoid arm's cone; watch the 60 s / 3 GB module cap.
  - Stage it: map in place, then filter and expand, then mapw.

**L3. J: known-tag jump threading in the prototype's Simplify.**
- **Where:** `VCode/Compile/Simplify.agda`.
  - `litI` folds only `vtag t; brt t` when they are adjacent and `t` has one use.
  - Extend it to propagate a known tag through `vmov` and across copied join blocks.
  - Let `testK` copy blocks whose bodies are pure instructions or `vmov` (`pureT` has no `vmov` today).
  - The source of the pattern: `muOut lay-null`'s join, followed by a case on its tag, and the D507 loop's carried `inl`/`inr`.
- **Gain:** about −12 to −14 per general fold (scan, general, every chk), and likewise for tree rows and Iter.
- **Proof:** a VCode-to-VCode simulation with the same environment and heap. The `vtag` step fixes `e t`, so `brt` picks one arm; this is the same argument as generic-walk L1's `litC`. Copying a block is a renaming, because a jump keeps the environment; this is shared with Simplify's own proof.
- **Risk:** low to medium, with small growth in code size.

**L4. S: free the general walk's chain once, at the end.**
- **Where:** `Image/Machine.agda` `backKᴵ`/`baseKᴵ` open each node without freeing it; at the loop exit, one `vfreec last first`. The reversed chain is linked through `cellLink`, which is also the free-list link (D633).
- **Applies:** when the algebra builds no cell of the same class.
- **Gain:** about −11 per general fold: list-general, every chk (−22 for expand), chkW.
- **Proof:**
  - the monoid arm's D633 end splice;
  - Events: a new `When` schedule (`Events/Semantics.agda:164`; D508 made this the extension point), which is LinCore, not the Spec;
  - the IO-only log means no statement changes.
- **Risk:** medium (the image simulation of the D507 loop).

**L5. R: reuse the freed cell at the next alloc of the same class (Perceus-style).**
- **Where:**
  - The back round must free its node before the algebra step. Today `backKᴵ` runs after the algebra (`r-cata late`), which needs a new `When` schedule (free after the children's trace, before this node's algebra).
  - Then a Simplify rule: `vfree p k ⨾ … ⨾ valloc d k`, with no heap operation or call in between, becomes `vmov d p`.
- **Gain:** −22 where the algebra rebuilds a cell of the same class: scan owned, and any rebuild that L2 does not catch (outside this family: tree-map, tree-mirror).
- **Proof:** a VCode-to-VCode simulation up to a block renaming (xchg's `Frm [θ i]` device), using the fact that alloc'd words are written before they are read.
- **Risk:** medium to high. It is the alternative to S, chosen per back round.

**L6. LW: a lent pointer-reversal walk.** This is the open T5 migration item "lent fold in constant stack" (`list-general.s`).
- **Where:**
  - `Image/Machine.agda` `bfoldᴵ`: for `LoopL` layers, use D507's `loopᴵ` with no frees and each node's link restored in the back round before that node's algebra step.
  - `CoreOpt/LentArm`: keep the algebra it sees through (a direct call) instead of the call through the closure.
- **Gain:** list-general borrowed 83 → about 25 [23]. The stack becomes constant, which also fixes the abort of `fold-long-list` and similar programs above about 50,000 elements.
- **Proof:** the D507 invariant plus restoration: at exit the heap equals the start heap (the lent frame rule). The algebra at node k reaches only k..n, which are already restored.
  - Gate: refuse when the fold's lent environment can alias the walked list (it holds a μ of F).
- **Risk:** medium to high. It mutates a lent structure for the duration of the fold.

**L7. BL: lend the folds that today read a copy.**
- **Where:** `Bridge/Expr/Translate.agda` `rd?`: a new `Rd` form for `app f (read)`, where `f` is an owned closed fold that consumes the read's fresh result. Plus the store arm's lent mode (destination passing over a lent list; `LSegG` input, `LSegH` output).
- **Gain:** removes the copy pass (22, and its cells) from every borrowed row:
  - map 29 → about 17 [16];
  - filter about 57 → about 36, and about 17 with inline `%` [16.7];
  - expand 43 → about 29 [26];
  - mapw 45 → about 23 [19];
  - scan borrowed → about 28 [24], with L6.
- **Proof:** D520's meaning law (a lent fold equals copy then fold; `LentFoldSem.bcata≈`), `ok-Rt` composed over the new form.
- **Risk:** medium. **It must land after L6 and the lent store mode.** Before them, a lent fold is a call per node and the rows get worse.

**L8. M: the D507 loop over lists with multi-word payloads.**
- **Where:** `loopL?` / `LoopL` (`Core/Syntax.agda:633`) generalised from `Kb b ⊗f Idf` to any flat payload; `downInrᴵ`/`backInrᴵ` over payload tuples.
- **Gain:** chkW 45 → about 22, with X, J and S; constant stack for lists of pairs.
- **Proof:** D511's loop is already parametric in G; extend the constructor and the cases of the loop's simulation.
- **Risk:** medium.

**L9. Small, arch-specific.**
- An x86 `lea` for `x*{3,5,9}+c` in `Target/X86-64/Peephole.agda`: −1 for map and mapw.
- The once-used literal 1 in mapw's g is not made an immediate (`mov $1,%rax; mov %rax,%r14; add %r14`), even though the prototype has `ro-lit`: −2. I have not checked why.

**Owned by other families, but they gate these numbers:**
- `%` by a literal, inline (plan 0.165): filter and general −18 to −19.
- The allocator: inline alloc, or generic-walk L3/L4, and SPLITFL (a user decision). Each called alloc in a store loop costs +4 over the hand's bump, +6 over its pop.

### 3. Which lever helps which row

| lever | map | filter | expand | scan | general | mapw |
|---|---|---|---|---|---|---|
| X | chk consumer | chk consumer | chk consumer (2N) | row + chk | row | row (until SA) |
| SA | owned + borrowed | owned + borrowed | owned + borrowed | – | – | owned + borrowed |
| J | chk | chk | chk | row + chk | row | chkW |
| S | chk | chk | chk | chk | row | chkW |
| R | – | – | – | row | – | – |
| LW | – | – | – | borrowed (with BL) | borrowed | – |
| BL + lent SA | borrowed | borrowed | borrowed | borrowed | – | borrowed |
| M | – | – | – | – | – | chkW |

None of these levers needs a change to `formal/Once/Spec`. S and R add a `When` schedule in `LinCore/Events`, which is not the Spec.

### 4. Where the rows should land (whole program, estimates)

These assume all levers in this family plus inline `%` (plan 0.165), with alloc still called; hand in brackets.

| row | owned: proto → target [hand] | borrowed: proto → target [hand] |
|---|---|---|
| map | 164 → ~45 [31] | 194 → ~61 [46] |
| filter | 134 → ~41 [32] | 162.7 → ~48 [38.7] |
| expand | 245 → ~79 [54] | 277 → ~93 [68] |
| scan | 165 → ~62 [39] | 195 → ~72 [54] |
| general | 110 → ~45 [35] | 107 → ~49 [41] |
| mapw | 146 → ~63 [50] | 174 → ~69 [54] |

What is left after that is mostly register shuffles and the called allocator.

### Files
All in /tmp/nix-shell.feTwgN/claude-1000/s/253492168320/scratchpad:
- the prototype builds (`.s`, `.core`, `.report`) and per-address instruction counts (`*.steps`): `buildfam/`
- the same rows built with the xchg-in-place compiler, for the X numbers: `buildfam/xc/`
- the hand mapw builds: `buildfam/hand/`
- the counting scripts: per symbol `persym.py`, calls per element `entries.py`, annotated listing `annot.py`