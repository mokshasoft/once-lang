exp-cata family (list-foldl, list-rev; owned and borrowed). Codegen lever design.

I built all four rows with the prototype compiler (default build, x86_64, plus `--inline-alloc` for comparison) and dumped their core. Each row was profiled with `perf record -e instructions:upp`, and I counted the hot paths by reading the asm. The code-read totals match the measured totals to within about 3%. Nothing in the repo was edited.

Build outputs (.s and .core) are in /tmp/nix-shell.feTwgN/claude-1000/s/253492168320/scratchpad/fam/ (`list-{foldl,rev}-{owned,borrowed}[-ia].s` / `.core`). One experiment is in /tmp/nix-shell.feTwgN/claude-1000/s/253492168320/scratchpad/exp/rb1.once.

## Facts that hold for all four rows (checked in the core and asm)

- **No reduction today.** After CoreOpt the fold is still `levω ∘ (lend (bsnd (lcata F owns (lcase nilClo consClo))) ⊗ a)`. It is printed as `cata … →other [nil: (lamωᶜ ()) cons: (lamω|lamωᶜ <(),<v0,v1>>)]`. KnownClosure and ExpMap (D800–D802) do not reduce a cata whose carrier is an exponential.
- **Both foldl rows fold an owned list.** In list-foldl borrowed, sumL is lent (`bcata`) and runs first, then foldlL consumes the list.
- **list-rev borrowed deep-copies the list (`dup`)**: copy loop `lincore_3b19`. rev and sum then each fold their own copy.
- **How the fold is lowered.** It goes down the D507 general fold:
  - **Down pass:** each cell is moved into a fresh stack cell (`call alloc_2f2`, then `call alloc_2a2`).
  - **Up pass:** builds one 7-word closure per element: 4 code words plus x and k (`alloc_2a7`).
  - **Application:** the closure chain is applied by non-tail `call *8(%r12)`, with a stack-room check in every callee.
- **foldl's cons arm is `lamω`, not `lamωᶜ`.** So the chain is applied by the lent path (thunk `2b9_0`) and then dropped by a second recursive pass (`3b21` → `3b22` → `3b23`). rev's arm is `lamωᶜ`, so it uses the owned apply (`2b7_0`), which frees as it goes.
- **`% 1009` is a call** to `once_24arithzdblockzdpiiRIFZISZ`, with the operands passed through a stack buffer. That is about 25 instructions including setup.
- **Layout.** Link is at offset 0, payload at offset 8, nil is 0. The free list also links through offset 0, so a consumed list is already a free chain, as in the hand code. `vfreec` (D633) already exists.

## Per-row counts (instructions per element, N=20000, whole program)

The build loop is about 18 in Once (default build) and about 13 in the hand code.

| row / mode | Once now | Once `--inline-alloc` | hand |
|---|---|---|---|
| list-foldl owned | 204.6 | 180.6 | 28.0 |
| list-foldl borrowed | 209.6 | 185.6 | 32.0 |
| list-rev owned | 228.1 | 188.1 | 31.0 |
| list-rev borrowed | 258.1 | 214.1 | 45.0 |

## Diff of the emitted loop against the hand loop, by cause (default build, per element)

### list-foldl owned (row about 187; hand loop 15: `imul`, `add mem`, MOD1009 ×9, mov, ld next, test, jnz)

| cause | count |
|---|---|
| A. D507 down pass: cell copied to a fresh stack cell (free call 10 + alloc call 10 + shuffles) | 41 |
| B. Closure built per element (bump alloc 11, 4 code-word stores, 2 env stores, stack cell freed 10, shuffles) | 46 |
| C. Chain application: thunk 7, room check 5, arg shuffles and indirect call ~16 | 28 |
| D. `%` as an out-of-line call (hand: 9 by reciprocal) | 25 |
| E. Separate drop pass over the chain (thunk 10, free 9, three nested calls 9, room check 5, indirect call) | 40 |
| Useful: imul, add, loop control | ~4 |

### list-foldl borrowed

Same as owned, plus the lent sumL (5 per element, the monoid arm, already at hand level). Hand: 14 + 5.

### list-rev owned (row about 210; hand rev loop 6 + chk 12)

| cause | count |
|---|---|
| A. Down pass | 41 |
| B. Closure built per element | 46 |
| C. Owned chain application (thunk 12, closure free 9, cons-cell alloc call 10, room check 5, call and shuffles ~17). Hand does it in place: 4 movs. | 53 |
| D. chk: a general fold run as the D507 down pass (41) plus up pass (25). Hand: relink 6 + fold 6. This is the general/affine-fold family's lever, not this family's, but it sits in both rev rows. | 66 |

### list-rev borrowed

Same as owned, plus:

| cause | count |
|---|---|
| F. Deep copy of the list (`dup`): copy loop 10 + bump alloc 11 | ~21 |
| sum, owned on the original (fine) | 5 |

Hand: rev with an `ALLOC2` per cell (~15) + chk 12 + sumL 5.

## Levers, in order

### L1. Accumulator loop: a cata into an exponential, applied at once, becomes `liter`

- **Layer:** CoreOpt, core-to-core.
- **Rows helped:** all 4.
- **Rewrite:** `levω ∘ (lcata F owns (lcase nArm cArm) ⊗ a)` becomes `liter round ∘ (id ⊗ a)`, where:
  - `round = [inl ∘ n₀ ∘ λ…, inr ∘ (xs ⊗ h(x,b))] ∘ ldist ∘ (lOutμ ⊗ id)`;
  - `round` reads the cata's `E`, which `liter` allows.
- **Conditions:**
  - F is a `LoopL` functor: `foldPick` gives `l-list` or `l-nat` (formal/Once/LinCore/Core/Syntax.agda:678).
  - The cons arm's owned body (llamωᶜ's b₀, or `ownT` of llamω's body) has the tail shape "pre `h`, then one `o-ev` of the env's k, no post". That is ExpMap's `Mp` view with an empty post, so the data is defined once and reused.
  - The cata is found in the operand through lend, bsnd and the structural maps. This reuses KnownClosure's `Pl`/`Fd`, plus lend/bsnd naturality to move the application inside the lend scope.
- **Files:**
  - New `formal/Once/LinCore/CoreOpt/AccLoop.agda` and `AccLoopLaws.agda`.
  - Hooked next to ExpMap: at composites in the `KnownTag.ktC` chain, and at a definition's tail (`Lifted.rootC`).
  - New clauses in `CoreOpt/Sound.agda` and `OpsKept.agda`.
- **What it removes:** A, B, C and E, including every per-call room check. All three arches benefit (core level).
- **Expected loop after L1 alone (default build, estimates):**
  - foldl: ld head, ld next, free call (10), imul, add, `%` call (25), test/br, ~2 movs: about 43. Gain about 140 per element for foldl owned and borrowed.
  - rev: ld, ld, free call, alloc call, 2 st, 2 mov, br: about 28. Gain about 115 per element for rev owned and borrowed.
- **Generality:**
  - Any cata written foldl-style ("accumulating parameter") over a list or counter: foldl, rev, revAppend, Horner from the left.
  - The monoid ForwardFold (D685) is its Cayley instance. They could be unified later; this lever does not need that.
  - The non-tail form (a post after the ev) and tree catas into exponentials (tree-flatten: k_l(x : k_r acc)) extend to a loop with an explicit continuation stack. That is a separate lever for the tree family.
- **Proof route:**
  - Induction on the finite list: `iter∞ ⟦round⟧ (xs,b) ≈ return∞ (⟦cata alg⟧ xs · b)`, one layer per round.
  - The nil case is the nil arm. The cons case uses ExpMapLaws' `mp-call` / `exp-call` (the tail ev is k applied to h(x,b)).
  - `Blk round` follows from `k-cata`'s `Blk alg`.
  - OpsKept holds: h's ops run in list order in both forms.
  - The lend/bsnd pull-through is lend naturality (CoreOpt/Laws.agda).
  - No new lowering proof is needed: liter and lOutμ are already simulated.
  - The theorem is foldr-into-exponential = foldl (fold universality). No Spec change.
- **Risks:**
  - Matching through `lend`.
  - Whether the round's `inl`/`inr` plus the null-tag test lower to a tight loop. This needs the prototype Simplify's literal-tag merge; the shape is untested.
  - Multiply-used cata results correctly do not fire.

### L2. `%` (and `/`) by a literal inline (plan 0.165 step 3, then D)

- **Layer:** arith and VCode `vop` inline (`RegOps.inline`, TwoAddr/ThreeAddr, per-arch `RSigopRun`).
- **Rows helped:** list-foldl owned and borrowed, and every row with `%`.
- **Gain per element:**
  - Step 3, guard elided for the safe literal 1009 (`mov`, `cqto`, `idivq`, `mov`): about 25 → 5, so 20 per element.
  - Step D, reciprocal multiply: about 9 instructions, hand parity, and roughly 4× fewer cycles than idiv. The magic constant is computed generically from the arch record's word size; the high-half multiply is emitted only in the arch modules.
- **Proof:** per-arch ISA semantics of `imul`-high / `mulh` (decision A1), plus the Granlund–Montgomery lemma, stated once over ℤ.
- **Risk:** the wider ISA models on x86-32.

### L3. Deferred free: a list consumed front to back is spliced once

- **Layer:** VCode, at Lower time for a `liter` whose state walks an owned list, or in `VCode/Compile/Simplify.agda`.
- **Rows helped:** list-foldl owned and borrowed, and every L1 consumer that does not rebuild cells.
- **What changes:** each round's `vfree p 2` becomes loop-carried first/last values, and one `vfreec first last 2` (Syntax.agda:82) runs at exit. The cell's link word is already the free link.
- **Gain:** about 10 per element in the default build (a free call), about 3 with `--inline-alloc`.
- **Proof:** an LSeg loop invariant, as in the SepFlat/monoid arm (VCode/Arm/Monoid/Segment, Drain; D633's `vfreec` lemma).
- **Risk:** the free list's order differs from freeing cell by cell. Allocation addresses change; D633 has the precedent.

### L4. Reuse in place: `vfree p k … valloc d k` becomes `vmov d p`, and an unchanged store is dropped

- **Layer:** VCode Simplify (plan T5 "reuse in place").
- **Rows helped:** list-rev owned and borrowed, and every rebuild-the-same-layer loop (map-like, in place).
- **Conditions:** same size class, no allocation in between, p dead after the free. In addition, `vst p o s` is dropped when s came from `vld s p o` and nothing stored there since.
- **Effect on rev:** the round becomes `vld nx p 0; vst p 0 acc; acc:=p; p:=nx; test/jnz`, which is the hand loop exactly. The payload at offset 8 is never touched.
- **Gain:** about 22 per element on top of L1.
- **Proof:** AllocState's LIFO lemma (a pop after a push returns the same block), plus the fact that the block's words other than the free-link word survive free followed by alloc.
- **Risk:** medium. If the flat machine forgets a freed block's contents, payload preservation has to be added to the allocator model.

### L5. Bridge: lend a pure fold read in either operand before a consuming one

- **Layer:** Bridge, `formal/Once/LinCore/Bridge/Expr/Translate.agda`: `pairRd?` / `prFst` / `prSnd`, `Rd` coverage.
- **Rows helped:** list-rev borrowed. The same pattern recurs in any row where the consuming use comes first in the source.
- **Why it fires today:** in `chkL (revL xs (nilL unit)) + 1000 * sumL xs`, the first operand is not an `Rd` (its argument applies the fold to the allocating `nilL unit`), so the pair falls back to `dup`.
- **Measured:** swapping the operands in the source gives `bcata` for sum and no `dup`. The count drops from 5,161,168 to 4,701,078, a gain of 23 per element. That is also the expected gain of the lever.
- **Proof route:** pure computations commute (D250, the Freyd reading). It needs plan 0.159 §4b A1b, effect soundness and the `PRd` premise.
- **Note:** after L1, L4 and L5, rev borrowed runs as a lent sum plus an in-place rev, which is below hand's 45, because hand allocates a fresh cell per element.

### L1b (fallback only). Own the arm

- **Layer:** CoreOpt.
- **What changes:** an `llamω` whose body bev's its env's closure exactly once and then drops the env becomes `llamωᶜ` via `ownT` (D480).
- **Gain:** removes the separate drop pass E (40 per element) wherever L1 does not fire, for example a function-carrier cata applied later or in a different scope.
- **Proof:** the meaning of `ownT`.
- **Rows:** none once L1 lands. It matters for generality only.

### Cross-family dependency (not this family's lever)

chk, the affine/general fold, costs 66 per element in both rev rows against hand's 12. It needs the general-fold levers: link reversal in place instead of copying into fresh cells, or the forward affine loop (hand `AFFINE`).

## Projected totals (default build, per element, estimates)

| row | now | after L1 | + L2 | + L3 / L4 / L5 | hand |
|---|---|---|---|---|---|
| list-foldl owned | 205 | ~65 | ~45 | L3: ~32 | 28 |
| list-foldl borrowed | 210 | ~70 | ~50 | L3: ~37 | 32 |
| list-rev owned | 228 | ~113 | — | L4: ~91; ~37 with the chk lever | 31 |
| list-rev borrowed | 258 | ~143 | — | L4 + L5: ~98; ~44 with the chk lever | 45 |

## Lever-to-row map

- **L1:** all 4 rows.
- **L2:** list-foldl owned and borrowed.
- **L3:** list-foldl owned and borrowed (and rev only if L4 is absent).
- **L4:** list-rev owned and borrowed.
- **L5:** list-rev borrowed.
- **L1b:** none (fallback).
- **chk lever (other family):** list-rev owned and borrowed.

No lever needs a Spec change.