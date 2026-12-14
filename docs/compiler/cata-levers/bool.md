BOOL FAMILY (bool-and, bool-or; owned and borrowed). Prototype compiler in wt-0166, x86-64, N=20000, perf stat instructions:u, whole program divided by N.

## 0. Summary
The fold itself is close to the hand loop. Both rows are recognised as `forward-monoid(and|or, zero=…)`. The owned loop is 7 instructions per element against 6 for the hand case form (5 for the `andq` form). There is a drain loop after the zero. The lent loop, where it is generated, is 6 against 5.

Almost all of the 6x comes from two other places:
- **(a) The build round's element `elemB`.** Its case blocks D799/D800/D802, so every round builds and enters a closure cell. The `==` is then an out-of-line arith block whose answer is turned into a tag and tested.
- **(b) Borrowed only.** `toI (andL xs)` is not a read in the bridge, so the list is deep-copied and folded owned. It is not folded lent.

bool-or has exactly the same counts and code as bool-and. Only the tag sense differs.

Note: BENCH_AT=0 means the zero never occurs (and: all true, or: all false), so short-circuiting is not exercised in these numbers.

## 1. Counts (instructions per element, whole program, incl. build)
| row | once | hand | ratio |
|---|---:|---:|---:|
| bool-and owned | 130.0 (2,600,248) | 22.0 (440,108) | 5.9x |
| bool-and borrowed | 196.0 (3,920,921) | 27.0 (540,119) | 7.3x |
| bool-or owned | 130.0 | 22.0 | 5.9x |
| bool-or borrowed | 196.0 | 27.0 | 7.3x |

Experiments (programs in /tmp/nix-shell.feTwgN/claude-1000/s/253492168320/scratchpad/bool/var/):

| program | per element |
|---|---:|
| C: `elemB i = trueB unit`, a constant element | 35.0 |
| C with --inline | 26.0 |
| D: `elemB i = (0 < i)`, a compare with no case | 50.0 (the closure is gone; the compare is out of line) |
| bool-and owned with --inline | 125 (the closures are still there) |
| G: list-sum borrowed with `idI (sumL xs)` | 51.0, against 28.0 (the lent read is lost, "not linear (a copy here)") |
| H: bool-and borrowed with `f` a path (rd-app) | both folds `borrowed forward-monoid(and, zero=false)`, lent loop 6 per element, 157 total |

## 2. The emitted code against the hand asm, owned (130 against 22), per element, grouped by cause
Read from `bool-and-owned.s`: the build loop is `lincore_2b8`/`3b17`, the round is `3b11` plus its thunk, the fold is `3b12`.

1. **Closure for `next p` built and called every round: about 60.**
   - closure cell alloc call `alloc_2a7`: 11
   - room check: 4
   - 7-word fill with leas: 13
   - indirect `call *8(%r12)` with setup: 6
   - thunk, plus freeing the cell with `alloc_2f7`: 19
   - frame moves and shuffles in `3b11`: about 8

   Cause: `CoreOpt.KnownClosure.kcAt` at-call requires `branchFree`. `elemB`'s `case (\_->trueB) (\_->falseB) (i==0)` is inlined into `next`'s body, so the body has an `lcase`. The core after CoreOpt still has 2 `lamωᶜ` and 3 `evω`; list-sum has 0.
2. **`i == 0` is an out-of-line arith block (`arith.block.piiK4…`): about 25.**
   - argument stores, lea, call: 7
   - block body: 12
   - its 0/1 answer turned into a tag with `cmp $1; sbb; add; mov`: 4
   - then `test; jne`: 2

   Cause: a comparison whose answer is a value gets no inline RegEx. `TwoAddr.inline?`/chains cover add, sub and mul only (D636). The case branches on the materialised Bool rather than on a fused `cd-cmp`. D shows the same for `<`: `call arith.block.piiK0`, whose body is `cmpq; setl; movzbq`.
3. **`trueB`/`falseB` are labels called per element (`call lincore_2b9` returns $1): 5.** They are not inlined because they are used more than once (`Inline.Defs.choose`).
4. **Cons alloc as a call (11) against the hand's inline ALLOC2 (about 6), plus loop shuffles (about 7 against 3).** This belongs to the build family (`--inline-alloc`, 23→19).
5. **Fold `3b12`: 7 against 6.** The code is `movq 8(%rdx),%rsi; testq; je` / `movq %rdx,%rsi; movq 0(%rdx),%rdx; testq; jne`. The extra instruction is load+test where the hand has `cmpq $0, 8(%cell)`. The drain loop is 4 per element. There is no missed forward loop, and the tag is not materialised in the fold.

Borrowed (+66 per element over owned):
- `3b30`/`3b31`/`3b32` deep-copy the list recursively. That is 3 calls per node, a room check and an alloc per node: about 55–59.
- Both folds are then owned (`--report`: owned, owned): 7. The hand has a lent loop at 5.
- Cause: the bridge's `Rd` (formal/Once/LinCore/Bridge/Expr/Translate.agda, `data Rd`, line ~622) has `rd-app` only for `Pth f`. `toI` is a definition (`CL f`), so `toI (andL xs)` is not a read and `xs` is `bcopy`'d. Experiments G and H confirm this.

## 3. Levers, in order

**L1. KnownSelect: a case with constant-tag arms is its test (coproduct η/σ). Layer: CoreOpt.**
- New module CoreOpt/KnownSelect.agda (plus Laws, Sound, OpsKept entries), applied in `KnownTag.ktC` before `KnownClosure`. Bottom-up, so `next`'s body is branch-free by the time `kcAt` checks `branchOk`.
- Rule R1: hoist arms that drop their context through `dist`: `lcase (k₁∘drop) (k₂∘drop) ∘ ldist ↦ lcase (k₁∘drop) (k₂∘drop) ∘ lul ∘ (drop ⊗ lid)` (naturality of dist). Restrict to `flatL X` to avoid reasoning about events.
- Rule R2: on `One⊕One` after `lop (cmp o)`:
  - `(linl, linr)` ↦ `lop (cmp o)` (η). This is bool-or's `elemB`.
  - `(linr, linl)` ↦ `lop (cmp ¬o)`. This is bool-and's: `eq`→`ne`, lt↔ge, le↔gt.
  - `(k, k)` ↦ `k ∘ drop`.
- Effect: the body becomes branch-free, so D799/D800/D802 fire and the round runs in registers, as in experiment D.
- Gain: about −80 per element on all four rows (130→about 50 owned, measured analogue D=50).
- Generality: high. Every Bool-valued function in Once surface is written as such a select (no not/&&): filter predicates, elements, flags.
- Proof route: the coproduct η law; naturality of dist and drop; for σ, a lemma over Spec.Numerics plus Spec.Bool, `⟦cmp ¬o⟧ = swap⊎ ∘ ⟦cmp o⟧`. No Spec change.
- Risk:
  - R2's σ case adds an op (`ne`) that the original does not call. That breaks `CoreOpt.OpsKept` (D745 item 1: "calls no op the original does not"). OpsKept has to be restated over a Z that is closed under comparison negation. The arith comparisons are pure primitives provided for every CmpOp.
  - bool-or needs only η, so it has no OpsKept issue.
  - Fallback B, with no op change: let `kcAt` at-call accept a body whose only branch is one such select. The continuation is copied once into each arm, a bounded code-size cost. Per element that is cmp+branch plus a literal tag store, about +2 over A.
  - Prerequisite: L2, otherwise the arms are `app L1`/`app L0` calls, not visible constants.

**L2. Inline definitions no bigger than a call. Layer: Inline decider.**
- In `formal/Once/LinCore/Inline/Defs.agda`, `choose`: add `∨ small (csSrc c)`, meaning a closed body that is a literal, an injection of unit, or structural.
- Gain:
  - Enables L1 for these rows.
  - −9 per element where a constant definition sits in a loop (C 35 → 26 measured: the call and the spills it forces).
  - Code size does not grow.
- Generality: high.
- Proof: none new. D753 already proves the pass for every decider (`Inline.Meaning`).
- Risk: very low.

**L3. A comparison's answer computed inline as a tag. Layer: arch chain record plus Emit.**
- `Arith/Machine/TwoAddr.agda` (chainSem/COp gain a final compare-to-tag step). `TwoAddrArch` gets a field for `cmp; setcc; movzx`, supplied in CCC/Target/X86-64/RegSigop.agda and X86-32/RegSigop.agda.
- The ThreeAddr arch for riscv64 supplies `slt`/`sltu`/`xori`/`sub+seqz|snez`.
- `RegOps.inline` then holds for `p-cmp`, and `Emit.inlOp` emits it in registers.
- The `vnz` after an inline compare is elided, because `sv-nz` is the identity on SV-Tag 0/1.
- Gain: about −20 per element (D: about 25 → 3–4). Owned goes to about 29–30. This is consistent with C under --inline (26) plus a setcc.
- Generality: high. Every comparison stored or returned as a value: Bool lists, filter keep-flags, the build round's Bool.
- Proof route: the per-arch ArithSim proofs (Adequacy/ArchCorrectness/ArithSimX86-64/32/RiscV) already cover the identical sequence in the out-of-line block body. Extend TwoAddr's chain law by one final step. Arch facts stay in the arch modules.
- Risk: low to medium (register pressure: setcc needs a byte register, which is fine on x86-64; on x86-32 only eax–edx have one).

**L4. A definition applied to a read is a read. Layer: Bridge.**
- In `Bridge/Expr/Translate.agda` `data Rd`, add `rd-call : CL f → Rd x → Rd (app f x)`. The Rt clause is D522's direct call on the read value.
- Proofs: MeaningProof `rt-eq`, `ExprOps.ok-Rt`, as D495 did for rd-app.
- Gain on borrowed rows only: the deep copy (about 55–59) goes, and the first fold becomes the lent loop (H shows it is generated: forward-monoid(and, zero=false), exits at the zero). About −60 per element: 196 → about 96 after L1–L3, then about 36. list-sum's borrowed−owned is 5.
- Generality: high. Any `g (fold xs)` with xs used again; G shows list-sum hit the same way. It also removes the "not linear (a copy here)" warning.
- Proof route: a definition's call means the same whether it is entered on an owned value or on a value copied out of a read (D495's argument with a label in place of a path). No Spec change.
- Risk: medium (the bridge's ExprOps and Meaning proofs).

**L5. A loaded tag tested in memory (x86). Layer: Emit/SMCore.**
- `vld h c k; brt h`, with h used once, becomes `cmpq $0, k(c); jcc`.
- Places: Emit's known operand (D635, generalised for immediates in f610a6486), `VCode/Compile/Emit.agda`; SMCore `Cond` (generalise cd-cmp's first operand to ROpnd, or add a cd-tag-at condition); `Flat.reg-test`; the x86 AbstractTo* modules.
- Guarded by `RegOps.mem-opnd`, so riscv is unchanged.
- Gain: −1 per element per fold (owned 7→6, lent 6→5). Both rows, all modes. It also helps any loop that cases on a head tag.
- Proof route: reg-test on memory = the load's semantics followed by the tag test, with the name dead after.
- Risk: low.

(Not a lever for this family: alloc inline and loop moves, about −4 to −5 per element via the build family's `--inline-alloc`. No missed forward loop, no missing short-circuit: the owned drain and the lent zero exit are both present.)

## 4. Expected result per row
| row | now | L1+L2 | +L3 | +L4 | +L5 | hand |
|---|---:|---:|---:|---:|---:|---:|
| owned (and, or) | 130 | about 50 | about 29–30 | — | about 28–29 | 22 |
| borrowed (and, or) | 196 | about 116 | about 96 | about 36 | about 34 | 27 |

What is left after L5 is the build family's alloc call and moves.

Which rows each lever helps:
- L1, L2, L3: all four rows (the build round).
- L4: borrowed rows only.
- L5: all four (fold loops).
- Spec: no change needed by any lever. The one thing to decide is OpsKept for L1's `ne` (bool-and only); fallback B avoids it.

Files: built asm, core and reports in /tmp/nix-shell.feTwgN/claude-1000/s/253492168320/scratchpad/bool/ (`bool-{and,or}-{owned,borrowed}.{s,core,report}`); experiments C, D, G, H (+ `-inl`) in /tmp/nix-shell.feTwgN/claude-1000/s/253492168320/scratchpad/bool/var/. No repository file was edited.