# bench/cata levers to the hand counts (plan 0.159, prototype-first; design workflow 2026-12-14)

Read-only designs per row family against the prototype on 0.159-build-proto (build loop then 19/elem), and a critic's merge into one order. Gains are estimates per element, x86-64 default build. User decisions open: KnownSelect σ (restate OpsKept vs braiding + arch fuse), reciprocal division (D776), a join block in compᴵ vs continuation copy, the LW aliasing gate, heap-event changes (T7, M-Reuse).

CRITIQUE OF THE FOUR FAMILY DESIGNS (exp-cata, bool, list-build, tree). Read-only. The only scratch builds are in /tmp/nix-shell.feTwgN/claude-1000/s/253492168320/scratchpad/crit/ (a.once, b.once and their .rep files).

## What I checked myself

**Confirmed:**
- **exp-cata core.** The foldl cons arm is `lamω` and the nil arm is `lamωᶜ`: `cata … →other [nil: (lamωᶜ ()) cons: (lamω <(),<v0,v1>>)]` (fam/list-foldl-owned.core). `% 1009` is `call once_24arithzdblockzdpiiRIFZISZ`, 4 call sites in list-foldl-owned.s.
- **bool.** KnownClosure's gate is real. `branchOk at-call = branchFree` (CoreOpt/KnownClosure.agda:93-96), and `branchFree (lcase …) = false`. It is a code-size guard: per the header comment at lines 60-64, `Image.Machine.compᴵ` copies a case's continuation into both arms, so there is no join.
- **bool.** `Inline/Defs.agda:194` is `choose all whole c = (usesIn … ≡ᵇ 1) ∨ all`, so bool L2 is a one-line decider change.
- **list-build M.** `LoopL` (Core/Syntax.agda:633) is only `l-list : Kone ⊕f (Kb b ⊗f Idf)` and `l-nat`, so a list of pairs gets no D507 loop.
- **Bridge.** `rd?` gives `rd-app` only for a `Pth f` and `rd-fold` only for `FDC f` with `FA x` (a path); see Translate.agda:622-640 and 744-766. A `CL f` (a named definition) applied to a read is not a read. This confirms bool L4.

**New finding, corrects exp-cata L5's diagnosis:**
- `pr-snd` / `prSnd` already exist (Translate.agda:1103-1126). Lending a pure read in the second operand is therefore not missing.
- Even `borrowed xs = chkL (revL xs (nilL unit)) + sumL xs` still gives "not linear (a copy here)" (crit/a.rep).
- The likely cause:
  - `prd? (rd-fold c a)` needs `algIm? c = imf? alg`.
  - `imf?` (Translate.agda:1063-1068) has no clause for a named definition (`closure name` / `poly`).
  - sumL's algebra is `case zeroI addPair`, which is two named definitions, so `PRd` fails.
- I have not traced this end to end, so it is plausible, not confirmed.
- So exp-cata L5 and bool L4 are the same gap: named definitions are invisible to the bridge's read and purity views (`Rd`, `ImF`). One fix serves both (data once).

## Cross-family duplicates (merge: data once)

| merged lever | duplicates | verdict |
|---|---|---|
| **M-Tag:** a known-tag branch is threaded across vmov and joins | list-build L3 J, tree T3, generic-walk L1 (Emit litC), prototype Simplify `litI` | one Simplify extension. Do not also add Emit `litC`: Simplify runs first. |
| **M-Div:** `/` and `%` inline | exp-cata L2, tree T13, list-build "other family" | this is plan 0.165 step 3. Tree T13 puts it in `AbstractTo*`, which is the wrong layer: it belongs in the generic chain, as plan 0.165 has it. Reciprocal multiply (step D) is deferred by D776 ("D later"), so it needs a user decision. |
| **M-Cmp:** a compare's answer computed inline as a tag | bool L3 | this is plan 0.165 steps 1–2 (setcc/slt, "a compare feeds its branch"). It is not a new lever. |
| **M-Bridge (a):** named definitions in the read and purity views | bool L4 (`rd-call : CL f → Rd x → Rd (app f x)`), exp-cata L5 (`imf-def`, so PRd and pr-snd fire) | one change. Proof: D495's argument with a label in place of a path, plus D522. |
| **M-Bridge (b):** a fold whose fresh result owns cells counts as a read, consumed by an owned call | list-build L7 BL, tree T6 | one change. It is gated on M-Lent (below). |
| **M-Lent:** the lent fold in constant stack, its algebra known | list-build L6 LW, tree T5 (foldRd passes the algebra's body; route (a) preferred) | one item: the T5 migration item "lent fold in constant stack". |
| **M-Reuse:** reuse in place, `vfree p k … valloc d k` becomes `vmov d p`, and an unchanged store is dropped | exp-cata L4, list-build L5 R, tree T9, the xchg add-on "skip same store" | one VCode Simplify rule plus the When schedule (free before the algebra). list-build L1 X (xchg in place, already proved on `0.159-xchg-inplace`) is its proved down-pass instance: land X as is, then generalise. |
| **M-Splice:** a consumed chain is freed once with `vfreec` (D633) | exp-cata L3, list-build L4 S, SA's mapw and filter splices | one mechanism over an LSeg invariant. Per site it is the alternative to M-Reuse: reuse when a same-class alloc follows, splice otherwise. Decide this in one place, not per family. |
| **M-Acc:** a cata into an exponential, applied at once, becomes a loop (curry plus Cayley) | exp-cata L1 AccLoop (list, tail form), tree T8 (flatten: tree, needs a continuation stack) | one AccLoop data type. List first, the tree and continuation-stack extension later. Both reuse ExpMap's `Mp` view, as exp-cata says. |

## Per family: levers, verdicts, notes

### exp-cata (list-foldl, list-rev)

| rank | lever | verdict | notes |
|---|---|---|---|
| 1 | L1 AccLoop | keep (merge with T8) | No Spec change. Proof route credible: fold universality; mp-call / exp-call; liter and lOutμ already simulated. It removes closure code pointers the compiler knows, which GOAL.md ("no code pointer where the compiler knows which function") calls a defect. Claimed gains (~140 foldl, ~115 rev) fit the measured A+B+C+E (155 / 128). It depends on M-Tag: the round's inl/inr plus the null test must fold, or about 10–13 stays per element. |
| 2 | L2 `%` inline | merge into M-Div | Step 3 gives about −20; step D needs the user (D776). |
| 3 | L4 reuse in place | merge into M-Reuse | Risk to check first: whether the flat allocator model keeps a freed block's non-link words. If not, payload preservation must be added to AllocState's model. |
| 4 | L3 deferred free | merge into M-Splice | about −10 per element in the default build. |
| 5 | L5 bridge, pure read in either operand | merge into M-Bridge (a) | The stated cause is wrong (see above): pr-snd exists. The fix is `imf?` / `Rd` over named definitions, smaller than designed. Gain −23 measured (operand swap). |
| 6 | L1b own the arm | drop for now | It only matters where AccLoop does not fire. Keep as a note. |

### bool (bool-and, bool-or)

| rank | lever | verdict | notes |
|---|---|---|---|
| 1 | L2 inline small definitions | keep, do first | One line in `choose`; D753's decider-generic proof covers it. Watch code size: "small" must mean no larger than the call sequence. |
| 2 | L1 KnownSelect | keep R1 and R2-η; R2-σ needs a user decision | See the σ alternatives and the join alternative below. Gain −80 per element on all 4 rows; measured analogue D = 50. |
| 3 | L3 compare inline as a tag | merge into M-Cmp | Gain −20. The x86-32 byte-register constraint must be an arch-record field, not generic code. |
| 4 | L4 rd-call | merge into M-Bridge (a) | Borrowed rows −60. H shows the lent forward-monoid loop exists, so this is safe now. |
| 5 | L5 tag tested in memory (x86) | keep, low priority | −1 per element per fold. Guarded by `RegOps.mem-opnd`. |

KnownSelect R2-σ, alternatives:
- `lcase linr linl` is the coproduct braiding. Lowering it as a tag flip (xor 1) adds no op, so OpsKept is untouched.
- The negated setcc is then an arch-level Emit fuse of cmp followed by a flip.
- This avoids restating OpsKept (D745). Recommend asking the user which way to go before restating OpsKept.

A more general alternative to KnownSelect:
- Give `Image.compᴵ`'s `lcase` a join block (VCode block parameters) instead of copying the continuation into both arms.
- KnownClosure could then drop `branchFree`, and Simplify's pure-test copy re-duplicates only small continuations.
- This helps every closure whose body branches (filter predicates, element functions), not only constant-tag selects.
- I flag it as needs-user-decision, because it changes code shape everywhere and is weighed against KnownSelect. KnownSelect stays worthwhile in any case: it removes the branch itself.

### list-build (map, filter, expand, scan, general, mapw)

| rank | lever | verdict | notes |
|---|---|---|---|
| 1 | L1 X, xchg in place | keep, land first | Already proved; rebase plus MAlonzo regeneration. Gain −21 to −23 per general fold, and −44 on expand's chk. |
| 2 | L3 J | merge into M-Tag | Gain −12 to −14 per general fold. |
| 3 | L2 SA, store arm | keep | The principle is sound: concatMap is the free-monoid homomorphism, so it is D768's loop with an open segment. Stage it as designed (map in place, then filter and expand, then mapw). The biggest gain in the family: map 80 → 7. Note the `sv-in` blast radius and the 60 s / 3 GB module cap. |
| 4 | L4 S | merge into M-Splice | |
| 5 | L8 M, multi-word LoopL | keep | Generic; it also gives lists of pairs constant stack (GOAL.md: "a fold over a list is a loop over the list"). |
| 6 | L6 LW | merge into M-Lent | It fixes the >50k-element stack abort, an embedded-memory correctness concern that GOAL.md weighs above speed. Ask the user about the aliasing gate. It mutates a lent structure, but the lent frame rule holds at exit. |
| 7 | L7 BL | merge into M-Bridge (b) | It must land after M-Lent and SA's lent mode. Before them, more folds become `bfoldᴵ`: recursive, not constant stack. That is a memory regression, not only a slowdown. |
| 8 | L5 R | merge into M-Reuse | |
| 9 | L9 lea peephole | keep | Arch module, −1. |
| 9 | L9 literal 1 not an immediate | keep, as a bug to fix | Investigate in the prototype's `ro-lit`; it is a prototype defect, not a design. |

### tree (sum, height, map, mirror, prune, flatten, drop, general)

| rank | lever | verdict | notes |
|---|---|---|---|
| 1 | T1 one copy function per μ, layer inlined, null children skipped | keep | Generic and low risk. The claimed −135 to −140 is overstated: the design's own breakdown of 71 extra per copied node keeps the called alloc (+6) and the room checks. T1 alone is about −90 to −100; about −120 with T3, T11 and T12. Code size grows slightly (layers inlined). |
| 2 | T2 μ free as a loop on the last recursive position | keep | Generalises D503's `Tail`. The event order stays pre-order (`freeAll`). Gain −55 on all 16 rows. |
| 3 | T3 | merge into M-Tag | |
| 4 | T4 peel null children at the recursive call | keep | cata β; generic. About −20 per fold. |
| 5 | T11 dominated room checks | keep | Generic, at AllocExpand. The proof rests on the limit being monotone; check that the limit word cannot be raised between two checks. |
| 6 | T5 lent algebra known (route a) | merge into M-Lent | Gain −80 on borrowed sum, height and general. Also a GOAL.md "no known code pointer" defect. |
| 7 | T6 | merge into M-Bridge (b) | Same gate as list-build L7. |
| 8 | T9 | merge into M-Reuse | |
| 9 | T8 | merge into M-Acc, later | High risk; continuation-stack extension. |
| 10 | T7 prune: fold-then-drop becomes a free | keep, needs a user OK | It changes LinCore alloc/free events, but D800/D802 already removed closure allocations at CoreOpt. GOAL.md: meaning is observable effects only, and VCodeCorrect logs IO only. So it is principled. Confirm that CoreOpt.Sound is not stated over heap events. |
| 11 | T10 worklist for a commutative monoid | keep, later | Needs `CommutativeMonoid` recognition. |
| 12 | T12 inline alloc | config, existing | SPLITFL is a user decision. |
| 13 | T13 | merge into M-Div | Fix its layer as noted above. |

## Spec

No lever needs a change to formal/Once/Spec. Three items need a user decision before implementation:
- **(i)** KnownSelect σ: restate OpsKept, or use the braiding plus an arch fuse.
- **(ii)** Reciprocal division (D776 deferred it).
- **(iii)** A join block in `compᴵ` instead of copying continuations, as an alternative to KnownSelect.

Also confirm:
- the LW aliasing gate;
- the change of heap events in T7 and M-Reuse (precedent: D800/D802).

## One implementation order across families (generic first; gains per element, x86-64, default build)

1. **bool L2, small-definition inlining.** Trivial, proof exists. Bool rows about −9; it enables step 7.
2. **list-build X, xchg in place (land the proved branch).** −21 to −23 per D507 fold: every chk consumer (rev rows, map, filter, expand ×2), scan, general.
3. **M-Tag, Simplify known-tag threading.** −12 to −14 per general fold; −4 to −10 per tree traversal. Prerequisite for clean AccLoop and SA rounds.
4. **M-Cmp plus M-Div step 3 (plan 0.165).**
   - bool all 4 rows: −20;
   - foldl rows: −20;
   - tree general and prune: about −8;
   - list filter and general: −18 to −19.
   Step D afterwards, only if the user approves.
5. **M-Bridge (a), named definitions in `Rd` and `ImF`.**
   - bool borrowed: −60, to about 36 after the rest;
   - rev borrowed: −23;
   - removes the "not linear" warnings.
   Confirm the `imf?` diagnosis first.
6. **T11 room checks.** −4 per recursion, all recursive rows.
7. **Tree T1, T2, T4.** About −170 to −200 per node on all 16 tree rows: sum owned 333 → about 100, drop 340 → about 90.
8. **bool L1 KnownSelect (R1 plus η; σ per decision).** −80 on the 4 bool rows: owned 130 → about 50, then about 29 with step 4.
9. **M-Acc, list part (exp-cata L1).**
   - foldl rows −140: 205 → about 65, then about 45 with step 4;
   - rev rows −115.
10. **M-Splice plus M-Reuse, one VCode rule set and the When schedule.**
    - foldl: −10;
    - rev: −22, giving rev owned about 91 and about 37 with chk;
    - list-general and chk: −11;
    - scan: −22;
    - tree map and mirror: −20.
11. **list-build SA, the store arm, staged.**
    - map row 80 → 7;
    - filter 94 → about 16 (with step 4);
    - expand 95 → about 21;
    - mapw 83 → about 23.
    Borrowed rows gain the same at once.
12. **M-Lent (LW plus T5a).**
    - list-general borrowed 83 → about 25;
    - tree borrowed sum, height, general −80;
    - constant stack for lent folds (a memory fix).
13. **M-Bridge (b), only after step 12 and SA's lent mode.** Removes the copy pass:
    - list borrowed rows −22 each;
    - tree map, mirror, prune and flatten borrowed −100.
14. **list-build M, multi-word LoopL.** chkW 45 → about 22.
15. **Row-specific and late.** T7 prune (−140), M-Acc tree part / T8 flatten (−130), T10 (−15), bool L5 (−1), lea peephole (−1), the ro-lit literal bug (−2). Inline alloc / SPLITFL are config and user decisions.

## Projected landing after all steps (whole program, alloc still called; hand in brackets)

**exp-cata:**

| row | now | target [hand] |
|---|---|---|
| foldl owned | 205 | ~32 [28] |
| foldl borrowed | 210 | ~37 [32] |
| rev owned | 228 | ~37 [31] |
| rev borrowed | 258 | ~44 [45] |

**bool:**

| row | now | target [hand] |
|---|---|---|
| owned | 130 | ~28 [22] |
| borrowed | 196 | ~34 [27] |

**list-build:** about 41–79 owned and 48–93 borrowed, against hand 31–54 and 39–68 (per that design's table).

**tree:** sum and height owned about 95–100 [88]. Borrowed rows need steps 12 and 13 to come within about 1.3x.

## Gaps in the designs to close before implementing

- exp-cata L5's cause is misdiagnosed (see the first section).
- tree T1's gain is overstated (see T1's notes).
- list-build L7 and tree T6 must state the stack hazard of landing before M-Lent.
- tree T13's layer contradicts plan 0.165.
- bool L3 and exp-cata L2 should cite plan 0.165 rather than being new levers.
- M-Splice versus M-Reuse needs one per-site decision rule, not one per family.