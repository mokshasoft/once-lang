TREE FAMILY: codegen levers (prototype wt-0166, x86-64 default build, TREE_D=14, so 16383 internal nodes)

How I measured: I built all 16 programs with the prototype compiler and ran each one, and each hand binary, under bench/cata/tools/stepcount (exact counts per instruction address). I then attributed the counts to functions and read the annotated asm and .core. Every number below is **instructions per internal node, whole program** (total divided by 16383). The script and data are in /tmp/nix-shell.feTwgN/claude-1000/s/253492168320/scratchpad/tree/:
- `<row>-<mode>.cnt` and `h-<row>-<mode>.cnt` are the step counts.
- `<row>-<mode>.s` and `.core` are the builds.
- /tmp/nix-shell.feTwgN/claude-1000/s/253492168320/scratchpad/tools2/ann.py prints them: `python3 ann.py BIN CNT 16383`.

No repo file was edited.

## 0. Main finding: about 70% of every tree row's gap is the shared build, not the row

Every row runs the same build: the grower in tree.prelude.once, which copies a and b each step (dup of μ), then drops b. The build costs:

| part | Once | hand | extra |
|---|---|---|---|
| tree copy | 204 (copy fns 182 + alloc 22) | 62 (`copyT`) | +142 |
| drop of b | 68 (free fns 59 + free call 9) | 12.5 (`freeT`) | +55 |
| **build total** | **272** | **74.5** | **≈ +197** |

The build alone accounts for 197 of tree-sum owned's 245 extra instructions per node.

**Why the copy costs so much.** `Image/Machine.agda` `copyμ F nothing` (l.334) is `eoutq ; call (kcopy layer) ; lIn`, and `copyᴵ` (l.337-345) emits one trampoline per type constructor. A tree copy is therefore 4 mutually recursive functions (e.g. sum-owned 3b11 μ, 3b12 ⊕, 3b13 ⊗, 3b14 Int⊗T). Per copied node, Once spends 102 against the hand's 31:
- Each leaf is copied by a call through 2 functions, about 27 instructions; the hand needs 5.
- 3 extra call/ret frames per node (sub/add rsp, call/ret): about 12.
- 2 room checks of 4 instructions each, against memory 0x403000: 8 (hand: 2).
- The sum tag is made into a 0/1 word and tested again 3 times: about 6.
- Argument shuffles between the per-constructor functions: about 10.
- The leaf arm zero-fills 4 payload words: 4.
- The alloc call: 12 (hand inline: about 6).

**Why the free costs so much.** `freeμ F nothing` (l.396) is the same trampoline chain: 4 functions (3b19-3b22), with the leaf as a call. The D503 `Tail` loop does not apply because a tree has an Id position that is not last.

## 1. Per row (Once / hand per node; "row" = total minus build: Once 272, hand 74.5)

| row | Once total | hand total | Once row | hand row | causes in the row (verified in asm) |
|---|---|---|---|---|---|
| sum owned | 333 | 88 | 61 | 13.5 | see breakdown below |
| sum borrowed | 466 | 98.5 | 194 | 24 | lent fold calls its algebra as a closure; then the owned `sumT` (51+9) |
| height owned | 335 | 90 | 63 | 15.5 | as sum |
| height borrowed | 458 | 100.5 | 186 | 26 | as sum borrowed |
| map owned | 420 | 110 | 148 | 35.5 | see below |
| map borrowed | 590 | 133.5 | 318 | 59 | `t` is dup'ed: a full extra copy (copy fns 120 instead of 80) plus owned `mapT`/`sumT` |
| mirror owned | 416 | 110 | 144 | 35.5 | as map |
| mirror borrowed | 586 | 132 | 314 | 57.5 | as map borrowed |
| prune owned | 434 | 87 | 162 | 12.5 | see below |
| prune borrowed | 600 | 88 | 328 | 13.5 | plus the input copy |
| flatten owned | 529 | 116.5 | 257 | 42 | see below |
| flatten borrowed | 697 | 128 | 425 | 53.5 | plus the input copy |
| drop owned | 340 | 87 | 68 | 12.5 | the row is a `kfree` μ trampoline chain (3b18-3b21) |
| drop borrowed | 333 | 88 | 61 | 13.5 | = owned `sumT` |
| general owned | 365 | 108.5 | 93 | 34 | as sum, plus `%1009` as an out-of-line arith call with `idiv` (`RIF`, 17; hand MOD1009 is 9) |
| general borrowed | 481 | 120 | 209 | 45.5 | lent fold via closure plus owned `sumT` |

**sum owned, row 61 vs 13.5:**
- Each leaf is a recursive call: entry 3 + flag/zero-fill 10 + return path 6 + call 1 + room check 4 = about 24.
- The free is a call: 11 (hand `FREE3` is 2).
- 2 room checks: 8 (one is counted in the leaf cost).
- The tag is made into a word and tested again (`mov $1,%rdx; mov %rdx,%r10; test; jne`): 4.
- Frame, spills and reloads: about 9.
- Real work: about 7.
- The hand uses a pre-order worklist on the hardware stack, pushes only non-null children, and has a bottom-tested loop.

**sum borrowed, row 194 vs 24:**
- The lent fold (2b7: 77) calls its algebra as a closure (`call *0x8(%r12)`), through a trampoline and a case dispatch (3b13 plus 2b8/2b9: about 47).
- Then the owned `sumT` (51 + free 9).

**map owned, row 148 vs 35.5:**
- `mapT` (2b5: 62) frees the old cell, then allocates a new one: 1 alloc + 1 free per node, no reuse in place (hand: in place, 12.5).
- `chkT` (2b4: 58 + free 9) vs hand 23: same causes as sum.

**prune owned, row 162 vs 12.5:**
- The fold is bottom-up over every node (2b5: 70), then frees the subtrees it cut (μ free trampolines 3b21/3b22: about 80).
- `%3` is the out-of-line `RIF` call (17; hand DIV3 is about 7).
- The hand goes top-down and frees a cut subtree without folding it.

**flatten owned, row 257 vs 42:**
- The cata builds an 8-word closure per node and a 5-word closure per leaf (2b6: 76, plus alloc/free of both: about 40).
- It then applies the closure chain with indirect calls (2b8: 45).
- `chkL`'s list-general loop (2b5: 38) frees and reallocates each cell when reversing (hand reverses links in place: 14). That part belongs to the list family.

## 2. Levers, ordered by gain × generality

Each lever: layer and place, what changes, expected gain, rows helped, proof route, risk.

**T1. One copy function per μ, the layer inlined, null children skipped.**
- Layer: Image/VCode. In `Image/Machine.agda` `copyμ`/`copyᴵ`, inline `copyᴵ` over `LF∙ F (μt F)` and keep `call (kcopy (μt F))` only at the μ positions. A null constructor (one with no payload, `lay-null`) is tested at the call site and gives its constant.
- Precedent: list copy as a loop (D513, `VCode/Compile/Lower.agda` `copyL`/`copyV`). T3 then fuses the `lIn` re-test.
- Gain: −135 to −140 per node in all 16 rows. A further −70 on the 4 borrowed rows that copy their input (map, mirror, prune, flatten), unless T6 removes that copy.
- Proof: a call to a non-recursive key is equivalent to running its body in the Image machine (structural on the type, finite because only μ recurses). Copy's meaning (`Events.Semantics.copy`, post-order) and its event order are unchanged. Copying a null constructor emits no events.
- Risk: low. No Spec change.

**T2. μ free as a loop on the last recursive position, with a call (or stack) for the others, layer inlined.**
- Layer: Image. Generalize D503's `Tail` (Machine.agda l.352-396, `floop`/`peel`) so that `t-pair` accepts an Id on the left, freed by `call (kfree (μt F))`.
- The free order stays pre-order (cell, left, right), which is `Events.Semantics.freeAll`'s order, so the event trace is identical.
- Gain: −55 per node in all 16 rows (the drop of b). drop owned gains another −55; prune owned/borrowed about −60 (cut subtrees).
- Proof: the D503 floop simulation plus a call case.
- Risk: low.

**T3. VCode tag jump-threading.**
- Layer: VCode, generic. `VCode/Compile/Simplify.agda` `litK`/`litI` fire only when `vtag t k` is directly before `brt t`. Extend it to:
  - look through `vmov` chains and instructions that do not define the tag;
  - follow a `jmp L as` whose target block starts with `brt` on a parameter whose argument is a `vtag`, and jump straight to the chosen arm with the arguments renamed.
- This removes the 0/1 flag and its re-test after `lOutμ` in every fold, copy and free, plus the dead zero-fill of the leaf arm.
- Gain: −4 to −10 per node per traversal (fold, copy, free); all rows.
- Proof: a one-step VCode equivalence (jump to a branch on a known tag = jump to the arm). It runs before allocation, so EmitSim is untouched.
- Risk: low.

**T4. Peel at the recursive call sites (null-skip for folds).**
- Layer: Image (`travᴵ Idf`, l.297) or the VCode lowering of `call kfold`, when `muLay F = lay-null`. Test the child; if it is the payload-free constructor, inline `alg ∘ inl` there (a constant for every row here). Otherwise call.
- Law: the cata's computation rule (`cata a ∘ In = a ∘ F(cata a)`, the Spec's cata β). No Spec change.
- Gain: about −20 per node per fold: the leaf call (entry, flag, zero-fill, return, call, room check).
- Rows: sum, height, general, map, mirror, prune, and `chkT` inside map, mirror and prune (so two folds there). Copy and free get it through T1/T2.
- Risk: low.

**T5. The lent fold's algebra known.**
- Cause: `Bridge/Expr/Translate.agda` `foldRd` (l.1388) lends the algebra as a closure (`bsnd bev`), so the lent fold makes an indirect call per node. The owned fold already has its algebra resolved by KnownClosure.
- Two routes:
  - (a) Preferred, data once: `foldRd` passes the algebra's body directly. The algebra is closed (`Expr SC.∅ []`).
  - (b) `CoreOpt/KnownClosure.agda` `Fd`: one more position, the environment of `lend (lcata … (borrows p) (bsnd bev)) ∘ ρl⁻ ∘ blift (lamω t …)`.
- Gain: about −80 per node on sum, height and general borrowed (and on the `sumT` of every borrowed row once T6 makes those folds lent).
- Proof: exponential β (`ExpMapLaws` exp-call) plus the lent fold's naturality in its read-only environment. For (a), the existing `MeaningProof` lent-fold lemma (l.893-918) with the cast removed.
- Risk: low to medium.

**T6. A lent fold whose result owns cells (borrowed map, mirror, prune, flatten).**
- Verified: `run xs = sumT (mapT xs) + sumT xs` warns a second "not linear" and has no `bcata`, so `mapT` runs owned on a dup of `xs`.
- Cause: the read gate in Translate.agda `rd?`/`flat?` (l.755-790, plan 0.157 S2: a read must be at a flat type). `rd-fold`'s result is freshly built, not copied out, so that gate's reason does not apply to it. Which premise rejects it exactly is still to confirm.
- Gain: about −100 per node on map, mirror, prune and flatten borrowed (the input copy, plus the owned fold's frees, minus the lent walk).
- Proof: the D522 lent-fold meaning (`foldRd` ≈ cata ∘ copy) at any carrier.
- Risk: medium (bridge).

**T7. A folded-then-dropped subtree is a free; the payload-only test hoisted (prune).**
- Layer: CoreOpt, new rule. When the algebra is a case on a test of non-recursive fields only, commute the case above `F(cata)`. In the arm that ignores the recursive results, `c ∘ F(cata) = c ∘ F(!)`, which is a free of the subtrees.
- Law: terminality (`! ∘ f = !` for a total, pure f) plus case naturality.
- Gain: about −140 per node on prune owned and borrowed (the row becomes about one free).
- Proof: as stated. The LinCore alloc/free events change (fewer cells), but the Spec meaning does not.
- Risk: medium. Is the event trace an obligation there?

**T8. A cata into an endomorphism applied at once becomes a parameterised walk (flatten).**
- The algebra composes the children's `X→X`, i.e. a fold into the monoid `End(List)`, applied to `nil`. Evaluated as Cayley, that is a right-to-left in-order walk threading the accumulator, with no closures (the hand's transformation 14).
- Layer: CoreOpt, same family as ExpMap D802 (the curry adjunction `Hom(μF, R^X) ≅ Hom(μF⊗X, R)` plus Cayley `(f∘g) x = f (g x)`).
- Gain: about −130 per node on flatten owned and borrowed.
- Risk: high (needs a new fold shape).

**T9. Reuse in place.**
- The owned `mapT`/`mirrorT` free the old node at the visit and allocate the new one after the children. Instead, keep the cell and overwrite it (plan T5, "reuse in place"; Events `r-cata-reuse`, A8).
- Layer: Lower/Image fold for an algebra that rebuilds the same constructor.
- Gain: about −20 per node on map and mirror owned (also prune's keep arm).
- Risk: medium (free-list state and events).

**T10. Worklist or loop on the last position for a commutative-monoid fold.**
- Applies to sum, and to the `sumT`/`sumB` used in every borrowed row and in drop borrowed. The monoid recogniser already exists (D768); D798 is the list precedent; D517's traversal region; the hand's hardware-stack worklist that pushes only non-null children.
- Gain: about −15 per node per such fold, after T3/T4.
- Proof: `CommutativeMonoid` (v moves ahead of l) and forward-fold-monoid (D685). Free order stays pre-order.
- Risk: medium.

**T11. Room checks.**
- A recursive function checks before each call against the limit in memory (4 instructions each, 2 per node). The second check is implied by the first: same rsp, and the limit only decreases.
- Fix: drop a check dominated by one of greater or equal need, in `CCC/Codegen/AllocExpand*` (facts: `RoomChecksFacts`).
- Gain: −4 per node per recursion (fold, copy, free); all rows.
- Proof: monotonicity of the reserve limit.
- Risk: low.

**T12. Inline alloc and free.**
- Measured: `--inline-alloc` on sum owned goes from 5,456,101 to 5,193,750, i.e. −16 per node. More on rows that allocate more (map, mirror, flatten).
- It is a config choice (code size against speed); the free-list head in a register would add more.
- Risk: low.

**T13. `%` by a literal as multiply-high (x86 arch module).**
- `RIF` is an out-of-line call with `idiv` (17). The hand's MOD1009 is 9 and DIV3 about 7.
- Place: `CCC/Target/X86_64` (AbstractTo*), D055 total division with the literal's guard elided.
- Gain: about −8 per node on general and prune.
- Proof: a bit-vector lemma per arch.
- Risk: medium.

## 3. Expected landing points and which rows each lever helps

- **T1 + T2 + T3 + T4 + T11 alone** give: sum owned about 333 → 95 (hand 88), height owned about 335 → 97, drop owned about 340 → 90, general owned about 365 → 125. They cover every row's build, about −200 per node in all 16.
- **Borrowed sum, height, general** also need T5 (about −80).
- **Borrowed map, mirror, prune, flatten** also need T6 (about −100).
- **Row-specific:** prune needs T7, flatten T8, map/mirror owned T9.
- **To reach the hand inside the rows:** T10 and T12/T13.

| lever | rows helped |
|---|---|
| T1, T2, T3, T11 | all 16 |
| T4 | sum, height, general, map, mirror, prune (plus `chkT`) |
| T5 | sum, height, general borrowed (later all borrowed `sumT`) |
| T6 | map, mirror, prune, flatten borrowed |
| T7 | prune |
| T8 | flatten |
| T9 | map, mirror owned |
| T10 | sum, drop borrowed, borrowed `sumT` |
| T12 | all |
| T13 | general, prune |

None of these levers needs a Spec change. T7 and T9 change LinCore heap events; please confirm that is acceptable.

**Left to the list family:** flatten's `chkL` frees and reallocates each cell when reversing (2b5: 38 vs hand 14); its fix is in-place link reversal in the list-general loop.