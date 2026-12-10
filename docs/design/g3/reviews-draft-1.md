# G3 draft 1: the three reviews (2026-12-10; draft rejected 2 of 3, fixable, no principled blocker)

Decided in the main session: frames stay >= 1 word (VLower untouched; frame 0 for leaves is a later item; call target ~54).

The revision (fix every point below, then re-review) was paused for credits before it ran.


## Review (reject)

I checked the design against the code at a80d96492 (read-only, nothing built). The direction is backed. The measured hand numbers are consistent with g3-hand/results-2026-12-10.txt: the walk's 85 and 70 are 107−22 and 92−22. The GOAL and D623 quotes are real. SMCore.clear-gp exists and is unused, ValidReg exempts a cleared Gp, and the T1/runs-unproved.allow precedent exists. Today's --vcode .s uses none of rcx/rsi/r10, and literals do go through %rax. But two defects break soundness and two cost omissions must be fixed before S1.

1. CORRECTNESS, §3.2 and §3.3: the volatile clear is keyed on the wrong test. The design clears the volatile bits "when `effect si` is not `Pure`", and its call-site table gives a "pure vop" no clobber because it is "proved per arch to keep every Gp". In Once/SigOp/Info.agda, `ffiV` (a pure FFI contract) has `effect-of ffiV = Pure` and is `External`. The code comment says: "The machine dispatches on THIS [sigop-owner], never on the effect shape — a pure FFI contract is `Pure` and still external." The EventEngine contract says the same: "not every `Pure` one: a pure FFI contract is `Pure` and external". A pure FFI SigOp is a `call once_<sym>` into C, which may clobber rcx, rsi and r10. As written, x86-64 would keep a name in rcx across it, which is unsound. Fix: key both the exec-abstract clear and the clobber analysis on `External (sem si)` / `sigop-owner`, not on `effect`.

2. SOUNDNESS GAP, §3.3 and §6 item 2: the checker leaves out facts the induction uses. C is an unproved parameter: D700 discharges it only through the checker's Bool facts. Yet §6 argues "external sigop clears only the volatile bits, which are inside C(g) *by definition*", and the induction needs C(g) = all whenever g makes a `vcallc`. Without that, a direct call to g that then calls a closure has a callee writing outside the caller's site clobber. The checker as listed tests only three things: cross ⟂ site clobber, writes ⊆ C(g), and C(h) ⊆ C(g). It must also check:
   - (a) a `vcallc` in g implies C(g) ⊇ {0..k−1};
   - (b) an external vop in g implies volatile ⊆ C(g);
   - (c) the convention moves (argument writes to `lr j` at call sites, result writes at `ret`) count as g's writes.

   Then state these in the new Check/Clobber soundness module.

3. OMITTED ISA-MODEL CHANGE, riscv64 (§3.2, §4, §7, S2): Once/Target/RiscV64/PhysReg.agda `data Reg` has only s1–s4 and no s5–s11. So "AbstractToRiscV: no use" is vacuously true, and S2's "only the arch tables change" is wrong. Going 2 → 9 adds seven constructors to the riscv ISA model: Reg, showReg, owner/convention, the Semantics register file, and every exhaustive per-register case such as the riscv analogues of AgreeCCC/write-nonccc-agrees. That fits A1 in kind, but it is a low-cone riscv change. It must be listed in §4, costed in §7 with its own whole-cone check, and staged in S2.

4. x86-64 FACTS WRONG OR MISSING (§3.2, §4):
   - Arith/Backend/X86-64/Preserve.AgreeCCC already has a-rcx and a-rsi (the 7 "CCC" registers are rcx rbx rbp rsi rsp r12 r15). Only r10 needs a new preservation fact, by a block-r10 lemma as for r13/r14, which are not in AgreeCCC.
   - r10 is `owner r10 = arith` and is in `arith-budget = r8 ∷ r9 ∷ r10 ∷ r11` with `budget-owned` (Target/X86-64/PhysReg.agda). It is unused today only because `arith-reg` maps XR0/XR1 to r8/r9. Making r10 a Gp means changing its owner and the budget (and its proof), and §4 must list PhysReg. Otherwise the convention still licenses arith code to write r10.

5. UNESTIMATED LOW-CONE COST (§7): changing the generic `exec-abstract (instr-sigop si)` in SMCore touches every structured-trace lemma about the sigop step, including the slot path. §7 gives "—". The design must name that cone, and probe and measure it against the 60 s / 3 GB module cap before S3, not after.

6. NITS:
   - §2 and §9 mix baselines in one row: instructions "over the build" (85 including frees) beside cycles "over the drop" (55). The labels are present, but give the raw 107/92 as well.
   - The "≈108 before G3" and "≈195 closure-call" figures are estimates. Keep them marked as such until S0 re-measures.

**Principled blockers:** None. The design keeps to GOAL and the Spec: it changes only lowering and emission, adds no run-time bookkeeping, and the recursion it handles is the structured fold's. IPRA clobber sets follow from "nothing known at compile time kept at run time" and from D623's convention. Weakening the external SigOp hypothesis so it may clobber the ABI's caller-saved registers is principled, provided it is keyed on External rather than effect ≠ Pure (problem 1). Problems 1–5 are correctness or costing defects in the design text that can be fixed without a user decision. Widening riscv's register model falls under the already-decided A1.


## Review (accept)

I accept the design. The core numbers reproduce, but I found the corrections below. I reran g3-hand/run.sh into scratchpad/rev/out, and rebuilt today's rows with once-g4a from the repo root. Nothing in the repository was edited, and no Agda or cabal ran.

CONFIRMED:
- Hand targets (instructions per round or element), exactly as recorded:
  - iter: IDEAL 4, NOG3 40, G3 37, G3X 7. Cycles 4.0 / 11.1 / 10.1 / 4.0.
  - call: G5 80, G5G3 50, SYSV 15.
  - walk: BUILD 22, DROP 37, G3 107, G3X 92.
  - Exit codes 224 / 0 / 10.
- Today's rows: iter 59 and call 269 per round. list-general owned, bench convention: 371 - 263 = 108 per element (I rebuilt it at N = 20000 and 40000).
- C: iter 6, call 10, list-general 41 - 18 = 23.
- rcx, rsi and r10 appear 0 times in the emitted --vcode .s of iter, call, closure and in-cata-gen.
- The syscall stubs and the Host runtime do write rcx and rsi (fd_read loads rsi; syscall clobbers rcx). So the volatile model in §3.2 is needed, not optional.
- §3.1 holds: compile-const takes any register on x86-64 (Primitives.compile-const), and x86-32 and riscv compile s-const into reg-for r.
- riscv s5..s11 are unused by the target.

PROBLEMS (none needs a design decision; all are fixes to the text or the module list):

1. r10 is not a free register at the type level. Target/X86-64/PhysReg.agda has `owner r10 = arith` and `arith-budget = r8 r9 r10 r11`, with `budget-owned` and Confine's `NotCCC` built on that partition. Preserve's write-nonccc-agrees treats r10 as a register the arith block may write.
   - §3.2 says "extend AgreeCCC with rcx, rsi and r10". But rcx and rsi are already fields of AgreeCCC (a-rcx, a-rsi), so sub-rcx and sub-rsi come cheap; only r10 needs work.
   - §4 must add Target/X86-64/PhysReg (move r10 out of arith ownership and the budget) and Arith/Backend/X86-64/Confine. I found no consumer of the budget's length, so this is low risk. The other route is a block-r10 lemma in the style of block-r13/block-r14.
   - "0 uses in the emitted .s" is not the evidence the proof needs; the ownership type is.

2. The walk's "with G3: 85" overstates G3's share.
   - The hand walk has no je/jmp layout pairs. §1 lists that layout cost with no owner.
   - It has none of today's block-parameter rotations (`movq %r14,%r13; movq %rbx,%r14; movq %rbp,%rbx` and similar).
   - It has no swap at all. §1 counts the swap through buffer slot 0 as a G3 gain, while §3.6 says a cycle breaker in a register saves nothing. The two sections contradict each other.
   - The design's own itemisation gives G3 about 15–18 per element (down 13 → ~2, up ~7), not the 23–25 implied by 108 → 85.
   - Fix: label 85 as G3 + D762 + D763 + layout + coalescing, or add a block-parameter coalescing preference to §3.3 and name an owner for the layout pairs. S0/S1 should measure the actual G3 delta rather than gate on 85.

3. The "bench convention" rows subtract different drops. Today subtracts Once's owned drop (27 per element in the trace); the hand subtracts its own drop loop (15 per element). So 108 → 70 and the cycles row 67.7 → 55 are not like for like. Only the "walk with its frees" comparison (135 vs 85) is consistent.

4. There are no x86-32 or riscv64 expected counts. Measured with once-g4a:
   - x86-32 iter is 80 per round today, against 59 on x86-64.
   - riscv iter (static reading of the .s) spills `i-1`, the literals and the tags through 48(sp)/56(sp) on every round.
   - On x86-32 (k = 2), G3.1 gives about 0 on iter: the temporaries are slot names, and §3.1 keeps ldConst plus store for slots. `movl $imm, slot` is a single x86 instruction, so this is a missed gain on the most register-starved arch.
   - On x86-32, clobber sets give nothing when the callee uses both registers.
   - The design should state x86-32 ≈ 0 on iter. S2 should gate on riscv and x86-32 counts per row (hand variants or at least a static round count), not "only if a row diverges".
   - riscv binaries could not be assembled with this build (it invoked the host `as`), so riscv was checked statically only.

5. Code size and memory are not quantified, although the target is embedded. S1d should record .text bytes and the per-function frame and stack-depth deltas, since frames by need shrink them.

6. §9's call row "≈195 before G5" is a rough derivation. Keep it marked as unmeasured until S0.

**Principled blockers:** None. The volatile and clobber model only weakens a hypothesis. The r10 ownership change is mechanical. The overstated walk figure and the missing per-arch numbers are measurement and labelling fixes, not changes to the Spec or to the design's direction.


## Review (reject)

I rejected the design. The measurements and the main arch facts hold. Several load-bearing parts of the proof route do not match the code. I edited nothing in the repository and ran no Agda or build. The only thing I ran was g3-hand/run.sh, with the scratchpad copies of the runtime objects, output under /tmp/nix-shell.x7v8xK/claude-1000/s/239094331131/scratchpad/rev/.

CHECKED AND CORRECT
- The hand targets reproduce exactly: iter 40/37, call 80/50, walk 107 − 22 = 85, with the same exit codes.
- rcx, rsi and r10 have 0 uses in today's .s and in once-rt.s.
- The Linux syscall stubs write rsi, rdx and r10, and `syscall` clobbers rcx, so the volatile model is the right one.
- `SMCore.clear-gp` exists and nothing uses it. The current flat machine keeps every Gp across calls, which G3 depends on.
- `arch-gp` is 4/2/2. The D623 quote is accurate.
- The shape of `external-sigop-contract` (a `CompiledCorr` of the post-state, with `ValidReg` exempting cleared bits) supports the claim that the hypothesis gets weaker.

PROBLEMS, MOST SEVERE FIRST

1. §6, "discharged once at the top by refl on checkP … ≡ true", cannot work.
   - The apex is over every program: `VCode.Apex.FlatTheorem.T` takes `tbl` and `ir` as parameters.
   - Today the check is discharged for every function in general: `Check/FromShape` uses `Check/Valid.validF-of` (D743), because the fallback passes by construction.
   - A per-program refl either does not typecheck at the apex, or the program's check becomes an extra hypothesis, which weakens the theorem.
   - G3 needs a general lemma that `checkP (allocP P) ≡ true` for every P. The §7 entry "Check/Valid ≈ today" is wrong.

2. The per-function fallback is not correct by construction across functions (§3.3).
   - C(g) is computed from the allocator's colouring. If g fails its check and falls back, its callers' checks against C(g) no longer protect them.
   - So C(g) must become "all", which can fail g's callers in turn, and so on up the call graph.
   - What passes by construction is a program-level fallback: C ≡ all everywhere and cross names ≥ k, which is D537 under the new convention. It has to be specified, and `Valid.good` extended to it.

3. "Frames by need" contradicts the code, and the `call` target depends on it.
   - `FrameCoversCode.Made` defines `VFun.frame g ≡ 1 ⊔ …`, so every frame is at least 1. `o-fr` requires `VFun.frame g ≤ fr g`.
   - A frame-0 leaf therefore needs a VLower change, which the design says it does not make. §3.4 says both "never below VFun.frame" and "a leaf … has frame 0".
   - `call.s` G5G3's `mix_reg` has no `%rsp` adjustment, so it is not reachable as designed: about +2 per call, roughly 54 per round, not 50. The per-arch `c-entry 0` case is moot.

4. The stack invariant changes shape, not just "one field".
   - `SuspendedCallers.Chain.above` requires `stackMem g b ≡ SV-Ptr (AtStack f 0)`: each callee's slot B holds the caller's buffer address, from `store-at-slot B` at entry. G3 drops that save except on overflow, so `Chain`/`Frames` must change as a data type.
   - `SavedAt.cross` (col ≥ k) and `FunP.crossC`/`crossCc` are replaced.
   - `saved-keep`/`chain-keep`/`frames-straight` gain a premise that registers are kept, so all 28 uses in `Emit/Assemble` change: every step case (syn, vfreec, vnz, vst, vop, fused, jmp, brt, leave, ret, vcall, vcallc). Enter and Return change too.
   - §7's "HeldRegisters kept out of Assemble, Assemble only gains a field" is unrealistic. Assemble's .agdai is 4.8 MB, so its 60 s cap is a real risk.

5. riscv64's s5–s11 do not exist in the model.
   - `Target/RiscV64/PhysReg.Reg` has only s1–s4, and `RiscV64.Semantics.RegFile` has no fields for s5–s11. "AbstractToRiscV: no use" is true only because they are absent.
   - Adding 7 constructors touches the 24 modules that import riscv `PhysReg`, including exhaustive per-register tables: `RSigopRun` has 446 such clauses and grows quadratically (21² → 28²), and `ArithFrame` has `wr-*` tables.
   - "≈ today each" is wrong for riscv. Cost it, or stage riscv at fewer registers.

6. The x86-64 arith-preservation facts are misstated.
   - `Arith/Backend/X86-64/Preserve.AgreeCCC` already has rcx and rsi.
   - r10 is `owner r10 = arith` and is in `arith-budget`, backed by the `budget-owned` proof. Making it a Gp means changing the `PhysReg` partition, the budget and the r10 clause of `write-nonccc-agrees`, not adding three `AgreeCCC` fields.
   - rcx and rsi alone are cheaper. r10 needs its own item.

7. §3.1 is more than "one clause in Emit.Lit".
   - `ldConst` is an abstract parameter, and `LdC` only gives a Σ (`ldConst v ≡ instr-load-const p x` for some p, x). The VCode `Step` semantics itself defines `vlit` through `ldConst` writing Output.
   - Emitting into `gp d` needs a general retarget of `instr-load s Output`, or a new parameter, plus re-proofs wherever `insC (vlit …)` is matched: `Assemble.synQ`/`LitC`, `EveryInstruction`, `Symbols*`, `Refers`, `Guarded`, `StackSegments`. It is feasible, but should be costed as such.

8. The wording "no statement changes" is too strong.
   - Clearing the volatile bits changes `exec-abstract` of an external `instr-sigop` in the low cone (`SMCore` and `FrameSemantics`, with `fs-volatile`), so the meaning of every flat-run statement changes. It is acceptable because the hypothesis gets weaker and the observable conclusion stays the same, but it should be stated that way.
   - D529's "a call clears them all" also needs amending: G3 relies on calls not clearing.

**Principled blockers:** None needs the user, if items 1 and 2 are fixed by a general program-level fallback (C ≡ all, D537's colouring under the register convention) and a proof that it passes for every program. If the design kept §6's per-program refl discharge, the apex would gain a per-program hypothesis. That weakens the theorem and would be a principled blocker. Item 3 is a design choice to record, not a blocker: either keep frames ≥ 1 and re-measure `call` at about 54, or change VLower's `1 ⊔` (FrameCoversCode.Made), which breaks the "VLower untouched" claim.
