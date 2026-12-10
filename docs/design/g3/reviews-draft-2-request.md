# G3 design revision 2: what a reviewer must check

Review `docs/design/g3/design.md` (revision 2 of `design-draft-1.md`), read-only. Do not edit the repository, do not
run Agda or cabal. You may rerun `docs/design/g3/hand/run.sh` with RT_DIR/OUT in your scratchpad (needs
`rt.Host.Linux.o`, `rt.Interpretations.Linux.Syscalls.o` from any `once build --save-temps`). Report: accept or
reject, each problem with file/line evidence, most severe first, and whether any problem is a **principled blocker**
(KEEP-GOING.md §1: a fork needing the user's decision, with options, GOAL/Spec alignment, run-time impact and a
recommendation). Fixed already and not to be reopened: frames stay ≥ 1 word (the user, 2026-12-10).

Read first: `GOAL.md`, `KEEP-GOING.md` §1 and §4, `docs/design/g3/reviews-draft-1.md` (the three draft-1 reviews),
plan `plans/0.111-interpretation-abi-in-the-spec.md` (§2, §3, §5, and §6: the S0 result), and D529, D534, D537, D539, D623 in
`docs/compiler/decision-log.md`.

## 1. Every draft-1 review point is really fixed

Appendix A claims a disposition per point. For each, check the evidence against the code and that the fix in the named
section actually closes the problem (not only re-words it). In particular:

- **Review 1 item 1 / §3.2:** every place that decides "external" (the flat clear, `K(s)`, the checker, `C(g)`) keys
  on `sigop-owner (sem si)` (`formal/Once/SigOp/Info.agda`), never on `effect`. Look for any remaining `Pure`-based
  wording.
- **Review 1 item 2 / §3.3:** with checker items 1–4 only, is §6.2's induction complete? Try to build a call chain
  (direct → closure → external, tail calls, recursive groups, trampolines, call-mode allocator routines) where the
  running code writes a register some suspended frame holds while every check passes.
- **Review 3 items 1–2 / §3.3, §6.0:** is `checkP P (allocG P) ≡ true` provable for **every** `P` from
  `Check/Valid.good` plus the three `C ≡ all` lemmas as claimed? Does `fallbackP` really satisfy items 2–4 under the
  new calling convention (the convention moves write `lr j` even when every name is in a slot)? Is there any place the
  apex (`LinCore/VCode/Apex/FlatTheorem.agda`) would still need a per-program hypothesis?
- **Review 3 item 3:** §3.4's `frOf = VFun.frame ⊔ (buffer + save + slots)` against `FrameCoversCode.Made` and
  `o-fr`; the `call` target 54 (`hand/call.s` variant `G5G3F1`, `hand/results-2026-12-10.txt`, last lines).
- **Review 3 item 4 / §6.2:** is the new `Chain`/`SavedAt`/`Frames` shape (held registers, conditional slot-`B`
  premise, `C ⊆ K(s_i)`) sufficient for `Emit/Return.joint-ret` and `Emit/Enter.joint-call`/`call-tail`? Is the
  plan to keep `Emit/Assemble` within its cap (premise produced in `Emit/HeldRegisters`, applied in `Assemble`)
  credible given how `frames-run`/`frames-straight` are used there?
- **Review 3 item 7 / §3.1:** is `retarget` + `retarget-run` derivable from `LdC` alone (`Image/EmittedFields`), and is
  the list of 13 `vlit` matchers complete (`grep -rl vlit formal/Once/LinCore/VCode`)?

## 2. The alignment with plan 0.111 (new in this revision)

- §3.2's composition: plan 0.111 makes the external step's caller-saved registers arbitrary (its §2.3) and proves
  `external-sigop-contract` (S4). Check that G3's abstract clear plus `ValidReg`'s exemption is exactly what that
  proof needs once x86-64's `Gp` file contains rcx, rsi, r10, and that G3 then adds **no** trusted fact.
- `arch-volatile` derived from 0.111's `Once.Spec.ABI` with `volatile-covers` (only the covering direction): is that
  direction the one the proof needs? Is "none" right for riscv64 (s3–s11) and x86-32 (edi, ebp)?
- The roles (`Input1`/`Output`, all caller-saved) are left to plan 0.111: check G3 really adds no new reliance on a
  role surviving an external call (§3.4's overflow path re-derives `Input1` from slot `B`).
- The ordering claim (0.111 S1–S4 before G3 S3) and §5's statement of what happens if that order were reversed.
- Nothing in the design edits plan 0.111 or the files G4 touches (`LinCore/CoreOpt/*`, `Compile/Driver`).

## 3. Correctness of the new or changed claims

- §3.2: the clear touches only `gp-ok`, so value lemmas about registers after a sigop are unaffected ("definitionally,
  by record η"). Check `CCC/Machine/SMCore.agda` (`readReg`, `writeReg`, `reg-ok`, `exec-abstract (instr-sigop si)`,
  `clear-gp`) for a counterexample.
- §3.2/§4: r10's move from `arith` to `free` — does anything besides `RegConvention.budget-owned` read the partition
  in a way that breaks (`Arith/Backend/X86-64/Confine.NotCCC`, `Preserve.write-nonccc-agrees`, arith `Emit`)? Is
  `block-r10` provable like `block-r13` (`Adequacy/ArchCorrectness/X86-64/ArithFrame.agda`)?
- §6.5: are the room check and call-mode allocator/free code proved per register today (so that rcx, rsi, r10 need
  the same facts as D626's rbx/rbp), or covered generically? Name the module.
- §3.3 heuristic 4 (block-parameter coalescing) is unproved allocator policy: confirm it needs no proof beyond the
  checker.

## 4. Numbers and labelling

- Every number is marked (m) or (est); every (m) traces to `hand/results-2026-12-10.txt` or a stated measurement.
  Rerun `hand/run.sh` if you can and compare.
- The walk: "G3 alone ≈ 15–18 per element" (§1) against the itemised trace; 85 labelled composite; no comparison left
  that subtracts different drops.
- x86-32 "≈ 0 on `iter`" and the riscv64 expectations (§1, §9): plausible from `once-g4a --vcode` output on those
  arches (static reading is enough).

## 5. Cost and staging

- §7: is every module G3 changes listed, with a believable estimate? In particular the low cone (`SMCore`: 422
  importers; 7 matchers of the sigop step) and riscv's 24 `PhysReg` importers (`RSigopRun.rw` quadratic).
- §8: is each probe placed **before** the stage that depends on it (S2a before S2b, S3a before S3b)? Are the gates
  sufficient (`--vcode` exit tests on all three arches; the volatile regression probe)?
- The riscv fallback (stay at k = 2 if S2a exceeds the cap): a scheduling choice, or a design fork the user must
  decide?

## 6. Principled blockers

§10 lists none. Check each candidate against `GOAL.md` and the Spec, and say whether any of them, or anything you found,
needs the user's decision.
