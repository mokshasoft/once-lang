# G3 — registers across the round, arguments and results in registers (plan 0.159 T4d)

Design for the lever `bench/audit/README.md` names G3. **Revision 2** (2026-12-10) of `design-draft-1.md`, which three
reviews (`reviews-draft-1.md`) rejected 2 of 3, fixably. Every review point was checked against the code at
a455c1d18 (read-only; no Agda, no build). Appendix A gives each point's disposition with its evidence. What a
re-reviewer must check is in `reviews-draft-2-request.md`.

**Revision 2.1** (2026-12-10, after the verification of revision 2; checked against 99cc06d02, no Agda, no build):
fixes the one soundness defect the verifier found (the fallback did not separate names live across an *external*
SigOp from the volatile registers: §3.3.1) and its nits (the `vlit` module count, §3.1; `volatile-covers` stated over
"not callee-saved", §3.2; the riscv64 stub-sweep gate before widening, §3.2 and S2a; the composition with
`Once.Spec.ABI`, D767, stated, §3.2). Appendix B lists them.

Decided before this revision (the user, 2026-12-10): **frames stay ≥ 1 word.** VLower is untouched
(`FrameCoversCode.Made g = VFun.frame g ≡ 1 ⊔ …`); a frame-0 leaf is a later item, not G3.

Aligned with **plan 0.111** (open on this branch, ahead of G3 in HANDOFF's order): external calls follow a
Spec-stated ABI (`Once.Spec.ABI`, plan 0.111 §2.1) under which the platform's caller-saved registers are UNSPECIFIED
after a call (§2.3). G3's volatile-register model is that clause read at the abstract level: §3.2 and §5 say how the
two compose.

Hand targets and numbers are in `hand/`, next to this file:

- `iter.s`, `call.s`, `list-general-walk.s`: the targets (x86-64);
- `once-rt.s`: Once's own allocator routines and arith blocks, copied verbatim;
- `run.sh`, `results-2026-12-10.txt`: how they were measured, and the results;
- `today/*.vcode.s`: today's `--vcode` code for the same rows.

"Today" is `once-g4a --vcode` (`~/.cache/once-g4/bin/once-g4a`: 98c94c538 with G1, D760). Measured numbers are
marked **(m)**; derived or estimated ones **(est)** and are re-measured at S0 before any stage gates on them.

---

## 0. Summary

- **G1 already did G3's best-known part on the `iter` round.** The README's "state in frame slots, ~20 per round" was
  measured before G1: the only calls in that round were the flat dup/drop helpers, which made `i` and `acc` *cross*
  names (D537: never in a register). G1 removed those calls; today's round keeps `i` and `acc` in r13 and r14
  (`today/iter.vcode.s`).
- **What G3 still gives on `iter` is 3 instructions per round on x86-64** (the three literals through `%rax`;
  40 → 37 (m) after D762 and D763), and about **0 on x86-32** (its temporaries are slot names; §3.1).
- **G3's real work is in two places:**
  - **Calls.** Every `vcall`/`vcallc` passes arguments and results through the caller's stack buffer, with `Input1`
    pointing at it; the callee saves `Input1` in slot `B`; every name live across a call is in a slot (D537).
  - **Register pressure in the generic walks.** x86-64 has 4 allocatable registers, riscv64 and x86-32 have 2. The
    `list-general` walk spills three names to slots and rotates block parameters through them.
- **The design in four parts:**
  1. a literal loaded straight into its name's register (§3.1);
  2. a larger register file from the arch record (x86-64 4 → 7, riscv64 2 → 9 after an ISA-model change, x86-32
     stays 2), with **the platform's caller-saved registers cleared at an *External* SigOp** — exactly plan 0.111's
     "caller-saved registers unspecified after a call", keyed on `sigop-owner`, never on the effect (§3.2);
  3. each call site's **clobber set**, computed per callee and checked, replacing D537's "never in a register across
     a call" with "never in a register that call may change" (§3.3), with a **program-level fallback that passes the
     check for every program** (§3.3, §6.0). An external SigOp is a site too (its clobber the volatile set), in the
     allocator, the per-function check and therefore the fallback (§3.3.1, the verifier's defect in revision 2);
  4. an internal calling convention: argument and result word `j` in `Gp j` for `j < k`, the rest through the buffer;
     the `Input1` save only when something overflows; frames sized by need **but never below `VFun.frame` (≥ 1)**
     (§3.4).
- **Nothing in VCode, VLower or the linear core changes.** G3 is allocation → check → emission, the per-arch register
  realisation, and one low-cone edit (the external-sigop volatile clear). The landings, the VCode semantics, NoLeak's
  route (2′) and NoCopy are untouched.
- **No theorem statement changes; one definition's meaning does** (§5): the flat machine's external `instr-sigop`
  forgets the validity of the volatile registers. After plan 0.111 that is what the Spec's ABI already permits, so G3
  adds no trusted fact and weakens no hypothesis of its own.
- **No principled blocker** (§10). Two costed risks: the stack-invariant redesign in `Emit/Assemble` (§6.2, §7) and
  the riscv64 register-model widening (§3.2, §7).

**Expected instructions, x86-64** (detail in §9):

| row | today `--vcode` | without G3 (after D762, D763) | with G3 | ideal | C -O2 |
|---|---:|---:|---:|---:|---:|
| `iter` round | 59 (m) | 40 (m, hand NOG3) | **37** (m, hand) | 4 | 6 |
| `call` row, `mix` called, per round, with G5's direct call | 269 (m) | 80 (m, hand G5) | **54** (m, hand G5G3F1: frames ≥ 1) | 15 (out of line) | 10 |
| `list-general` owned walk incl. its frees, per element | 135 (m) | ≈108 (est) | G3 alone ≈ 90–93 (est); **85** (m, hand) is G3 + coalescing + layout, §1 | 18 (A5, over its drop) | 23 (over its drop) |

---

## 1. What is left of G3 after G1 (measured)

### `iter`

`today/iter.vcode.s`, 59 per round. Blocks `_1` (test), `_3` (step) and `_6` (back edge):

| item | instructions | owner |
|---|---:|---|
| `==` arith block: caller 5 (`movq` ×2 to the buffer, `leaq`, `movq %rax,%rdi`, `call`), body 12, `put` 1 | 18 | plan 0.165 (compares inline) |
| Bool re-encode: `movq; cmpq $1; sbbq; addq; movq` | 5 | plan 0.165 decision C |
| `*` arith block: caller 5 + body 9 + `put` 1, against an r-sigop's 3 | 12 saved | D762 (merged) |
| known tags: `movq $1,%r13; testq; je; jmp`, and again in `_6` | 6 | D763 / G4 (in flight) |
| literals through `%rax` (`movq $k,%rax; movq %rax,%reg`) ×3 | 3 | **G3** |
| `i − 1` two-address through r8: `movq; subq; movq` (3 against `lea -1`) | 2 | G8 (immediates) |
| the back-edge move `movq %rbx,%r13` (`i` and `i−1` overlap) | 1 | not G3: ordering, §3.6 |
| loop not rotated (test at the top, `jmp` back) | 2 | not G3: layout, §3.6 |

`hand/iter.s` NOG3 (40) against G3 (37) measures exactly the literals, under the assumption that D762 emits `*` in
today's r-sigop shape (D762 is merged; S0 re-measures).

**Other arches (static, from review 2; S0 re-measures):** x86-32 `iter` is 80 per round today. Its k = 2 registers
hold `i` and `acc`; the literals and temporaries are slot names, and §3.1 leaves a slot name's literal as
`ldConst ∷ store`, so **G3 gives x86-32 ≈ 0 on `iter`**. The single-instruction `movl $imm, slot` would need an
abstract store-immediate instruction (a flat ISA change): recorded under G8 (immediates), not G3. riscv64 `iter`
spills `i−1`, the literals and the tags through `48(sp)`/`56(sp)` every round; with k = 9 those go to registers
(S2 gates on the count).

### Generic walk (`list-general` owned)

`today/list-general.walk.vcode.s`; the executed sequence was traced with gdb. Per element, 135 incl. frees (m):

- **Down, 60:**
  - slot traffic: the walk's `72/80/88(%rsp)` slots fed through `%rax` (6) — **G3** (k = 7: no spill);
  - a 3-cycle parallel move of block parameters through buffer slot 0 (7) — **partly G3**: with the names in
    registers the slot traffic goes (7 → 4: a 3-cycle still needs a breaker, §3.6); the cycle itself goes only when
    the block parameters are coalesced with their arguments (§3.3 heuristic 4), which the hand walk does;
  - known tags (`movq $1,%rax; movq %rax,72(%rsp)`; `movq $1,%rbp; testq; je`) — G4;
  - `je`/`jmp` pairs — **layout** (loop rotation / block order, §3.6; not G3);
  - the allocator: `alloc_2f2` 9 and `alloc_2a2` 17, in call mode — D482's `--inline-alloc` switch, not G3.
- **Up, 75:**
  - `prev` spilled through `%rax` (3), the literal 1009 through `%rax` (1) — **G3**;
  - the swap through slot 0 (3) — coalescing, as above;
  - the `*` block, 14 → 3 — D762;
  - the `%` block (24) stays — plan 0.165 / G8;
  - G4 tags (≈9); free 9.

**G3's own share (review 2, accepted):** about 15–18 per element (down ≈ 13 → ≈ 2–5, up ≈ 7 → ≈ 3) (est). The hand
walk (85 incl. frees, raw 107 − 22 build) has, beyond G3: no `je`/`jmp` layout pairs, no block-parameter rotations,
no swap (its registers are chosen so no parallel move has a cycle). So **85 is the composite target
G3 + D762 + D763 + coalescing + layout**, not G3's. S1 measures G3's delta per sub-step and gates on "no worse than
the previous sub-step and the expected direction", not on 85.

Before G1 the same walk was 74 instructions in `lincore_3b12` alone: register pressure (k = 4 against 5–6 live names),
not calls.

### Calls

`today/call.vcode.s`: today a Call of a top-level def is a closure cell plus a thunk plus the body (G5 removes that).
Under the buffer convention each call boundary also costs, with `as`, `rs` the argument and result names:

- the caller: `toBuf` (1–2 per word, slot to slot through `%rax`), `leaq`/`movq` into `%rdi`, `call`, `fromBuf`;
- the callee: `subq`, `movq %rdi,%rax; movq %rax,B(%rsp)` (the save slot), `paramsIn` (one load per word through
  `%rdi`), then at the return `restore-input B`, `retOut` (one store per word), `addq`, `ret`;
- the caller's names live across the call: in slots (D537), each use a load.

`hand/call.s`, with G5 assumed: the buffer convention 80 per round (m); G3's convention 50 (m) with an empty callee
frame, **54 (m) with frames ≥ 1** (`G5G3F1`: `subq $8`/`addq $8` in `mix_reg`, 2 calls per round). 54 is the target.

---

## 2. The hand targets (`hand/`, T4c step 1)

All targets are linked with Once's runtime objects. Allocation and the out-of-line arith use Once's own routines,
copied verbatim into `once-rt.s`, so a variant pays what the compiler's code pays. Per round (or element) is the
difference between N and 2N. Every variant exits as `once --vcode` does (224, 0, 10). Reproduced by review 2 and
review 3 independently.

| file / variant | what it is | instr | cycles |
|---|---|---:|---:|
| `iter.s` IDEAL | `imul; add; dec; jnz` (`bench/audit/hand/loop.s`) | 4 | 4.0 |
| `iter.s` NOG3 | after G1 + D762 + D763, `==` still the block (0.165) | 40 | 11.2 |
| `iter.s` **G3** | same plus literals straight into registers | **37** | 10.1 |
| `iter.s` G3X | plus 0.165 (`cmp; je`) and G8 (`lea -1`, `imul $31`) | 7 | 4.0 |
| C, `bench/audit/c/loop.c -DR_iter` | gcc -O2 | 6 | 3.3 |
| `call.s` G5 | direct call (G5), today's buffer convention, `i`/`acc` in slots (D537) | 80 | 26.7 |
| `call.s` G5G3 | G3's convention, `mix`'s clobber set {r13, r14, rbx}, `i`/`acc` in rbp/rcx, `mix` frameless | 50 | 16.5 |
| `call.s` **G5G3F1** | G5G3 with the one-word frame (frames ≥ 1, decided) | **54** | 18.1 |
| `call.s` SYSV | ideal out-of-line leaf call (3 + 3 per call) | 15 | 10.0 |
| `list-general-walk.s` BUILD / DROP | the build loop / the hand's own drop loop | 22 / 37 | — |
| `list-general-walk.s` **G3** | Once's generic walk algorithm, every name in a register (7 Gp), D762 `*`, G4 tags folded, `%` through the block, allocator in call mode; coalesced, laid out | raw **107**; − build = **85** | 73.4 raw |
| `list-general-walk.s` G3X | plus `% 1009` by reciprocal (0.165/G8) | raw 92; − build = 70 | 37.2 raw |
| today `--vcode` | the walk with its frees (gdb trace) | 135 | — |
| C (`bench/cata/c/list-general.c -DOWNED`) | 41 − its drop 18 | 23 | — |
| A5 ideal (`bench/cata/hand/list-general.s`) | link reversal, over its drop | 18 | — |

**Comparable pairs only (review 2, accepted).** "Walk incl. its frees" (today 135, hand 85) is like for like. The
draft's "bench convention" rows (today 108 = row − Once's owned drop of 27; hand 70 = 107 − its own drop loop of 37)
subtract different drops and are **withdrawn**, as is the cycles-over-the-drop comparison (67.7 → 55). S0 measures
today's and G3's rows under one convention (row − build, both from the same binary).

**Reading.** G3 plus the composites makes the walk's own code register-clean: 85 per element, of which the allocator
routines are 35 and the `%` block 24. Above C remain allocation in call mode (`--inline-alloc`), the walk's algorithm
(a stack cell per element; A5's link reversal: 18), and 0.165 / G8 (the `%`). G3 cannot close those and should not.

---

## 3. Design

G3 changes `VCode ℕ → AbstractTrace` (allocation, check, emission), the per-arch realisation of `Gp`, the per-arch
ISA register models where the file grows (x86-64 r10's ownership; riscv64 s5–s11), and one low-cone definition (the
external-sigop clear). It does not change `VCode` (`VCode.Syntax`), `VCode.Compile.Lower` (VLower), CoreOpt, the
linear core or the image.

### 3.1 A literal straight into its register (G3.1)

Today `Emit.insC (vlit d v) = ldConst v ∷ put d`: `ldConst` loads into `Output`, then `put` moves it. `ldConst` is an
**abstract parameter** of the emission and of the VCode `Step` semantics (which defines `vlit` through `ldConst`
writing `Output`); the image fact `LdC ldConst` (`Image.EmittedFields`) only gives a Σ: `ldConst v ≡
instr-load-const p x` for some `p`, `x`, i.e. `instr-load (s-const p x) Output`.

- **The change:** for `inReg d`, emit `retarget (gp d) (ldConst v)` where `retarget r (instr-load s Output) =
  instr-load s r` (identity elsewhere; by `LdC` it is always the load case). A slot name keeps `ldConst ∷ store`.
- **No flat ISA change.** `s-const` into any register is compiled by every arch (x86-64 `compile-const`, x86-32
  `mov (reg (reg-for r)) (imm …)`, riscv `li (reg-for r)`; confirmed by review 2).
- **Proof (costed, review 3 item 7):** one generic lemma `retarget-run`: from `LdC`, running `retarget (Gp d) (ldConst
  v)` writes to `Gp d` the value `ldConst v` writes to `Output`, and nothing else (`load-src` does not depend on the
  target; `load-ok?` passes for `d < k`). Then every module that matches the *emitted* literal takes one changed
  clause. Recounted (grep at 99cc06d02; revision 2's "13 modules" was wrong): **31 modules under `LinCore/VCode`
  mention `vlit`**, but 21 of them match it at the VCode level only (`Syntax`'s step, liveness in `Compile/Alloc`,
  `Compile/Lower`, `Shape/Lowering`, `Check/{Soundness, Valid, FusedLoad}`, `Trace/{Residue, Straight,
  StraightCopy}`, `Machine/{FrameCoversCode, LoadCell}`, `Sim/Step/SumTag`, `Arm/ListSum/{Blocks, Function}`,
  `Apex/OwedInstance`, `Image/Refers`, `Emit/{Placed, StepSimulationWindowed, StepResidue, StepImageFacts}`: their
  clauses are `tt`, `refl` or VCode steps) and `Emit/Output` names it in a comment only; these 22 are untouched,
  since VCode's semantics does not change. **The modules that match the
  emitted form** (`insC (vlit …)` = `ldConst v ∷ put d`, `SynI`'s `s-lit`, `EveryInstruction`'s `q-lit`,
  `joint-vlit`/`vlit-step`):
  - among the 31: `Compile/Emit` (the definition), `Emit/Lit` (`vlit-step`), `Emit/Joint` (`joint-vlit`),
    `Emit/Assemble` (`s-lit`, `LitC`'s `lit-free`/`lit-freeB`), `Emit/Step` (`stepIns (vlit …)`), `Emit/ImageFacts`
    (`insQ (vlit …)`), `Image/EveryInstruction` (`q-lit`, `insQ`), `Image/SymbolsAny` (`insJ`), `Image/Owed`
    (`q-lit`): **9**;
  - outside the 31 (no `vlit` token, but they instantiate `q-lit : P (vlit d v) → Q (ldConst v)`):
    `Image/EmittedFields` (4 instances) and `Image/Symbols`: **2**; `Emit/Output`'s `put d` lemma is reused, plus
    the new `retarget-run` beside it.
  So **11 modules**, each a local clause; none changes a statement. `Image/{StackSegments, Guarded}` (named in
  revision 2) do not match `vlit`: they read `funC` structurally through `SymbolsAny`/`ImageFacts` and are
  rechecked, not edited. `LitC` (`Apex/EmissionFacts`) is unchanged: it is a fact about `ldConst` alone.
- **Gain:** one instruction per literal into a register name (x86-64 `iter`: 3 per round; x86-32: ≈ 0, §1).
- Independent of the rest; can land first, verified (S1a).

### 3.2 The register file from the arch record, and the volatile registers (G3.2)

Today `Target.Arch.arch-gp` is x86-64 4 (r13 r14 rbx rbp), x86-32 2 (edi ebp), riscv64 2 (s3 s4). **Every one of
those is callee-saved in its platform ABI**, which is why "the callee changes nothing" (`ret-call`) has not yet been
observed false on a `Gp` (plan 0.111 §5).

| arch | today | G3 | added | ISA-model change |
|---|---:|---:|---|---|
| x86-64 | 4 | **7** | rcx, rsi, r10 (all caller-saved in SysV) | **r10**: `PhysReg.owner r10 = arith` and r10 ∈ `arith-budget` (with `budget-owned`). G3 moves r10 to `free` (as r13, r14) and the budget to `r8 ∷ r9 ∷ r11` (`budget-owned` is three `refl`s; `arith-budget` has no other consumer than `RegConvention`'s field, grep at a455c1d18). rcx and rsi stay `ccc`. |
| riscv64 | 2 | **9** | s5 … s11 (callee-saved) | **They do not exist in the model.** `Target/RiscV64/PhysReg.Reg` has s1–s4 only, and `RiscV64.Semantics.RegFile` has no fields for s5–s11. Adding seven constructors reaches the 24 modules that import riscv `PhysReg`, including quadratic per-register tables (`RSigopRun.rw`: 422 clauses for 21 registers today → ≈ 784 for 28; `eqR-refl`, `parse-show`; `ArithFrame`'s `wr-*`). See S2 and §7. |
| x86-32 | 2 | 2 | — | none. All 8 registers already have roles; G3's convention and clobber sets still apply over its 2. |

Why these x86-64 registers: no role, room check (r11), allocator routine (rax, rdi, r11, r15) or arith block (r8, r9,
rax, rdx; `Confine`) writes rcx, rsi or r10 in today's emitted code (0 uses in the `--vcode` `.s` of `iter`, `call`,
closure, in-cata-gen and in `once-rt.s`, reviews 2 and 3). The proof does not rest on that count: it rests on the
per-register preservation facts listed in §6.5 (reviews 2, 3: "the ownership type is the evidence").
r8, r9 and rdx join when plan 0.165 retires the out-of-line blocks and r8 stops being the r-sigop's two-address
scratch (D762's scratch stays outside the `Gp` file).

**The volatile registers — keyed on `External`, aligned with plan 0.111.**

- An **external** SigOp is one whose `sigop-owner (sem si)` is `inj₂ _` (`SigOp/Info`: `ext-ffi`, `ext-calls`,
  `ext-emits`, `ext-halts`). It is a `call-sym` into code outside the image. **A pure FFI contract is `Pure` and
  external** (`effect-of ffiV = Pure`; the `sigop-owner` comment: "the machine dispatches on THIS, never on the effect
  shape"). The draft keyed the clear on `effect si ≢ Pure`, which would keep a name in rcx across a pure FFI call:
  **unsound; fixed** (review 1 item 1). Every place below keys on `sigop-owner`, as `FlatCore/EventDispatch.sigop-step`
  and `ImageSyms` already do.
- **The arch's volatile set** `arch-volatile : Arch → ℕ → Bool` is the set of `j < arch-gp a` with `reg-for (Gp j)`
  **not callee-saved in plan 0.111's `Once.Spec.ABI` (D767) for that arch**: x86-64 `Gp 4..6` (rcx, rsi, r10);
  riscv64 none (s3–s11 callee-saved); x86-32 none (edi, ebp callee-saved). It is not a new fact about the platform:
  each arch proves
  `volatile-covers : ∀ j → j < arch-gp a → ¬ CalleeSaved (ABI a) (reg-for (Gp j)) → arch-volatile a j ≡ true`
  against 0.111's Spec module, by cases. It is phrased over **callee-saved, negated**, because that is what the ABI
  states positively: 0.111 §2 item 1 lists what the callee *preserves* (the callee-saved registers, `sp`, memory
  outside its frame and given cells) and leaves everything else unspecified. A register the ABI does not list as
  preserved is volatile, whether or not some document calls it "caller-saved"; there is no third class G3 could rely
  on. (The converse is not needed; a larger volatile set is only slower.) `FrameSemantics` gains `fs-volatile`
  (instantiated from `arch-volatile`).
- **The flat machine:** `exec-abstract (instr-sigop si)` additionally clears the `gp-ok` bit of every volatile `Gp`
  **when `sigop-owner (sem si)` is external**. Internal SigOps (`blockV`, `primV`: the out-of-line arith blocks and
  the inline r-sigops) are proved code and keep every `Gp` (`ArithFrame.block-ccc`, the r-sigop runs); they clear
  nothing.
  - The clear changes only `gp-ok`. `readReg` reads `gp`, `input1`, `output`, never `gp-ok`, so every lemma about a
    register's *value* after a sigop is unchanged (with record η, definitionally). **This needs the `sigop-owner`
    test inside the `gp-ok` field** (as `clear-gp` builds it), never a case around the whole `regs` record: on an
    abstract `si` a test outside the field blocks reduction of every field, values included (verifier of revision
    2; today's step dispatches on `effect`, `SMCore.agda:2621`). What changes is every lemma about
    *validity* after a sigop (`reg-ok`, `load-ok?`, `RegsReal`/`ValidReg`). That is the cone §7 costs and S3a probes.
  - A read of a cleared register faults (D529's gate). The run never faults (`run-sound`), so no reached step reads a
    volatile register after an external call: the checker's facts (§3.3) say so statically.
- **Composition with plan 0.111** (stated here, executed by 0.111; G3 does not edit plan 0.111):
  - **G3 composes with `Once.Spec.ABI` (D767) as stated there: caller-saved registers are UNSPECIFIED after an
    external call.** G3 reads only the ABI's positive clause (the callee-saved registers and `sp` are preserved) and
    never relies on a register outside it surviving an external call: the volatile clear (above) and the checker's
    separation at every external `vop` site (§3.3, item 2, in the checked path *and* the fallback) make that a checked
    fact of every allocation G3 emits. G3 needs no ABI clause beyond 0.111's and does not strengthen any.
  - 0.111 S1 states the ABI in the Spec; S3 makes the model's external step (`ret-call`) leave caller-saved registers
    arbitrary; S4 proves `external-sigop-contract`, including `CompiledCorr` after the call, from the ABI's
    guarantees. With today's `Gp` files the volatile set is empty, so 0.111's theorem needs no clear for `Gp`.
  - G3 then puts caller-saved registers into x86-64's `Gp` file. 0.111's proof of `CompiledCorr` after `ret-call`
    extends unchanged in shape: a volatile `Gp` is arbitrary on the concrete side and invalid (bit cleared) on the
    abstract side, and `ValidReg` exempts an invalid register. Without G3's clear, that extension would be unprovable
    — correctly: 0.111's S5 regression probe ("keep a value in `rcx` across `call-sym`; the apex must go red") is
    exactly the case G3's checker forbids (a cross name coloured in the volatile set at an external call).
  - So **G3 adds no trusted fact**: it relies on caller-saved registers being *unspecified*, which is what 0.111's
    ABI says, and on nothing the ABI does not say. The draft's "the external SigOp contract (a hypothesis) gets
    weaker" is obsolete under 0.111 (the contract becomes a theorem); if G3's S3 ever landed before 0.111 S4, the
    statement would be the draft's (a weaker postulate), but HANDOFF's order puts 0.111 first.
  - **Plan 0.111 S0's measurement (its §6, fa8d4e2bd) confirms the model.** x86-64: `syscall` clobbers rcx and r11,
    and the Linux stubs also overwrite rdi, rsi, rdx and r8–r10, so the three registers G3 adds are *actually*
    written by external code: the volatile set is required, not merely permitted. Over all 305 external call sites,
    values live across a call sit in callee-saved registers and no caller-saved register is read before being
    rewritten — "true by luck", an emitter habit. G3's checker item 2 turns that habit into a checked fact for every
    `Gp`. x86-32: the i386 ABI lets a stub clobber eax, ecx, edx (none is a `Gp`). s3–s11 are callee-saved in the
    RISC-V psABI, but that is not enough to widen riscv's `Gp` file: 0.111 S0 found callee-saved preservation "true
    by luck" (honoured by the stubs, checked by nothing). **Gate (S2a): before riscv64's file is widened, plan 0.111
    S0's riscv sweep confirms that every riscv stub (`Syscalls.riscv64`, every interpretation's riscv64 code, both
    Hosts) preserves s5–s11 (and s3, s4, as today).** Status: the sweep was recorded in 0.111 §6 at b2a47b4ed
    (landed while this revision was written). Every stub and Host helper saves and restores the `s` registers it
    writes, except `raise`, which writes `s0` without restoring it (`Syscalls.riscv64:1039`): `s0` is not and will
    not be a `Gp`, and the stub is a 0.111 S4 fix. So the gate reads as passed for s5–s11; S2a re-reads 0.111 §6 (and
    re-runs its sweep script over the stubs then present) before widening, since stubs change. A stub that writes
    one of them is a 0.111 finding (the stub violates the ABI and is fixed there), never a reason for G3 to treat the
    register as volatile. The other S0 findings (3-tuple argument layout,
    structured answers, the 5-word room below `rsp`, entry layout) are 0.111's and independent of G3: G3 changes no
    external call's arguments, answer, stack room or memory.
  - **Roles are 0.111's, not G3's.** `Input1`/`Output` (x86-64 rdi/rax, riscv64 t0/a0, x86-32 ecx/eax) are
    caller-saved on every platform. Whatever 0.111 S0 finds about them across `call-sym` is fixed by 0.111 (its
    marshalling into the ABI's argument register, its save/restore). G3 adds no new reliance on a role surviving an
    external call: its convention uses `Input1` only for the overflow, and re-derives it from slot `B`
    (`restore-input B`) as today.
  - **The external argument ABI is 0.111's; the internal convention is G3's.** An external `vop` keeps 0.111's
    marshalling (riscv64 `a0`, x86-64 `rdi`); G3's `Gp j` convention (§3.4) applies only between functions of one
    image.
- **D529 amended (review 3 item 8):** D529 designed "a call clears all `Gp` bits"; as built, `clear-gp` is unused and
  D534 (3)/D537 keep cross names out of registers instead. G3 records: internal calls (direct, closure, call-mode
  allocation and free routines) clear nothing — they are verified code and the clobber facts (§3.3) separate them; an
  external SigOp clears the arch's volatile set.
- This is the only low-cone edit (`SMCore`, `FrameSemantics`). It lands as one batch with one whole-cone check
  (memory: batch low-cone edits), after the S3a probe (§8).

### 3.3 Clobber sets replace D537's rule (G3.3)

D537 keeps a name live across *any* call out of every register, because "the register file is global and a callee
writes it" (D534 (3)). G3 keeps the reason and makes it exact: a name live across a call stays out of the registers
**that call may change**.

**The definitions** (all sets are `List ℕ` over `{0 … k−1}`, like the allocator's name sets):

- **A call site's clobber `K(s)`**, for each site `s` in function `g`:
  - `vcall h` (and a direct tail call): `C(h)` ∪ the call's argument registers ∪ its result registers;
  - `vcallc` (closure call, or a trampoline): all of `{0 … k−1}` (the callee is unknown);
  - external `vop`: the volatile set;
  - internal `vop`, allocation, frees, room checks: ∅ (each proved per arch to keep every `Gp`, §6.5).
- **A function's clobber `C(g)`**: the least set containing
  - every register `g`'s code writes: its names' colours `< k`, **and the convention moves**: the argument registers
    it writes at its call sites, the result registers it writes at its `ret`s, its parameter moves at entry (review 1
    item 2(c));
  - `K(s)` for every call site `s` in `g` (this covers `C(h)` for direct calls, all for `vcallc` and the volatile set
    for an external `vop`: review 1 item 2(a), 2(b)).

**Computing it (unproved, D539: the allocator's output is checked, never trusted).** Program-level allocation
`allocP` (new; today only per-function `allocV` exists): functions bottom-up over the call graph; a recursive group
(the lent fold's call per node, D520) treats its intra-group calls as clobbering all; a fuelled fixpoint, "all" when it
does not settle. The allocator may also *repair* (set a failing function's `C` to all and recompute its callers) with
fuel. None of this is in the proof.

**The checker** `checkP` (new, program level; extends `checkF`, proved sound) holds iff for every function `g`:

1. `checkF` as today, except D537's cross conjunct (`k ≤ col n` for a cross name) is replaced by item 2;
2. **separation:** for every call site `s` of `g` — `vcall`, `vcallc` **and every external `vop`** — every name live
   across `s` (live after it, not its results: `Walk.atCall` at a `vcall`/`vcallc`, the new `Walk.atExt` at an
   external `vop`, §3.3.1) has a colour outside `K(s)` (a slot colour `≥ k` is always outside);
3. **writes:** every register `g`'s emitted code writes (names' colours `< k`, the convention moves) is in `C(g)`;
4. **sites:** `K(s) ⊆ C(g)` for every call site `s` of `g`.

Items 3 and 4 make "C(g) is a sound summary of everything that can run while `g` is active" a checked fact rather than
"by definition" (review 1 item 2). `K(s)` is computed from the table `C` by the checker itself, so `C(h) ⊆ C(g)`,
"`vcallc` ⇒ all" and "external ⇒ volatile" are all instances of item 4.

**The fallback is program-level and passes by construction (review 3 items 1, 2; review 3's per-function objection
accepted).** A per-function fallback is unsound across functions: `g`'s fallback changes `g`'s writes, which its
callers' `K` sites read. So:

```
allocG P = if checkP P (allocP P) then allocP P else fallbackP P
fallbackP P = (per function: today's allocV k g — itself falling back per function to "every name a slot")
            , C ≡ λ _ → upTo k
```

Under `fallbackP`, item 2 at a `vcall`/`vcallc` site is D537's `Cross` (proved for `allocV`'s output:
`Check/Valid.good`); **at an external `vop` site it is the new external conjunct of §3.3.1, which `allocV` must
therefore also check and fall back on**. Item 3 holds because every written register is `< k`, item 4 because every
`K(s) ⊆ upTo k`. So **`checkP P (allocG P) ≡ true` for every `P`** is a general lemma (`if-dep`, as `Valid.good`
does per function today), and the apex discharges it for its parameter program with no new hypothesis (§6.0). This
is D537's behaviour under the new calling convention, with D537 extended to external SigOps.

#### 3.3.1 The external-SigOp site (verification defect in revision 2, fixed)

**The defect.** Revision 2 said "under `fallbackP`, item 2 is D537's `Cross`". That is false. D537's `Cross`
is computed by `Walk.atCall` (`Compile/Alloc.agda:105-109`), which counts only `vcall` and `vcallc`; `atCall` of a
`vop` is `[]` (also `Check/Valid.atCall-in`, `Check/Soundness.cross-tail`). An external `vop`'s clobber is the
volatile set, so `allocV` at `k = 7` — and hence `fallbackP` — can colour a name live across an external `vop` with
`Gp 4..6` (rcx, rsi, r10). After the call that register is unspecified (0.111's ABI; the stubs really write rcx and
rsi, 0.111 §6), the abstract clear invalidates it, and the next read of the name faults — or, without the clear, reads
garbage. `goodP` would not hold, so the apex discharge of §6.0 would fail. Today this is latent: every arch's
volatile set is empty (every `Gp` is callee-saved), so `atCall` missing external sites costs nothing.

**The fix chosen: D537 is extended to external SigOp sites, in the allocator and the per-function check, keyed on
`sigop-owner`.** One notion of "a site and what it may change", used identically by `allocV` (and so by the
fallback), `allocP` and `checkP`:

- `Compile/Alloc`: `Walk.atExt : VIns ℕ → List ℕ → List ℕ`, `atExt (vop s as rs) out = minusN out rs` when
  `sigop-owner (SigOpInfo.sem (Sig.info s))` is `inj₂ _` (external), `[]` otherwise and for every other
  instruction. `walk3` carries it as one more accumulated component (`crossX`), exactly as it carries `atCall`'s;
  `Graph` gains `crossX`. `colourAll` forbids a `crossX` name the volatile colours `filterᵇ vol (upTo k)` (beside
  today's `upTo k` for a `cross` name). The volatile set enters as a parameter `vol : ℕ → Bool` beside `k`
  (instantiated from `fs-volatile`, i.e. `arch-volatile`); 6 modules open `allocV` today (`Compile/{Check, Emit}`,
  `Check/{Valid, Soundness}`, `Emit/{Step, StepImageFacts}`), each takes the extra parameter.
- `Compile/Check.checkG` gains the conjunct `all (λ n → k ≤ᵇ col n ∨ not (vol (col n))) (Graph.crossX g)`. Stated
  with the disjunct, it needs no arch fact (`vol j → j < k` is not assumed): a slot colour passes outright.
- `allocP` uses the same `atExt` per site with `K(s) = vol` (§3.3's definition, now actually computed by the walk).
- **Proof:** `Check/Valid.good` gains its third component. The allocator's branch reads it from `S.crossX-ok`
  (as `cross-ok` today); the fallback's branch from `k ≤ k + n` (the left disjunct), as today's `goodF` does for
  `Cross`. Plus `atExt-in`/`crossX-in` (the names live across an external `vop` are among the graph's names), the
  14-clause pattern of `atCall-in`/`cross-in`. `Check/Soundness` gains `crossX-ok` and the external-site analogue of
  `cross-tail`. The consumer is the `vop` step's simulation (`Emit/Op`, through `Emit/Step`'s `vop` case and
  `HeldRegisters`, §6.1): after an external `vop`, every live name's register is outside the volatile set, so the
  abstract clear invalidates no register a live name occupies, and `RegsReal` holds after the step.
- With `vol` empty (x86-32, riscv64, x86-64 before k = 7) the conjunct is `true` for every colouring and `colourAll`
  forbids nothing new: **no codegen change** until S1b; it can land first, verified, with S1a.

**The alternative, costed and rejected: the fallback colours only from non-volatile registers.** `fallbackP`
would run `allocV` at `k′ = k − |vol|` and shift slot colours `c ≥ k′` by `|vol|`. It needs the arch fact that the
volatile set is the top segment `{k′ … k−1}` of the `Gp` numbering (true for x86-64's planned `reg-for` order, but an
arch-layout fact inside generic code: memory "arch instantiates specifics"), a colour renaming threaded through the
proof of `good` and the emission, and it gives up rcx/rsi/r10 in every fallback function, also in those with no
external call. And it fixes only the fallback: the checked path (`allocP`, item 2) needs the external sites anyway.
Its proof cost is not smaller (the shift is a new lemma over every conjunct of `checkF`). Option (a) is the
categorical reading: a site is a morphism out of the function's code, `K(s)` is what it may change, and the cross
names at `s` are separated from `K(s)` whichever kind of site it is; D537's `vcall`/`vcallc` rule is the instance
`K = all`, the external `vop` the instance `K = vol`, internal `vop`s the instance `K = ∅`.

**Allocator heuristics** (unproved; measured, not proved):

1. a callee colours from 0 upward, as today;
2. a name live across a call prefers the highest free colour outside the site's clobber;
3. a parameter or result prefers its convention register (§3.4);
4. **a block parameter prefers the colour of its incoming argument(s)** (coalescing; removes rotations and cycles
   at jumps: review 2 item 2's "block-parameter rotations", measured separately at S1).

Leaves stay low and their callers' long-lived values high: D623's "a convention that leaves the loop's registers
alone (the algebra a leaf, or the loop state in callee-saved registers)", at zero run-time cost (GOAL: nothing known at
compile time is kept at run time).

**Not chosen:** a fixed callee-saved set with prologue saves: stores and loads on every non-leaf call whether needed or
not, and a second proof mechanism (saved-register slots).

### 3.4 The internal calling convention (G3.4)

**The convention, for any internal call (`vcall`, `vcallc`, a trampoline):** argument word `j` and result word `j` in
`Gp j` when `j < k`; word `j ≥ k` through the caller's buffer at slot `j − k`, its address in `Input1` (today's
mechanism, kept only for the overflow). It depends only on the arity, never on the callee (a closure call does not
know its thunk). No new arch field: the convention's width is `k`.

**The emission** (`Compile.Emit`):

- **Call site.** A parallel move from the argument names' locations to `lr 0 … lr (n−1)` (D627's `pmSeq`, D648's
  checked `movesChk`/`pmOK`; their targets are any locations). The overflow words `toBuf` plus `lea-slot`/
  `mov-to-input` only when `n > k`. Then `c-call-fn` or `instr-call-closure` (for `vcallc` the `Input1`/
  `save-closure-reg` set-up stays). After the call, a parallel move from `lr j` to the result names (usually nothing,
  by heuristic 3).
- **Entry.** `c-entry` as today; `mov-to-output; store-at-slot B` **only if the function has overflow parameters or
  results**; `paramsIn` becomes a parallel move `lr j →` parameters' colours, plus `p-at Input1 j` loads for the
  overflow.
- **Return.** A parallel move of the results to `lr j`; `restore-input B` and `retOut` only for the overflow; `c-ret`.
- **Frames by need, never below `VFun.frame` (decided: ≥ 1 word).**
  - Today `frOf f = suc (bufOf f) + (slots ⊔ (1 ∸ k))` with `bufOf f = 1 ⊔ sizeF f`: always a buffer and a save slot.
  - Under G3: `frOf f = VFun.frame f ⊔ (buffer + save + slots)`, where `buffer` is the max of the function's sigop
    buffers, overflow words and the parallel moves' breaker (buffer slot 0), and `save = 1` only with overflow.
    `VFun.frame f ≥ 1` (`FrameCoversCode.Made`), and D541's frame polymorphism needs `VFun.frame ≤ fr`
    (`o-fr`, R2b's `VLowered`): both hold by the `⊔`.
  - So a leaf with every name in a register and no sigop buffer gets the one-word frame VLower reserves: `subq $8` /
    `addq $8` on x86-64. The draft's frame-0 leaf and its per-arch `c-entry 0` case are **withdrawn**; `call` is 54,
    not 50 (§2). Frame 0 needs VLower's `1 ⊔` changed: a later item.
- **Code size and memory (review 2 item 5).** Frames shrink (no unconditional save slot, buffer by need), so per-call
  stack use falls; `.text` falls with the removed `toBuf`/`fromBuf`/save code. S1d records `.text` bytes per program,
  the per-function frame size and the maximum stack depth (`BoundedStack`'s bound) against today, all three arches.

### 3.5 Composition with the units in flight

- **Plan 0.111 (ABI in the Spec)** — §3.2. Ordering: 0.111 lands first. G3's S1/S2 (unproved, behind a switch) may run
  before; G3's S3 builds on 0.111's `Once.Spec.ABI` and its `ret-call`.
- **`*` inline (D762, merged).** Each arch's ISA model has its multiply and `*` is an `r-sigop` on registers. G3
  changes only which `Gp` the operands are in. D762's r-sigop scratch (x86 r8) stays outside the `Gp` file.
- **Known tags (D763, G4, in flight; it touches `LinCore/CoreOpt/*`, `Compile/Driver`).** A CoreOpt/VCode rewrite:
  its output is VCode, and G3 lowers any VCode, so they compose by construction; G4 lowers register pressure (fewer tag
  names), hence the walk's estimates assume it. If D763 adds a VCode instruction, the clobber analysis gives it a
  clobber (∅ for a pure one). G3 rebases on G4 at S0.
- **G2 / plan 0.165 (compares, `/`, `%`).** Disjoint. G3 does not touch the sigop buffer ABI (`vopBuf`, `k-mem`
  arguments through `lea-slot 0`). Observable SigOps with structured arguments keep it.
- **G5 (direct calls), G6 (static closed functions).** Later; compose. G3 already speeds today's closure calls (each
  boundary closure → thunk → body gets the register convention). `call.s` assumes G5 to isolate G3's share
  (80 → 54).

### 3.6 Recorded as not G3

- **The parallel move's cycle breaker in a register** instead of buffer slot 0: no instruction saved (a 3-cycle needs
  4 moves either way), and `Loc` would need a role-register case. Dropped. (Removing the *cycle* is coalescing,
  heuristic 4, which is G3.)
- **Ordering independent pure computations** so a loop-carried update is the operand's last use (`dec %r13`): a
  VCode-level reordering with its own commuting proof. Saves 1 per `iter` round. Later.
- **Loop rotation and block layout** (test at the bottom; the walk's `je`/`jmp` pairs). VCode block layout. Later;
  named owner: the loop-shape item of `bench/audit/README.md`.
- **Immediates** (G8), including x86-32's literal straight to a slot; **compares fused** (0.165); **allocation inline**
  (D482's `--inline-alloc`, already a switch); **frame 0 for leaves** (VLower).

---

## 4. Where each piece lives

**Generic** (over the arch record; no arch fact inside):

| module | change |
|---|---|
| `LinCore/VCode/Compile/Alloc` | `Walk.atCall` per call site and **`Walk.atExt` per external `vop` site (keyed on `sigop-owner`; `walk3`'s `crossX` component, `Graph.crossX`), §3.3.1**; `colourAll` forbids a name the union of the clobbers it crosses (`upTo k` at a call, `vol` at an external `vop`); parameter `vol`; heuristics 1–4 |
| `LinCore/VCode/Compile/Clobber` (new) | call graph from `vcall` names, `C` by fuelled fixpoint (recursive groups "all"), `K(s)`; extracted, unproved |
| `LinCore/VCode/Compile/Check` | `checkG`'s external conjunct (`k ≤ col n ∨ not (vol (col n))` over `crossX`, §3.3.1); `checkP` (items 1–4 of §3.3); `fallbackP`; `allocG` = `if checkP … then … else fallbackP` |
| `LinCore/VCode/Check/Clobber` (new) | soundness of items 2–4 (Bool → facts, `Check/Soundness`' pattern) |
| `LinCore/VCode/Check/Valid` | **not ≈ today** (review 3 item 1): `good` gains the external conjunct (`atExt-in`, `crossX-in`; fallback by `k ≤ k + n`, §3.3.1); `goodP : checkP P (allocG P) ≡ true` for every `P`, from that `good` plus the three `C ≡ all` lemmas; `Check/FromShape` reads it |
| `LinCore/VCode/Check/Soundness` | `crossX-ok`; the external-site analogue of `cross-tail` (§3.3.1) |
| `LinCore/VCode/Emit/Op` | the external `vop` step: live names' registers are outside `vol`, so the clear keeps `RegsReal` (§3.3.1) |
| `LinCore/VCode/Compile/Emit` | `insC vlit` (§3.1); call/entry/return moves (§3.4); save slot and buffer by need; `frOf = VFun.frame ⊔ …`; `progC` takes the program's colouring and `C` |
| `LinCore/VCode/Emit/*` | §6 |
| `CCC/Machine/SMCore`, `CCC/FrameSemantics` | `fs-volatile`; external (`sigop-owner`) `instr-sigop` clears the volatile `gp-ok` bits. The one low-cone edit |
| `Target/Arch` | `arch-gp` 7 / 2 / 9; `arch-volatile` |

**Per arch** (`Target/<arch>`, `CCC/Target/<arch>`, `Adequacy/ArchCorrectness/<arch>`, `Arith/Backend/<arch>`):

| arch | modules |
|---|---|
| x86-64 | `Target/X86-64/PhysReg` (`owner r10 = free`, `arith-budget = r8 ∷ r9 ∷ r11`, `budget-owned`); `AbstractToX86.reg-for` (Gp 4 rcx, 5 rsi, 6 r10); `FrameInstantiation` (`fs-gp 7`, `fs-volatile`); `VCode/Instantiation.kg`; `RegRoles` (`gp-k 7`); `ArithFrame`: `sub-rcx`/`sub-rsi` from the existing `AgreeCCC.a-rcx`/`a-rsi` (as D626's `sub-rbx`), **`writes-r10`/`step-r10`/`block-r10` as for r13/r14** (arith-reg is r8/r9, so `ar≢r10` per clause); `Arith/Backend/X86-64/Preserve`: no new `AgreeCCC` field (rcx, rsi are already there; r10 stays non-CCC, `write-nonccc-agrees`' r10 clause unchanged); `Confine` re-checked (its `NotCCC` is unchanged for r10); `ConcFlatSim` (`gp-eq` 7, the role/gp cases at the arith block, the room check and the call-mode allocator, the external step with the volatile bits cleared, against 0.111's ABI); `volatile-covers` |
| riscv64 | `Target/RiscV64/PhysReg` (+ s5–s11: `Reg`, `showReg`, `owner`), `CCC/Target/RiscV64/{Syntax, Semantics (RegFile), Emit, AbstractToRiscV, RegSigop}`, `Arith/Backend/RiscV64/{Emit, Confine, RunTrace, Dispatch, Preserve, ExecArith}`, `Adequacy/ArchCorrectness/RiscV64/*` (24 importers of `PhysReg` in all); `reg-for` Gp 2…8 = s5…s11; `FrameInstantiation`, `Instantiation`, `RegRoles` (`gp-k 9`); no volatile; `volatile-covers` (vacuous) |
| x86-32 | `Instantiation` only (k stays 2); `volatile-covers` (vacuous) |

---

## 5. Theorems: what changes, what must not

**No theorem statement changes.** `EmitSim`, `VCodeCorrect`, the per-arch `--vcode` file theorems, `Certified`'s
claims, `ApexOf.Obligations` and `BoundedStack` (D758) keep their statements. `NoLeak` (owed; route (2′), D761) and
`NoCopy` (owed, flat) are untouched in kind: G3 changes no heap event and no VCode instruction.

**One definition's meaning changes (review 3 item 8: stated, not hidden).** `exec-abstract` of an external
`instr-sigop` now also clears the volatile `gp-ok` bits, so every flat-run statement reads a machine that forgets
those registers' validity at an external call. That is acceptable because:

- it is what the platform does and, after plan 0.111, what the Spec's ABI says (caller-saved: unspecified);
- the observable conclusion (events, answer, exit) is unchanged;
- on x86-32 and riscv64, and on x86-64 before G3's k = 7, the volatile set is empty and the definition is
  extensionally today's.

**Hypotheses.** After plan 0.111 S4, `external-sigop-contract` is a theorem; G3 adds none and weakens none of its own
(§3.2). If G3's S3 preceded 0.111 S4, the x86-64 postulate would have to be restated with the volatile registers
exempt — weaker, not stronger — but HANDOFF's order makes that moot.

**What the proofs gain:**

- the checker's soundness (`Check/Clobber`): separation (item 2, at calls and external `vop`s), writes ⊆ `C(g)`
  (item 3), `K(s) ⊆ C(g)` (item 4), replacing D537's `Cross` (its special case `K = all`);
- the per-function external conjunct (`Check/{Valid, Soundness}`, §3.3.1), which the fallback passes by construction;
- `goodP` for every program (§3.3), so `Check/FromShape` stays general.

**BoundedStack.** `StackSegments`' facts are structural over `funC`: the new entry and call code contains no
`c-entry`/`c-start` beyond today's one per function, and each function is still one static frame `frOf g ≥ 1`, now
possibly smaller, never dynamic. D584's clamp is not touched (frames stay ≥ 1).

**No postulate, `with`, renaming, hiding or `public`.** D700's rule holds (§6.0).

---

## 6. The proof route (existing machinery)

The R4 per-step simulation (`Emit/StepSimulation`) stays the frame. The joints G3 changes are redone, and the stack
invariant changes **shape** (review 3 item 4, accepted), not just gains a field.

### 6.0 Discharge (review 3 item 1, fixed)

The apex is over every program (`VCode.Apex.FlatTheorem.T tbl ir`), and today the check is discharged generally
(`Check/FromShape` via `Check/Valid.validF-of`, D743). A per-program `refl` on `checkP … ≡ true` would either not
typecheck at the apex or become a per-program hypothesis (a weaker theorem: that would be a principled blocker). G3
uses `goodP` (§3.3), proved for every `P`. The table `C` and the colouring are module **parameters** of the proof
modules, with `checkP`'s Bool facts as hypotheses discharged by `goodP` at `FromShape`. No module compares `allocG P`
with `allocV f` or unfolds `C` (D700). The program is named once (as `VFind.FB.Prog`).

### 6.1 Straight steps keep held registers

A syntactic fact `GpKept W t`: trace `t` writes no `Gp` outside `W`. Proved per emitted instruction form, as
`Assemble.Forms.SynI`/`syn-free` prove `Free`/`FreeB` today: a register name's code writes only its colour; the
convention moves write only `lr j`; roles are not `Gp`; heap, alloc, room and internal sigop instructions write no
`Gp`; an external sigop invalidates only the volatile set. With checker item 3, a straight run of `g` keeps every
`Gp` outside `C(g)`.

### 6.2 Held registers along the stack (the invariant changes shape)

Today `SuspendedCallers.Chain.above` carries, per suspended caller, `stackMem g b ≡ just (SV-Ptr (AtStack f 0))`
(the callee's slot `B` holds the caller's buffer address, from `store-at-slot B` at entry) and `SavedAt` with `cross`
(every cross name's colour `≥ k`); `FunP.crossC`/`crossCc` state D537's rule per call position. Under G3:

- `SavedAt.cross` and `FunP.crossC`/`crossCc` are replaced by **`held`**: each name live after the site has its
  colour outside `K(s)`, and a name with colour `< k` has its value in `Gp col` (`RegsReal`-style), not in the frame;
- `Chain.above`'s slot-`B` premise becomes **conditional on the callee's overflow** (a Bool computed by the emission
  per function): without overflow there is no save and no premise. This is a data-type change of `Chain`;
- `Frames` gains the invariant: **for every suspended site `s_i`, the running function's `C ⊆ K(s_i)`**. Base: a
  direct call has `C(h) ⊆ K(s)` by `K`'s definition; `vcallc` has `K = all`. Step: the running function's own sites
  satisfy `K ⊆ C` (checker item 4), so a deeper callee's `C ⊆` the running `C ⊆` every outer `K`. With item 2
  (`held_i ∩ K(s_i) = ∅`) and 6.1, the running code never writes a register a suspended frame holds;
- `saved-keep`/`chain-keep`/`frames-straight`/`frames-run` gain the premise "the step writes no `Gp` in any held set".
  `Emit/Assemble` uses `frames-run` 18 times and `frames-straight` 10 times (grep at a455c1d18): **every step case**
  (syn, vfreec, vnz, vst, vop, fused, jmp, brt, leave, ret, vcall, vcallc) supplies the premise, from 6.1. To keep
  `Assemble` (4.75 MB `.agdai`) within its cap, the premise is produced in a new module (`Emit/HeldRegisters`) as one
  function of the step's syntactic form, and `Assemble` only applies it; §7 still treats `Assemble` as the main risk.

### 6.3 The call joint (`Emit/Enter.joint-call`/`call-tail`, D574/D575)

The argument moves are a parallel move from names to fixed `lr j`: `Emit/ParallelMove`'s proof is over `pmOK`-checked
location pairs, reused with targets `lr j`. The callee's entry is a parallel move `lr j →` params (the same lemma). The
overflow keeps today's `toBuf`/`paramsIn` lemmas restricted to `j ≥ k`. `SavedAt` records `held`. The slot-`B` save
is proved only on the overflow branch.

### 6.4 The return joint (`Emit/Return.joint-ret`, D573)

Results into `lr j` (parallel move), the overflow `retOut`, `c-ret`, then the caller's move `lr j → rs` (the same
lemma). The held registers are back by 6.2; `Input1` is re-derived from slot `B` only on the overflow branch.

### 6.5 The arch side

- `RegsReal` (FlatCorrespondence) for the larger `gp-k`;
- the arith blocks keep the added registers: x86-64 rcx/rsi from `AgreeCCC` (existing fields), r10 by `block-r10`;
  riscv64 s5–s11 by the same per-register lemmas over the widened model;
- the room check and the call-mode allocator/free code keep them (per-register facts in `ConcFlatSim`, beside D626's
  rbx/rbp);
- the external step: with plan 0.111's `ret-call` (caller-saved arbitrary) and the abstract clear, `CompiledCorr`
  holds after the call because `ValidReg` exempts a register whose bit is clear (§3.2);
- `volatile-covers` per arch against `Once.Spec.ABI`.

The D760 landing machinery is not needed: no VCode step is added or removed.

---

## 7. Modules and estimated checking cost

Estimates from current `.agdai` sizes and times recorded in D-entries. Each module must fit 60 s and 3 GB alone;
anything above about 45 s is split by ownership, never by prompt. **Probes before the stage that depends on them**
(review 1 item 5), not after.

| module | kind | estimate | note |
|---|---|---|---|
| `VCode/Compile/Clobber` (new) | extracted code | < 10 s | plain list functions |
| `VCode/Compile/{Alloc, Check, Emit}` | extracted code | 10–20 s each | as today |
| `VCode/Check/Clobber` (new) | soundness of items 2–4 | ≈ 15 s | |
| `VCode/Compile/{Alloc, Check}`: external sites (§3.3.1) | extracted code | + < 2 s | one walk component, one conjunct, parameter `vol` in 6 openers |
| `VCode/Check/Valid` | `good`'s external conjunct (≈ 40 lines: `atExt-in` 14 clauses, `crossX-in`, two branches) + `goodP` | today + ≈ 15 s | not "≈ today": a new general lemma |
| `VCode/Check/{Soundness, FromShape}` | edited (`crossX-ok`, external `cross-tail`, ≈ 30 lines) | ≈ today | |
| `VCode/Emit/Op` | external `vop` step keeps `RegsReal` under the clear | ≈ today + 5 s | already one of the 7 sigop-step matchers (low-cone row) |
| `VCode/Emit/CallMoves` (new) | moves to and from `lr j` over `ParallelMove` | ≈ 25 s | |
| `VCode/Emit/HeldRegisters` (new) | `GpKept` per form; the per-step premise | ≈ 20 s | |
| `VCode/Emit/SuspendedCallers`, `Frames` | **data-type change** (`held`, conditional slot `B`, `C ⊆ K`) | ≈ 30 s each | redesign, not a field |
| `VCode/Emit/Assemble` (4.75 MB) | every step case threads the premise | **risk** | probe at S3 start; split by ownership (step cases by family) before G3 touches it if over 45 s |
| `VCode/Emit/Enter` (2.4 MB), `Return` (1.7 MB) | redone | ≈ 40 / 30 s | split `Enter.Registers`/`Enter.Overflow` if over 45 s |
| `VCode/Emit/{Step, StepImageFacts}` | hypotheses threaded | risk | Step was 73/130 s before its split (D744); keep its `Hyp` abstract |
| 11 emitted-literal matchers (§3.1; 9 of the 31 `vlit` modules + `Image/{EmittedFields, Symbols}`) | one clause each | ≈ today | StackCompiled 28 s, StackSegments 17 s (D758), rechecked only |
| **low cone: `SMCore`, `FrameSemantics` and everything reading `gp-ok` after a sigop** | whole-cone recheck | **probe S3a** | `SMCore` is imported by 422 modules; 7 match on `exec-abstract (instr-sigop …)` (`AllocExpandSigop`, `FlatLog`, `FlatCore/SigOpFrame`, `SMCore`, `ReadLocal`, `Emit/RegisterResidue`, `Emit/Op`). Value lemmas are unaffected (§3.2); validity lemmas change. S3a measures every module of the cone against the cap |
| x86-64 per arch: `PhysReg`, `RegRoles`, `ArithFrame`, `Preserve`, `Confine`, `Instantiation`, `FrameInstantiation`, `ConcFlatSim` | small | ≈ today each | `ArithFrame` + ≈ 60 lines (r10) |
| **riscv64 register model** (24 importers of `PhysReg`; `RSigopRun.rw` 422 → ≈ 784 clauses) | **low cone, riscv** | **probe S2a** | first replace the quadratic `rw` table by one generic lemma over a decidable `Reg` equality (stdlib structure, memory: standard structures), then add s5–s11; or, if the probe exceeds the cap, stage riscv at k = 2 (G3's convention and clobber sets still apply) and widen later |

Per commit: `make agda MODULE=<topmost>` only, under the machine's two Agda slots (`agda-slot.sh`).

---

## 8. Staged order

Each stage is committed green and pushed. Codegen changes are recorded by the freeze and approved at merge
(plan 0.164 D5). **Dependencies:** G4 (D763) merged; plan 0.111 S1–S4 merged before G3's S3.

- **S0. Rebase on D762 and D763; measure.**
  - Re-measure `iter`, `call`, `list-general` against `hand/` on x86-64; the static per-round counts of the same rows
    on riscv64 and x86-32 (review 2 item 4); `.text` bytes and frame sizes (review 2 item 5). Every **(est)** above
    becomes measured or is dropped.
  - One measurement convention for the walk (row − build, same binary), §2.
  - Write the D-entry (the branch's next number at S0; D764–D767 are taken or reserved): this design, D537 amended
    (per-site clobber; external SigOp sites included, §3.3.1),
    D529 amended (calls clear nothing; external SigOps clear the volatile set), the volatile set derived from 0.111's
    ABI.
- **S1. x86-64, unproved, behind a development switch** (`runs-unproved.allow` until S3, T1's precedent).
  - **S1a** literals (§3.1): `iter` 40 → 37 (this one may land verified on its own: §3.1's lemma + 11 modules'
    clauses); with it, verified, the external-site conjunct of §3.3.1 (`vol` empty on every arch: no codegen change);
  - **S1b** k = 7 plus the volatile clear at external SigOps (keyed on `sigop-owner`) and r10's ownership: the walk's
    spills go;
  - **S1c** clobber sets and `checkP`/`fallbackP` (§3.3), heuristics 1–3; then heuristic 4 (coalescing) measured as
    its own delta;
  - **S1d** the convention and frames by need, ≥ 1 (§3.4): `call` with G5 80 → 54; today's closure calls measured;
    `.text`, frame and stack-depth deltas recorded.
  - Gates per sub-step: `cabal test`, `once-test` (sequential, `once` on PATH), the `--vcode` exit tests **on all
    three arches** (HANDOFF rule), `bench/audit` and `bench/cata` (no FAIL), the asm diff of changed rows against
    `hand/`. Gate on the direction and the per-sub-step delta, not on the composite 85 (§1).
  - A regression probe for the volatile rule: force a cross name into rcx at an external call; `checkP` must fail and
    the program fall back (and, after S3, the apex must stay green because the fallback is taken). A second probe
    for §3.3.1: force `allocP` to fail on a program with a name live across an external `vop` and check that the
    fallback's colour for it is a slot or a non-volatile register (`--vcode` `.s`: no rcx/rsi/r10 live across the
    `call`).
- **S2. riscv64 and x86-32, unproved.**
  - **S2a gate:** plan 0.111 S0's riscv64 sweep (0.111 §6, recorded at b2a47b4ed) confirms every riscv stub
    preserves s3–s11, re-checked over the stubs present at S2a (§3.2). If it does not, riscv stays at k = 2 until
    0.111 fixes the stub.
  - **S2a** probe the riscv register-model widening (§7): the generic `rw` refactor first, then s5–s11; whole-cone
    check measured. If over the cap, riscv stays at k = 2 for G3 and the widening becomes its own item.
  - **S2b** riscv64 k = 9 (no volatile), x86-32 k = 2: the same generic code. **Gate per row on riscv64 and x86-32
    counts** (static round counts, or hand variants where a row diverges from the expected direction).
- **S3. Proof.**
  - **S3a** the low-cone probe: the volatile clear with every arch's volatile set empty (no behaviour change), whole
    cone checked, per-module times recorded; anything over 60 s / 3 GB optimised (KEEP-GOING §4) before S3b.
  - **S3b** the generic emission proofs (§6.0–6.4) against the new emission, then the per-arch facts (§6.5). The
    low-cone change and the x86-64 k = 7 volatile set land as one batched commit.
  - Then the switch is removed: the proved emission is the new one. The freeze shows the change, with counts.
- **S4. Close.** Remove the old buffer-convention code; re-run `bench/audit/run.sh` and record the rows in
  `bench/audit/README.md`; update D-entry and plan text (nothing only in history).

---

## 9. Expected instructions

**x86-64:**

| row | today | after D762 + D763 | after G3 | then 0.165 + G8 | ideal | C |
|---|---:|---:|---:|---:|---:|---:|
| `iter` / round | 59 (m) | 40 (m, hand) | **37** (m, hand) | 7 (m, hand) | 4 | 6 |
| `call` / round (2 Calls, not inlined), before G5 | 269 (m) | ≈ 240 (est) | ≈ 195 (est, unmeasured: about −11 per call boundary, 2 boundaries per Call) | — | 15 | 10 |
| `call` / round, with G5 | — | 80 (m, hand) | **54** (m, hand, frames ≥ 1) | — | 15 | 10 |
| `list-general` owned walk incl. frees / element | 135 (m) | ≈ 108 (est) | ≈ 90–93 (est, G3 alone); 85 (m, hand: + coalescing + layout) | 70 (m, hand) | 18 (A5, over its drop) | 23 (over its drop) |

Raw hand walk: G3 107, G3X 92, build 22 (m). The "bench convention" and cycles-over-the-drop rows of draft 1 are
withdrawn (§2).

**x86-32 and riscv64** (review 2 item 4): today x86-32 `iter` 80 / round (m, review 2); G3 ≈ 0 on `iter` (§1),
gains from the convention and clobber sets on calls only where the callee leaves one of its two registers free.
riscv64: largest gain in the walks and `iter` (2 → 9 registers), conditional on S2a; numbers at S0 (static counts),
gated at S2b.

---

## 10. Principled blockers (KEEP-GOING §1)

**None.** The candidates, and why each is settled:

1. **Clobber sets (IPRA) against a fixed callee-saved set.** GOAL: "a value lives in a register while the target has
   one free … moved only when it must be, at a call" and "nothing known at compile time is kept at run time". D623
   asked for this convention. §3.3.
2. **Using the platform's caller-saved registers on x86-64.** Not a Spec change by G3: plan 0.111 states the ABI
   (caller-saved unspecified after an external call) in the Spec, under its own D-entry (D767); G3 composes with it
   as stated, relies on its callee-saved clause and nothing more, keyed on `External`, and checks at every external
   site, the fallback included, that no live name sits in a register the ABI leaves unspecified (§3.2, §3.3.1). The alternative, requiring Interpretations to preserve rcx, rsi and r10,
   would impose on every Interpretation author a contract stronger than the platform ABI and stronger than 0.111's
   Spec module: rejected.
3. **The apex discharge.** A per-program check hypothesis would weaken the theorem (a blocker); the program-level
   fallback with `goodP` for every program avoids it (§3.3, §6.0).
4. **Frames ≥ 1.** Decided by the user (2026-12-10); frame 0 is a later VLower item.
5. **riscv64's register model.** Widening the ISA model falls under the already-decided A1 (D762's precedent); its
   cost is probed (S2a), with a stated fallback (k = 2) that is a scheduling choice, not a design fork.
6. **The exported (`--lib`) entry ABI.** G3 changes only the convention between functions of one image;
   `docs/design/ffi.md`'s "exported functions use the C ABI" is a wrapper concern.
7. **The arith blocks' buffer ABI** belongs to plan 0.165 and to the Interpretation contract.
8. **Codegen approval.** Every `--vcode` build changes; approved at merge (plan 0.164 D5), not a stop.

---

## Appendix A. Review dispositions (draft 1 → this revision)

Checked against the code at a455c1d18 (grep and reads; no Agda, no build). "Accepted" = the review is right, with the
evidence; "refined" = right in substance, with a correction.

**Review 1 (reject).**

| # | point | disposition | evidence / where fixed |
|---|---|---|---|
| 1 | volatile clear keyed on `effect ≢ Pure` is unsound (pure FFI is external) | accepted | `SigOp/Info.agda`: `effect-of ffiV = Pure`, `ext-ffi : External ffiV`, `sigop-owner` comment. §3.2, §3.3 key on `sigop-owner` |
| 2 | checker misses (a) `vcallc` ⇒ all, (b) external ⇒ volatile, (c) convention moves as writes | accepted | §3.3: `K(s) ⊆ C(g)` (item 4) subsumes (a), (b) and `C(h) ⊆ C(g)`; writes include the moves (item 3); §6.2's induction uses only checked facts |
| 3 | riscv s5–s11 absent from the ISA model | accepted | `Target/RiscV64/PhysReg.agda` `data Reg`: s1–s4 only; 24 importers. §3.2 table, §4, §7, S2a |
| 4 | rcx, rsi already in `AgreeCCC`; r10 is `arith`-owned, in `arith-budget` | accepted | `Preserve.agda` `a-rcx`, `a-rsi`; `PhysReg.agda` `owner r10 = arith`, `arith-budget = r8 ∷ r9 ∷ r10 ∷ r11`. §3.2, §4: owner and budget changed, `block-r10` |
| 5 | low-cone cost unestimated | accepted | `SMCore` 422 importers, 7 matchers of the sigop step; §7 row, S3a probe before S3b; refined: value lemmas unaffected (the clear touches only `gp-ok`) |
| 6 | mixed baselines; estimates unmarked | accepted | (m)/(est) marks throughout; raw 107/92 given; §2, §9 |

**Review 2 (accept).**

| # | point | disposition | evidence / where fixed |
|---|---|---|---|
| 1 | r10 not free at the type level; rcx/rsi cheap | accepted | as review 1 item 4. No consumer of `arith-budget` beyond `RegConvention`'s field (grep) |
| 2 | walk's 85 overstates G3's share; swap counted vs §3.6 | accepted, refined | §1: G3 alone ≈ 15–18 (est); 85 labelled composite; heuristic 4 (coalescing) added with its own measured delta; layout owner named (§3.6). Refined: §1 and §3.6 are consistent once the swap's slot traffic (G3) is separated from the cycle (coalescing): 7 → 4 by registers, → 0 only by coalescing |
| 3 | bench-convention rows subtract different drops | accepted | rows withdrawn; one convention at S0 (§2) |
| 4 | no x86-32 / riscv64 counts; x86-32 G3.1 ≈ 0 | accepted | §1, §9; S2b gates per row; `movl $imm, slot` recorded under G8 (needs an abstract store-immediate) |
| 5 | code size and memory unquantified | accepted | §3.4 last bullet; S1d records `.text`, frames, stack depth |
| 6 | `call` ≈195 is rough | accepted | marked (est, unmeasured) in §9 |

**Review 3 (reject).**

| # | point | disposition | evidence / where fixed |
|---|---|---|---|
| 1 | per-program `refl` discharge cannot work at the apex | accepted | `Apex/FlatTheorem.agda`: `module T (tbl) (ir) (bf)`; `Check/FromShape` uses `Col.V.validF-of` for any `f`; `Check/Valid.good` by `if-dep`. §3.3 `goodP`, §6.0 |
| 2 | per-function fallback not correct across functions | accepted | §3.3: program-level `fallbackP` (today's `allocV` per function, `C ≡ all`); `Compile/Check.fallback` puts every name in a slot, so the new conjuncts hold trivially |
| 3 | frames by need contradicts `VFun.frame ≥ 1`; `call` ≈ 54 | accepted (decided by the user) | `FrameCoversCode.agda:172` `Made g = VFun.frame g ≡ 1 ⊔ …`. §3.4 frames `≥ VFun.frame`; frame-0 and `c-entry 0` withdrawn; `hand/call.s` G5G3F1 measured **54** |
| 4 | stack invariant changes shape; 28 uses in `Assemble` | accepted | `SuspendedCallers.agda:153–158` (`Chain.above`'s slot-`B` premise), `SavedAt.cross`, `FunP.crossC`/`crossCc`; `Assemble` 18 × `frames-run` + 10 × `frames-straight`. §6.2, §7 |
| 5 | riscv s5–s11; `RSigopRun` 446 quadratic clauses | accepted | `RSigopRun.rw`: 422 clauses for 21 registers (plus `eqR-refl`, `parse-show` tables). §7, S2a (generic `rw` first) |
| 6 | x86-64 arith facts misstated | accepted | as review 1 item 4 |
| 7 | §3.1 is more than one clause | accepted | `ldConst` abstract, `LdC` a Σ, `Step` defines `vlit` via `ldConst`; 11 modules match the emitted literal (recounted in revision 2.1; draft said 13). §3.1 `retarget` + lemma + clauses |
| 8 | "no statement changes" too strong; D529 needs amending | accepted | §5 states the changed definition; D529 amendment in §3.2 and S0's D-entry. `SMCore.clear-gp` exists, unused (grep) |

No review point was refuted outright. Two were refined (review 2 item 2: §1 and §3.6 consistent once split; review 1
item 5: the cone is narrower than "every structured-trace lemma about the sigop step", because the clear touches only
`gp-ok`, to be confirmed by S3a).

## Appendix B. Verification of revision 2 (dispositions in revision 2.1)

Checked against 99cc06d02 (grep and reads; no Agda, no build).

| # | point | disposition | evidence / where fixed |
|---|---|---|---|
| 1 | **soundness:** "under `fallbackP`, item 2 is D537's `Cross`" is false; `allocV` at k = 7 can put a name live across an external `vop` in a volatile register | accepted | `Compile/Alloc.agda:105-109`: `atCall` counts `vcall`/`vcallc` only (`vop` → `[]`; likewise `Check/Valid.atCall-in`, `Check/Soundness.cross-tail`). Fixed by extending D537 to external sites (`Walk.atExt`, `Graph.crossX`, `checkG`'s conjunct, `good`'s third component) in `allocV`, so in the fallback, and in `allocP`; the non-volatile-fallback alternative costed and rejected. §3.3.1, §4, §7, S1a, S1 probe |
| 2 | "13 modules match `vlit`" is wrong | accepted | 31 modules under `LinCore/VCode` mention `vlit`; 9 of them match the emitted literal, plus `Image/{EmittedFields, Symbols}` outside (11); `StackSegments`/`Guarded` do not match it. §3.1, §7 |
| 3 | `volatile-covers` should be stated over "not callee-saved" | accepted | plan 0.111 §2 item 1 states what the callee preserves; everything else is unspecified. §3.2 |
| 4 | riscv64 widening needs 0.111 S0's riscv sweep first | accepted | gate in §3.2 and S2a; the sweep was recorded at b2a47b4ed (every stub preserves s1–s11 except `raise`, which writes s0, not a `Gp`), re-checked at S2a |
| 5 | say that G3 composes with `Once.Spec.ABI` (caller-saved unspecified) | accepted | §3.2 first composition bullet, §10 item 2 (D767) |
