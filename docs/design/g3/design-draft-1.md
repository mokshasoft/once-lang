# G3 — registers across the round, arguments and results in registers (plan 0.159 T4d)

Design for the lever `bench/audit/README.md` names G3. Written 2026-12-10, read-only on the repository
(no file in it was edited, nothing was built, no Agda was run). The measurements use the installed
`once` binaries: the repository's `dist-newstyle` build (00:36, before G1: 162 per `iter` round), and the
G4 unit's base build `~/.cache/once-g4/bin/once-g4a`. The latter is 98c94c538 with G1, and gives 59 per
round, as D760 records. Every "today" number below is `once-g4a --vcode`.

Hand targets and numbers are in `g3-hand/`, next to this file:

- `iter.s`, `call.s`, `list-general-walk.s`: the targets;
- `once-rt.s`: Once's own allocator routines and arith blocks, copied verbatim;
- `run.sh`, `results-2026-12-10.txt`: how they were measured, and the results;
- `today/*.vcode.s`: today's `--vcode` code for the same rows.

---

## 0. Summary

- **G1 already did G3's best-known part on the Iter round.** The README's "state in frame slots, ~20 per
  round" was measured before G1. The only calls in that round were the flat dup/drop helpers, which made
  `i` and `acc` *cross* names (D537: never in a register). G1 removed those calls, so today's round keeps
  `i` and `acc` in r13 and r14 (`today/iter.vcode.s`).
- **What G3 still gives on `iter` is 3 instructions per round:** the three literals that go through
  `%rax` (37 against 40, after D762 and D763). The rest of the gap to the ideal 4 belongs to plan 0.165
  (the `==` block and the Bool re-encode), G8 (immediates), and a loop shape (rotation, update in place).
- **G3's real work is in two places:**
  - **Calls.** Today every `vcall`/`vcallc` passes its arguments and results through the caller's stack
    buffer, with `Input1` pointing at it. The callee saves `Input1` in slot `B`. Every name live across a
    call is in a slot.
  - **Register pressure in the generic walks.** x86-64 has 4 allocatable registers, riscv64 has 2. The
    `list-general` walk spills three names to slots, and swaps through buffer slot 0.
- **Measured hand targets (x86-64, instructions):**

  | row | today `--vcode` | without G3 (after D762, D763) | with G3 | ideal | C -O2 |
  |---|---:|---:|---:|---:|---:|
  | `iter` round | 59 | 40 | **37** | 4 | 6 |
  | `call` row, `mix` called not inlined, per round, with G5's direct call | 269 | 80 | **50** | 15 (out of line) | 10 |
  | `list-general` owned, generic walk, per element (its frees included) | 135 | ≈108 (estimate) | **85** | 18 (A5) | 23 |

  Cycles: `iter` 11.2 → 10.1; `call` 26.7 → 16.5; walk 67.7 (today) → 55 per element over the drop.
- **The design in four parts:**
  1. a literal loaded straight into its name's register;
  2. a larger register file from the arch record (x86-64 4 → 7, riscv64 2 → 9, x86-32 stays 2), with
     the platform's caller-saved registers modelled as clobbered by an external SigOp;
  3. each call's **clobber set**, computed per callee and checked. This replaces D537's "never in a
     register across a call" with "never in a register the call may change";
  4. an internal calling convention: argument and result word `j` in `Gp j` for `j < k`, the rest
     through the buffer. The `Input1` save happens only when something overflows, and frames are sized
     by need.
- **Nothing in VCode, VLower or the linear core changes.** G3 is entirely in
  allocation → check → emission, and the per-arch register realisation. So the landings, the VCode
  semantics, NoLeak's route (2′) and NoCopy are untouched. The proof is the emission's existing per-step
  simulation (R4, `EmitSim`): the call, entry and return joints are redone, and the suspended callers'
  relation gains the registers they hold.
- **No theorem statement changes.** One hypothesis gets weaker: the external SigOp contract no longer
  promises the platform's caller-saved registers.
- **No principled blocker** (§10).

---

## 1. What is left of G3 after G1 (measured)

### `iter`

`today/iter.vcode.s`, 59 per round. Blocks `_1` (test), `_3` (step) and `_6` (back edge):

| item | instructions | owner |
|---|---:|---|
| `==` arith block: caller 5 (`movq` ×2 to the buffer, `leaq`, `movq %rax,%rdi`, `call`), body 12, `put` 1 | 18 | plan 0.165 (compares inline) |
| Bool re-encode: `movq; cmpq $1; sbbq; addq; movq` | 5 | plan 0.165 decision C |
| `*` arith block: caller 5 + body 9 + `put` 1, against an r-sigop's 3 | 12 saved | D762 (in flight) |
| known tags: `movq $1,%r13; testq; je; jmp`, and again in `_6` | 6 | D763 / G4 (in flight; the g4b build: 55) |
| literals through `%rax` (`movq $k,%rax; movq %rax,%reg`) ×3 | 3 | **G3** |
| `i − 1` two-address through r8: `movq; subq; movq` (3 against `lea -1`) | 2 | G8 (immediates) |
| the back-edge move `movq %rbx,%r13` (`i` and `i−1` overlap, because `f` reads `i` after `i−1` is computed) | 1 | not G3: ordering, §3.6 |
| loop not rotated (test at the top, `jmp` back) | 2 | not G3 |

So on `iter`, G3 is the three literals. `g3-hand/iter.s` NOG3 (40) against G3 (37) measures exactly that,
under the stated assumption that D762 emits `*` in today's r-sigop shape.

### Generic walk (`list-general` owned)

`today/list-general.walk.vcode.s`; the executed sequence was traced with gdb. Per element:

- **Down, 60:**
  - G3: the walk's `72/80/88(%rsp)` slots, fed through `%rax` (6), and a 3-cycle parallel move through
    buffer slot 0 (7). With registers that is about 2.
  - G4: the known tags (`movq $1,%rax; movq %rax,72(%rsp)`; `movq $1,%rbp; testq; je`).
  - Layout: `je`/`jmp` pairs.
  - The allocator: `alloc_2f2` 9 and `alloc_2a2` 17, in call mode.
- **Up, 75:**
  - G3: `prev` spilled through `%rax` (3), the swap through slot 0 (3), the literal 1009 (1).
  - D762: the `*` block, 14 → 3.
  - The `%` block stays (24, plan 0.165 / G8).
  - G4 tags (≈9).
  - Free 9.

Before G1 the same walk was 74 instructions in `lincore_3b12` alone. The slots came from k = 4 against
5–6 live names (cursor, stack, pending head, have-pending, head, and the algebra's temporaries). That is
register pressure, not calls.

### Calls

`today/call.vcode.s`: today a Call of a top-level def is a closure cell plus a thunk plus the body (G5
removes that). Under the buffer convention each call boundary also costs, with `as`, `rs` the argument
and result names:

- the caller: `toBuf` (1–2 per word, slot to slot through `%rax`), `leaq`/`movq` into `%rdi`, `call`,
  `fromBuf`;
- the callee: `subq`, `movq %rdi,%rax; movq %rax,B(%rsp)` (the save slot), `paramsIn` (one load per
  word through `%rdi`), then at the return `restore-input B`, `retOut` (one store per word), `addq`,
  `ret`;
- the caller's names live across the call: in slots (D537), each use a load.

`g3-hand/call.s`, with G5 assumed: the buffer convention 80 per round against 50 with G3's. That is
15 per call boundary, plus the caller's `i`/`acc` slot traffic.

---

## 2. The hand targets (`g3-hand/`, T4c step 1)

All targets are linked with Once's runtime objects. Allocation and the out-of-line arith use Once's own
routines, copied verbatim into `once-rt.s`, so a variant pays what the compiler's code pays. Per round
(or element) is measured as the difference between N and 2N. Every variant exits as `once --vcode` does
(224, 0, 10).

| file / variant | what it is | instr | cycles |
|---|---|---:|---:|
| `iter.s` IDEAL | `imul; add; dec; jnz` (`bench/audit/hand/loop.s`) | 4 | 4.0 |
| `iter.s` NOG3 | after G1 + D762 + D763, `==` still the block (0.165) | 40 | 11.2 |
| `iter.s` **G3** | same plus literals straight into registers | **37** | 10.1 |
| `iter.s` G3X | plus 0.165 (`cmp; je`) and G8 (`lea -1`, `imul $31`) | 7 | 4.0 |
| C, `bench/audit/c/loop.c -DR_iter` | gcc -O2 | 6 | 3.3 |
| `call.s` G5 | direct call (G5), today's buffer convention, `i`/`acc` in slots (D537) | 80 | 26.7 |
| `call.s` **G5G3** | G3's convention: arguments and result in Gp 0/1 (r13, r14), `mix`'s clobber set {r13, r14, rbx}, so `i`/`acc` stay in rbp/rcx; `mix` has an empty frame | **50** | 16.5 |
| `call.s` SYSV | ideal out-of-line leaf call (3 + 3 per call) | 15 | 10.0 |
| `list-general-walk.s` **G3** | Once's generic walk algorithm, every name in a register (7 Gp), D762 `*`, G4 tags folded, `%` through the block, allocator in call mode; per element over the build | **85** | 55 over the drop |
| `list-general-walk.s` G3X | plus `% 1009` by reciprocal (0.165/G8) | 70 | 19 over the drop |
| today `--vcode` | the walk with its frees | 135 | 67.7 over the drop |
| C (`bench/cata/c/list-general.c -DOWNED`) | over its drop | 23 | — |
| A5 ideal (`bench/cata/hand/list-general.s`) | link reversal, over the drop | 18 | — |

**Reading.**

- G3 makes the generic walk's own code register-clean: 85 per element, of which the allocator routines
  are 35 and the `%` block 24.
- What remains above C is:
  - allocation in call mode (D482's switch, `--inline-alloc`; the hand uses 4 inline);
  - the walk's algorithm, which pushes a stack cell per element (A5: link reversal, 18);
  - 0.165 / G8 (the `%`).
- G3 cannot close those, and should not: they are other levers.
- G3's bound on the generic walk is therefore **85 → 70 with 0.165**, measured.

---

## 3. Design

G3 changes `VCode ℕ → AbstractTrace` (allocation, check, emission) and the per-arch realisation of `Gp`.
It does not change:

- `VCode` (`VCode.Syntax`: `VIns`, `VCode`, `VFun`, the machine `Step`/`Machine`);
- `VCode.Compile.Lower` (VLower);
- CoreOpt;
- the linear core or the image.

### 3.1 A literal straight into its register (G3.1)

`Emit.insC (vlit d v) = ldConst v ∷ put d` loads into `Output`, then moves the value. The arch's `ldConst`
is `instr-load-const p x` (the `LdC` fact, `Image.EmittedFields`), which is `instr-load (s-const p x) Output`.

- The change: for `inReg d`, emit `instr-load (s-const p x) (gp d)`. A slot name keeps today's
  `ldConst ∷ store`.
- No flat ISA change. `s-const` into any register is already compiled by every arch: x86 `movq $imm`,
  riscv `li (reg-for r)`.
- Proof: `Emit.Lit`, one case. The image facts' clause for `vlit`.
- Gain: one instruction per literal into a register name (3 per `iter` round).
- Independent of the rest, so it can land first.

### 3.2 The register file from the arch record (G3.2)

Today `Target.Arch.arch-gp` is x86-64 4 (r13 r14 rbx rbp), x86-32 2 (edi ebp), riscv64 2 (s3 s4).

| arch | today | G3 | added | why these |
|---|---:|---:|---|---|
| x86-64 | 4 | **7** | rcx, rsi, r10 | No role, room check (r11), allocator routine (rax, rdi, r11, r15) or arith block (r8, r9, rax, rdx; `Confine`) writes them. Checked in the emitted `.s`: 0 uses. r8, r9 and rdx join when plan 0.165 retires the out-of-line blocks and r8 stops being the r-sigop's two-address scratch. |
| riscv64 | 2 | **9** | s5 … s11 | Callee-saved in the C ABI. Unused by roles (s1 closure, s2 heap), arith (a3, a4), room checks and the allocator (AbstractToRiscV: no use). |
| x86-32 | 2 | 2 | — | All 8 registers already have roles. G3's convention and clobber sets still apply over its 2. |

**The caller-saved problem (x86-64 only).**

- rcx, rsi and r10 are caller-saved in the SysV ABI, and `syscall` clobbers rcx.
- An **external** SigOp (an Interpretation's operation, a call into code outside the image) may change
  them.
- Today the flat machine keeps every `Gp` across `instr-sigop`. The x86-64 `external-sigop-contract`
  (ConcFlatSim) states the run *preserves the correspondence on every realised `Gp`*. With rcx in the
  file, that would be false of the Linux stubs.

**Decided: model it, as D529 already designed.**

- The register file has validity bits, and `SMCore.clear-gp` exists ("a call clears them"), unused so far.
- The arch record gains `arch-volatile : Arch → ℕ → Bool` (x86-64: `Gp 4..6`; riscv64 and x86-32: none).
  `FrameSemantics` gains `fs-volatile`.
- `exec-abstract (instr-sigop si)` clears the volatile bits when `effect si` is not `Pure`.
- The hypothesis then asks *less* of an Interpretation: it may change the platform's caller-saved
  registers, as its ABI allows. The compiler's theorem is unchanged and rests on a weaker hypothesis.
- The pure arith blocks are proved code, not hypotheses (`ArithFrame.block-ccc`). They keep every `Gp`:
  extend `AgreeCCC` with rcx, rsi and r10, and `sub-rcx`/`sub-rsi`/`sub-r10` beside D626's
  `sub-rbx`/`sub-rbp`.

This is the only low-cone edit (`SMCore`, `FrameSemantics`). It lands as one batch with one whole-cone
check (memory: batch low-cone edits).

### 3.3 Clobber sets replace D537's rule (G3.3)

D537 keeps a name live across *any* call out of every register, because "the register file is global and
a callee writes it". G3 keeps the reason and makes it exact: a name live across a call stays out of the
registers **that call may change**.

**The definitions.**

- For a function `g` of the program, `C(g) ⊆ {0 … k−1}` (as a `List ℕ`, like the allocator's name sets)
  is the least set with:
  - every colour `< k` of `g`'s names;
  - `Gp j` for every result word `j` of `g`'s `ret`s, and for every argument word `j` of each call `g`
    makes;
  - `C(h)` for every direct call `vcall h` in `g`;
  - all of `{0 … k−1}` if `g` makes an indirect call (`vcallc`: the callee is unknown);
  - the volatile set if `g` performs an external `vop`.
- A call site's clobber is:
  - `vcall h`: `C(h)` together with that call's argument and result registers;
  - `vcallc`: everything below `k`, as today;
  - external `vop`: the volatile set;
  - pure `vop`, allocation, frees, room checks: nothing (all proved per arch to keep every `Gp`).

**Computing it.**

- This is the program-level allocation (`allocP`). Functions are taken bottom-up over the call graph.
- A recursive group (the lent fold's call per node, D520) treats its intra-group calls as clobbering
  everything below `k`. That is the correct shape: a recursion keeps its live values in its own frame,
  as C's saves do.
- The fixpoint over a finite lattice is iterated with fuel. If it does not settle, the fallback is "all".
- The allocator stays unproved, as D539 has it: its output is checked.

**The checker** (`Check`, extending `checkF`, proved sound) checks, per function:

- for every call, the names live across it (`Walk.cross`, now per call site) have colours outside that
  site's clobber;
- `g`'s writes are inside `C(g)`;
- `C(h) ⊆ C(g)` for every direct call `g → h`.

If a check fails, that function falls back to D537 (all cross names in slots), so the fallback stays
correct by construction.

**Allocator heuristics** (unproved; measured, not proved):

- a callee colours from 0 upward, as today;
- a name live across a call prefers the highest free colour;
- a parameter or result prefers its convention register (§3.4).

So leaves stay low, and their callers' long-lived values stay high. This is what D623 asked for:
"a convention that leaves the loop's registers alone (the algebra a leaf, or the loop state in
callee-saved registers)". IPRA gets the leaf case at zero run-time cost. GOAL: "nothing known at
compile time is kept at run time": no save of a register the callee does not touch.

**Not chosen:** a fixed callee-saved set with prologue saves. It costs stores and loads on every
non-leaf call whether needed or not, and a second proof mechanism (saved-register slots).

### 3.4 The internal calling convention (G3.4)

**The convention, for any call (`vcall`, `vcallc`, a trampoline):**

- argument word `j` and result word `j` are in `Gp j` when `j < k`;
- word `j ≥ k` goes through the caller's buffer at slot `j − k`, with its address in `Input1` (today's
  mechanism, kept only for the overflow).

This depends only on the arity, never on the callee. That is required, because a closure call does not
know its thunk. It needs no new arch field: `A = k`.

**The emission** (`Compile.Emit`):

- **Call site.**
  - A parallel move from the argument names' locations to `lr 0 … lr (n−1)`. This reuses D627's `pmSeq`
    and D648's checked `movesChk`/`pmOK`, whose targets are any locations.
  - The overflow words go `toBuf` plus `lea-slot`/`mov-to-input`, as today, only when `n > k`.
  - Then `c-call-fn` or `instr-call-closure` (for `vcallc`, the `Input1`/`save-closure-reg` set-up stays).
  - After the call, a parallel move from `lr j` to the result names' locations (usually coalesced to
    nothing by the preference in §3.3).
- **Entry.**
  - `c-entry` as today.
  - `mov-to-output; store-at-slot B` (the save slot) only if the function has overflow parameters or
    results.
  - `paramsIn` becomes a parallel move from `lr j` to the parameters' colours, plus `p-at Input1 j` loads
    for the overflow.
- **Return.** A parallel move of the results to `lr j`. `restore-input B` and `retOut` only for the
  overflow. Then `c-ret`.
- **Frames by need.**
  - `frOf f` today is `suc (bufOf f) + slots`, where `bufOf f = 1 ⊔ …` always holds a buffer and the save
    slot.
  - Under G3: buffer `=` max over the function's sigop buffers, overflow and breaker needs, plus the save
    slot only with overflow, but never below `VFun.frame f`. D541's frame-polymorphism requires
    `fr ≥ VFun.frame` (R2b's `VLowered`).
  - A leaf with every name in a register and no sigop buffer has frame 0. Its `c-entry 0` / `c-ret 0`
    emit no `%rsp` adjustment on x86-64: a per-arch emission case in `AbstractToX86`.
  - Today the allocator routines show the cost: `subq $0,%rsp` … `addq $0,%rsp`.

### 3.5 Composition with the units in flight

- **`*` inline (D762, A1).**
  - Each arch's ISA model gains its multiply, and `*` becomes an `r-sigop` on registers.
  - It touches `RegOps.inline`, the per-arch `TwoAddr`/`ThreeAddr` and `RSigopRun`, none of which G3
    changes. G3 only changes which `Gp` the operands are in.
  - D762's per-arch r-sigop scratch (x86 r8) must stay outside the `Gp` file. §3.2 keeps it out.
  - Merge order: D762 first, then G3 rebased. G3's emission of `vop` (regSig) is untouched except that
    `inReg` is true more often.
- **Known tags (D763, G4).**
  - A CoreOpt/VCode rewrite: its output is VCode, and G3 lowers any VCode, so they compose by
    construction.
  - G4 lowers register pressure: fewer tag names. Hence the walk's estimates assume G4.
  - If D763 changes VLower's emitted VCode (blocks or parameters), G3 needs nothing. If it adds a VCode
    instruction, the clobber analysis gives it a clobber (none for a pure one).
- **G2 / plan 0.165 (compares, `/`, `%`).**
  - Disjoint. G3 does not touch the sigop's buffer ABI (`vopBuf`, `k-mem` arguments through
    `lea-slot 0`); 0.165 removes it for the pure compares and divisions.
  - Observable SigOps with structured arguments keep it: it is the Interpretation's contract, not the
    compiler's to change.
- **G5 (direct calls), G6 (static closed functions).**
  - Later in the README's order, and they compose.
  - G3 already speeds today's closure calls: each boundary (closure → thunk → body) gets the register
    convention.
  - G5 then removes the cell and the thunk. `call.s` assumes G5 to isolate G3's share (80 → 50).

### 3.6 Recorded as not G3

- **The parallel move's cycle breaker in a register instead of buffer slot 0.** No instruction is saved
  (a 3-move swap either way), only latency, and `Loc` would need a role-register case. Dropped.
- **Ordering independent pure computations** so that a loop-carried update is the operand's last use
  (`i − 1` after `f` reads `i`, then coalesced: `dec %r13`). That is a VCode-level reordering with its
  own commuting proof, so it is not a lowering-only change. It saves 1 per `iter` round. A later
  generic-walk item.
- **Loop rotation** (test at the bottom). Also VCode block layout. Later.
- **Immediates** (G8), **compares fused** (0.165), **allocation inline** (D482's `--inline-alloc`,
  already a switch).

---

## 4. Where each piece lives

**Generic** (over the arch record; no arch fact inside):

| module | change |
|---|---|
| `LinCore/VCode/Compile/Alloc` | `Walk.atCall` per call site with its clobber; `colourAll` forbids a name the union of the clobbers it crosses (not `upTo k`); preferences for parameters, arguments and results to `Gp j`; the cross-name colour order (high first) |
| `LinCore/VCode/Compile/Clobber` (new) | the call graph from `vcall` names, `C(g)` by fuelled fixpoint (bottom-up, recursive groups "all"), the per-site clobber; extracted, unproved |
| `LinCore/VCode/Compile/Check` | `checkF` gains the per-call cross ⟂ clobber test and `writes ⊆ C(g)`; `checkP` gains `C(h) ⊆ C(g)`; `allocP` = allocation + check + fallback per function |
| `LinCore/VCode/Compile/Emit` | `insC vlit` (§3.1); `callArea`/`fromBuf` → argument/result moves (§3.4); `paramsIn`, `retOut`, the save slot by need; `bufOf`/`frOf` by need, at least `VFun.frame`; `progC` takes the program's colouring (`colOfP`) |
| `CCC/Machine/SMCore`, `CCC/FrameSemantics` | `fs-volatile`; external `instr-sigop` clears the volatile `gp-ok` bits (§3.2). The one low-cone edit |
| `Target/Arch` | `arch-gp` 7 / 2 / 9; `arch-volatile` |

**Per arch** (`CCC/Target/<arch>`, `Adequacy/ArchCorrectness/<arch>`, `Arith/Backend/<arch>`):

| arch | modules |
|---|---|
| x86-64 | `AbstractToX86.reg-for` (Gp 4 rcx, 5 rsi, 6 r10); `c-entry 0`/`c-ret 0` emit nothing; `FrameInstantiation` (`fs-gp 7`, `fs-volatile`); `VCode/Instantiation.kg`; `RegRoles` (`gp-k 7`); `ArithFrame` (`sub-rcx`/`rsi`/`r10`); `Arith/Backend/X86-64/Preserve` (`AgreeCCC` three fields); `ConcFlatSim` (`gp-eq` 7, the role-gp cases at the arith block, the external step clearing volatile) |
| riscv64 | `reg-for` Gp 2…8 = s5…s11; `FrameInstantiation`, `Instantiation`, `RegRoles` (`gp-k 9`); `ArithFrame` and `Preserve` for s5–s11; no volatile |
| x86-32 | `Instantiation` only, unchanged at 2 |

---

## 5. Theorems: what changes, what must not

**No statement weakens.**

- `EmitSim`, `VCodeCorrect`, the per-arch `--vcode` file theorems, `Certified`'s claims and
  `ApexOf.Obligations` keep their statements.
- `BoundedStack` (D758) keeps its statement, and its `--vcode` case is re-checked:
  - `StackSegments`' facts are structural over `funC`, and still hold: the new entry and call code
    contains no `c-entry`/`c-start`, and each function is still one static frame `frOf g`, now possibly
    smaller, never dynamic;
  - to verify during S3: no `Seg`/`StackTag` lemma assumes `frOf g ≥ 1` (D584's clamp was for `k = 0`).
- `NoLeak` (owed; route (2′) at the VCode level, D761) and `NoCopy` (owed, flat, over the table) are
  untouched in kind. G3 changes no heap event and no VCode instruction, and `EmitSim` carries VCode facts
  as before.

**What does change:**

- **One hypothesis gets weaker:** the external SigOp contract (x86-64) no longer covers the volatile
  registers (§3.2). Weaker hypothesis, same conclusion: a gain.
- **The checker's soundness** (`Check/Soundness`) gives more facts: the per-call clobber separation and
  `writes ⊆ C`. These replace D537's `Cross` ("cross names outside the registers"), which is the special
  case where the clobber is everything.
- **The emission's relation:**
  - `SuspendedCallers.SavedAt`: a suspended caller's names live after the call may now be in registers,
    each outside the call site's clobber;
  - `Frames` gains the invariant "the running function's `C` is inside every suspended call site's
    clobber" (§6).
- **No postulate, `with`, renaming, hiding or `public`.** D700's rule holds (§6).

---

## 6. The proof route (existing machinery)

The R4 per-step simulation (`Emit/StepSimulation`: a relation kept by each VCode step through a flat
run) stays the frame. Only the joints that G3's emission changes are redone.

1. **Straight steps keep held registers.** A new syntactic fact, `GpKept W t`: trace `t` writes no `Gp`
   outside `W`.
   - It is proved per emitted instruction form, as `Assemble.Forms.SynI`/`syn-free` prove `Free`/`FreeB`
     today: a register name's code writes only its colour; `Output`/`Input1` are roles; heap, alloc, room
     and pure sigop instructions write no `Gp`.
   - `frames-run` (D576) gains: a straight run of function `g` keeps every `Gp` outside `C(g)`.
   - An external sigop clears only the volatile bits, which are inside `C(g)` by definition.
2. **Held registers along the stack** (the induction).
   - For each suspended frame `i`, held set `H_i` and call-site clobber `K_i`, the checker gives
     `H_i ∩ K_i = ∅`.
   - The running function satisfies `C(run) ⊆ K_1`: a direct call has `C(callee) ⊆ K_1`, and an indirect
     call has `K_1` = all.
   - Each frame's own function satisfies `C(f_i) ⊆ K_{i+1}`, from `C(h) ⊆ C(g)` for direct calls.
   - By induction, the running code never writes a `Gp` some suspended frame holds.
   - This is one new field of `Frames` and one lemma in `chain-keep`'s style.
3. **The call joint** (`Emit/Enter.joint-call`/`call-tail`, D574/D575):
   - the argument moves are a parallel move from names to fixed `lr j`: `Emit/ParallelMove`'s proof is
     over `pmOK`-checked location pairs, so it is reused with targets `lr j`;
   - the callee's entry is a parallel move `lr j → params` (the same lemma);
   - the overflow keeps today's `toBuf`/`paramsIn` lemmas restricted to `j ≥ k`;
   - `SavedAt` records the held registers.
4. **The return joint** (`Emit/Return.joint-ret`, D573): results into `lr j` (parallel move), the
   overflow `retOut`, `c-ret`, then the caller's move from `lr j` to `rs` (the same lemma). The held
   registers are back by item 2.
5. **Literal** (`Emit/Lit`), **frames by need** (`Emit/Frames`, `Emit/Start`, `Image/StackSegments`):
   local edits.
6. **The arch side:**
   - `RegsReal` (FlatCorrespondence) for the larger `gp-k`;
   - the arith block and room check keep the added registers (`block-ccc` fields);
   - the external step's correspondence with the volatile bits cleared: `ValidReg` already exempts a
     register whose bit is clear, so the hypothesis' `CompiledCorr` holds with nothing to say about rcx;
   - `c-entry 0` compiled to nothing: the x86 `do-thunk` with 0 slots leaves `%rsp`, and no flag is read
     across it.

**D700 discipline (check cost).**

- The clobber table and the program's colouring are computed from the whole program. Every proof
  module takes them as **parameters** (`C : EntryId → List ℕ`, `col`) with the checker's Bool facts as
  hypotheses.
- They are discharged once, at the top (`Image.Equation`/`Top.Obligations`), by `refl` on
  `checkP … ≡ true` from the compiler's own call.
- No module compares `allocP P` with `allocV f` or unfolds `C(g)`. The program is named once (as
  `VFind.FB.Prog`).

The D760 landing machinery ("a step the machine does not take") is not needed: no VCode step is added or
removed.

---

## 7. Modules and estimated checking cost

The estimates come from the current `.agdai` sizes and the times recorded in D-entries. Each must fit
60 s and 3 GB alone. Anything above about 45 s is split by ownership, never by prompt.

| module | kind | estimate | note |
|---|---|---|---|
| `VCode/Compile/Clobber` (new) | extracted code | < 10 s | plain list functions |
| `VCode/Compile/{Alloc, Check, Emit}` | extracted code | 10–20 s each | as today |
| `VCode/Check/Clobber` (new) | soundness of the new checks | ≈ 15 s | Bool → facts, `Check/Soundness`' pattern |
| `VCode/Check/{Soundness, Valid}` | edited | ≈ today | |
| `VCode/Emit/CallMoves` (new) | argument/parameter/result parallel moves to and from `lr j` over `ParallelMove` | ≈ 25 s | |
| `VCode/Emit/HeldRegisters` (new) | `GpKept` per form, the stack induction | ≈ 20 s | kept out of `Assemble` (4.8 MB `.agdai`) so that module only gains a field |
| `VCode/Emit/Enter` (2.4 MB) | redone | ≈ 40 s | split `Enter.Registers` / `Enter.Overflow` if over 45 s |
| `VCode/Emit/Return` (1.7 MB) | redone | ≈ 30 s | |
| `VCode/Emit/{SuspendedCallers, Frames}` | field + lemma | ≈ 20 s each | |
| `VCode/Emit/{Assemble, Step, StepImageFacts}` | re-check, hypotheses threaded | risk | Step was 73/130 s before its split (D744); keep its `Hyp` abstract so its body does not change |
| `VCode/Emit/{Lit, Start, ImageFacts}`, `VCode/Image/{EveryInstruction, Symbols*, Refers, Guarded, StackSegments, StackCompiled}` | structural over the changed clauses | ≈ today | StackCompiled 28 s, StackSegments 17 s (D758) |
| `CCC/Machine/SMCore`, `CCC/FrameSemantics` | low cone | — | whole-cone recheck once, batched (§3.2) |
| per arch: `RegRoles`, `ArithFrame`, `Preserve`, `Instantiation`, `FrameInstantiation`, `ConcFlatSim` | small | ≈ today each | the per-arch roots stay at the apex cap (4500M) |

Per commit: `make agda MODULE=<topmost>` only. That is the per-arch `Adequacy.VCodeCorrect.<arch>`
roots, or the new module's top. Never two Agda units beyond the machine's two slots.

---

## 8. Staged order

Each stage is committed green and pushed. Codegen changes are recorded by the freeze and approved at
merge (plan 0.164 D5).

- **S0. Rebase on D762 and D763.**
  - Re-measure `iter`, `call` and `list-general` against `g3-hand` (the NOG3 baselines become measured,
    not estimated).
  - Write D764, or the branch's next number: this design as a D-entry, including the amendment of D537.
- **S1. x86-64, unproved, behind a development switch.**
  - The new allocation, clobber, check and emission sit in new functions selected by a hidden switch.
    The proved `--vcode` emission and the freeze stay unchanged; the switch is listed in
    `runs-unproved.allow` until S4. This is T1's precedent.
  - Sub-steps, each with `.s` diffed against `g3-hand` and the suite run:
    - **S1a**, literals (§3.1): `iter` 40 → 37;
    - **S1b**, k = 7 plus the volatile clobber of external sigops (§3.2): the walk's spills go;
    - **S1c**, clobber sets (§3.3): cross names in registers;
    - **S1d**, the convention and frames by need (§3.4): `call.s` 80 → 50 with G5, and today's closure
      calls about −20 per Call.
  - Gates per sub-step: `cabal test`, `once-test` (sequential, `once` on PATH), the `--vcode` exit
    tests, `bench/audit` and `bench/cata` (no FAIL), and the asm diff of the changed rows against
    `g3-hand`.
- **S2. riscv64 (k = 9, no volatile) and x86-32 (k = 2), unproved.**
  - The same generic code, and only the arch tables change. Measured, with riscv hand variants of
    `iter.s`/`call.s` if a row diverges.
- **S3. Proof.**
  - The generic emission proofs first (§6, items 1–5) against the new emission, then the per-arch facts
    (§6, item 6). The low-cone flat change is one batched commit.
  - Then the switch is removed: the proved emission is the new one. The freeze shows the change, with
    counts.
- **S4. Close.**
  - Remove the old buffer-convention code.
  - Re-run `bench/audit/run.sh` and record the new rows in `bench/audit/README.md`.
  - Update D-entry and plan text (nothing only in history).

S1a can land verified on its own before S1b–d if the proof unit is free (one clause in `Emit.Lit`).

---

## 9. Expected instructions (x86-64)

| row | today | after D762 + D763 | after G3 | then 0.165 + G8 | ideal | C |
|---|---:|---:|---:|---:|---:|---:|
| `iter` / round | 59 | 40 | **37** | 7 | 4 | 6 |
| `call` / round (2 Calls, not inlined) | 269 | ≈ 240 | ≈ 195 (closure calls, before G5; rough: about −11 per call boundary, 2 boundaries per Call) / **50** with G5 (measured hand) | — | 15 | 10 |
| `list-general` owned, walk with its frees / element | 135 | ≈ 108 | **85** | 70 | 18 (A5) | 23 |
| same, bench convention (row − drop) | 108 | ≈ 81 | **70** | 55 | 18 | 23 |
| `list-general` cycles / element over the drop | 67.7 | — | **55** | 19 | — | — |

The "≈" entries are derived from today's traced code by removing what D762 and D763 remove, and are
re-measured at S0. The G3 and G3X columns are measured hand targets. riscv64 gains more than x86-64 in
the walk (2 → 9 registers), and x86-32 gains only from the convention and the clobber sets.

---

## 10. Principled blockers (KEEP-GOING §1)

**None.** The candidates, and why each is settled:

1. **Clobber sets (IPRA) against a fixed callee-saved set.** GOAL settles it: "a value lives in a
   register while the target has one free … moved only when it must be, at a call" and "nothing known
   at compile time is kept at run time" (no save of a register the callee never writes). D623 asked for
   exactly this convention. Decided in §3.3.
2. **Using the platform's caller-saved registers on x86-64**, with the external SigOp contract weakened
   accordingly.
   - Not the Spec.
   - It weakens a hypothesis about the world, so the theorem rests on less.
   - It follows D529's existing design (validity bits, "a call clears them").
   - The alternative was to require Interpretations to preserve rcx, rsi and r10: a stronger contract
     imposed on every Interpretation author, against the platform ABI. It was rejected as the less
     principled option (§3.2).
   - Recorded, not floated.
3. **The exported (`--lib`) entry ABI.**
   - Today's internal convention is not the C ABI either. `docs/design/ffi.md`'s "exported functions use
     the C ABI" is a separate wrapper concern.
   - G3 changes only the convention between functions of one image.
   - Recorded.
4. **The arith blocks' buffer ABI** belongs to plan 0.165 (pure compares and divisions inline) and to
   the Interpretation contract (structured observable SigOps). G3 does not touch it.
5. **Codegen approval.** Every `--vcode` build changes. That is approved at merge (plan 0.164 D5), not a
   stop.

**D-entry to write at S0:**

- G3's design;
- D537 amended: "never in a register the call may change";
- the volatile model.

All are decided per GOAL and recorded for the user's review at merge, as the D-log's
"unattended, for review" entries are.
