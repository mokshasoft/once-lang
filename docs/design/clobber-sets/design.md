# Registers by clobber sets — design (plan 0.166, D774)

Status: draft 1, 2026-12-12, written while the slot path was being unwired (D775). For the user's review before
step 2 starts. Read with plan 0.166 and `bench/audit/README.md` (this is its lever G3).

## 0. The joint: what the proof reads

The `--vcode` allocation is validated, not proved (D539). The proof reads three things, and only these change:

1. **The checker's verdict** `Check.checkF k f col ≡ true` (`VCode/Compile/Check.agda`). Today one of its
   conjuncts is the call rule, `all (λ n → k ≤ᵇ col n) (Graph.cross g)`: a name live across a `vcall`/`vcallc`
   (`Alloc.Walk.atCall`) is coloured `≥ k`, i.e. a frame slot.
2. **The per-name relation** `Emit.Names` (D543): at a code point every live name holds its word at its colour's
   location (`InFun.locOf`: colour `< k` is `Gp c`, else a slot). A step keeps it when it writes `d`'s location and
   no other colour's location.
3. **The per-instruction step lemmas** (`VCode/Emit/*`, `VCode/Sim/*`): what each emitted flat instruction writes.
   Today "no other colour's location" holds because every `Gp` below `k` is outside everything any instruction's
   code touches (the arch's allocatable list is disjoint from the arith budget, the room checks' scratch, the
   `r-sigop` spare and the roles: D524 (4)), and a `vcall` callee's writes are kept out by the call rule.

The plan replaces the global disjointness by a per-kind statement: each instruction kind has a set of `Gp` indices
it may overwrite, supplied by the arch, and the checker forbids a live name in that set across it.

## 1. What an arch supplies

Generic over the arch (the user, 2026-12-12: argue over what an arch supplies, never per-arch counts).

```agda
-- the instruction kinds whose code may write registers outside its defined names
data Kind : Set where
  k-arith  : Kind   -- an internal SigOp run as an arith block (`instr-sigop`, internal)
  k-rsig   : Kind   -- a register SigOp (`instr-reg-op (r-sigop …)`)
  k-ext    : Kind   -- an external SigOp (`instr-sigop`, external: the convention's callee)
  k-alloc  : Kind   -- `instr-alloc-heap` (the routine or the inlined sequence)
  k-free   : Kind   -- `instr-free-heap`, `instr-free-chain`
  k-room   : Kind   -- a room check (at an entry, and before an allocation)
  k-callfn : Kind   -- `c-call-fn`: a Once function
  k-callc  : Kind   -- `instr-call-closure`

record RegClasses : Set where
  field
    gp      : ℕ                   -- the allocatable registers `Gp 0 … gp-1` (every register but the roles)
    clob    : Kind → ℕ → Bool     -- `clob κ i`: an instruction of kind κ may overwrite `Gp i`
```

The plumbing follows the existing pattern (2026-12-12, read from the tree): `clob` is a field of `RegOps` (the
arch's register record the compiler already threads as `ro`, which already carries an arch fact beyond SigOps,
`align-1`), so no module gains a parameter; `FrameSemantics` mirrors it as `fs-clob`, as it mirrors
`RegOps.inline` as `fs-rsig` and the count as `fs-gp`, and each arch's instantiation proves the two equal (as `kg`
does for the count). **Refined on reading the code (2026-12-12):**
- `Kind` holds only the kinds the FLAT machine runs as one step (`k-arith`, `k-rsig`, `k-ext`, `k-alloc`, `k-free`,
  `k-room`). A Once call and a closure call are the callee's own code, whose writes the flat machine already models;
  their rule stays the call rule (`Graph.cross`, `≥ k`) until step 6 (callee-saved) changes it.
- The checker keeps `cross` and gains `xcross : List (ℕ × Kind)`: the names live across an instruction with each of
  its kinds whose clobber set meets the allocatable registers (`any (clob κ) (upTo k)`), so an arch whose kinds
  clobber nothing allocatable gets an empty list and today's code.
- The room checks follow every boundary instruction (`RoomChecks.checks`: entries, labels, after calls), so nearly
  every live name crosses one: their scratch stays outside the allocatable registers (an interface role in effect),
  and `k-room`'s clobber set is empty over them.
- One batch, not two stages: `Kind` and `clob` in `SMCore` are low in the cone, and with today's values alone they
  change nothing, so they land with the flat machine clearing the bits, the checker's conjunct and the joints'
  `Kept`, checked as one whole cone; then each arch raises `gp-k` over its caller-saved registers. Each arch instantiates it in its target directory and proves, per
kind, that the physical code of an instruction of that kind keeps `areg (Gp i)` whenever `clob κ i ≡ false`. These
facts exist today as disjointness lemmas (`ArithFrame`'s `wr-…`, `RegSigop`'s spare, the room checks' code, the
convention's preserved set in `Once.Target.<arch>.ABI`); they become per-kind statements.

Phase 1 values (per class, not per arch): `k-callfn` and `k-callc` clobber every `Gp` (today's rule, as a case of
the general one); `k-ext` clobbers the convention's caller-saved class; `k-arith` its working registers; `k-rsig`
its spare; `k-room` its scratch; `k-alloc`/`k-free` what their routine writes.

**Where `clob` enters the arch side (read from the tree, 2026-12-12).** The per-arch proofs are already generic
over `RegRoles` (`FlatCore/RegRoles.agda`: `reg-of`, `gp-k`, `Realised (role-gp i) = i < gp-k`), and the facts
that today say "every allocatable register survives" are a handful of FlatCore joints, each over `Realised`:
`SigOpFrame.ar-role` (an arith block or register SigOp keeps every realised role but `Output`),
`ExternalMove.Saved` and `ExternalCaller.role-kept` (an external call: every realised role but `Output`/`Input1`
has a preserved copy), `PreservesCaller.pv-role`. With `clob` in `RegRoles` (beside `gp-k`, the arch's record),
each becomes "realised and not clobbered by the kind": `Realised ρ → Kept κ ρ → …` with `Kept κ (role-gp i) =
clob κ i ≡ false` and `⊤` for the fixed roles. Each arch then proves its joints for its own `clob`; the allocatable
set grows by raising `gp-k` and extending `reg-of`, and the facts for a new register are its kinds' code leaving it
alone, or its kind listing it in `clob`.

## 2. The abstract machine (`SMCore`)

A step of an instruction of kind κ clears the validity bit of every `Gp i` with `clob κ i` (`gp-ok`, the pattern of
the unused `clear-gp`). Reading a `Gp` whose bit is clear is what the relation must never need, so the checker's rule
below is exactly what keeps the names' relation. Everything else in `SMCore` stays. `SMCore` is low in the cone:
batch this with step 3's arch records and check the whole cone once (memory: batch low-cone edits).

## 3. The checker and the allocator

- `Alloc.Walk.atCall i out` becomes `atKind i out = [ (n , κ) | n ∈ out ∖ defI i, κ ∈ kinds i ]`: each name live
  across an instruction, with the instruction's kinds (an instruction whose emitted code holds a room check and an
  allocation has two). `Graph.cross : List (ℕ × Kind)`.
- The rule: `all (λ (n , κ) → k ≤ᵇ col n ∨ not (clob κ (col n))) cross` — a name in a register crosses only
  instructions that keep that register. Today's rule is the case `clob k-callfn = λ _ → true`.
- The allocator (unproved) colours over `0 … gp-1` with the clobber sets as precoloured interference: a name that
  crosses κ is never given a colour `c` with `clob κ c`. The fallback (a slot per name) is unchanged.
- `Check.Soundness` follows the walk as before; the new conjunct is local.

**Refinement (2026-12-12): every clobber set a prefix.** Each arch lists its allocatable registers caller-saved first,
then callee-saved (`reg-of (role-gp i)`). Then every kind's clobber set is a prefix `[0, p)` of the colours:
- an external call clobbers the caller-saved block `[0, c)` (the convention's preserved set is the rest);
- a Once call clobbers `[0, P)`, `P` the words passed in registers either way (`length as ⊔ length rs`, capped at
  `k`), once callees save what they write above their own `P` (step 6);
- a room check, an arith block (its budget registers are roles, not `Gp`s) and an allocation routine (a caller-saved
  scratch role, the user 2026-12-12) clobber nothing allocatable.
So `clob κ` is a number, the rule is `p ≤ col n` for each (name, bound) pair, `Graph.cross : List (ℕ × ℕ)`, and the
allocator forbids `upTo p`. Today's call rule is the case `p = k`. The arguments then sit in caller-saved registers,
as C passes them, and loop state across an external call takes a callee-saved one. Per arch, with today's roles:
x86-64 `rcx, rdx, rsi, r8–r11` then `rbx, rbp, r13, r14`; x86-32 `edx` then `edi, ebp`; riscv64 `a1, a2, a6, a7,
t1–t6` then `s3–s11`. (The step 6 spike, `wt-0166-spike6`, already uses this form: `Alloc.crossP`, `Check.checkG`.)

## 4. The step lemmas and `Emit.Names`

"The step writes only `d`'s location" becomes "`d`'s location and the `Gp` of `clob (kind i)`": the lemma that keeps
`Names` takes the checker's new conjunct for the names live across `i`. Each per-instruction lemma states the
registers its code writes; today it proves them as disjointness from the allocatable list.

**Where the work is (read from the tree, 2026-12-12, after D785).**
- *Stage 1, landed with no emitted change:* `Alloc.atSig`/`Walk.xcross`/`Graph.xcross`, the checker's conjunct
  `sigClob ≤ col n` (`Check.sigClob = 0`), `Soundness.Sound.cross-sig`, `Valid`'s `xcross-in` and `Good`'s third part
  (the fallback's slots above the block by `sig-le-k : sigClob ≤ k`).
- *The flat machine (step 3):* `SMCore.sigop-regs` (the buffer SigOps: arith blocks, external calls) also clears
  `gp-ok i` for `i < fs-sclob FS`; `setReg (r-sigop …)` (inline ops: their destination and the spare role) clears
  nothing. Today `gp-ok` passes `sigop-regs` definitionally; the lemmas that use that (`VCode.Emit.Op` and its
  consumers keeping `Names`) take `cross-sig` instead. `sigClob` becomes `RegOps.sig-clob ro`, threaded as `k` is
  (`allocV k cs f`), and each arch proves `fs-sclob ≡ sig-clob` as it proves the count (`kg`). **Landed: D787 (the
  bound), D788 (the clearing; `Inst.sclob`, `FunP.crossS`, `Op.Seps.kept`, the arch side's `compiled-sclob`).**
- *The arch (step 5):* `FlatCorrespondence.gp-eq` already relates a `Gp` only while its bit is set. So after a buffer
  SigOp only `Gp i` with `i ≥ sig-clob` must be kept, on x86-64 `[5, 9)` = `rbx, rbp, r13, r14`, today's set, whose
  keeping the arith frame and the external call already prove. The new obligations are the other kinds' code
  leaving the new registers (`rdx, r9, r10, rcx, rsi`) alone: moves and loads/stores write only their destination,
  the room checks and allocation sequences only `r11` (a role), a call clears every bit (`clear-gp`). Each is a
  disjointness of a concrete instruction list's writes from `reg-of (role-gp i)`, per arch. Worked out in §10.
- *The sizes:* x86-64 `gp-k` 4 → 9 (spike 2b's order), x86-32 and riscv64 by the same audit (riscv64's `a1, a2, a6,
  a7, t1–t6` and `s5–s11` unused today; x86-32 has `edx` only); `arch-gp`, `reg-for` and `RegRoles` change together.

## 5. Calls (G3's other half, and D4)

Two further costs the audit charges to G3, done after steps 1–4 and measured separately:

- **Arguments and results in registers.** A call passes its arguments and results through a memory area
  (`callArea`, `fromBuf`, D571) and every call takes a pointer to it. D524 (5)'s convention (first words in
  `Gp 0 …`, the rest in the area) becomes the emitted one; the call's argument names are precoloured.
- **Callee-saved registers between Once functions** (plan 0.166 D4): a function saves, at entry, the preserved
  registers its allocation uses and restores them at its returns; `clob k-callfn` is then the caller-saved class, so
  loop state crosses an algebra's call in a register. The saved words are in the callee's frame (`Emit.Frames`).

## 6. Interface roles

`Input1`/`Output` stay roles at a SigOp, a closure call and the allocation/free sequences (`get Input1 p`,
`put d`): today these move through them. Making them precoloured names (plan 0.166 D3) is a later step; it removes
the moves into and out of them (and riscv64's `mv a0 t0` before an external call, whose `Input1` is not the
convention's argument register).

## 7. Measurement and gates

Before step 2: the per-row counts of plan 0.166 step 1 (D774: frame-slot traffic 12–16% of instructions on the list
rows, 23–27% on the trees; register moves 11–19%), taken with an exact ptrace single-step count (perf sampling is
clamped on this machine). After each step: the same count, VCodeCorrect ×3, the corpus freeze with every changed
`.s` measured (plan 0.164), exit tests ×3; the decision entry records the totals.

## 8. Settled (the user, 2026-12-12, by GOAL.md)

GOAL.md "A functional interface, assembly performance": "A value lives in a register while the target has one free,
and in memory only when it does not; it is moved only when it must be, at a call or where control flow joins."

- The `k-alloc`/`k-free` routines use a scratch `Gp` from the caller-saved class instead of saving the argument
  register through their memory record (a value in memory while a register is free is what GOAL.md rules out).
- §5 (arguments and results in registers, callee-saved Once calls) comes before plan 0.159's next T4c rows
  (`list-map`, `ana`): every row pays it.

## 9. Arguments and results in registers (D777 put it first; D778)

Measured first (D777): 57% of frame-slot traffic is the call area. The spike (emitter only, every arch's exit tests
as the base) cut the `bench/cata` instructions per element by 24.3% (trees −29…−40%, lists −7…−20%), whole programs: the lists' share is mostly the shared build loop
(`list-drop`, −43 per element); above it list-sum and list-count were ≈ 0 and the trees gained −210…−350 (D788).

**The convention** (`VCode/Compile/Emit`, `inRegsN a = a ≤ᵇ k`): a call whose arguments fit in the `k` allocatable
registers passes them in `Gp 0 … a-1`; a return whose results fit returns them in `Gp 0 … r-1`. Each is decided by
its own count, which caller and callee agree on (the call's `length as` is the callee's `length params`, the call's
`length rs` the return's `length xs`: the proofs already carry both equalities). The moves are the jump's parallel
move (`pmSeq`, checked by `pmOK`, D648) over the pairs `(locOf a_j , lr j)` and `(lr j , locOf r_j)`; when the check
fails, through the buffer (`toBuf` then `Gp j ← slot j`; `slot j ← Gp j` then `fromBuf`). No name is live in a
register across the call (the call rule), so the target registers hold nothing the caller needs.

**Stage A (this step):** the caller still passes the area's address in `Input1` and every callee still keeps it in
its slot `B`, so a return through the area (results that do not fit) finds it, and the frames' invariant
(`Calls.Top.slot`) is unchanged. Cost: two instructions at each call and two at each entry, which the spike did not
pay (stage A measured −14.7% per element, the spike −24.3%; D778). **Stage B:** drop them where no return needs the
area. A callee saves the area's address when `retsF f`, the LARGEST of its returns' counts (a maximum over its code,
as `bufOf` is), does not fit; a caller passes it when its call's results (or arguments) do not fit. No checker
change: at a return through the area, `length xs ≤ retsF fn` (a placement fact, as `Sizes.code-buf`) so the callee
saved, and the step's `length (Susp.sres sp) ≡ length xs` says the caller passed. `Top.slot` becomes conditional:
slot `B` holds the area's address when the callee keeps it (`keepsA`) and the call's result count does not fit. A
callee never keeps an address its caller did not pass: every return of a called function returns the call's count
(`retF`, D606), so `retsF ≤ length rs` and a callee whose largest return does not fit is called with results that
do not fit (`Soundness.RetsBound.keeps-rs`, used by `Enter.keeps-call`). (An earlier plan made the return arity a
conjunct of `Defd`; it would have threaded a parameter through every `Joint*` module.)

**The proof, stage A.** One lemma module (`Emit.RegPass`) over `ParallelMove.mvSeq` (location-generic):
`namesToRegs-core` (after it `Gp j` holds `w_j`, every location but `Gp 0 … a-1`, the breaker `ls 0` and, on the
fallback, the buffer's first `a` slots kept; only the current frame written) and `regsToNames-core` (each name's
location holds its register's word: the names' chain, as `fromBuf-core` gives it). Then: `Emit.Return` (a register
case beside the area case; the caller's side reads `Gp j` after `c-ret`, which keeps the registers),
`Emit.Enter`/`ParamsIn` (the entry's parameters from `Gp j`), the call step (`SavedAt.at` over `callBack rs`), and the
instruction-form facts (`ImageFacts`, `StepImageFacts`, `Assemble`: every new instruction is a load or a store).

## 10. Growing the set (step 5 and the sizes; after D788)

D788 put the clearing in the flat machine and its consequence in the VCode proofs, with every block size 0. Growing
x86-64 to spike 2b's nine (`rdx r9 r10 | rcx rsi | rbx rbp r13 r14`, `sig-clob` 5, D785) leaves the generic layers
alone (`gp-eq` relates a `Gp` only while its bit is set; `Realised` follows `gp-k`) and moves every new obligation into
the arch's directories. Read from the tree (2026-12-13):

**A. Distinctness by decision, not enumeration (do first; it is what makes nine cheap).** Each arch's
`FlatCorrespondence` proves "a write to one role's register leaves every other realised role's" by listing role pairs
(`sets-role-x86.off`: 25 clauses for five fixed roles, four `Gp` cases times the fixed roles again; `keeps-r11-x86.kr`,
`reg-for-areg`, `sets-role-at`, `ExternalCall.saved` likewise list the `Gp` one by one). The reason is written there:
`Reg` has no decidable equality. With 14 realised roles the pairs grow quadratically. Instead, per arch, once:
- `regIx : Reg → ℕ` and `fromIx : ℕ → Maybe Reg` with `fromIx (regIx r) ≡ just r` (one `refl` clause per register; `fromIx n = head (drop n regs)`, since
  a catch-all clause breaks exact splitting),
  so `regIx` is injective and register equality is decided by `ℕ`'s;
- `write-miss : r′ ≢ r → readReg (writeReg rf r v) r′ ≡ readReg rf r′` LINEARLY, not by pairs (pairs would be 256
  clauses on x86-64, 441 on riscv64): the arch supplies `fromF : (Reg → Word) → RegFile` (its constructor applied to
  `f` at each register), `write-as : writeReg rf r v ≡ fromF (λ r′ → if regIx r ≡ᵇ regIx r′ then v else readReg rf r′)`
  (one clause per `r`, `refl`: the record update is the constructor by eta, and `≡ᵇ` on two literals reduces) and
  `read-from : readReg (fromF f) r ≡ f r` (one clause per `r`, `refl`); `write-miss` and `write-hit` are generic;
- the realised roles' registers as a list (`map (reg-of ∘ role-gp) (upTo gp-k) ++ fixed`), their distinctness and a
  scratch register's absence (`r11`, the inline spare `r8`) as COMPUTED facts (`AllPairs _≢_` / `∉` by `T`-evidence
  from a decision on the concrete list, `refl`-checked), from which `reg-of-inj` on realised roles follows.
Then `off`, `kr`, `sets-role-at` are each one generic clause, in `FlatCore` over a record the arch fills
(`RegFacts`: `regIx`, `write-miss`, `reg-of-inj`, the scratch list's absence), and the per-arch files lose their
enumerations (arch instantiates specifics; generic code over what it supplies).

**B. The two runs that write caller-saved registers state the block.**
- `SigOpFrame.ArithRun.ar-role` (every realised role but `Output` kept) gains the premise `¬ Clob ρ`,
  `Clob (role-gp i) = i < fs-sclob`: the arith block may write `rdx`, `r9` (today scratch, then `Gp 0`, `Gp 1`).
  `sigop-arith-corr₀` uses `ar-role` for `gp-eq` only at set bits, which after D788 are the `Gp i` with `fs-sclob ≤ i`.
- `ExternalCall.Saved` (each kept role a callee-saved register of the convention) gains the same premise: `Gp 5…8` are
  `rbx rbp r13 r14`, callee-saved under SysV.
Each arch's arith-block proof (`<arch>.ArithBlockValue`) and external-call proof then show only what they show today
for the roles above the block.

**C. What does not change.** Moves, loads, stores, `lea`, constants: one role written (`sets-role-at`, via A). Room
checks and allocation sequences: `r11` only (`keeps-r11`, via A; `r11` stays a role-less scratch, never allocatable).
Inline register SigOps: destination and the spare `r8` (stays outside the set, D785's spike 2 lesson). Once calls and
closure calls: `clear-gp`, the names live across in slots (`crossC`), as today.

**D. The sizes, together.** `Target.Arch.arch-gp`, `AbstractTo<arch>.reg-for`, `<arch>.RegRoles` (`reg-of`, `gp-k`),
`FrameInstantiation.fs-gp`, `ConcFlatSim`'s `gp-eq` premise, `RegSigop.reg-ops.sig-clob`; `Inst.sclob` stays `refl`.
**The audit (2026-12-13; per arch every `compiler/test` program compiled, writes counted per register, an
independent verifier each; `step5-audit` in the session scratchpad):**
- *x86-64:* D785 holds on today's compiler (`rcx`, `rsi`, `r10` never written; `rdx`, `r9` only inside arith blocks;
  `r8` the arith block's and the inline spare, `r11` the room checks', both stay roles). Order spike 2b's, as measured:
  `rdx r9 r10 | rcx rsi | rbx rbp r13 r14`, `gp-k` 9, `sig-clob` 5. With one bound, the arith frame's existing
  `sub-rbx/rbp/r13/r14` cover `Gp 5…8`; nothing new for `rcx`/`rsi`.
- *x86-32:* nothing to add. Of eight registers five are roles and two `Gp` (`edi ebp`); `edx` is the scratch of
  every room check, the inline SigOps' spare and the external call's answer register. `gp-k` 2, `sig-clob` 0; only A
  (the enumerations go) and B's premise (vacuous at 0) touch it.
- *riscv64:* the model has 21 registers (no `gp tp s5–s11 t5 t6`). Free: `a5 a2 a6 a7 t4` and `fp` (callee-saved,
  modelled, never emitted); `a3 a4` only inside arith blocks, `a1` only the external call's move; `t1 t2 t3` are the
  room checks', closure call's and inline spares' scratch (roles). Order `a3 a4 a5 | a1 a2 a6 a7 t4 | s3 s4 fp`,
  `gp-k` 2 → 11, `sig-clob` 8 (arith blocks write `[0, 3)`, external calls `[0, 8)`; one bound, so 8).
  `s5–s11` need the model grown (PhysReg, Semantics, `AgreeCCC`, `ABIMachine.toPhys`): later, cheap after A.
- *Later, not now:* a per-kind bound (arith 3 beside external 5/8) would let names cross an arith block in the
  caller-saved registers the block keeps; one bound is today's form (D787).

**E. Tests.** A program whose loop keeps more names live than the old set held, with an arith SigOp and an external
call inside the loop (names across both); every `bench/cata` row's exit code against the base (D785: the exit tests
alone missed spike 2's breakage).

**Parallel work.** A is one generic module plus three arch instances; B and D are per arch. After A's generic record
is fixed (one person), the three arches are independent: each its own target directory, checked through the shared
Agda slots (at most two at once).
