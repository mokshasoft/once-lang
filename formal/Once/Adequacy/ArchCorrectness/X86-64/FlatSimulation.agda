-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-64.FlatSimulation
--
-- Plan 0.32 Phase D, Stage 2: the abstract↔x86 plus-simulation over the
-- flat machine. `CompiledCorr hv prog fs s` relates a FlatState `fs` (flat
-- pc/fuel machine, typed StoredValues) to an x86 `State s` running the
-- compiled program `compile-trace prog`, where:
--   * the DATA agrees (registers under enc-sv, heap under enc-hl, flags,
--     halt) — exactly the FlatCorrespondence.FlatCorr data fields, and
--   * the CONTROL agrees up to the block offset: x86.pc = blk-off prog
--     (fpc fs)  (one flat instruction ↦ a contiguous x86 BLOCK; NOT 1-to-1
--     lockstep — see [[feedback-injectivity-not-lockstep]]).
--
-- The jump correspondence rides `FlatComposition.find-label-corr`. The
-- per-instruction DATA effects ride the FlatCorrespondence `sim-*` lemmas.
-- This module composes them under fuel.
--
-- ROADMAP (this file, in progress):
--   [x] CompiledCorr relation (data ⊕ block-offset pc)
--   [ ] block-step: one flat step ↔ `exec (blk-len i)` of its x86 block,
--       preserving CompiledCorr (uses sim-* for data, find-label-corr for
--       jumps, blk-off for the pc advance). Needs the per-x86-instr
--       "execInstr reduces to the sim-* post-state" facts (the deferred
--       (B) obligations).
--   [ ] fuel induction: exec-flat fuel prog fs ↔ exec (bound) (compile-
--       trace prog) s, lifting block-step; fuel bound = Σ blk-len.
--   [ ] wire into Correct.agda (retires compile-ir).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word; frame-base; shift-frame; shift-base; slot-addr; slot-addr-linear)
open import Once.CCC.Target.X86-64.Syntax using (slot-size)
open import Once.Type using (fits-int)
open import Data.Nat using (ℕ; _+_; _∸_; _*_; _≡ᵇ_; _<_; _≤_; s≤s; z≤n)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Name using (CanonicalName)

-- `fmt-eq`'s type names a format, so this import must precede the header.
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Spec.Float.Decimal using (Decimal)
open import Once.Float.Word using (round)
open import Data.Integer.Base using (ℤ)
import Once.Spec.Word as OnceWord
module IntW = OnceWord.Width 64
  using (fromℤ)
import Data.Nat as ℕ

module Once.Adequacy.ArchCorrectness.X86-64.FlatSimulation
  -- D089's definition identity, threaded only so `CompiledCorrespondence` can
  -- state `bs-lea-slot`'s `RunAt` premise (2026-08-16).
  (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : frame-word FS ≡ slot-size)
  -- …and the same kind of pinning for the FLOAT FORMAT (plan 0.73, D113).
  -- The emitter writes `round binary64` into the immediate; the abstract machine
  -- materialises a float literal at `float-format FS`. For those to be the
  -- same number, THIS `FS` has to be this arch's — and with `FS` abstract
  -- here, that is not derivable, it is a premise. Discharged by `refl` at
  -- instantiation, exactly as `word-eq` is.
  (fmt-eq : FrameSemantics.float-format FS ≡ binary64)
  where

open import Once.CCC.Machine.SMCore
open AllocState using (frame-slots; current-frame; saved-frames; next-heap-ref)
open LocState using (stackMem; halted; regs; heapMem)
open import Once.CCC.Machine.Locations using (Slot; AtDynamic; AtStack)
open import Once.Memory.HeapAddress using (module HeapLocation; module HeapRef; sucHL; offsetHL; heap-loc; mkHeapRef)
open ExecFinal {FS} using (in-block?; live-size)
open AllocState using (block-size)
open HeapLocation using (heap-ref)
open HeapRef using (ref-id)
open import Data.Unit.Base using (tt)
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (falloc; fret; flink; floc; fpc; fclosure)
open import Once.CCC.Machine.FlatStoreWF FS using (sv-below; svm-below)
import Once.CCC.Target.X86-64.Semantics as X
open X using (mkstate; execInstr; mkflags; _<ᵇ_; writeMem; updateFlags)
  renaming (readReg to xreadReg; writeReg to xwriteReg)
open X.State using (memory; flags; pc) renaming (regs to xregs; halted to xhalted)
open import Once.CCC.Target.X86-64.Syntax
  using (Program; reg; imm; mem; push; pop; mov; add; sub; cmp; label; jmp; je; jne; test; lea; rip+label; rip+sym; sbb; base; base+disp; slots; slot-size; ret; call; call-l; call-sym; ja-sym; jae-sym; local-2; je-fwd3; local-3; setcc; movzb; cc-e)
open import Once.Target.X86-64.PhysReg using (Reg; rsp; rax; rdi; r12; r15; r11; r14; gp-order)
import Once.Target.GpOrder
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe
open import Data.Bool.Properties using (not-involutive)
open import Once.CCC.Target.X86-64.RegSigop using (ccOf)
open import Once.Arith.CmpOp using (c-eq; c-ne; c-lt; c-ge; c-gt; c-le)
import Once.Arith.Machine.CmpFlags
import Once.Spec.Numerics
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; not; T)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ)
open import Once.Target.SymbolFresh using (host-exhausted-symbol; alloc-record-symbol)
import Once.Arith.Backend.X86-64.RunTrace as RTx
import Data.Nat
open import Data.List using (_∷_; []; _++_; drop; length)
open import Relation.Binary.PropositionalEquality.Core using (refl)

import Once.Adequacy.ArchCorrectness.X86-64.FlatCorrespondence as FC
import Once.Adequacy.ArchCorrectness.X86-64.RegFacts as XF
import Once.CCC.Machine.ZeroFlag
open Once.CCC.Machine.ZeroFlag using (zk)
module C = FC FS word-eq   -- HeapView / enc-sv / FlatCorr data fields
  using (keeps-r11-x86; sets-2roles-x86; sets-mem-x86; sets-role-x86; sets-role-at; reg-for-areg; module FlatCorrespondence)
open C using ()
open C.FlatCorrespondence using (HeapView)
open C.FlatCorrespondence.HeapView using (HDom; haddr)
open import Once.CCC.Label using (Label; once; thunk; callee; e-thunk; e-fn)
-- Plan 0.65 G1c step 2: the register-poke sims take any post-state `SetsRole`
-- describes; `C.sets-role-x86` is x86-64 exhibiting the one it builds.
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
  using (role-sp; role-clos; role-heap; role-out; role-in1; role-of; role-gp; role-hd)
open import Once.Adequacy.ArchCorrectness.X86-64.FlatComposition FS
  using (module FlatComposition)
open FlatComposition using (blk-off; blk-len; fetch-block-head; blk-off-suc; find-label-corr; fetch-block-2nd; find-thunk-corr; fetch-block-3rd; fetch-block-nth)
open import Once.Adequacy.ArchCorrectness.X86-64.StepLemmas using (low-set; fetch-exec; exec-cmp; exec-1; step-mov-rr; step-mov-ri; step-label; step-jmp; step-mov-rm; step-mov-mr; step-add-ri; step-sub-ri; step-sbb-rr; nz-val; step-cmp-ri; step-cmp-mi; step-je-taken; step-jne-taken; step-jne-not; step-test-rr; step-je-not; step-lea; step-lea-label; step-ret; step-call; step-call-l; step-cmp-rr; step-cmp-rm; step-push; step-pop; step-ja-not; step-jae-not; find-local-2-past-lower; step-jbe2-taken; step-jbe2-not; step-local-2; step-je3-taken; step-je3-not; step-local-3; find-local-3-past-push)
open import Once.CCC.Target.X86-64.AbstractToX86 using (compile-trace; compile-abstract; slot-to-disp; place-of; heap-code; stack-code; lower-code; room-code; top-room; push-room; reg-for; recOf; nextCode; head-reg-word; linkCode)
open import Data.List.Properties using (++-assoc)
import Data.List
open import Data.Empty using (⊥)
open import Data.Nat using (zero; suc)
import Data.Nat.Properties
open import Data.Nat.Properties using (+-assoc; +-identityʳ; +-comm; +-monoʳ-<; *-monoˡ-<; <⇒≢; <-≤-trans; ≤-trans; m∸n+n≡m; m<m+n; ≤-refl; ≤-<-trans; m≤n+m; +-monoʳ-≤; *-distribʳ-+; m+n≤o⇒m≤o∸n; m⊓n≤m; m⊓n≤n; ⊓-glb; m∸n≤m; +-suc; +-identityˡ)
open import Data.Empty using (⊥-elim)
import Data.Empty
open import Data.Nat using (_⊓_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; cong₂; subst; subst₂)
open MemOps {FS} using (writeLoc; writeLocToHeap; readLoc)
open import Once.Type using (fits-float)

------------------------------------------------------------------------
-- The compiled correspondence = the DATA correspondence (FlatCorr, now
-- pc-free) ⊕ the block-offset pc relation. block-step gets the data from
-- the sim-* lemmas (which produce FlatCorr) and the pc from blk-off-suc /
-- find-label-corr — cleanly separated. (Plan 0.34: no zf-eq.)
------------------------------------------------------------------------
-- THE COMPILED CORRESPONDENCE — NOW THE CORE'S (plan 0.65 G2, item 4's first
-- slice). x86-64's record and riscv64's were structurally identical, differing
-- only in the state type, so it moved to `FlatCore.CompiledCorrespondence` and
-- both arches instantiate it. The field comments (why `pc-off`/`ret-eq`/
-- `code-eq` live here rather than in `FlatCorr` — D093, D096) moved with it.
open import Once.Adequacy.ArchCorrectness.X86-64.RegRoles using (x86-64-roles)
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Once.CCC.Codegen.RoomChecks using (r0)
xrreg : X.State → Reg → ℕ
xrreg s r = X.readReg (X.State.regs s) r

-- WHERE AN UNSPILLED RETURN LIVES ON x86-64: exactly where a spilled one does.
-- `call` PUSHES the return address, so the head row of `RetAddrs` in the
-- call/marker window is the same memory claim as every other row — which is
-- what makes this arch's three structural proofs a two-clause adapter rather
-- than an argument. RISC-V is where the two rows differ.
x86-64-link-claim : X.State → ℕ → ℕ → Set
x86-64-link-claim s a v = X.State.memory s a ≡ just v

import Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence
module CompiledCorrespondence = Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence
       o FS slot-size word-eq Reg x86-64-roles X.State xrreg X.State.memory X.State.halted X.heap-base
       x86-64-link-claim
       X.State.pc Program compile-trace X.find-label blk-off blk-len X.exec
       X.W.modulus
  using (chain-compiled; dead-compiled; bit-compiled; condM; opndM; CondW; BlockStep; BlockStepAt; BlockSteps; RSigopStep; RSigopZf; MoveZf; StoreZf; CondF; CompiledCorr; store-guard; module CompiledCorr)
open CompiledCorrespondence
open CompiledCorrespondence.CompiledCorr using (dataCorr; ret-eq; code-eq; pc-off)

------------------------------------------------------------------------
-- (B) execInstr-reduces facts. For each x86 instruction the codegen
-- emits, `execInstr` reduces to the exact post-state the FlatCorrespondence
-- `sim-*` lemmas assume. The PURE ones (register/imm/arith/cmp) are stated
-- standalone here; the memory ones (loads/stores) depend on the heap
-- correspondence and are discharged inside block-step.
------------------------------------------------------------------------
-- mov (reg dst) (reg src): rax↔rdi register shuffles (mov-to-output, …).
b-mov-reg-reg : ∀ (prog : Program) (s : X.State) (dst src : Reg)
  → execInstr prog s (mov (reg dst) (reg src))
    ≡ just (mkstate (xwriteReg (xregs s) dst (xreadReg (xregs s) src))
                    (memory s) (flags s) (pc s + 1) (xhalted s))
b-mov-reg-reg prog s dst src = refl

-- mov (reg dst) (imm n): tag/reg-op immediate loads (load-tag-lit, …).
-- PLAN 0.70 PHASE D: the machine NORMS an immediate (an immediate field holds a
-- machine word), so this readout says so. Consumers convert with `WL.norm-id` /
-- `WL.norm-0` where they know the immediate fits.
b-mov-reg-imm : ∀ (prog : Program) (s : X.State) (dst : Reg) (n : ℕ)
  → execInstr prog s (mov (reg dst) (imm n))
    ≡ just (mkstate (xwriteReg (xregs s) dst (X.W.norm n))
                    (memory s) (flags s) (pc s + 1) (xhalted s))
b-mov-reg-imm prog s dst n = refl

-- cmp (reg dst) (imm n): the control test (c-test-scratch). Like the flat
-- test, it SETS zf (= the dst≟n result) — so it preserves zf-eq, unlike
-- the arithmetic ops below.
b-cmp-reg-imm : ∀ (prog : Program) (s : X.State) (dst : Reg) (n : ℕ)
  → execInstr prog s (cmp (reg dst) (imm n))
    ≡ just (mkstate (xregs s) (memory s)
                    (mkflags (xreadReg (xregs s) dst ≡ᵇ X.W.norm n) (xreadReg (xregs s) dst <ᵇ X.W.norm n) (xreadReg (xregs s) dst X.W.<ˢ X.W.norm n))
                    (pc s + 1) (xhalted s))
b-cmp-reg-imm prog s dst n = refl

------------------------------------------------------------------------
-- block-step (Plan 0.32 Stage 2): one flat step ↔ X.exec (blk-len i) of
-- its compiled block, preserving CompiledCorr. Result type abbreviation:
------------------------------------------------------------------------
-- A step may EXTEND the heap view (only `instr-alloc-heap` does); `BlockStep`
-- is the same-view case, `BlockStepAt hv hv'` the general one.
-- (`BlockStepAt`/`BlockStep` moved to FlatCore.CompiledCorrespondence:
--  identical on both arches but for the state type and which `exec`.)

-- THE RETURN PICTURE IS UNTOUCHED (D093). The generic helpers below are
-- polymorphic in the instruction, so `falloc (flat-exec-instr i prog fs)` does
-- not reduce and they cannot see that a straight-line step moves neither the
-- frame stack nor the ghost return stack. Stated once as a pair of equations
-- the caller discharges with `refl refl` (`i` is concrete there) — the same
-- shape as the `fpc-eq` premise beside it, and the same reason.
-- (Third component added 2026-08-16: `RetAddrs` now selects its head row by
-- `flink`, so "the return picture is untouched" includes the link marker. Every
-- straight-line instruction discharges it `refl` — `flinkView` says so, and
-- these call sites are where that pays out.)
RetSame : AbstractTrace → FlatState → AbstractInstr → Set
RetSame prog fs i =
  (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr i prog fs)) ≡ C.FlatCorrespondence.frames-of (falloc fs))
  × (AllocState.marks (falloc (flat-exec-instr i prog fs)) ≡ AllocState.marks (falloc fs))
  × (fret (flat-exec-instr i prog fs) ≡ fret fs)
  × (flink (flat-exec-instr i prog fs) ≡ flink fs)

-- …and its use: carry the pre-state's component across such a step. `mem` is
-- explicit because the helpers that WRITE memory (the stores) need it at their
-- own post-memory, with a separation argument rather than this.
ret-same : ∀ (prog : AbstractTrace) (fs : FlatState) (i : AbstractInstr)
             (mem : X.Memory) {LK : ℕ → ℕ → Set} (rs : RetSame prog fs i)
         → C.FlatCorrespondence.RetAddrs (blk-off prog) mem LK (flink fs) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
         → C.FlatCorrespondence.RetAddrs (blk-off prog) mem LK (flink (flat-exec-instr i prog fs))
                      (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr i prog fs))) (AllocState.marks (falloc (flat-exec-instr i prog fs)))
                      (fret (flat-exec-instr i prog fs))
ret-same prog fs i _ (fr-eq , mk-eq , rt-eq , fl-eq) r
  rewrite fr-eq | mk-eq | rt-eq | fl-eq = r

-- B1.7b (D458): a slot step is the plain step once its slot is in the frame
-- (`slot-go`); the return addresses and the data move along that equation
ret-at : ∀ {prog} {fs₁ fs₂ : FlatState} {mem LK} → fs₁ ≡ fs₂
       → C.FlatCorrespondence.RetAddrs (blk-off prog) mem LK (flink fs₂) (C.FlatCorrespondence.frames-of (falloc fs₂)) (AllocState.marks (falloc fs₂)) (fret fs₂)
       → C.FlatCorrespondence.RetAddrs (blk-off prog) mem LK (flink fs₁) (C.FlatCorrespondence.frames-of (falloc fs₁)) (AllocState.marks (falloc fs₁)) (fret fs₁)
ret-at refl r = r

corr-at : ∀ {hv} {fs₁ fs₂ : FlatState} {s′} → fs₁ ≡ fs₂ → C.FlatCorrespondence.FlatCorr hv fs₂ s′ → C.FlatCorrespondence.FlatCorr hv fs₁ s′
corr-at refl c = c

-- A HEAP STORE MISSES THEM TOO, and more easily: a live heap cell is below the
-- frontier (`dom-below`), the frontier is below the high-water mark
-- (`front-lo`), and every live frame's base is at or above that mark — so the
-- whole heap is under every return cell. This is the layout separation the
-- correspondence already carries, read at a new address.
ret-heap-store : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s : X.State)
                   (a : ℕ) (v : X.Word)
               → CompiledCorr hv prog fs s
               → a < C.FlatCorrespondence.HeapView.lo hv
               → C.FlatCorrespondence.RetAddrs (blk-off prog) (writeMem (X.State.memory s) a v)
                            (λ ad w → writeMem (X.State.memory s) a v ad ≡ just w)
                            (flink fs) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
ret-heap-store {hv} prog fs s a v cc a<lo =
  C.FlatCorrespondence.ret-agree-above (blk-off prog) (X.State.memory s) (writeMem (X.State.memory s) a v)
    (x86-64-link-claim s) (λ ad w → writeMem (X.State.memory s) a v ad ≡ just w)
    (flink fs)
    (stackMem (floc fs)) (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
    (λ c le → C.FlatCorrespondence.read-write-miss (X.State.memory s) a v c (λ eq → <⇒≢ (<-≤-trans a<lo le) (sym eq)))
    -- THE HEAD ROW TRAVELS BY THE SAME MISS, because on x86-64 it IS the memory
    -- claim (`call` pushed the return address). This is the two-line adapter the
    -- plan promised, and it is why the ~21 call sites did not move.
    (λ c w le p → trans (C.FlatCorrespondence.read-write-miss (X.State.memory s) a v c
                           (λ eq → <⇒≢ (<-≤-trans a<lo le) (sym eq))) p)
    (C.FlatCorrespondence.FlatCorr.stack-eq (dataCorr cc)) (ret-eq cc)

-- A STACK STORE MISSES EVERY PENDING RETURN (D093). The write is inside this
-- frame's window (`slot < frame-slots`, the emitted-code discipline), and the
-- head's return cell is the window END — one slot above the last slot it can
-- reach. Everything older is above that end by the floor thread. This is the
-- D086 gap doing its job.
ret-slot-store : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s : X.State)
                   (slot : Slot) (v : X.Word)
               → CompiledCorr hv prog fs s
               → slot < frame-slots (falloc fs)
               → C.FlatCorrespondence.RetAddrs (blk-off prog)
                   (writeMem (X.State.memory s) (X.readReg (xregs s) rsp + slot-to-disp slot) v)
                   (λ ad w → writeMem (X.State.memory s)
                               (X.readReg (xregs s) rsp + slot-to-disp slot) v ad ≡ just w)
                   (flink fs) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
ret-slot-store {hv} prog fs s slot v cc slot<b =
  C.FlatCorrespondence.ret-write-in-frame (blk-off prog) (X.State.memory s)
    (x86-64-link-claim s)
    (λ ad w → writeMem (X.State.memory s)
                (X.readReg (xregs s) rsp + slot-to-disp slot) v ad ≡ just w)
    (flink fs) (stackMem (floc fs))
    (X.readReg (xregs s) rsp + slot-to-disp slot) v (C.FlatCorrespondence.HeapView.lo hv)
    (current-frame (falloc fs)) (frame-slots (falloc fs))
    (saved-frames (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
    w<end
    -- the same adapter as `ret-heap-store`'s, at this write's own miss
    (λ c w lt p → trans (C.FlatCorrespondence.read-write-miss (X.State.memory s)
                           (X.readReg (xregs s) rsp + slot-to-disp slot) v c
                           (λ eq → <⇒≢ lt (sym eq))) p)
    (C.FlatCorrespondence.FlatCorr.stack-eq (dataCorr cc)) (ret-eq cc)
  where
    w<end : X.readReg (xregs s) rsp + slot-to-disp slot
          < frame-base FS (current-frame (falloc fs)) + slots (frame-slots (falloc fs))
    w<end rewrite C.FlatCorrespondence.FlatCorr.sp-eq (dataCorr cc) =
      +-monoʳ-< (frame-base FS (current-frame (falloc fs))) (*-monoˡ-< slot-size slot<b)

-- D527: what the compiler's register for an abstract one holds (its role's)
reg-at : ∀ {hv : HeapView} {fs : FlatState} {s : X.State} → C.FlatCorrespondence.FlatCorr hv fs s
       → ∀ r → {C.FlatCorrespondence.ValidReg (regs (floc fs)) r} → xreadReg (xregs s) (reg-for r) ≡ C.FlatCorrespondence.enc-sv hv (readReg (regs (floc fs)) r)
reg-at dc Output {v} = C.FlatCorrespondence.FlatCorr.out-eq dc v
reg-at dc Input1 {v} = C.FlatCorrespondence.FlatCorr.in1-eq dc v
reg-at {s = s} dc (Gp i) {v} = trans (cong (xreadReg (xregs s)) (C.reg-for-areg (Gp i))) (C.FlatCorrespondence.reg-eq dc (Gp i) {v})

-- Generic single-`mov reg,reg` block-step: any straight-line instruction
-- whose x86 block is one `mov (reg dst) (reg src)`. The caller supplies the
-- compile-abstract shape (refl) + the DATA correspondence (a sim-* lemma).
-- Assembly: fetch-block-head + step-mov-rr + exec-1 (x86), then pc via
-- pc-off + blk-off-suc. No flags (Plan 0.34).
block-step-mov-rr : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s : X.State)
    (i : AbstractInstr) (dst src : Reg)
  → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just i
  → compile-abstract i ≡ mov (reg dst) (reg src) ∷ []
  → fpc (flat-exec-instr i prog fs) ≡ suc (fpc fs)         -- i is straight-line
  → RetSame prog fs i                                      -- …and moves no frame
  → C.FlatCorrespondence.FlatCorr hv (flat-exec-instr i prog fs)
               (record s { regs = xwriteReg (xregs s) dst (xreadReg (xregs s) src) ; pc = pc s + 1 })
  → BlockStep hv prog fs s i
block-step-mov-rr {hv} prog fs s i dst src cc h-flat ft ca fpc-eq rsame dataPost =
  post , exec-eq-len , record { dataCorr = dataPost ; pc-off = pco'
                             ; ret-eq = ret-same prog fs i (memory s) rsame (ret-eq cc)
                             ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h-flat
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg dst) (reg src))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (trans (fetch-block-head prog (fpc fs) i ft)
                             (cong (λ b → X.fetch (b ++ compile-trace (drop (suc (fpc fs)) prog)) 0) ca))
    post : X.State
    post = record s { regs = xwriteReg (xregs s) dst (xreadReg (xregs s) src) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-rr {compile-trace prog} {s} {dst} {src} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    exec-eq-len : X.exec (blk-len i) (compile-trace prog) s ≡ just post
    exec-eq-len = trans (cong (λ m → X.exec m (compile-trace prog) s) (cong length ca)) exec-eq
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr i prog fs))
    pco' rewrite fpc-eq =
      trans (cong (_+ 1) po)
            (trans (sym (cong (blk-off prog (fpc fs) +_) (cong length ca)))
                   (sym (blk-off-suc prog (fpc fs) i ft)))

-- D527: a register's value into another — `mov dst, src`.
block-step-load-reg : ∀ {hv : HeapView} prog fs s r′ r → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-reg r′) r) → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-reg r′) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-reg r′) r)
block-step-load-reg {hv} prog fs s r′ r cc h ft rr ok =
  block-step-mov-rr prog fs s (instr-load (s-reg r′) r) (reg-for r) (reg-for r′) cc h ft refl refl (refl , refl , refl , refl)
    (C.FlatCorrespondence.sim-load-reg r′ r fs s _ (dataCorr cc) ok (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-reg r′) r (floc fs) ok}) (λ ok′ → reg-at (dataCorr cc) r′ {C.FlatCorrespondence.mv-src-valid rr r′ r (floc fs) ok ok′}))


-- (plan 0.159) the zero flag is register `r`'s zero test
ZeroFlag : X.State → Reg → Set
ZeroFlag s r = X.Flags.zf (flags s) ≡ (xreadReg (xregs s) r ≡ᵇ 0)

-- …which a store keeps: its code is one `mov` to memory, which writes no flag and no register
block-step-store-zf : CompiledCorrespondence.StoreZf ZeroFlag
block-step-store-zf prog fs s r p g cc h ft s′ ex zf = go p ft ex
  where
    areg′ = Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles
    just-inj′ : ∀ {x y : X.State} → just x ≡ just y → x ≡ y
    just-inj′ refl = refl
    hs = trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h

    fin : ∀ m → X.fetch (compile-trace prog) (pc s) ≡ just (mov (mem m) (reg (reg-for r))) → X.exec 1 (compile-trace prog) s ≡ just s′
        → ZeroFlag s′ (areg′ (Gp g))
    fin m fx e = subst (λ q → ZeroFlag q (areg′ (Gp g)))
                   (just-inj′ (trans (sym (exec-1 {compile-trace prog} {0} {s} {_} hs (step-mov-mr {compile-trace prog} {s} {m} {reg-for r} fx) hs)) e)) zf

    hd : ∀ q → fetch prog (fpc fs) ≡ just (instr-store r q) → X.fetch (compile-trace prog) (pc s) ≡ just (mov (place-of q) (reg (reg-for r)))
    hd q f = trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-store r q) f)

    -- D818: the head word is `%r14`: the store is a move to it, which writes no flag and no allocatable register
    apart : areg′ (Gp g) ≡ r14 → ⊥
    apart e = by (Once.Target.GpOrder.cover gp-order g)
      where
        by : Σ ℕ (λ j → Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.Realised x86-64-roles (role-gp j) × (areg′ (Gp g) ≡ areg′ (Gp j))) → ⊥
        by (j , re , e′) = no (XF.O.reg-of-inj (role-gp j) role-hd re tt (trans (sym e′) e))
          where no : role-gp j ≡ role-hd → ⊥
                no ()
    hdz : X.fetch (compile-trace prog) (pc s) ≡ just (mov (reg r14) (reg (reg-for r))) → X.exec 1 (compile-trace prog) s ≡ just s′
        → ZeroFlag s′ (areg′ (Gp g))
    hdz fx e = subst (λ q → ZeroFlag q (areg′ (Gp g)))
                 (just-inj′ (trans (sym (exec-1 {compile-trace prog} {0} {s} {_} hs (step-mov-rr {compile-trace prog} {s} {r14} {reg-for r} fx) hs)) e))
                 (trans zf (cong (_≡ᵇ 0) (sym (XF.F.write-miss (xregs s) r14 (areg′ (Gp g)) _ apart))))
    rc : ∀ k b → X.fetch (compile-trace prog) (pc s) ≡ just (mov (recOf b k) (reg (reg-for r))) → X.exec 1 (compile-trace prog) s ≡ just s′
       → ZeroFlag s′ (areg′ (Gp g))
    rc k true  fx e = hdz fx e
    rc k false fx e = fin (rip+sym alloc-record-symbol (slot-to-disp k)) fx e
    go : ∀ q → fetch prog (fpc fs) ≡ just (instr-store r q) → X.exec 1 (compile-trace prog) s ≡ just s′ → ZeroFlag s′ (areg′ (Gp g))
    go (p-slot k)  f e = fin (base+disp rsp (slot-to-disp k)) (hd (p-slot k) f) e
    go (p-at a k)  f e = fin (base+disp (reg-for a) (slot-to-disp k)) (hd (p-at a k) f) e
    go (p-rec k)   f e = rc k _ (hd (p-rec k) f) e

-- …which a move to another register keeps: `mov` writes no flag
block-step-load-reg-zf : CompiledCorrespondence.MoveZf ZeroFlag
block-step-load-reg-zf prog fs s a d g (zk .a .d .g ne) cc h ft rr ok gi s′ ex zf =
  subst (λ q → ZeroFlag q (areg′ (Gp g))) (just-inj′ (trans (sym run) ex))
    (trans zf (cong (_≡ᵇ 0) (sym (XF.F.write-miss (xregs s) (reg-for d) (areg′ (Gp g)) _ apart))))
  where
    areg′ = Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles
    just-inj′ : ∀ {x y : X.State} → just x ≡ just y → x ≡ y
    just-inj′ refl = refl
    hs = trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h
    run : X.exec (blk-len (instr-load (s-reg a) d)) (compile-trace prog) s
        ≡ just (record s { regs = xwriteReg (xregs s) (reg-for d) (xreadReg (xregs s) (reg-for a)) ; pc = pc s + 1 })
    run = exec-1 {compile-trace prog} {0} {s} {_} hs
            (step-mov-rr {compile-trace prog} {s} {reg-for d} {reg-for a}
               (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-load (s-reg a) d) ft))) hs
    apart : areg′ (Gp g) ≡ reg-for d → ⊥
    apart e = role-apart d ne (XF.O.reg-of-inj (role-of (Gp g)) (role-of d) (rr (Gp g) gi)
                                (C.FlatCorrespondence.load-dst rr (s-reg a) d (floc fs) ok) (trans e (C.reg-for-areg d)))
      where
        role-apart : ∀ d → Once.CCC.Machine.ZeroFlag.isGp g d ≡ false → role-of (Gp g) ≡ role-of d → ⊥
        role-apart (Gp .g) n refl = t≢f (trans (sym (self g)) n)
          where
            t≢f : true ≡ false → ⊥
            t≢f ()
            self : ∀ k → (k ≡ᵇ k) ≡ true
            self ℕ.zero    = refl
            self (ℕ.suc k) = self k
        role-apart Input1 n ()
        role-apart Output n ()

-- Generic single-`mov reg,imm` block-step (load-tag-lit, reg-op imm loads).
block-step-mov-ri : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s : X.State)
    (i : AbstractInstr) (dst : Reg) (n : ℕ)
  → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just i
  → compile-abstract i ≡ mov (reg dst) (imm n) ∷ []
  -- PLAN 0.70 PHASE D — THE IMMEDIATE FITS IN A MACHINE WORD. The machine norms
  -- an immediate (an immediate field IS a word), so reading the post-state back
  -- as a bare `n` needs `n` in range. This is the `lit-word : Carrier → Word`
  -- seam made visible: the model used to admit a register holding a value no
  -- register can hold. Callers with a literal immediate discharge it by
  -- computation; `instr-load-const` is where it becomes a real obligation.
  → n < X.W.modulus
  → fpc (flat-exec-instr i prog fs) ≡ suc (fpc fs)
  → RetSame prog fs i                                      -- …and moves no frame
  → C.FlatCorrespondence.FlatCorr hv (flat-exec-instr i prog fs)
               (record s { regs = xwriteReg (xregs s) dst n ; pc = pc s + 1 })
  → BlockStep hv prog fs s i
block-step-mov-ri {hv} prog fs s i dst n cc h-flat ft ca fits fpc-eq rsame dataPost =
  post , exec-eq-len , record { dataCorr = dataPost ; pc-off = pco'
                             ; ret-eq = ret-same prog fs i (memory s) rsame (ret-eq cc)
                             ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h-flat
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg dst) (imm n))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (trans (fetch-block-head prog (fpc fs) i ft)
                             (cong (λ b → X.fetch (b ++ compile-trace (drop (suc (fpc fs)) prog)) 0) ca))
    post : X.State
    post = record s { regs = xwriteReg (xregs s) dst n ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = subst (λ w → X.step-not-halted (compile-trace prog) s
                       ≡ just (record s { regs = xwriteReg (xregs s) dst w ; pc = pc s + 1 }))
                (X.WL.norm-id fits)
                (step-mov-ri {compile-trace prog} {s} {dst} {n} fetch-x86)
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    exec-eq-len : X.exec (blk-len i) (compile-trace prog) s ≡ just post
    exec-eq-len = trans (cong (λ m → X.exec m (compile-trace prog) s) (cong length ca)) exec-eq
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr i prog fs))
    pco' rewrite fpc-eq =
      trans (cong (_+ 1) po)
            (trans (sym (cong (blk-off prog (fpc fs) +_) (cong length ca)))
                   (sym (blk-off-suc prog (fpc fs) i ft)))

-- PLAN 0.70 PHASE D: the tag literal must FIT IN A MACHINE WORD. Propagated
-- rather than discharged here, because `n` is this lemma's own parameter — the
-- caller is where a concrete tag is known.
block-step-load-tag : ∀ {hv : HeapView} prog fs s r n → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-tag n) r) → n < X.W.modulus
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-tag n) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-tag n) r)
block-step-load-tag {hv} prog fs s r n cc h ft fits rr ok =
  block-step-mov-ri prog fs s (instr-load (s-tag n) r) (reg-for r) n cc h ft refl fits refl (refl , refl , refl , refl) (C.FlatCorrespondence.sim-load-tag r n fs s _ (dataCorr cc) ok (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-tag n) r (floc fs) ok}))


-- c-label: pc passes through (x86 `label` is a 1-instr no-op). The flat
-- step only bumps fpc, so the DATA correspondence transports unchanged
-- (no sim-* needed — floc/regs are untouched on both sides).
block-step-c-label : ∀ {hv : HeapView} prog fs s n → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-label n)) → BlockStep hv prog fs s (instr-ctrl (c-label n))
block-step-c-label {hv} prog fs s n cc h ft = post , exec-eq , record
  { dataCorr = record { gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq (dataCorr cc) ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq (dataCorr cc)
                      ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq (dataCorr cc)
                      ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq (dataCorr cc) ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc) ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq (dataCorr cc) ; head-eq = C.FlatCorrespondence.FlatCorr.head-eq (dataCorr cc)
                      ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq (dataCorr cc) ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq (dataCorr cc) ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh (dataCorr cc) ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written (dataCorr cc) ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized (dataCorr cc)
                      ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le (dataCorr cc) ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq (dataCorr cc) ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq (dataCorr cc) ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def (dataCorr cc) }
  ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (label (once n))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-ctrl (c-label n)) ft)
    post : X.State
    post = record s { pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-label {compile-trace prog} {s} {once n} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-ctrl (c-label n)) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-ctrl (c-label n)) ft))

-- Plan 0.63 step 2a: `c-thunk` NO LONGER HAS A BLOCK-STEP HERE. Step 1's
-- `block-step-c-thunk` was a copy of `block-step-c-label` — sound while the
-- marker lowered to a bare `label`. It now lowers to `label ; subq $b*8,%rsp`
-- and RESERVES THE BODY'S FRAME, so its correspondence is
-- `block-step-alloc-stack`'s: the descending high-water view plus freshness
-- of the callee frame (`fresh-abs`) and the honest `stack-room`.
-- Those premises cannot be supplied until the bodies are emitted and the
-- per-frame story exists (plan 0.63 steps 2b/2c), so until then the marker
-- has no producer and `events-running-fetch` routes it absurdly — the same
-- fence as `c-ret` and the frame ops. The brick to compose when 2c lands is
-- `block-step-alloc-stack` below, preceded by a `step-label` fetch.

-- worklist-init / worklist-check: pure cata bookkeeping — compile to [] (blk-len 0),
-- flat step is identity (exec-abstract = s,alloc) mod fpc, x86 does nothing. FlatCorr
-- copied (floc/falloc unchanged); pc-off shifts by blk-len 0 (+-identityʳ). The
-- cleanest possible block-step: `X.exec 0 = just s` is refl.


-- instr-reclaim-to: allocation bookkeeping — compile to [] (blk-len 0), flat step
-- lowers `next-slot` (floc + heapMem unchanged). The heap correspondence is carried
-- by the VIEW (not indexed by the abstract alloc state), so it copies through
-- unchanged — this is what retired the old `LiveIn-reclaim` allocator postulate.

-- instr-free-heap past its gate (D470): no code yet (the free lists are the next
-- step); the machine clears the block's cells, so its written cells, and what
-- they claim, are a subset of before, and every other field is carried across.
block-step-free-heap : ∀ {hv : HeapView} prog fs s n → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-free-heap n)
  → (FlatMachine.block-base? {FS} n (readReg (regs (floc fs)) Input1) (falloc fs) Data.Bool.∧ reg-ok (regs (floc fs)) Input1) ≡ true
  → BlockStep hv prog fs s (instr-free-heap n)
block-step-free-heap {hv} prog fs s n cc h ft g =
  s , refl , subst (λ z → CompiledCorr hv prog z s) (sym (FlatMachine.straight-pass {FS} (instr-free-heap n) fs g)) (record
  { dataCorr = record { gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq dc ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                      ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = λ hl e → C.FlatCorrespondence.FlatCorr.dom-written dc hl (AbstractExec.freeMem-just {FS} (readReg (regs (floc fs)) Input1) (heapMem (floc fs)) hl e) ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc
                      ; heap-eq = λ hl im e → C.FlatCorrespondence.FlatCorr.heap-eq dc hl im (AbstractExec.freeMem-just {FS} (readReg (regs (floc fs)) Input1) (heapMem (floc fs)) hl e)
                      ; head-eq = λ on e → C.FlatCorrespondence.FlatCorr.head-eq dc on (AbstractExec.freeMem-just {FS} (readReg (regs (floc fs)) Input1) (heapMem (floc fs)) _ e)
                      ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
  ; pc-off = trans (pc-off cc)
             (sym (trans (blk-off-suc prog (fpc fs) (instr-free-heap n) ft) (+-identityʳ _)))
             ; ret-eq = ret-eq cc ; code-eq = code-eq cc })
  where dc = dataCorr cc

-- c-jmp: unconditional jump. find-label-corr maps the flat label index to
-- the x86 block-offset, so the x86 `jmp` lands at the same place. Data
-- unchanged (jmp touches only the pc). Hypothesis: the target exists.
block-step-c-jmp : ∀ {hv : HeapView} prog fs s n j → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-jmp n))
  → find-label prog n ≡ just j
  → BlockStep hv prog fs s (instr-ctrl (c-jmp n))
block-step-c-jmp {hv} prog fs s n j cc h ft fl-eq = block-step
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (jmp (once n))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-ctrl (c-jmp n)) ft)
    fl-x86 : X.find-label (compile-trace prog) (once n) ≡ just (blk-off prog j)
    fl-x86 = find-label-corr prog n 0 j fl-eq
    post : X.State
    post = record s { pc = blk-off prog j }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-jmp {compile-trace prog} {s} {once n} {blk-off prog j} fetch-x86 fl-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    block-step : BlockStep hv prog fs s (instr-ctrl (c-jmp n))
    block-step rewrite fl-eq = post , exec-eq , record
      { dataCorr = record { gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq dc ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc
                          ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                          ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written dc ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq dc ; head-eq = C.FlatCorrespondence.FlatCorr.head-eq dc
                          ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
      ; pc-off = refl ; ret-eq = ret-eq cc ; code-eq = code-eq cc }

-- load-indirect: Output := *Input1 ↔ `mov rax, [rdi]`. The read VALUE comes
-- from heap-eq (memory s at haddr hv hl = enc-sv w), the ADDRESS from in1-eq
-- (rdi = haddr hv hl since Input1 = SV-Ptr (AtDynamic hl)).

-- load-indirect-suc: Output := *(sucLoc Input1) ↔ `mov rax, [rdi + slot]`.
-- The address law C.haddr-suc hv bridges the x86 effective address (haddr hv hl +
-- slot-size) to the heap cell at sucHL hl (haddr hv (sucHL hl)).

-- load-from-slot: Output := stack[current-frame, slot] ↔ `mov rax, [rsp + disp]`.
-- The read VALUE comes from the NEW stack-eq field (memory s at rsp+disp = enc-maybe
-- of the slot's abstract value); with the slot holding `just w`, that pins the x86
-- read to `just (enc-sv w)` — feeding step-mov-rm exactly as load-indirect uses heap-eq.
-- FIRST consumer of stack-eq: deleting the field breaks `rd`.
block-step-load-slot : ∀ {hv : HeapView} prog fs s r slot w → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-slot slot)) r)
  → slot < frame-slots (falloc fs)   -- the read slot is within the runtime frame (WF)
  → stackMem (floc fs) (current-frame (falloc fs)) slot ≡ just w
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-slot slot)) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-word (p-slot slot)) r)
block-step-load-slot {hv} prog fs s r slot w cc h ft slot<ns st-eq rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-slot r slot w fs s _ dc ok slot<ns st-eq (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-slot slot)) r (floc fs) ok}) ; pc-off = pco'
                       ; ret-eq = ret-same prog fs (instr-load (s-word (p-slot slot)) r) (memory s)
                                     (cong (λ z → C.FlatCorrespondence.frames-of (falloc z)) G , cong (λ z → AllocState.marks (falloc z)) G , cong fret G , cong flink G) (ret-eq cc)
                       ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    G : flat-exec-instr (instr-load (s-word (p-slot slot)) r) prog fs ≡ straight-go (instr-load (s-word (p-slot slot)) r) fs
    G = slot-go (instr-load (s-word (p-slot slot)) r) prog fs refl slot<ns
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s)
              ≡ just (mov (reg (reg-for r)) (mem (base+disp rsp (slot-to-disp slot))))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-load (s-word (p-slot slot)) r) ft)
    rd : X.readMem (memory s) (X.effectiveAddr s (base+disp rsp (slot-to-disp slot))) ≡ just (C.FlatCorrespondence.enc-sv hv w)
    rd = C.FlatCorrespondence.stack-eq-cur dc slot slot<ns _ st-eq
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r) (C.FlatCorrespondence.enc-sv hv w) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-rm {compile-trace prog} {s} {(reg-for r)} {base+disp rsp (slot-to-disp slot)} {C.FlatCorrespondence.enc-sv hv w} fetch-x86 rd
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-slot slot)) r) prog fs))
    pco' = trans (trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-slot slot)) r) ft))) (cong (λ z → blk-off prog (fpc z)) (sym G))

------------------------------------------------------------------------
-- (plan 0.159) A FRAME'S STACK-POINTER ADJUSTMENT (`spAdj`): one `sub`/`add` on `%rsp`, none at size 0.
-- `spSt op t p b` is the state after it, entered at `t` with the pc at `p`; each fact by cases on `b`.
------------------------------------------------------------------------
subF addF : ℕ → Once.CCC.Target.X86-64.Syntax.Instr
subF n = sub (reg rsp) (imm n)
addF n = add (reg rsp) (imm n)

spLen : ℕ → ℕ
spLen b = length (Once.CCC.Target.X86-64.AbstractToX86.spAdj subF (slots b))

spSt : (ℕ → ℕ → ℕ) → X.State → ℕ → ℕ → X.State
spSt op t p zero    = record t { pc = p }
spSt op t p (suc b) = record t { regs  = xwriteReg (xregs t) rsp (op (xreadReg (xregs t) rsp) (slots (suc b)))
                               ; flags = updateFlags (op (xreadReg (xregs t) rsp) (slots (suc b))) (xreadReg (xregs t) rsp)
                               ; pc    = p + 1 }

sp-mem : ∀ op t p b → X.State.memory (spSt op t p b) ≡ X.State.memory t
sp-mem op t p zero    = refl
sp-mem op t p (suc b) = refl

sp-halt : ∀ op t p b → X.State.halted (spSt op t p b) ≡ X.State.halted t
sp-halt op t p zero    = refl
sp-halt op t p (suc b) = refl

sp-pc : ∀ op t p b → X.State.pc (spSt op t p b) ≡ p + spLen b
sp-pc op t p zero    = sym (+-identityʳ p)
sp-pc op t p (suc b) = refl

sp-rsp-add : ∀ t p b → xreadReg (xregs (spSt _+_ t p b)) rsp ≡ xreadReg (xregs t) rsp + slots b
sp-rsp-add t p zero    = sym (+-identityʳ _)
sp-rsp-add t p (suc b) = refl

-- the reservation sets `%rsp`, nothing else a role reads
sp-role-sub : ∀ t p b → C.FlatCorrespondence.SetsRole t (spSt _∸_ t p b) role-sp (xreadReg (xregs t) rsp ∸ slots b)
sp-role-sub t p zero    = record { at-role = refl ; off-role = λ _ _ → refl ; keeps-mem = refl ; keeps-halt = refl }
sp-role-sub t p (suc b) = C.sets-role-x86 t role-sp _ _ _

-- the release and the `ret`'s pop set `%rsp`
sp-role-ret : ∀ t q b → C.FlatCorrespondence.SetsRole t
                (record (spSt _+_ t (X.State.pc t) b) { regs = xwriteReg (xregs (spSt _+_ t (X.State.pc t) b)) rsp
                                                                (xreadReg (xregs (spSt _+_ t (X.State.pc t) b)) rsp + slot-size)
                                                      ; pc = q })
                role-sp (xreadReg (xregs t) rsp + slots b + slot-size)
sp-role-ret t q zero    = subst (C.FlatCorrespondence.SetsRole t _ role-sp) (cong (_+ slot-size) (sym (+-identityʳ (xreadReg (xregs t) rsp))))
                            (C.sets-role-x86 t role-sp _ _ _)
sp-role-ret t q (suc b) = C.sets-role-x86 t role-sp _ _ _

-- the reservation runs, no borrow
sp-exec-sub : ∀ cp t p b r → X.State.halted t ≡ false
            → X.fetch cp p ≡ X.fetch (Once.CCC.Target.X86-64.AbstractToX86.spAdj subF (slots b) ++ r) zero
            → slots b ≤ xreadReg (xregs t) rsp → xreadReg (xregs t) rsp < X.W.modulus
            → X.exec (spLen b) cp (record t { pc = p }) ≡ just (spSt _∸_ t p b)
sp-exec-sub cp t p zero    r h ft fits lt = refl
sp-exec-sub cp t p (suc b) r h ft fits lt =
  exec-1 {cp} {0} {record t { pc = p }} {spSt _∸_ t p (suc b)} h
    (subst (λ w → X.step-not-halted cp (record t { pc = p })
                  ≡ just (record t { regs = xwriteReg (xregs t) rsp w ; flags = updateFlags w (xreadReg (xregs t) rsp) ; pc = p + 1 }))
           (trans (X.WL.⊖-normʳ (xreadReg (xregs t) rsp) (slots (suc b)) (≤-<-trans fits lt))
                  (X.WL.⊖≡∸ (xreadReg (xregs t) rsp) (slots (suc b)) fits lt))
           (step-sub-ri {cp} {record t { pc = p }} {rsp} {slots (suc b)} ft))
    h

-- the release runs, no wrap; what follows it runs from its post-state
sp-exec-add : ∀ cp t b ys r → X.State.halted t ≡ false
            → X.fetch cp (X.State.pc t) ≡ X.fetch ((Once.CCC.Target.X86-64.AbstractToX86.spAdj addF (slots b) ++ ys) ++ r) zero
            → xreadReg (xregs t) rsp + slots b < X.W.modulus
            → X.exec (length (Once.CCC.Target.X86-64.AbstractToX86.spAdj addF (slots b) ++ ys)) cp t
              ≡ X.exec (length ys) cp (spSt _+_ t (X.State.pc t) b)
sp-exec-add cp t zero    ys r h ft lt = refl
sp-exec-add cp t (suc b) ys r h ft lt =
  exec-1 {cp} {length ys} {t} {spSt _+_ t (X.State.pc t) (suc b)} h
    (subst (λ w → X.step-not-halted cp t
                  ≡ just (record t { regs = xwriteReg (xregs t) rsp w ; flags = updateFlags w (xreadReg (xregs t) rsp) ; pc = X.State.pc t + 1 }))
           (trans (X.WL.⊕-normʳ (xreadReg (xregs t) rsp) (slots (suc b))) (X.WL.⊕≡+ (xreadReg (xregs t) rsp) (slots (suc b)) lt))
           (step-add-ri {cp} {t} {rsp} {slots (suc b)} ft))
    h

-- past the release, the block's rest
sp-drop : ∀ b ys (r : Program) → X.fetch (drop (spLen b) ((Once.CCC.Target.X86-64.AbstractToX86.spAdj addF (slots b) ++ ys) ++ r)) zero
                                 ≡ X.fetch (ys ++ r) zero
sp-drop zero    ys r = refl
sp-drop (suc b) ys r = refl

-- alloc-stack: reserve n slots ↔ `sub rsp, n*8`. Uses step-sub-ri; the flag
-- clobber is invisible (FlatCorr flag-free). The 3 fresh-frame facts (entry,
-- fresh-abs) are threaded to sim-alloc-stack; heap liveness now rides
-- the carried view, so the old `liveinv` premise is gone.

------------------------------------------------------------------------
-- THE CLOSURE BODY ENTRY: `c-thunk n b` ↔ `label (thunk n) ; sub rsp, 8b`.
--
-- TWO x86 instructions, one abstract step. The label is a pc-only no-op; the
-- `sub` is the body's reservation, which `C.FlatCorrespondence.sim-thunk` matches with
-- `grow-frame` (D086: the body GROWS the frame the call already entered — it
-- does not push one, because the concrete `call` already spent a slot on the
-- return address and that slot is not abstractly addressable).
--
-- THIS IS THE ONE THE HANDOFF SAID NOT TO BUILD, and it was right at the time:
-- against the old bidirectional `C.FlatCorrespondence.Window` its premise was FALSE, because the
-- callee window demanded unmapped concrete cells and a closure applied twice at
-- one depth re-enters over its predecessor's live data. With `Window`
-- one-directional the head window is vacuous from `fresh-abs` alone, so the
-- block-step is a plain two-step composition.
------------------------------------------------------------------------
-- (`r` and the live-link premise are the FIELD's, added 2026-08-16 for riscv64,
-- whose marker SPILLS onto the head return cell. x86-64's marker writes no
-- memory, so it ignores both and its `ret-unlink` stays `λ _ _ p → p`.)
block-step-c-thunk : ∀ {hv : HeapView} prog fs s n b r rpc rest → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-entry n b))
  -- NO freshness premise: `do-thunk` CLEARS the entered frame, so the callee
  -- window holds by computation. Neither the abstract nor the concrete
  -- freshness claim survives frame re-entry, and this is why neither is needed.
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ X.readReg (xregs s) rsp ∸ slots b
  → slots b ≤ X.readReg (xregs s) rsp
  -- THE FRAME IT DEEPENS RESERVES NOTHING (D093). A body entry is reached by a
  -- CALL, and `enter-call` reserves 0 (D086) — so the window end this marker
  -- moves the frame away from is the frame's own base, and it lands back on it
  -- (`ret-head`). Without this the pending return's cell would move by the
  -- pre-state's reservation and the component would be lost. Supplied at the
  -- dispatch site from the run invariant, where the emitter's layout lives.
  → frame-slots (falloc fs) ≡ 0
  -- THE MACHINE IS FINITE (plan 0.70 phase C), as at `block-step-alloc-stack`.
  → xreadReg (xregs s) rsp < X.W.modulus
  → flink fs ≡ just r
  → fret fs ≡ rpc ∷ rest
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s (instr-ctrl (c-entry n b))
block-step-c-thunk {hv} prog fs s n b r rpc rest cc h ft lo' lo'≤lo front-lo' lo'≤rsp fits empty-frame rsp<mod no-link pend =
  post-sub , exec-eq , record { dataCorr = dataPost ; pc-off = pco' ; ret-eq = retPost ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    -- step 1: the body-entry label (pc only)
    fetch-lab : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (label (callee n))
    fetch-lab = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-ctrl (c-entry n b)) ft)
    post-lab : X.State
    post-lab = record s { pc = pc s + 1 }
    step-lab : X.step-not-halted (compile-trace prog) s ≡ just post-lab
    step-lab = step-label {compile-trace prog} {s} {callee n} fetch-lab
    -- step 2: the reservation (none at size 0, plan 0.159)
    fetch-sub : X.fetch (compile-trace prog) (X.State.pc post-lab)
              ≡ X.fetch (Once.CCC.Target.X86-64.AbstractToX86.spAdj subF (slots b) ++ compile-trace (drop (suc (fpc fs)) prog)) zero
    fetch-sub = trans (cong (λ q → X.fetch (compile-trace prog) (q + 1)) po)
                      (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-entry n b)) ft)
    post-sub : X.State
    post-sub = spSt _∸_ s (pc s + 1) b
    -- (`fits` and `rsp<mod`: no borrow, plan 0.70 phases C/D, in `sp-exec-sub`)
    exec-eq : X.exec (suc (spLen b)) (compile-trace prog) s ≡ just post-sub
    exec-eq = trans (exec-1 {compile-trace prog} {spLen b} {s} {post-lab} halt-s step-lab halt-s)
                    (sp-exec-sub (compile-trace prog) s (pc s + 1) b _ halt-s fetch-sub fits rsp<mod)
    dataPost : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo')
                          (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs) post-sub
    dataPost = C.FlatCorrespondence.sim-thunk b fs s _ dc
                           lo' lo'≤lo front-lo' lo'≤rsp fits
                           (sp-role-sub s (pc s + 1) b)
    pco' : X.State.pc post-sub
         ≡ blk-off prog (fpc (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs))
    pco' = trans (sp-pc _∸_ s (pc s + 1) b)
                 (trans (cong (λ q → q + 1 + spLen b) po)
                        (trans (+-assoc (blk-off prog (fpc fs)) 1 (spLen b))
                               (sym (blk-off-suc prog (fpc fs) (instr-ctrl (c-entry n b)) ft))))
    -- THE PENDING RETURN'S CELL DOES NOT MOVE (D093). The marker shifts the
    -- frame down by its reservation and sets the reservation to it, so the
    -- window END returns to the frame's own base — which is where it already
    -- was, because the frame a CALL entered reserves nothing (`empty-frame`).
    -- `slots b ≤ frame-base` is `fits` read through `sp-eq`.
    fits-base : slots b ≤ frame-base FS (current-frame (falloc fs))
    fits-base = subst (slots b ≤_) (C.FlatCorrespondence.FlatCorr.sp-eq dc) fits
    addr-eq : frame-base FS (shift-frame FS (current-frame (falloc fs)) b) + slots b
            ≡ frame-base FS (current-frame (falloc fs)) + slots (frame-slots (falloc fs))
    addr-eq =
      trans (cong (_+ slots b)
                  (trans (shift-base FS (current-frame (falloc fs)) b)
                         (cong (frame-base FS (current-frame (falloc fs)) ∸_)
                               (cong (b *_) word-eq))))
      (trans (m∸n+n≡m fits-base)
             (trans (sym (+-identityʳ (frame-base FS (current-frame (falloc fs)))))
                    (cong (frame-base FS (current-frame (falloc fs)) +_)
                          (sym (cong slots empty-frame)))))
    -- THE SPILL (plan 0.65 G2). The body marker converts the head row from the
    -- link claim to the stack cell, and on x86-64 that conversion is the
    -- IDENTITY: `call` wrote the cell, so the claim it left behind IS the cell's.
    -- riscv64's `sd ra` is where this becomes an instruction.
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post-sub) (x86-64-link-claim post-sub)
                         (flink (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs))
                         (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs))) (AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs)))
                         (fret (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs))
    retPost = subst (λ m → C.FlatCorrespondence.RetAddrs (blk-off prog) m (λ a v → m a ≡ just v)
                         (flink (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs))
                         (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs))) (AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs)))
                         (fret (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs)))
                    (sym (sp-mem _∸_ s (pc s + 1) b)) (C.FlatCorrespondence.ret-head (blk-off prog) (X.State.memory s) (x86-64-link-claim s) nothing
                         (current-frame (falloc fs))
                         (shift-frame FS (current-frame (falloc fs)) b)
                         (frame-slots (falloc fs)) b
                         (saved-frames (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                         addr-eq
                         (C.FlatCorrespondence.ret-unlink (blk-off prog) (X.State.memory s) (x86-64-link-claim s)
                            (flink fs) (current-frame (falloc fs)) (frame-slots (falloc fs))
                            (saved-frames (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                            (λ v p → p) (ret-eq cc)))

------------------------------------------------------------------------
-- THE CALL (D098): `instr-call-closure` ↔ `call *0x8(%r12)`.
--
-- The last correspondence step, and it consumes every piece the previous four
-- decisions put in place:
--
--   `%r12` mirrors `fclosure`            (D097) — so the target is reachable;
--   a code address is an ADDRESS         (D096) — so the value found there is
--                                                 the body's index, not a label
--                                                 number;
--   `RetAddrs` + `GapNext`               (D093/D095) — so the pushed cell is
--                                                 described, and the frame it
--                                                 enters sits one slot under;
--   the machine performs the transfer    (D092) — so there is something to
--                                                 correspond to at all.
--
-- The two scans agree by `find-thunk-corr`; the pushed return address is
-- `blk-off prog (suc (fpc fs))` on both sides by `blk-off-suc`, since the
-- call's block is one instruction.
------------------------------------------------------------------------
block-step-call : ∀ {hv : HeapView} prog fs s hl ℓ j → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just instr-call-closure
  → fclosure fs ≡ SV-Ptr (AtDynamic hl)
  → X.readReg (xregs s) r12 ≡ C.FlatCorrespondence.enc-sv hv (fclosure fs)   -- D924: the closure's register holds it
  → heapMem (floc fs) (sucHL hl) ≡ just (SV-Code ℓ)
  → HDom hv (sucHL hl)                       -- the code cell is live
  → C.FlatCorrespondence.InMem (sucHL hl)     -- …in memory (D818: not the record's head cell)
  → find-thunk prog ℓ ≡ just j               -- …and names a body
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ X.readReg (xregs s) rsp ∸ slot-size
  → slot-size ≤ X.readReg (xregs s) rsp      -- room for the return address
  -- (the range premise is riscv64's — `call` reserves the slot in hardware here)
  → xreadReg (xregs s) rsp < X.W.modulus
  -- …and NO UNSPILLED RETURN ALREADY PENDING (plan 0.65 G2). The call PUSHES a
  -- head, so the one it pushes onto must be the stack-cell row this step
  -- carries across. The engine derives it from `run-link-at-thunk`.
  → flink fs ≡ nothing
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s instr-call-closure
block-step-call {hv} prog fs s hl ℓ j cc h ft ceq cl heq live im fteq lo' lo'≤lo front-lo' lo'≤rsp fits rsp<mod no-link =
  post , exec-eq , record { dataCorr = dataPost ; pc-off = pco' ; ret-eq = retPost
                          ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s)
              ≡ just (call (mem (base+disp r12 slot-size)))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) instr-call-closure ft)
    -- THE TARGET: `%r12` is the closure pointer, its second cell is the code
    -- address, and that address is the body's index.
    r12-val : X.readReg (xregs s) r12 ≡ haddr hv hl
    r12-val = trans cl (cong (C.FlatCorrespondence.enc-sv hv) ceq)
    cell-addr : X.readReg (xregs s) r12 + slot-size ≡ haddr hv (sucHL hl)
    cell-addr = trans (cong (_+ slot-size) r12-val) (sym (C.FlatCorrespondence.HeapView.haddr-suc hv hl))
    conc-res : X.find-label (compile-trace prog) (thunk ℓ) ≡ just (blk-off prog j)
    conc-res = find-thunk-corr prog (e-thunk ℓ) 0 j fteq
    rd : X.readMem (X.State.memory s) (X.effectiveAddr s (base+disp r12 slot-size))
       ≡ just (blk-off prog j)
    rd = trans (cong (X.readMem (X.State.memory s)) cell-addr)
        (trans (C.FlatCorrespondence.FlatCorr.heap-eq dc (sucHL hl) im heq)
               (cong just (code-eq cc ℓ (blk-off prog j) conc-res)))
    retAddr : ℕ
    retAddr = X.State.pc s + 1
    post : X.State
    post = record s { regs   = xwriteReg (xregs s) rsp (X.readReg (xregs s) rsp ∸ slot-size)
                    ; memory = writeMem (memory s) (X.readReg (xregs s) rsp ∸ slot-size) retAddr
                    ; pc     = blk-off prog j }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-call {compile-trace prog} {s} {base+disp r12 slot-size} {blk-off prog j} fetch-x86 rd
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    -- the abstract post-state, in the shape `callView` hands back
    absPost : FlatState
    -- …and the LINK (plan 0.65 G2): x86-64's `call` writes the return address
    -- to memory AND leaves it as the link in the same instruction, so this is
    -- the degenerate case of the abstract link register — the spill has already
    -- happened by the time the callee's prologue runs.
    absPost = record fs { falloc = enter-call (falloc fs)
                        ; fret   = suc (fpc fs) ∷ fret fs
                        ; flink  = just (suc (fpc fs))
                        ; fpc    = j }
    step-eq : flat-exec-instr instr-call-closure prog fs ≡ absPost
    step-eq = trans (cong (λ z → do-call-sv prog z fs) ceq)
             (trans (cong (λ z → do-call-code prog z fs) heq)
                    (cong (λ z → do-call-at z fs) fteq))
    -- THE PUSHED CELL, described: the entered frame reserves nothing, so its
    -- window END is its own base — the very cell the call wrote.
    newbase : X.readReg (xregs s) rsp ∸ slot-size
            ≡ frame-base FS (shift-frame FS (current-frame (falloc fs)) 1)
    newbase = trans (cong (_∸ slot-size) (C.FlatCorrespondence.FlatCorr.sp-eq dc))
                    (trans (cong (λ w → frame-base FS (current-frame (falloc fs)) ∸ 1 * w)
                                 (sym word-eq))
                           (sym (shift-base FS (current-frame (falloc fs)) 1)))
    -- THE STATE THE CALL DOES NOT PASS THROUGH (plan 0.65 G2): `%rsp` moved,
    -- memory not. `call` does both in one instruction, but they are separate
    -- FACTS and only the first is shared with RISC-V — so the core proves the
    -- frame descent (`sim-call-frame`) and x86-64 composes its own push on top.
    -- The pushed cell IS the post-state's gap cell, so the store lemma is the
    -- one the body marker uses.
    mid : X.State
    mid = record s { regs = xwriteReg (xregs s) rsp (X.readReg (xregs s) rsp ∸ slot-size) }
    dataMid : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') absPost mid
    dataMid = C.FlatCorrespondence.sim-call-frame j fs s mid dc lo' lo'≤lo front-lo' lo'≤rsp fits
                (C.sets-role-x86 s role-sp _ _ _)
    gap-post : C.FlatCorrespondence.GapNext (frame-base FS (shift-frame FS (current-frame (falloc fs)) 1) + slots 0)
                         (C.FlatCorrespondence.frames-of (falloc fs))
    gap-post = trans (cong (_+ slot-size) (trans (+-identityʳ _) (sym newbase)))
                     (trans (m∸n+n≡m fits) (C.FlatCorrespondence.FlatCorr.sp-eq dc))
    mem-post : X.State.memory post
             ≡ writeMem (X.State.memory mid)
                 (frame-base FS (shift-frame FS (current-frame (falloc fs)) 1) + slots 0)
                 retAddr
    mem-post = cong (λ a → writeMem (memory s) a retAddr)
                    (trans (sym (+-identityʳ (X.readReg (xregs s) rsp ∸ slot-size)))
                           (cong (_+ 0) newbase))
    dataPost : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo')
                          (flat-exec-instr instr-call-closure prog fs) post
    dataPost = subst (λ z → C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') z post)
                     (sym step-eq)
                     (C.FlatCorrespondence.corr-store-gap absPost mid post retAddr dataMid
                        (λ r → refl) refl mem-post gap-post)
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr instr-call-closure prog fs))
    pco' = cong (λ z → blk-off prog (fpc z)) (sym step-eq)
    ret-val : retAddr ≡ blk-off prog (suc (fpc fs))
    ret-val = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) instr-call-closure ft))
    w<base : X.readReg (xregs s) rsp ∸ slot-size < frame-base FS (current-frame (falloc fs))
    w<base = subst (X.readReg (xregs s) rsp ∸ slot-size <_) (C.FlatCorrespondence.FlatCorr.sp-eq dc)
                   (subst (suc (X.readReg (xregs s) rsp ∸ slot-size) ≤_) (m∸n+n≡m fits)
                          (m<m+n (X.readReg (xregs s) rsp ∸ slot-size) (s≤s z≤n)))
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post)
                         (flink (flat-exec-instr instr-call-closure prog fs))
                         (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr instr-call-closure prog fs))) (AllocState.marks (falloc (flat-exec-instr instr-call-closure prog fs)))
                         (fret (flat-exec-instr instr-call-closure prog fs))
    retPost = subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post)
                             (x86-64-link-claim post) (flink z)
                             (C.FlatCorrespondence.frames-of (falloc z)) (AllocState.marks (falloc z)) (fret z))
                    (sym step-eq)
                    ( head-cell , gap , tail )
      where
        waddr = X.readReg (xregs s) rsp ∸ slot-size
        head-cell : X.readMem (X.State.memory post)
                      (frame-base FS (shift-frame FS (current-frame (falloc fs)) 1) + slots 0)
                    ≡ just (blk-off prog (suc (fpc fs)))
        head-cell = trans (cong (λ a → X.readMem (X.State.memory post) a)
                               (trans (+-identityʳ _) (sym newbase)))
                          (trans (C.FlatCorrespondence.read-write-hit (memory s) waddr retAddr) (cong just ret-val))
        gap : C.FlatCorrespondence.GapNext (frame-base FS (shift-frame FS (current-frame (falloc fs)) 1) + slots 0)
                        (C.FlatCorrespondence.frames-of (falloc fs))
        gap = trans (cong (_+ slot-size) (trans (+-identityʳ _) (sym newbase)))
                    (trans (m∸n+n≡m fits) (C.FlatCorrespondence.FlatCorr.sp-eq dc))
        tail : C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post)
                          nothing (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
        tail = C.FlatCorrespondence.ret-agree-above (blk-off prog) (memory s) (X.State.memory post)
                 (x86-64-link-claim s) (x86-64-link-claim post) nothing
                 (stackMem (floc fs)) (frame-base FS (current-frame (falloc fs)))
                 (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                 (λ a le → C.FlatCorrespondence.read-write-miss (memory s) waddr retAddr a
                             (λ eq → <⇒≢ (<-≤-trans w<base le) (sym eq)))
                 (λ a v le p → trans (C.FlatCorrespondence.read-write-miss (memory s) waddr retAddr a
                                        (λ eq → <⇒≢ (<-≤-trans w<base le) (sym eq))) p)
                 (C.FlatCorrespondence.windows-reanchor (C.FlatCorrespondence.HeapView.lo hv) (frame-base FS (current-frame (falloc fs)))
                    (current-frame (falloc fs)) (frame-slots (falloc fs))
                    (saved-frames (falloc fs)) ≤-refl (C.FlatCorrespondence.FlatCorr.stack-eq dc))
                 (subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (memory s) (x86-64-link-claim s) z
                                 (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                        no-link (ret-eq cc))

------------------------------------------------------------------------
-- D245: THE DIRECT CALL, `c-call-fn f` ↔ `call once_f`. `block-step-call`
-- with the target named statically: no closure register and no code cell,
-- only the label scan; the frame, the pushed return address and the
-- pending-return component are the closure call's, line for line.
------------------------------------------------------------------------
block-step-fncall : ∀ {hv : HeapView} prog fs s {i : AbstractInstr} (f : CanonicalName) j → FnCall i f → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just i
  → find-fn prog f ≡ just j                  -- the function's entry
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ X.readReg (xregs s) rsp ∸ slot-size
  → slot-size ≤ X.readReg (xregs s) rsp      -- room for the return address
  -- (the range premise is riscv64's — `call` reserves the slot in hardware here)
  → xreadReg (xregs s) rsp < X.W.modulus
  -- …and NO UNSPILLED RETURN ALREADY PENDING (plan 0.65 G2). The call PUSHES a
  -- head, so the one it pushes onto must be the stack-cell row this step
  -- carries across. The engine derives it from `run-link-at-thunk`.
  → flink fs ≡ nothing
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s i
block-step-fncall {hv} prog fs s {i} f j fc cc h ft fteq lo' lo'≤lo front-lo' lo'≤rsp fits rsp<mod no-link =
  post , exec-eq′ , record { dataCorr = dataPost ; pc-off = pco' ; ret-eq = retPost
                          ; code-eq = code-eq cc }
  where
    -- (either call: one `call`, one flat call step)
    code-of : ∀ {i′} → FnCall i′ f → compile-abstract i′ ≡ call-l (callee (e-fn f)) ∷ []
    code-of fc-fn  = refl
    code-of fc-top = refl
    code = code-of fc
    stp : ∀ {i′} → FnCall i′ f → flat-exec-instr i′ prog fs ≡ do-call-at (find-fn prog f) fs
    stp fc-fn  = refl
    stp fc-top = refl
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s)
              ≡ just (call-l (callee (e-fn f)))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (trans (fetch-block-head prog (fpc fs) i ft)
                             (cong (λ c → X.fetch (c ++ compile-trace (drop (suc (fpc fs)) prog)) zero) code))
    -- THE TARGET: named statically, resolved by the label scan, which agrees
    -- with the abstract entry scan (`find-thunk-corr` at `e-fn f`).
    conc-res : X.find-label (compile-trace prog) (callee (e-fn f)) ≡ just (blk-off prog j)
    conc-res = find-thunk-corr prog (e-fn f) 0 j fteq
    retAddr : ℕ
    retAddr = X.State.pc s + 1
    post : X.State
    post = record s { regs   = xwriteReg (xregs s) rsp (X.readReg (xregs s) rsp ∸ slot-size)
                    ; memory = writeMem (memory s) (X.readReg (xregs s) rsp ∸ slot-size) retAddr
                    ; pc     = blk-off prog j }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-call-l {compile-trace prog} {s} {callee (e-fn f)} {blk-off prog j} fetch-x86 conc-res
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    exec-eq′ : X.exec (length (compile-abstract i)) (compile-trace prog) s ≡ just post
    exec-eq′ = subst (λ n → X.exec n (compile-trace prog) s ≡ just post) (sym (cong length code)) exec-eq
    -- the abstract post-state, in the shape `callView` hands back
    absPost : FlatState
    -- …and the LINK (plan 0.65 G2): x86-64's `call` writes the return address
    -- to memory AND leaves it as the link in the same instruction, so this is
    -- the degenerate case of the abstract link register — the spill has already
    -- happened by the time the callee's prologue runs.
    absPost = record fs { falloc = enter-call (falloc fs)
                        ; fret   = suc (fpc fs) ∷ fret fs
                        ; flink  = just (suc (fpc fs))
                        ; fpc    = j }
    step-eq : flat-exec-instr i prog fs ≡ absPost
    step-eq = trans (stp fc) (cong (λ z → do-call-at z fs) fteq)
    -- THE PUSHED CELL, described: the entered frame reserves nothing, so its
    -- window END is its own base — the very cell the call wrote.
    newbase : X.readReg (xregs s) rsp ∸ slot-size
            ≡ frame-base FS (shift-frame FS (current-frame (falloc fs)) 1)
    newbase = trans (cong (_∸ slot-size) (C.FlatCorrespondence.FlatCorr.sp-eq dc))
                    (trans (cong (λ w → frame-base FS (current-frame (falloc fs)) ∸ 1 * w)
                                 (sym word-eq))
                           (sym (shift-base FS (current-frame (falloc fs)) 1)))
    -- THE STATE THE CALL DOES NOT PASS THROUGH (plan 0.65 G2): `%rsp` moved,
    -- memory not. `call` does both in one instruction, but they are separate
    -- FACTS and only the first is shared with RISC-V — so the core proves the
    -- frame descent (`sim-call-frame`) and x86-64 composes its own push on top.
    -- The pushed cell IS the post-state's gap cell, so the store lemma is the
    -- one the body marker uses.
    mid : X.State
    mid = record s { regs = xwriteReg (xregs s) rsp (X.readReg (xregs s) rsp ∸ slot-size) }
    dataMid : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') absPost mid
    dataMid = C.FlatCorrespondence.sim-call-frame j fs s mid dc lo' lo'≤lo front-lo' lo'≤rsp fits
                (C.sets-role-x86 s role-sp _ _ _)
    gap-post : C.FlatCorrespondence.GapNext (frame-base FS (shift-frame FS (current-frame (falloc fs)) 1) + slots 0)
                         (C.FlatCorrespondence.frames-of (falloc fs))
    gap-post = trans (cong (_+ slot-size) (trans (+-identityʳ _) (sym newbase)))
                     (trans (m∸n+n≡m fits) (C.FlatCorrespondence.FlatCorr.sp-eq dc))
    mem-post : X.State.memory post
             ≡ writeMem (X.State.memory mid)
                 (frame-base FS (shift-frame FS (current-frame (falloc fs)) 1) + slots 0)
                 retAddr
    mem-post = cong (λ a → writeMem (memory s) a retAddr)
                    (trans (sym (+-identityʳ (X.readReg (xregs s) rsp ∸ slot-size)))
                           (cong (_+ 0) newbase))
    dataPost : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo')
                          (flat-exec-instr i prog fs) post
    dataPost = subst (λ z → C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') z post)
                     (sym step-eq)
                     (C.FlatCorrespondence.corr-store-gap absPost mid post retAddr dataMid
                        (λ r → refl) refl mem-post gap-post)
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr i prog fs))
    pco' = cong (λ z → blk-off prog (fpc z)) (sym step-eq)
    ret-val : retAddr ≡ blk-off prog (suc (fpc fs))
    ret-val = trans (cong (_+ 1) po) (sym (trans (blk-off-suc prog (fpc fs) i ft) (cong (λ c → blk-off prog (fpc fs) + length c) code)))
    w<base : X.readReg (xregs s) rsp ∸ slot-size < frame-base FS (current-frame (falloc fs))
    w<base = subst (X.readReg (xregs s) rsp ∸ slot-size <_) (C.FlatCorrespondence.FlatCorr.sp-eq dc)
                   (subst (suc (X.readReg (xregs s) rsp ∸ slot-size) ≤_) (m∸n+n≡m fits)
                          (m<m+n (X.readReg (xregs s) rsp ∸ slot-size) (s≤s z≤n)))
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post)
                         (flink (flat-exec-instr i prog fs))
                         (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr i prog fs))) (AllocState.marks (falloc (flat-exec-instr i prog fs)))
                         (fret (flat-exec-instr i prog fs))
    retPost = subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post)
                             (x86-64-link-claim post) (flink z)
                             (C.FlatCorrespondence.frames-of (falloc z)) (AllocState.marks (falloc z)) (fret z))
                    (sym step-eq)
                    ( head-cell , gap , tail )
      where
        waddr = X.readReg (xregs s) rsp ∸ slot-size
        head-cell : X.readMem (X.State.memory post)
                      (frame-base FS (shift-frame FS (current-frame (falloc fs)) 1) + slots 0)
                    ≡ just (blk-off prog (suc (fpc fs)))
        head-cell = trans (cong (λ a → X.readMem (X.State.memory post) a)
                               (trans (+-identityʳ _) (sym newbase)))
                          (trans (C.FlatCorrespondence.read-write-hit (memory s) waddr retAddr) (cong just ret-val))
        gap : C.FlatCorrespondence.GapNext (frame-base FS (shift-frame FS (current-frame (falloc fs)) 1) + slots 0)
                        (C.FlatCorrespondence.frames-of (falloc fs))
        gap = trans (cong (_+ slot-size) (trans (+-identityʳ _) (sym newbase)))
                    (trans (m∸n+n≡m fits) (C.FlatCorrespondence.FlatCorr.sp-eq dc))
        tail : C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post)
                          nothing (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
        tail = C.FlatCorrespondence.ret-agree-above (blk-off prog) (memory s) (X.State.memory post)
                 (x86-64-link-claim s) (x86-64-link-claim post) nothing
                 (stackMem (floc fs)) (frame-base FS (current-frame (falloc fs)))
                 (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                 (λ a le → C.FlatCorrespondence.read-write-miss (memory s) waddr retAddr a
                             (λ eq → <⇒≢ (<-≤-trans w<base le) (sym eq)))
                 (λ a v le p → trans (C.FlatCorrespondence.read-write-miss (memory s) waddr retAddr a
                                        (λ eq → <⇒≢ (<-≤-trans w<base le) (sym eq))) p)
                 (C.FlatCorrespondence.windows-reanchor (C.FlatCorrespondence.HeapView.lo hv) (frame-base FS (current-frame (falloc fs)))
                    (current-frame (falloc fs)) (frame-slots (falloc fs))
                    (saved-frames (falloc fs)) ≤-refl (C.FlatCorrespondence.FlatCorr.stack-eq dc))
                 (subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (memory s) (x86-64-link-claim s) z
                                 (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                        no-link (ret-eq cc))



block-step-call-fn : ∀ {hv : HeapView} prog fs s (f : CanonicalName) j → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-call-fn f))
  → find-fn prog f ≡ just j                  -- the function's entry
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ X.readReg (xregs s) rsp ∸ slot-size
  → slot-size ≤ X.readReg (xregs s) rsp      -- room for the return address
  -- (the range premise is riscv64's — `call` reserves the slot in hardware here)
  → xreadReg (xregs s) rsp < X.W.modulus
  -- …and NO UNSPILLED RETURN ALREADY PENDING (plan 0.65 G2). The call PUSHES a
  -- head, so the one it pushes onto must be the stack-cell row this step
  -- carries across. The engine derives it from `run-link-at-thunk`.
  → flink fs ≡ nothing
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s (instr-ctrl (c-call-fn f))
block-step-call-fn prog fs s f j = block-step-fncall prog fs s f j fc-fn

-- (plan 0.159 C3) …and a push function's own top call: the same `call`, the same flat call step
block-step-call-top : ∀ {hv : HeapView} prog fs s (f : CanonicalName) j → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-call-top f))
  → find-fn prog f ≡ just j
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ X.readReg (xregs s) rsp ∸ slot-size
  → slot-size ≤ X.readReg (xregs s) rsp
  → xreadReg (xregs s) rsp < X.W.modulus
  → flink fs ≡ nothing
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s (instr-ctrl (c-call-top f))
block-step-call-top prog fs s f j = block-step-fncall prog fs s f j fc-top

------------------------------------------------------------------------
-- (plan 0.159 C3) A WORD PUSHED AND POPPED: `c-keep r` ↔ `pushq r`, `c-pop r` ↔ `popq r`. The push is the call's
-- descent with the word where the call writes its return (`sim-push-word`); the pop its inverse (`sim-pop-word`), the
-- frame under the pushed one a slot up (`restores`, from the push region's chain).
------------------------------------------------------------------------
-- …the push itself of a register holding a word's encoding, at any state whose pc fetches it (a block's head, or past
-- a checked push's check)
keep-core : ∀ {hv : HeapView} prog fs (s : X.State) (x : Reg) (v : StoredValue FS)
  → C.FlatCorrespondence.FlatCorr hv fs s
  → C.FlatCorrespondence.RetAddrs (blk-off prog) (memory s) (x86-64-link-claim s) nothing
      (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
  → xhalted s ≡ false
  → X.fetch (compile-trace prog) (X.State.pc s) ≡ just (push (reg x))
  → X.readReg (xregs s) x ≡ C.FlatCorrespondence.enc-sv hv v
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ X.readReg (xregs s) rsp ∸ slot-size
  → slot-size ≤ X.readReg (xregs s) rsp
  → Σ X.State (λ post → (∀ n → X.exec (1 + n) (compile-trace prog) s ≡ X.exec n (compile-trace prog) post) × (X.State.pc post ≡ X.State.pc s + 1)
      × C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') (push-word v fs) post
      × C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post) nothing
          (C.FlatCorrespondence.frames-of (falloc (push-word v fs)))
          (AllocState.marks (falloc (push-word v fs))) (fret fs))
keep-core {hv} prog fs s x v dc ret0 halt-s fetch-x86 r-val lo' lo'≤lo front-lo' lo'≤rsp fits =
  post , exec-eq , refl , dataPost , retPost
  where
    a = X.readReg (xregs s) rsp ∸ slot-size
    w = X.readReg (xregs s) x
    post : X.State
    post = record s { regs = xwriteReg (xregs s) rsp a ; memory = writeMem (memory s) a w ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-push {compile-trace prog} {s} {x} fetch-x86
    exec-eq : ∀ n → X.exec (1 + n) (compile-trace prog) s ≡ X.exec n (compile-trace prog) post
    exec-eq n = exec-1 {compile-trace prog} {n} {s} {post} halt-s snh halt-s
    mid : X.State
    mid = record s { regs = xwriteReg (xregs s) rsp a }
    dataPost : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') (push-word v fs) post
    dataPost = C.FlatCorrespondence.sim-push-word v fs s mid post dc lo' lo'≤lo front-lo' lo'≤rsp fits
                 (C.sets-role-x86 s role-sp _ _ _)
                 (subst (λ x → C.FlatCorrespondence.SetsMem mid post a x) r-val (C.sets-mem-x86 mid a w _ _))
    w<base : a < frame-base FS (current-frame (falloc fs))
    w<base = subst (a <_) (C.FlatCorrespondence.FlatCorr.sp-eq dc)
                   (subst (suc a ≤_) (m∸n+n≡m fits) (m<m+n a (s≤s z≤n)))
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post) nothing
                (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs)
    retPost = C.FlatCorrespondence.ret-push (blk-off prog) (X.State.memory post) (x86-64-link-claim post)
                (shift-frame FS (current-frame (falloc fs)) 1) 1 (C.FlatCorrespondence.frames-of (falloc fs))
                (AllocState.marks (falloc fs)) (fret fs) tail
      where
        tail : C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post)
                 nothing (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
        tail = C.FlatCorrespondence.ret-agree-above (blk-off prog) (memory s) (X.State.memory post)
                 (x86-64-link-claim s) (x86-64-link-claim post) nothing
                 (stackMem (floc fs)) (frame-base FS (current-frame (falloc fs)))
                 (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                 (λ a′ le → C.FlatCorrespondence.read-write-miss (memory s) a w a′
                             (λ eq → <⇒≢ (<-≤-trans w<base le) (sym eq)))
                 (λ a′ v′ le p → trans (C.FlatCorrespondence.read-write-miss (memory s) a w a′
                                        (λ eq → <⇒≢ (<-≤-trans w<base le) (sym eq))) p)
                 (C.FlatCorrespondence.windows-reanchor (C.FlatCorrespondence.HeapView.lo hv) (frame-base FS (current-frame (falloc fs)))
                    (current-frame (falloc fs)) (frame-slots (falloc fs))
                    (saved-frames (falloc fs)) ≤-refl (C.FlatCorrespondence.FlatCorr.stack-eq dc))
                 ret0

block-step-keep : ∀ {hv : HeapView} prog fs s r → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-keep r))
  → C.FlatCorrespondence.RegsReal → AbstractExec.reg-rd {FS} (floc fs) r ≡ true
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ X.readReg (xregs s) rsp ∸ slot-size
  → slot-size ≤ X.readReg (xregs s) rsp
  → flink fs ≡ nothing
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s (instr-ctrl (c-keep r))
block-step-keep {hv} prog fs s r cc h ft rr er lo' lo'≤lo front-lo' lo'≤rsp fits no-link =
  go (keep-core prog fs s (reg-for r) v dc ret0 halt-s fetch-x86 (reg-at dc r {C.FlatCorrespondence.reg-rd-valid rr (floc fs) r er})
        lo' lo'≤lo front-lo' lo'≤rsp fits)
  where
    I = instr-ctrl (c-keep r)
    dc = dataCorr cc ; po = pc-off cc
    v = readReg (regs (floc fs)) r
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (push (reg (reg-for r)))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) I ft)
    step-eq : flat-exec-instr I prog fs ≡ push-word v fs
    step-eq = cong (λ b → push-if (just false) (ifRd b (just v)) fs) er
    ret0 : C.FlatCorrespondence.RetAddrs (blk-off prog) (memory s) (x86-64-link-claim s) nothing
             (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
    ret0 = subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (memory s) (x86-64-link-claim s) z
                          (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                 no-link (ret-eq cc)
    go : Σ X.State (λ post → (∀ n → X.exec (1 + n) (compile-trace prog) s ≡ X.exec n (compile-trace prog) post) × (X.State.pc post ≡ X.State.pc s + 1)
           × C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') (push-word v fs) post
           × C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post) nothing
               (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs))
       → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s I
    go (post , exec-eq , pce , dp , rp) =
      post , exec-eq 0 , record
        { dataCorr = subst (λ z → C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') z post) (sym step-eq) dp
        ; pc-off = trans pce (trans (trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) I ft))) (cong (λ z → blk-off prog (fpc z)) (sym step-eq)))
        ; ret-eq = subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post) (flink z)
                                  (C.FlatCorrespondence.frames-of (falloc z)) (AllocState.marks (falloc z)) (fret z))
                         (sym step-eq)
                         (subst (λ lk → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post) lk
                                          (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs))
                                (sym no-link) rp)
        ; code-eq = code-eq cc }

block-step-pop : ∀ {hv : HeapView} prog fs s r v → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-pop r))
  → C.FlatCorrespondence.RegsReal → pop-ok r (falloc fs) ≡ true
  → stackMem (floc fs) (current-frame (falloc fs)) 0 ≡ just v
  → X.readReg (xregs s) rsp + slot-size ≡ frame-base FS (current-frame (leave-frame (falloc fs)))
  → BlockStep hv prog fs s (instr-ctrl (c-pop r))
block-step-pop {hv} prog fs s r v cc h ft rr ok st-eq restores =
  post , exec-eq , record { dataCorr = dataPost ; pc-off = pco' ; ret-eq = retPost ; code-eq = code-eq cc }
  where
    I = instr-ctrl (c-pop r)
    dc = dataCorr cc ; po = pc-off cc
    ev = C.FlatCorrespondence.enc-sv hv v
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (pop (reg-for r))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) I ft)
    one : 0 < frame-slots (falloc fs)
    one = subst (0 <_) (sym (C.FlatCorrespondence.pop-one r (falloc fs) ok)) (s≤s z≤n)
    rd : X.readMem (memory s) (X.readReg (xregs s) rsp) ≡ just ev
    rd = trans (cong (X.readMem (memory s)) (sym (+-identityʳ (X.readReg (xregs s) rsp))))
               (C.FlatCorrespondence.stack-eq-cur dc 0 one v st-eq)
    post : X.State
    post = record s { regs = xwriteReg (xwriteReg (xregs s) (reg-for r) ev) rsp (X.readReg (xregs s) rsp + slot-size) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-pop {compile-trace prog} {s} {reg-for r} {ev} fetch-x86 rd
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    mid : X.State
    mid = record s { regs = xwriteReg (xregs s) (reg-for r) ev }
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr I prog fs) post
    dataPost = C.FlatCorrespondence.sim-pop-word r v fs s mid post dc ok st-eq
                 (C.sets-role-at s r ev _ _ {rr r (C.FlatCorrespondence.pop-reg r (falloc fs) ok)})
                 restores (C.sets-role-x86 mid role-sp _ _ _)
    step-eq : flat-exec-instr I prog fs ≡ record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) r v }
                                                    ; falloc = leave-frame (falloc fs) ; fpc = suc (fpc fs) }
    step-eq = trans (cong (λ b → pop-at b r fs) ok)
                    (cong (λ mv → record fs { floc = pop-mem r mv (floc fs) ; falloc = leave-frame (falloc fs) ; fpc = suc (fpc fs) }) st-eq)
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr I prog fs))
    pco' = trans (trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) I ft))) (cong (λ z → blk-off prog (fpc z)) (sym step-eq))
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post)
                (flink (flat-exec-instr I prog fs))
                (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr I prog fs))) (AllocState.marks (falloc (flat-exec-instr I prog fs)))
                (fret (flat-exec-instr I prog fs))
    retPost = subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post) (flink z)
                             (C.FlatCorrespondence.frames-of (falloc z)) (AllocState.marks (falloc z)) (fret z))
                    (sym step-eq)
                    (C.FlatCorrespondence.ret-pop-at (blk-off prog) (memory s) (x86-64-link-claim s) (flink fs) (falloc fs) (fret fs)
                       (C.FlatCorrespondence.pop-push r (falloc fs) ok) (ret-eq cc))

------------------------------------------------------------------------
-- THE RETURN (D095): `c-ret b` ↔ `add rsp, 8b ; ret`.
--
-- Two x86 instructions, one abstract step, and the FIRST step of the
-- correspondence that reads the pending-return component: the `ret` pops
-- exactly the cell `RetAddrs` describes, at exactly the address the `add`
-- leaves `%rsp` on. Everything the proof needs comes from the component:
--
--   the ADDRESS  — `sp-eq` puts `%rsp` at the frame's base, the bracket
--                  premise `b ≡ frame-slots` makes `add rsp,8b` land on the
--                  window END, which is where the call put the address;
--   the VALUE    — `RetAddrs`' head says that cell holds `blk-off prog rpc`,
--                  so the concrete pc lands where the abstract `fpc` does;
--   the NEW %rsp — `GapNext` says the caller's base is one slot above that
--                  cell, which is exactly where `ret` leaves `%rsp` (sp-eq
--                  for the post-state);
--   the TAIL     — the post-state's component IS the pre-state's tail, since
--                  `frames-of (leave-frame alloc)` is `saved-frames alloc`.
------------------------------------------------------------------------
block-step-c-ret : ∀ {hv : HeapView} prog fs s b rpc rest f₀ b₀ frs
  → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-ret b))
  → fret fs ≡ rpc ∷ rest
  -- THE BRACKET (D095): the budget a return releases IS the reservation in
  -- force — `ir-to-trace'` emits `c-thunk ℓ bb … c-ret bb`.
  → Once.CCC.Machine.Flat.FlatMachine.by-call {FS} (AllocState.marks (falloc fs)) ≡ true
  → b ≡ frame-slots (falloc fs)
  -- …and the frame it returns INTO, from the same `RetMatch` pairing
  → saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs
  -- THE ADDRESS SPACE DOES NOT WRAP (plan 0.70 phase C): the released `%rsp`
  -- is representable. `add` computes `W.⊕` unconditionally — D054 forbids a
  -- no-overflow precondition ON THE INSTRUCTION — so the consumer that wants
  -- plain `+` pays here. A LAYOUT fact, not a claim about user arithmetic:
  -- `addr-eq`/`gap` below show this sum IS the caller's frame base less one
  -- slot. Threaded as `AddrNoWrap.ret-no-wrap` (D087).
  → xreadReg (xregs s) rsp + slots (suc b) < X.W.modulus
  -- …and NO UNSPILLED RETURN (plan 0.65 G2). The `ret` READS the head cell, so
  -- the head row must be the stack claim and not the arch's link claim. The
  -- engine derives it from `run-link-at-thunk`: this branch fetched a `c-ret`.
  → flink fs ≡ nothing
  → BlockStep hv prog fs s (instr-ctrl (c-ret b))
block-step-c-ret {hv} prog fs s b rpc rest f₀ b₀ frs cc h ft req ceq beq feq no-wrap-suc no-link =
  post-ret , exec-eq , record { dataCorr = dataPost ; pc-off = pco' ; ret-eq = retPost ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    -- x86-64 only ADDS `8b` here — the extra slot rides in the `ret`'s own pop —
    -- so it takes the weaker half of the caller's-base bound.
    no-wrap : xreadReg (xregs s) rsp + slots b < X.W.modulus
    no-wrap = ≤-<-trans (+-monoʳ-≤ (xreadReg (xregs s) rsp)
                           (m≤n+m (slots b) slot-size))
                        no-wrap-suc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    -- step 1: the frame release (none at size 0, plan 0.159)
    fetch-add : X.fetch (compile-trace prog) (X.State.pc s)
              ≡ X.fetch ((Once.CCC.Target.X86-64.AbstractToX86.spAdj addF (slots b) ++ ret ∷ []) ++ compile-trace (drop (suc (fpc fs)) prog)) zero
    fetch-add = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-ctrl (c-ret b)) ft)
    post-add : X.State
    post-add = spSt _+_ s (pc s) b
    -- THE COMPONENT, projected at the cons shape of `fret`
    -- (plan 0.159) the frame a return leaves was a call's (`by-call`), so its row is a return's
    comp : C.FlatCorrespondence.RowAt true (blk-off prog) (X.State.memory s) (x86-64-link-claim s) nothing
                      (current-frame (falloc fs)) (frame-slots (falloc fs)) (saved-frames (falloc fs))
                      (C.FlatCorrespondence.mtl (AllocState.marks (falloc fs))) rpc rest
    comp = subst (λ c → C.FlatCorrespondence.RowAt c (blk-off prog) (X.State.memory s) (x86-64-link-claim s) nothing
                          (current-frame (falloc fs)) (frame-slots (falloc fs)) (saved-frames (falloc fs))
                          (C.FlatCorrespondence.mtl (AllocState.marks (falloc fs))) rpc rest)
                 (C.FlatCorrespondence.call-mhd (AllocState.marks (falloc fs)) ceq)
                 (subst₂ (λ lk rl → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory s)
                                      (x86-64-link-claim s) lk (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) rl)
                         no-link req (ret-eq cc))
    -- …and the address it speaks about IS where the `add` left `%rsp`
    addr-s : X.readReg (xregs s) rsp + slots b
           ≡ frame-base FS (current-frame (falloc fs)) + slots (frame-slots (falloc fs))
    addr-s = trans (cong (_+ slots b) (C.FlatCorrespondence.FlatCorr.sp-eq dc)) (cong (λ z → frame-base FS (current-frame (falloc fs)) + slots z) beq)
    addr-eq : X.readReg (X.State.regs post-add) rsp
            ≡ frame-base FS (current-frame (falloc fs)) + slots (frame-slots (falloc fs))
    addr-eq = trans (sp-rsp-add s (pc s) b) addr-s
    rd : X.readMem (X.State.memory post-add) (X.readReg (X.State.regs post-add) rsp)
       ≡ just (blk-off prog rpc)
    rd = subst (λ m → X.readMem m (X.readReg (X.State.regs post-add) rsp) ≡ just (blk-off prog rpc)) (sym (sp-mem _+_ s (pc s) b))
               (trans (cong (X.readMem (X.State.memory s)) addr-eq) (proj₁ comp))
    -- step 2: the pop-and-jump
    fetch-ret : X.fetch (compile-trace prog) (X.State.pc post-add) ≡ just ret
    fetch-ret = trans (cong (X.fetch (compile-trace prog)) (trans (sp-pc _+_ s (pc s) b) (cong (_+ spLen b) po)))
                      (trans (fetch-block-nth prog (fpc fs) (spLen b) (instr-ctrl (c-ret b)) ft)
                             (sp-drop b (ret ∷ []) (compile-trace (drop (suc (fpc fs)) prog))))
    post-ret : X.State
    post-ret = record post-add { regs = xwriteReg (X.State.regs post-add) rsp
                                          (X.readReg (X.State.regs post-add) rsp + slot-size)
                               ; pc = blk-off prog rpc }
    step-r : X.step-not-halted (compile-trace prog) post-add ≡ just post-ret
    step-r = step-ret {compile-trace prog} {post-add} {blk-off prog rpc} fetch-ret rd
    halt-a : X.State.halted post-add ≡ false
    halt-a = trans (sp-halt _+_ s (pc s) b) halt-s
    exec-eq : X.exec (length (Once.CCC.Target.X86-64.AbstractToX86.spAdj addF (slots b) ++ ret ∷ [])) (compile-trace prog) s ≡ just post-ret
    exec-eq = trans (sp-exec-add (compile-trace prog) s b (ret ∷ []) _ halt-s fetch-add no-wrap)
                    (exec-1 {compile-trace prog} {0} {post-add} {post-ret} halt-a step-r halt-a)
    -- THE CALLER'S BASE is one slot above that cell — `GapNext`, read through
    -- the frame list's shape.
    gap : frame-base FS (current-frame (falloc fs)) + slots (frame-slots (falloc fs)) + slot-size
        ≡ frame-base FS f₀
    gap = subst (λ fr → C.FlatCorrespondence.GapNext (frame-base FS (current-frame (falloc fs))
                                   + slots (frame-slots (falloc fs))) fr)
                feq (proj₁ (proj₂ comp))
    base-leave : saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs
               → frame-base FS (current-frame (leave-frame (falloc fs))) ≡ frame-base FS f₀
    base-leave e rewrite e = refl
    restores : X.readReg (xregs s) rsp + slots b + slot-size
             ≡ frame-base FS (current-frame (leave-frame (falloc fs)))
    restores = trans (cong (_+ slot-size) addr-s) (trans gap (sym (base-leave feq)))
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) post-ret
    dataPost = C.FlatCorrespondence.sim-ret b rpc rest fs s _ dc req ceq beq restores (sp-role-ret s (blk-off prog rpc) b)
    pco' : X.State.pc post-ret ≡ blk-off prog (fpc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))
    pco' = cong (blk-off prog) (sym (do-ret-pc-∷ b fs rpc rest req ceq beq))
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post-ret) (x86-64-link-claim post-ret)
                         (flink (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))
                         (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))) (AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)))
                         (fret (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))
    retPost = subst (λ m → C.FlatCorrespondence.RetAddrs (blk-off prog) m (λ a v → m a ≡ just v)
                              (flink (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))
                              (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))) (AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)))
                              (fret (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)))
                    (sym (sp-mem _+_ s (pc s) b))
              (subst (λ lk → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory s) (x86-64-link-claim s) lk
                              (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))) (AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)))
                              (fret (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)))
                    (sym lk-post)
                    (subst (C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory s) (x86-64-link-claim s) nothing
                              (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))) (AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))))
                           (sym (do-ret-fret-∷ b fs rpc rest req ceq beq))
                      (subst (λ a → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory s) (x86-64-link-claim s) nothing
                                      (C.FlatCorrespondence.frames-of a) (AllocState.marks a) rest)
                             (sym (do-ret-alloc b fs rpc rest req ceq beq))
                        (subst₂ (λ fr ms → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory s) (x86-64-link-claim s) nothing fr ms rest)
                                (sym (proj₁ (frames-leave feq))) (sym (proj₂ (frames-leave feq)))
                                (proj₂ (proj₂ comp))))))
      where frames-leave : saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs
                         → (C.FlatCorrespondence.frames-of (leave-frame (falloc fs)) ≡ saved-frames (falloc fs))
                           × (AllocState.marks (leave-frame (falloc fs)) ≡ C.FlatCorrespondence.mtl (AllocState.marks (falloc fs)))
            frames-leave e rewrite e = refl , refl
            -- a RETURN threads the link (`flinkView`), and it was `nothing`
            lk-post : flink (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) ≡ nothing
            lk-post = trans (flink-do-ret b (fret fs) fs) no-link

-- dealloc-stack: free n slots ↔ `add rsp, n*8`. At a full-frame exit
-- (frame-slots ≡ n), sim-dealloc-stack's post bound is vacuous. Uses step-add-ri.

-- push-frame / pop-frame: THE `%rbp` FRAME MODEL IS A FOSSIL. Their
-- `block-step-*` pair was deleted 2026-08-04 — flagged deletable on
-- 2026-07-31 ("now DEAD, nothing references them") and confirmed again here.
-- The live model is frameless and `%rsp`-relative, and Plan 0.63's closure
-- frames ride on `alloc-stack`/`dealloc-stack`, whose block-steps are kept
-- above precisely because `c-thunk`/`c-ret` compose from them.

-- load-const (int): Output := SV-Lit fits-int v ↔ `mov rax, imm v` (1 step).
-- With the enc-sv fix the immediate matches exactly (sim-load-const's out-eq = refl).
--
-- PLAN 0.70 PHASE D — THIS IS THE `lit-word` SEAM, AND IT IS NOW A PREMISE.
-- `lit-word : Carrier → Word` is the identity, which is only FAITHFUL for a
-- literal that fits in a machine word: the immediate field of a `mov` holds a
-- word, and the machine norms it. Before phase D this lemma silently concluded
-- that the register held `v` for ANY `v` — a register holding a value no
-- register can hold. Now the obligation is visible, and it is the honest one:
-- D054 makes `Int` a modular `Word`, so an elaborated literal is in range by
-- construction; the day that is threaded from the frontend, this premise is
-- discharged rather than assumed.
-- D115: the payload is a `ℤ` and the machine MATERIALISES it at its own
-- width. No new premise: `word-eq` already pins it.
bits-eq : 8 ℕ.* FrameSemantics.frame-word FS ≡ 64
bits-eq = cong (8 ℕ.*_) word-eq

-- (D812) the word 0 by `clr` (`xorl`: it writes the flags too, which no correspondence reads here)
block-step-load-const-clr : ∀ {hv : HeapView} prog fs s r (v : ℤ) → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-const fits-int v) r)
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-const fits-int v) r (floc fs) ≡ true
  → (IntW.fromℤ v ≡ᵇ 0) ≡ true
  → BlockStep hv prog fs s (instr-load (s-const fits-int v) r)
block-step-load-const-clr {hv} prog fs s r v cc h ft rr ok e =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-const r v fs s _ dc ok sr ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (Once.CCC.Target.X86-64.Syntax.clr (reg-for r))
    fetch-x86 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s)
                             ≡ just (if b then Once.CCC.Target.X86-64.Syntax.clr (reg-for r) else mov (reg (reg-for r)) (imm (IntW.fromℤ v)))) e
                  (trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) (instr-load (s-const fits-int v) r) ft))
    zero-eq : 0 ≡ IntW.fromℤ v
    zero-eq = sym (Data.Nat.Properties.≡ᵇ⇒≡ (IntW.fromℤ v) 0 (subst T (sym e) tt))
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r) 0 ; flags = mkflags true false false ; pc = pc s + 1 }
    sr : C.FlatCorrespondence.SetsRole s post (role-of r) (C.FlatCorrespondence.lit-word (AbstractExec.lit-value {FS} fits-int v))
    sr = subst (λ b → C.FlatCorrespondence.SetsRole s post (role-of r) (C.FlatCorrespondence.lit-word (OnceWord.Width.fromℤ b v)))
               (sym bits-eq)
               (subst (C.FlatCorrespondence.SetsRole s post (role-of r)) zero-eq
                  (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-const fits-int v) r (floc fs) ok}))
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = fetch-exec {compile-trace prog} {s} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-const fits-int v) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-const fits-int v) r) ft))

-- …any other word by `mov $v`
block-step-load-const-mov : ∀ {hv : HeapView} prog fs s r (v : ℤ) → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-const fits-int v) r)
  → AbstractExec.lit-value {FS} fits-int v < X.W.modulus
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-const fits-int v) r (floc fs) ≡ true
  → (IntW.fromℤ v ≡ᵇ 0) ≡ false
  → BlockStep hv prog fs s (instr-load (s-const fits-int v) r)
block-step-load-const-mov {hv} prog fs s r v cc h ft fits rr ok ez =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-const r v fs s _ dc ok sr ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (imm (IntW.fromℤ v)))
    fetch-x86 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s)
                             ≡ just (if b then Once.CCC.Target.X86-64.Syntax.clr (reg-for r) else mov (reg (reg-for r)) (imm (IntW.fromℤ v)))) ez
                  (trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) (instr-load (s-const fits-int v) r) ft))
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r) (IntW.fromℤ v) ; pc = pc s + 1 }
    fits64 : IntW.fromℤ v < X.W.modulus
    fits64 = subst (λ b → OnceWord.Width.fromℤ b v < X.W.modulus) bits-eq fits
    sr : C.FlatCorrespondence.SetsRole s post (role-of r) (C.FlatCorrespondence.lit-word (AbstractExec.lit-value {FS} fits-int v))
    sr = subst (λ b → C.FlatCorrespondence.SetsRole s post (role-of r) (C.FlatCorrespondence.lit-word (OnceWord.Width.fromℤ b v)))
               (sym bits-eq)
               (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-const fits-int v) r (floc fs) ok})
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = subst (λ w → X.step-not-halted (compile-trace prog) s
                       ≡ just (record s { regs = xwriteReg (xregs s) (reg-for r) w ; pc = pc s + 1 }))
                (X.WL.norm-id fits64)
                (step-mov-ri {compile-trace prog} {s} {(reg-for r)} {IntW.fromℤ v} fetch-x86)
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-const fits-int v) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-const fits-int v) r) ft))

block-step-load-const : ∀ {hv : HeapView} prog fs s r (v : ℤ) → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-const fits-int v) r)
  → AbstractExec.lit-value {FS} fits-int v < X.W.modulus
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-const fits-int v) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-const fits-int v) r)
block-step-load-const {hv} prog fs s r v cc h ft fits rr ok =
  go (IntW.fromℤ v ≡ᵇ 0) refl
  where
    go : ∀ b → (IntW.fromℤ v ≡ᵇ 0) ≡ b → BlockStep hv prog fs s (instr-load (s-const fits-int v) r)
    go true  e = block-step-load-const-clr prog fs s r v cc h ft rr ok e
    go false e = block-step-load-const-mov prog fs s r v cc h ft fits rr ok e

-- …and the FLOAT constant (D079): the same one-step immediate load, with
-- the IEEE-754 bit pattern. Was a divergence (`ud2` vs. a running abstract
-- machine); now the two machines agree instruction for instruction.
-- …and the same seam on the float side. Here the bound is TRUE BY CONSTRUCTION
-- — `float-bits` (as it was) is `primWord64ToNat` of a `Word64`, whose image is below 2⁶⁴ by
-- definition — but the standard library carries no such lemma, so it arrives as
-- a premise rather than a proof. That is the one place in phase D where a
-- premise stands in for something already known; it is discharged the day
-- `Data.Word.Properties` gains the bound.
block-step-load-const-float : ∀ {hv : HeapView} prog fs s r (v : Decimal) → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-const fits-float v) r)
  -- Stated in the INTERFACE's language (`lit-value`, the machine's own
  -- materialisation) rather than the emitter's, so `BlockSteps` needs no
  -- adapter. `fmt-eq` converts, once, below.
  → AbstractExec.lit-value {FS} fits-float v < X.W.modulus
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-const fits-float v) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-const fits-float v) r)
block-step-load-const-float {hv} prog fs s r v cc h ft fits rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-const-float r v fs s _ dc ok sr ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (imm (round binary64 v)))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-load (s-const fits-float v) r) ft)
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r) (round binary64 v) ; pc = pc s + 1 }
    -- The premise speaks of `float-format FS`; `norm-id` needs the emitter's
    -- concrete format. One `subst`, and `fmt-eq` has done its job.
    fits64 : (round binary64) v < X.W.modulus
    fits64 = subst (λ F → round F v < X.W.modulus) fmt-eq fits
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = subst (λ w → X.step-not-halted (compile-trace prog) s
                       ≡ just (record s { regs = xwriteReg (xregs s) (reg-for r) w ; pc = pc s + 1 }))
                (X.WL.norm-id fits64)
                (step-mov-ri {compile-trace prog} {s} {(reg-for r)} {(round binary64) v} fetch-x86)
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-const fits-float v) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-const fits-float v) r) ft))
    -- `rewrite` cannot be used here: it would generalise `float-format FS`
    -- over the whole type, `post` included, and the abstraction fails.
    sr : C.FlatCorrespondence.SetsRole s post (role-of r) (C.FlatCorrespondence.lit-word (AbstractExec.lit-value {FS} fits-float v))
    sr = subst (λ F → C.FlatCorrespondence.SetsRole s post (role-of r) (C.FlatCorrespondence.lit-word (round F v)))
               (sym fmt-eq)
               (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-const fits-float v) r (floc fs) ok})

-- load-code-addr: Output := SV-Code n ↔ `lea rax, .L_thunk_n(%rip)`.
--
-- D096: the concrete `lea` RESOLVES the label now, so this dispatches on that
-- resolution exactly as `block-step-c-jmp` does on `find-label`. A label with
-- no body halts on both sides — but that route is unreachable for emitted code
-- and is not claimed here; the premise pins the found case, which is the only
-- one codegen produces.
block-step-load-code-addr : ∀ {hv : HeapView} prog fs s r n j → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-code n) r)
  → X.find-label (compile-trace prog) (thunk n) ≡ just j
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-code n) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-code n) r)
block-step-load-code-addr {hv} prog fs s r n j cc h ft fl rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-code-addr r n j fs s _ dc ok (code-eq cc n j fl) (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-code n) r (floc fs) ok})
                          ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (lea (reg-for r) (rip+label n))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-load (s-code n) r) ft)
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r) j ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-lea-label {compile-trace prog} {s} {(reg-for r)} {n} {j} fetch-x86 fl
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-code n) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-code n) r) ft))

-- save-closure-reg: abstract identity ↔ `mov r12, rdi`. r12 is untracked, so the
-- whole FlatCorr copies through (sim-save-closure-reg).
block-step-save-closure-reg : ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just instr-save-closure-reg
  → reg-ok (regs (floc fs)) Input1 ≡ true
  → BlockStep hv prog fs s instr-save-closure-reg
block-step-save-closure-reg {hv} prog fs s cc h ft ok =
  post , exec-eq , subst (λ b → CompiledCorr hv prog (save-closure-at b fs) post) (sym ok) (record
    { dataCorr = subst (λ b → C.FlatCorrespondence.FlatCorr hv (save-closure-at b fs) post) ok (C.FlatCorrespondence.sim-save-closure-reg fs s _ dc ok (C.sets-role-x86 s role-clos _ _ _))
    ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc })
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg r12) (reg rdi))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) instr-save-closure-reg ft)
    post : X.State
    post = record s { regs = xwriteReg (xregs s) r12 (xreadReg (xregs s) rdi) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-rr {compile-trace prog} {s} {r12} {rdi} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (suc (fpc fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) instr-save-closure-reg ft))

-- worklist-push / worklist-pop: their abstract semantics + x86 lowering are
-- IDENTICAL to store-at-slot / load-from-slot respectively (SMCore/AbstractToX86),
-- so flat-exec-instr reduces the same way and the sim-* lemmas are reused verbatim.


-- store-indirect: *Input1 := Output ↔ `mov [rdi], rax`. step-mov-mr writes
-- the RAW register values (readReg rdi / readReg rax); sim-store-indirect's
-- post has the ENCODED values (haddr hv hl / enc-sv Output) — bridge the two
-- post-states via in1-eq + out-eq, then transport the data correspondence.

-- store-indirect-suc: *(sucLoc Input1) := Output ↔ `mov [rdi+slot], rax`.
-- Like store-indirect + the address law C.haddr-suc hv for the +slot offset.

-- plan 0.123 B.4 α: load-at k ↔ `mov rax, [rdi + 8k]`; the address is the
-- slot law iterated (`C.FlatCorrespondence.haddr-offset`).
block-step-load-at : ∀ {hv : HeapView} prog fs s r′ r k hl w → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-at r′ k)) r)
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
  → HDom hv (offsetHL hl k)
  → C.FlatCorrespondence.InMem (offsetHL hl k)
  → heapMem (floc fs) (offsetHL hl k) ≡ just w
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-at r′ k)) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-word (p-at r′ k)) r)
block-step-load-at {hv} prog fs s r′ r k hl w cc h ft i-eq live im h-eq rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-at r′ r k hl w fs s _ dc ok i-eq h-eq (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-at r′ k)) r (floc fs) ok}) ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (mem (base+disp (reg-for r′) (slot-to-disp k))))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-load (s-word (p-at r′ k)) r) ft)
    rdi-val : xreadReg (xregs s) (reg-for r′) ≡ haddr hv hl
    rdi-val = trans (reg-at dc r′ {C.FlatCorrespondence.load-src-valid rr (s-word (p-at r′ k)) r (floc fs) ok r′ refl}) (cong (C.FlatCorrespondence.enc-sv hv) i-eq)
    addr-eq : X.effectiveAddr s (base+disp (reg-for r′) (slot-to-disp k)) ≡ haddr hv (offsetHL hl k)
    addr-eq = trans (cong (_+ slot-to-disp k) rdi-val) (sym (C.FlatCorrespondence.haddr-offset hv hl k))
    rd : X.readMem (memory s) (X.effectiveAddr s (base+disp (reg-for r′) (slot-to-disp k))) ≡ just (C.FlatCorrespondence.enc-sv hv w)
    rd = trans (cong (X.readMem (memory s)) addr-eq) (C.FlatCorrespondence.FlatCorr.heap-eq dc (offsetHL hl k) im h-eq)
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r) (C.FlatCorrespondence.enc-sv hv w) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-rm {compile-trace prog} {s} {(reg-for r)} {base+disp (reg-for r′) (slot-to-disp k)} {C.FlatCorrespondence.enc-sv hv w} fetch-x86 rd
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-at r′ k)) r) ft))

-- plan 0.123 B.4 α: addr-at k ↔ `lea rax, [rdi + 8k]`, the address of a cell of
-- its block (`lea` is not an add, so nothing wraps — as `lea-slot`).
block-step-addr-at : ∀ {hv : HeapView} prog fs s r′ r k hl → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-addr-at r′ k) r)
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
  → HDom hv (offsetHL hl k)
  → in-block? (block-size (falloc fs)) (AtDynamic (offsetHL hl k)) ≡ true
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-addr-at r′ k) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-addr-at r′ k) r)
block-step-addr-at {hv} prog fs s r′ r k hl cc h ft i-eq live ib rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-addr-at r′ r k hl fs s post dc ok i-eq ib (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-addr-at r′ k) r (floc fs) ok})
                          ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (lea (reg-for r) (base+disp (reg-for r′) (slot-to-disp k)))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-load (s-addr-at r′ k) r) ft)
    rdi-val : xreadReg (xregs s) (reg-for r′) ≡ haddr hv hl
    rdi-val = trans (reg-at dc r′ {C.FlatCorrespondence.load-src-valid rr (s-addr-at r′ k) r (floc fs) ok r′ refl}) (cong (C.FlatCorrespondence.enc-sv hv) i-eq)
    addr-eq : X.effectiveAddr s (base+disp (reg-for r′) (slot-to-disp k)) ≡ haddr hv (offsetHL hl k)
    addr-eq = trans (cong (_+ slot-to-disp k) rdi-val) (sym (C.FlatCorrespondence.haddr-offset hv hl k))
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r) (haddr hv (offsetHL hl k)) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = subst (λ w → X.step-not-halted (compile-trace prog) s
                       ≡ just (record s { regs = xwriteReg (xregs s) (reg-for r) w ; pc = pc s + 1 }))
                addr-eq
                (step-lea {compile-trace prog} {s} {(reg-for r)} {(reg-for r′)} {slot-to-disp k} fetch-x86)
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-addr-at r′ k) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-addr-at r′ k) r) ft))

-- plan 0.123 B.4 α: store-at k ↔ `mov [rdi + 8k], rax`, a cell of its block.
block-step-store-at : ∀ {hv : HeapView} prog fs s r r′ k hl → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-store r (p-at r′ k))
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
  → HDom hv (offsetHL hl k)
  → C.FlatCorrespondence.InMem (offsetHL hl k)
  → in-block? (live-size (falloc fs)) (AtDynamic (offsetHL hl k)) ≡ true
  → writeLoc (floc fs) (AtDynamic (offsetHL hl k)) (readReg (regs (floc fs)) r)
    ≡ writeLocToHeap (floc fs) (offsetHL hl k) (readReg (regs (floc fs)) r)
  → C.FlatCorrespondence.RegsReal → AbstractExec.store-ok? {FS} r (p-at r′ k) (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-store r (p-at r′ k))
block-step-store-at {hv} prog fs s r r′ k hl cc h ft i-eq live im ib guard rr ok =
  post , exec-eq , record { dataCorr = dataPost ; pc-off = pco'
                          ; ret-eq = subst (λ m → C.FlatCorrespondence.RetAddrs (blk-off prog) m
                                                    (λ ad w → m ad ≡ just w) (flink fs)
                                                    (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                                           (cong₂ (writeMem (memory s)) (sym addr-val) refl)
                                           (ret-heap-store prog fs s (haddr hv (offsetHL hl k)) _ cc
                                              (≤-trans (C.FlatCorrespondence.HeapView.dom-below hv live) (C.FlatCorrespondence.HeapView.front-lo hv)))
                          ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (mem (base+disp (reg-for r′) (slot-to-disp k))) (reg (reg-for r)))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-store r (p-at r′ k)) ft)
    rdi-val : xreadReg (xregs s) (reg-for r′) ≡ haddr hv hl
    rdi-val = trans (reg-at dc r′ {C.FlatCorrespondence.store-at-valid rr r r′ k (floc fs) ok}) (cong (C.FlatCorrespondence.enc-sv hv) i-eq)
    addr-val : xreadReg (xregs s) (reg-for r′) + slot-to-disp k ≡ haddr hv (offsetHL hl k)
    addr-val = trans (cong (_+ slot-to-disp k) rdi-val) (sym (C.FlatCorrespondence.haddr-offset hv hl k))
    post : X.State
    post = record s { memory = writeMem (memory s) (X.effectiveAddr s (base+disp (reg-for r′) (slot-to-disp k))) (xreadReg (xregs s) (reg-for r))
                    ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-mr {compile-trace prog} {s} {base+disp (reg-for r′) (slot-to-disp k)} {(reg-for r)} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    post-eq : post ≡ mkstate (xregs s) (writeMem (memory s) (haddr hv (offsetHL hl k)) (C.FlatCorrespondence.enc-sv hv (readReg (regs (floc fs)) r)))
                             (flags s) (pc s + 1) (xhalted s)
    post-eq = cong (λ m → mkstate (xregs s) m (flags s) (pc s + 1) (xhalted s))
                   (cong₂ (writeMem (memory s)) addr-val (reg-at dc r {C.FlatCorrespondence.store-val-valid rr r (p-at r′ k) (floc fs) ok refl}))
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-at r′ k)) prog fs) post
    dataPost = subst (C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-at r′ k)) prog fs)) (sym post-eq)
                     (C.FlatCorrespondence.sim-store-at r r′ k hl fs s _ dc ok i-eq live ib guard im (C.sets-mem-x86 s _ _ _ _))
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-store r (p-at r′ k)) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-store r (p-at r′ k)) ft))

-- D470/D472: the allocator record's word k ↔ `mov rax, once_alloc_record+8k(%rip)` /
-- `mov once_alloc_record+8k(%rip), rax`: the record's symbol is `heap-base` in the model, where
-- the record is (`rec-cell-addr`).
-- D818: x86-64 keeps the record's word `head-reg-word` in `%r14` (`recOf`): a cell of memory is not it (`InMem`)
rec-inmem : ∀ k → (k ≡ᵇ head-reg-word) ≡ false → C.FlatCorrespondence.InMem (C.FlatCorrespondence.rec-cell k)
rec-inmem k e _ q = no (subst (λ j → (j ≡ᵇ head-reg-word) ≡ false) (cong HeapLocation.heap-offset q) e)
  where no : (head-reg-word ≡ᵇ head-reg-word) ≡ false → ⊥
        no ()

-- …the head word: `mov %r14, r`
block-step-load-rec-hd : ∀ {hv : HeapView} prog fs s r k w → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-rec k)) r)
  → heapMem (floc fs) (heap-loc (mkHeapRef 0) k) ≡ just w
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-rec k)) r (floc fs) ≡ true
  → (k ≡ᵇ head-reg-word) ≡ true → k ≡ head-reg-word
  → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
block-step-load-rec-hd {hv} prog fs s r k w cc h ft h-eq rr ok e q =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-rec r k w fs s _ dc ok h-eq
                                         (subst (C.FlatCorrespondence.SetsRole s post (role-of r)) r14-val
                                            (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-rec k)) r (floc fs) ok}))
                          ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (reg r14))
    fetch-x86 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (recOf b k))) e
                  (trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft))
    r14-val : xreadReg (xregs s) r14 ≡ C.FlatCorrespondence.enc-sv hv w
    r14-val = C.FlatCorrespondence.FlatCorr.head-eq dc tt (subst (λ j → heapMem (floc fs) (heap-loc (mkHeapRef 0) j) ≡ just w) q h-eq)
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r) (xreadReg (xregs s) r14) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-rr {compile-trace prog} {s} {reg-for r} {r14} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-rec k)) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft))

-- …a word of memory
block-step-load-rec-mem : ∀ {hv : HeapView} prog fs s r k w → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-rec k)) r)
  → heapMem (floc fs) (heap-loc (mkHeapRef 0) k) ≡ just w
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-rec k)) r (floc fs) ≡ true
  → (k ≡ᵇ head-reg-word) ≡ false
  → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
block-step-load-rec-mem {hv} prog fs s r k w cc h ft h-eq rr ok ehd =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-rec r k w fs s _ dc ok h-eq (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-rec k)) r (floc fs) ok}) ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    m = rip+sym alloc-record-symbol (slot-to-disp k)
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (mem m))
    fetch-x86 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (recOf b k))) ehd
                  (trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft))
    addr-eq : X.effectiveAddr s m ≡ haddr hv (C.FlatCorrespondence.rec-cell k)
    addr-eq = sym (C.FlatCorrespondence.rec-cell-addr hv k (C.FlatCorrespondence.FlatCorr.dom-written dc (C.FlatCorrespondence.rec-cell k) h-eq))
    rd : X.readMem (memory s) (X.effectiveAddr s m) ≡ just (C.FlatCorrespondence.enc-sv hv w)
    rd = trans (cong (X.readMem (memory s)) addr-eq) (C.FlatCorrespondence.FlatCorr.heap-eq dc (C.FlatCorrespondence.rec-cell k) (rec-inmem k ehd) h-eq)
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r) (C.FlatCorrespondence.enc-sv hv w) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-rm {compile-trace prog} {s} {(reg-for r)} {m} {C.FlatCorrespondence.enc-sv hv w} fetch-x86 rd
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-rec k)) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft))

block-step-load-rec : ∀ {hv : HeapView} prog fs s r k w → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-rec k)) r)
  → heapMem (floc fs) (heap-loc (mkHeapRef 0) k) ≡ just w
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-rec k)) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
block-step-load-rec {hv} prog fs s r k w cc h ft h-eq rr ok = go (k ≡ᵇ head-reg-word) refl
  where
    go : ∀ b → (k ≡ᵇ head-reg-word) ≡ b → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
    go false e = block-step-load-rec-mem prog fs s r k w cc h ft h-eq rr ok e
    go true  e = block-step-load-rec-hd prog fs s r k w cc h ft h-eq rr ok e
                   (Data.Nat.Properties.≡ᵇ⇒≡ k head-reg-word (subst T (sym e) tt))

-- D769: …a word stored dead: the arch reads the word its store left (`rdead-def`)
-- …the head word: `mov %r14, r`, whatever word it holds
block-step-load-rec-dead-hd : ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-rec k)) r)
  → heapMem (floc fs) (heap-loc (mkHeapRef 0) k) ≡ nothing
  → LocState.rdead (floc fs) k ≡ true
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-rec k)) r (floc fs) ≡ true
  → (k ≡ᵇ head-reg-word) ≡ true
  → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
block-step-load-rec-dead-hd {hv} prog fs s r k cc h ft h-eq d rr ok e =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-rec-dead r k fs s _ dc ok h-eq d (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-rec k)) r (floc fs) ok})
                          ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (reg r14))
    fetch-x86 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (recOf b k))) e
                  (trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft))
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r) (xreadReg (xregs s) r14) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-rr {compile-trace prog} {s} {reg-for r} {r14} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-rec k)) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft))

-- …a word of memory
block-step-load-rec-dead-mem : ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-rec k)) r)
  → heapMem (floc fs) (heap-loc (mkHeapRef 0) k) ≡ nothing
  → LocState.rdead (floc fs) k ≡ true
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-rec k)) r (floc fs) ≡ true
  → (k ≡ᵇ head-reg-word) ≡ false
  → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
block-step-load-rec-dead-mem {hv} prog fs s r k cc h ft h-eq d rr ok ehd = go (C.FlatCorrespondence.FlatCorr.rdead-def dc k (rec-inmem k ehd) d)
  where
    dc = dataCorr cc ; po = pc-off cc
    m = rip+sym alloc-record-symbol (slot-to-disp k)
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (mem m))
    fetch-x86 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (recOf b k))) ehd
                  (trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft))
    pco′ : ∀ (post : X.State) → X.State.pc post ≡ pc s + 1 → X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-rec k)) r) prog fs))
    pco′ post e = trans e (trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft)))
    go : C.FlatCorrespondence.RecDef (memory s) k → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
    go (rw , w′ , rd) =
      post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-rec-dead r k fs s _ dc ok h-eq d (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-rec k)) r (floc fs) ok})
                              ; pc-off = pco′ post refl ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
      where
        post : X.State
        post = record s { regs = xwriteReg (xregs s) (reg-for r) w′ ; pc = pc s + 1 }
        snh : X.step-not-halted (compile-trace prog) s ≡ just post
        snh = step-mov-rm {compile-trace prog} {s} {(reg-for r)} {m} {w′} fetch-x86 rd
        exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
        exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s

block-step-load-rec-dead : ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-rec k)) r)
  → heapMem (floc fs) (heap-loc (mkHeapRef 0) k) ≡ nothing
  → LocState.rdead (floc fs) k ≡ true
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-rec k)) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
block-step-load-rec-dead {hv} prog fs s r k cc h ft h-eq d rr ok = by (k ≡ᵇ head-reg-word) refl
  where
    by : ∀ b → (k ≡ᵇ head-reg-word) ≡ b → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
    by false e = block-step-load-rec-dead-mem prog fs s r k cc h ft h-eq d rr ok e
    by true  e = block-step-load-rec-dead-hd prog fs s r k cc h ft h-eq d rr ok e

-- …the head word: `mov r, %r14` — no memory written
block-step-store-rec-hd : ∀ {hv : HeapView} prog fs s r → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-store r (p-rec head-reg-word))
  → RecW head-reg-word
  → C.FlatCorrespondence.RegsReal → AbstractExec.store-ok? {FS} r (p-rec head-reg-word) (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-store r (p-rec head-reg-word))
block-step-store-rec-hd {hv} prog fs s r cc h ft lt rr ok =
  post , exec-eq , record { dataCorr = dataPost ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    i = instr-store r (p-rec head-reg-word)
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg r14) (reg (reg-for r)))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) i ft)
    post : X.State
    post = record s { regs = xwriteReg (xregs s) r14 (xreadReg (xregs s) (reg-for r)) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-rr {compile-trace prog} {s} {r14} {reg-for r} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr i prog fs) post
    dataPost = by (reg-ok (regs (floc fs)) r) refl
      where
        by : ∀ b → reg-ok (regs (floc fs)) r ≡ b → C.FlatCorrespondence.FlatCorr hv (flat-exec-instr i prog fs) post
        by true e = C.FlatCorrespondence.sim-store-rec-hd r fs s post dc tt ok e lt (store-guard fs r (C.FlatCorrespondence.rec-cell head-reg-word))
                      (subst (C.FlatCorrespondence.SetsRole s post role-hd) (reg-at dc r {C.FlatCorrespondence.rec-val-valid rr r head-reg-word (floc fs) ok e})
                         (C.sets-role-x86 s role-hd _ _ _ {tt}))
        by false e = C.FlatCorrespondence.sim-store-rec-hd-dead r fs s post dc tt ok e (C.sets-role-x86 s role-hd _ _ _ {tt})
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr i prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) i ft))

-- …a word of memory
block-step-store-rec-mem : ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-store r (p-rec k))
  → RecW k
  → C.FlatCorrespondence.RegsReal → AbstractExec.store-ok? {FS} r (p-rec k) (floc fs) ≡ true
  → (k ≡ᵇ head-reg-word) ≡ false
  → BlockStep hv prog fs s (instr-store r (p-rec k))
block-step-store-rec-mem {hv} prog fs s r k cc h ft lt rr ok ehd =
  post , exec-eq , record { dataCorr = dataPost ; pc-off = pco'
                          ; ret-eq = subst (λ mm → C.FlatCorrespondence.RetAddrs (blk-off prog) mm
                                                    (λ ad w → mm ad ≡ just w) (flink fs)
                                                    (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                                           (cong₂ (writeMem (memory s)) (sym addr-eq) refl)
                                           (ret-heap-store prog fs s (haddr hv cell) _ cc
                                              (≤-trans (C.FlatCorrespondence.HeapView.dom-below hv live) (C.FlatCorrespondence.HeapView.front-lo hv)))
                          ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    cell = C.FlatCorrespondence.rec-cell k
    live = C.FlatCorrespondence.HeapView.rec-dom hv k lt
    m = rip+sym alloc-record-symbol (slot-to-disp k)
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (mem m) (reg (reg-for r)))
    fetch-x86 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (recOf b k) (reg (reg-for r)))) ehd
                  (trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) (instr-store r (p-rec k)) ft))
    addr-eq : X.effectiveAddr s m ≡ haddr hv cell
    addr-eq = sym (C.FlatCorrespondence.rec-cell-addr hv k live)
    post : X.State
    post = record s { memory = writeMem (memory s) (X.effectiveAddr s m) (xreadReg (xregs s) (reg-for r))
                    ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-mr {compile-trace prog} {s} {m} {(reg-for r)} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    -- (D769: a written register stores its value's word, an unwritten one some word, stored dead)
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-rec k)) prog fs) post
    dataPost = by (reg-ok (regs (floc fs)) r) refl
      where
        by : ∀ b → reg-ok (regs (floc fs)) r ≡ b → C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-rec k)) prog fs) post
        by true e = subst (C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-rec k)) prog fs)) (sym post-eq)
                      (C.FlatCorrespondence.sim-store-rec r k fs s _ dc ok e lt (rec-inmem k ehd) (store-guard fs r cell) (C.sets-mem-x86 s _ _ _ _))
          where
            post-eq : post ≡ mkstate (xregs s) (writeMem (memory s) (haddr hv cell) (C.FlatCorrespondence.enc-sv hv (readReg (regs (floc fs)) r)))
                                     (flags s) (pc s + 1) (xhalted s)
            post-eq = cong (λ mm → mkstate (xregs s) mm (flags s) (pc s + 1) (xhalted s))
                           (cong₂ (writeMem (memory s)) addr-eq (reg-at dc r {C.FlatCorrespondence.rec-val-valid rr r k (floc fs) ok e}))
        by false e = subst (C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-rec k)) prog fs)) (sym post-eq)
                       (C.FlatCorrespondence.sim-store-rec-dead r k fs s _ dc ok e lt (rec-inmem k ehd) (C.sets-mem-x86 s _ _ _ _))
          where
            post-eq : post ≡ mkstate (xregs s) (writeMem (memory s) (haddr hv cell) (xreadReg (xregs s) (reg-for r)))
                                     (flags s) (pc s + 1) (xhalted s)
            post-eq = cong (λ mm → mkstate (xregs s) mm (flags s) (pc s + 1) (xhalted s))
                           (cong₂ (writeMem (memory s)) addr-eq refl)
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-store r (p-rec k)) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-store r (p-rec k)) ft))

block-step-store-rec : ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-store r (p-rec k))
  → RecW k
  → C.FlatCorrespondence.RegsReal → AbstractExec.store-ok? {FS} r (p-rec k) (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-store r (p-rec k))
block-step-store-rec {hv} prog fs s r k cc h ft lt rr ok = by (k ≡ᵇ head-reg-word) refl
  where
    hd : ∀ k → k ≡ head-reg-word → fetch prog (fpc fs) ≡ just (instr-store r (p-rec k)) → RecW k
       → AbstractExec.store-ok? {FS} r (p-rec k) (floc fs) ≡ true → BlockStep hv prog fs s (instr-store r (p-rec k))
    hd .head-reg-word refl ft′ lt′ ok′ = block-step-store-rec-hd prog fs s r cc h ft′ lt′ rr ok′
    by : ∀ b → (k ≡ᵇ head-reg-word) ≡ b → BlockStep hv prog fs s (instr-store r (p-rec k))
    by false e = block-step-store-rec-mem prog fs s r k cc h ft lt rr ok e
    by true  e = hd k (Data.Nat.Properties.≡ᵇ⇒≡ k head-reg-word (subst T (sym e) tt)) ft lt ok

-- D454: the three offset forms through a STACK pointer — the same instruction,
-- the slot of a live frame's window (the gate's outcome) in place of a cell
block-step-load-at-stack : ∀ {hv : HeapView} prog fs s r′ r k f j w → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-at r′ k)) r)
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtStack f j)
  → ExecFinal.frame-gate {FS} (falloc fs) k (just (AtStack f j)) ≡ just (AtStack f j)
  → LocState.stackMem (floc fs) f (k + j) ≡ just w
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-at r′ k)) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-word (p-at r′ k)) r)
block-step-load-at-stack {hv} prog fs s r′ r k f j w cc h ft i-eq g h-eq rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-at-stack r′ r k f j w fs s _ dc ok i-eq g h-eq (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-at r′ k)) r (floc fs) ok})
                          ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for r)) (mem (base+disp (reg-for r′) (slot-to-disp k))))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-load (s-word (p-at r′ k)) r) ft)
    rd : X.readMem (memory s) (X.effectiveAddr s (base+disp (reg-for r′) (slot-to-disp k))) ≡ just (C.FlatCorrespondence.enc-sv hv w)
    rd = trans (cong (λ a → X.readMem (memory s) (a + slot-to-disp k)) (cong (xreadReg (xregs s)) (C.reg-for-areg r′)))
               (C.FlatCorrespondence.stack-read r′ {C.FlatCorrespondence.load-src-valid rr (s-word (p-at r′ k)) r (floc fs) ok r′ refl} k f j w dc i-eq g h-eq)
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r) (C.FlatCorrespondence.enc-sv hv w) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-rm {compile-trace prog} {s} {(reg-for r)} {base+disp (reg-for r′) (slot-to-disp k)} {C.FlatCorrespondence.enc-sv hv w} fetch-x86 rd
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-at r′ k)) r) ft))

block-step-store-at-stack : ∀ {hv : HeapView} prog fs s r r′ k f j → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-store r (p-at r′ k))
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtStack f j)
  → ExecFinal.frame-gate {FS} (falloc fs) k (just (AtStack f j)) ≡ just (AtStack f j)
  → C.FlatCorrespondence.RegsReal → AbstractExec.store-ok? {FS} r (p-at r′ k) (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-store r (p-at r′ k))
block-step-store-at-stack {hv} prog fs s r r′ k f j cc h ft i-eq g rr ok =
  post , exec-eq , record { dataCorr = dataPost ; pc-off = pco'
                          ; ret-eq = subst (λ m → C.FlatCorrespondence.RetAddrs (blk-off prog) m
                                                    (λ ad w → m ad ≡ just w) (flink fs)
                                                    (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                                           (cong₂ (writeMem (memory s)) (sym addr-val) refl)
                                           (C.FlatCorrespondence.ret-write-in-window (blk-off prog) (X.State.memory s)
                                              (x86-64-link-claim s) (λ ad w → writeMem (X.State.memory s) A _ ad ≡ just w)
                                              (flink fs) (LocState.stackMem (floc fs)) _ (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs) f (k + j)
                                              (C.FlatCorrespondence.gate-win (falloc fs) k f j g)
                                              (λ c w ne p → trans (C.FlatCorrespondence.read-write-miss (X.State.memory s) A _ c ne) p)
                                              (C.FlatCorrespondence.FlatCorr.stack-eq dc) (ret-eq cc))
                          ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    A = frame-base FS f + slot-to-disp (k + j)
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (mem (base+disp (reg-for r′) (slot-to-disp k))) (reg (reg-for r)))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-store r (p-at r′ k)) ft)
    addr-val : xreadReg (xregs s) (reg-for r′) + slot-to-disp k ≡ A
    addr-val = trans (cong (λ a → a + slot-to-disp k) (cong (xreadReg (xregs s)) (C.reg-for-areg r′))) (C.FlatCorrespondence.stack-addr r′ {C.FlatCorrespondence.store-at-valid rr r r′ k (floc fs) ok} k f j dc i-eq)
    post : X.State
    post = record s { memory = writeMem (memory s) (X.effectiveAddr s (base+disp (reg-for r′) (slot-to-disp k))) (xreadReg (xregs s) (reg-for r))
                    ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-mr {compile-trace prog} {s} {base+disp (reg-for r′) (slot-to-disp k)} {(reg-for r)} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    post-eq : post ≡ mkstate (xregs s) (writeMem (memory s) A (C.FlatCorrespondence.enc-sv hv (readReg (regs (floc fs)) r)))
                             (flags s) (pc s + 1) (xhalted s)
    post-eq = cong (λ m → mkstate (xregs s) m (flags s) (pc s + 1) (xhalted s))
                   (cong₂ (writeMem (memory s)) addr-val (reg-at dc r {C.FlatCorrespondence.store-val-valid rr r (p-at r′ k) (floc fs) ok refl}))
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-at r′ k)) prog fs) post
    dataPost = subst (C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-at r′ k)) prog fs)) (sym post-eq)
                     (C.FlatCorrespondence.sim-store-at-stack r r′ k f j fs s _ dc ok i-eq g (C.sets-mem-x86 s _ _ _ _))
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-store r (p-at r′ k)) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-store r (p-at r′ k)) ft))

-- store-at-slot: stack[current-frame, slot] := Output ↔ `mov [rsp+disp], rax`.
-- step-mov-mr writes the RAW rax; sim-store-at-slot's post has enc-sv Output —
-- bridge via out-eq (the address is rsp+disp, definitional, no register bridge).
-- The stack/heap disjointness (`disj`) is threaded to sim-store-at-slot.
block-step-store-slot : ∀ {hv : HeapView} prog fs s r slot → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-store r (p-slot slot))
  → slot < frame-slots (falloc fs)   -- the written slot is inside this frame (D085)
  → (∀ hl' → HDom hv hl' → (X.readReg (xregs s) rsp + slot-to-disp slot ≡ haddr hv hl') → ⊥)
  → C.FlatCorrespondence.RegsReal → AbstractExec.store-ok? {FS} r (p-slot slot) (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-store r (p-slot slot))
block-step-store-slot {hv} prog fs s r slot cc h ft slot<ns disj rr ok =
  post , exec-eq , record { dataCorr = dataPost ; pc-off = pco'
                          ; ret-eq = ret-at G (ret-slot-store prog fs s slot _ cc slot<ns)
                          ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    G : flat-exec-instr (instr-store r (p-slot slot)) prog fs ≡ straight-go (instr-store r (p-slot slot)) fs
    G = slot-go (instr-store r (p-slot slot)) prog fs refl slot<ns
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s)
              ≡ just (mov (mem (base+disp rsp (slot-to-disp slot))) (reg (reg-for r)))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-store r (p-slot slot)) ft)
    post : X.State
    post = record s { memory = writeMem (memory s) (X.effectiveAddr s (base+disp rsp (slot-to-disp slot)))
                                        (xreadReg (xregs s) (reg-for r))
                    ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-mr {compile-trace prog} {s} {base+disp rsp (slot-to-disp slot)} {(reg-for r)} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    post-eq : post ≡ mkstate (xregs s)
                             (writeMem (memory s) (X.readReg (xregs s) rsp + slot-to-disp slot)
                                       (C.FlatCorrespondence.enc-sv hv (readReg (regs (floc fs)) r)))
                             (flags s) (pc s + 1) (xhalted s)
    post-eq = cong (λ v → mkstate (xregs s)
                            (writeMem (memory s) (X.readReg (xregs s) rsp + slot-to-disp slot) v)
                            (flags s) (pc s + 1) (xhalted s))
                   (reg-at dc r {C.FlatCorrespondence.store-val-valid rr r (p-slot slot) (floc fs) ok refl})
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-slot slot)) prog fs) post
    dataPost = subst (C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-slot slot)) prog fs)) (sym post-eq)
                     (C.FlatCorrespondence.sim-store-slot r slot fs s _ dc ok slot<ns disj (C.sets-mem-x86 s _ _ _ _))
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-store r (p-slot slot)) prog fs))
    pco' = trans (trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-store r (p-slot slot)) ft))) (cong (λ z → blk-off prog (fpc z)) (sym G))


-- plan 0.108: `out-nz` ↔ `cmp rax, 1 ; sbb rax, rax ; add rax, 1`. CF is
-- `rax <u 1`, i.e. `rax = 0`; `sbb` leaves `−CF`, `add` leaves `1 − CF` — the
-- word's truth as a tag (`Word.sbb-zero` / `sbb-pos`, per value of CF).
block-step-out-nz : ∀ {hv : HeapView} prog fs s w → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-reg-op out-nz)
  → readReg (regs (floc fs)) Output ≡ SV-Lit fits-int w
  → nz-gate (regs (floc fs)) ≡ true
  → xreadReg (xregs s) rax < X.W.modulus
  → BlockStep hv prog fs s (instr-reg-op out-nz)
block-step-out-nz {hv} prog fs s w cc h ft o-eq ok rng =
  -- D367: `out-nz` steps only on an `Int` word — `o-eq` says this is one.
  post , exec-eq , subst (λ fs' → CompiledCorr hv prog fs' post) (sym nz-eq) (record
    { dataCorr = subst (λ t → C.FlatCorrespondence.FlatCorr hv t post) (straight-pass (instr-reg-op out-nz) fs ok)
                       (C.FlatCorrespondence.sim-out-nz w fs s _ dc ok o-eq (C.sets-role-x86 s role-out _ _ _))
    ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc })
  where
    nz-eq : flat-exec-instr (instr-reg-op out-nz) prog fs ≡ straight-go (instr-reg-op out-nz) fs
    nz-eq = trans (cong (λ v → do-nz v fs) o-eq) (straight-pass (instr-reg-op out-nz) fs ok)
    dc = dataCorr cc ; po = pc-off cc
    x : ℕ
    x = xreadReg (xregs s) rax
    x≡w : x ≡ w
    x≡w = trans (C.FlatCorrespondence.FlatCorr.out-eq dc (nz-out (regs (floc fs)) ok)) (cong (C.FlatCorrespondence.enc-sv hv) o-eq)
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    t : ℕ
    t = if w Data.Nat.≡ᵇ 0 then 0 else 1
    -- the three instructions
    f1 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (cmp (reg rax) (imm 1))
    f1 = trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) (instr-reg-op out-nz) ft)
    s1 : X.State
    s1 = record s { flags = mkflags (x Data.Nat.≡ᵇ X.W.norm 1) (x X.<ᵇ X.W.norm 1) (x X.W.<ˢ X.W.norm 1) ; pc = pc s + 1 }
    st1 : X.step-not-halted (compile-trace prog) s ≡ just s1
    st1 = step-cmp-ri {compile-trace prog} {s} {rax} {1} f1
    f2 : X.fetch (compile-trace prog) (X.State.pc s1) ≡ just (sbb (reg rax) (reg rax))
    f2 = trans (cong (λ q → X.fetch (compile-trace prog) (q + 1)) po) (fetch-block-2nd prog (fpc fs) (instr-reg-op out-nz) ft)
    c : ℕ
    c = if (x X.<ᵇ X.W.norm 1) then 1 else 0
    v2 : ℕ
    v2 = (x X.W.⊖ x) X.W.⊖ c
    s2 : X.State
    s2 = record s1 { regs = xwriteReg (xregs s) rax v2 ; flags = updateFlags v2 x ; pc = pc s + 1 + 1 }
    st2 : X.step-not-halted (compile-trace prog) s1 ≡ just s2
    st2 = step-sbb-rr {compile-trace prog} {s1} {rax} {rax} f2
    f3 : X.fetch (compile-trace prog) (X.State.pc s2) ≡ just (add (reg rax) (imm 1))
    f3 = trans (cong (X.fetch (compile-trace prog)) (trans (+-assoc (pc s) 1 1) (cong (_+ 2) po)))
               (fetch-block-3rd prog (fpc fs) (instr-reg-op out-nz) ft)
    v3 : ℕ
    v3 = v2 X.W.⊕ X.W.norm 1
    -- THE ARITHMETIC (`StepLemmas.nz-val`): `1 − CF` is the word's truth
    val : v3 ≡ t
    val = trans (nz-val x rng) (cong (λ y → if y Data.Nat.≡ᵇ 0 then 0 else 1) x≡w)
    post : X.State
    post = record s { regs = xwriteReg (xregs s) rax t ; flags = updateFlags v3 v2 ; pc = pc s + 1 + 1 + 1 }
    st3 : X.step-not-halted (compile-trace prog) s2 ≡ just post
    st3 = subst (λ z → X.step-not-halted (compile-trace prog) s2
                       ≡ just (record s { regs = xwriteReg (xregs s) rax z ; flags = updateFlags v3 v2 ; pc = pc s + 1 + 1 + 1 }))
                val
                (step-add-ri {compile-trace prog} {s2} {rax} {1} f3)
    exec-eq : X.exec 3 (compile-trace prog) s ≡ just post
    exec-eq = trans (exec-1 {compile-trace prog} {2} {s} {s1} halt-s st1 halt-s)
             (trans (exec-1 {compile-trace prog} {1} {s1} {s2} halt-s st2 halt-s)
                    (exec-1 {compile-trace prog} {0} {s2} {post} halt-s st3 halt-s))
    pco' : X.State.pc post ≡ blk-off prog (suc (fpc fs))
    pco' = trans (trans (+-assoc (pc s + 1) 1 1) (trans (+-assoc (pc s) 1 2) (cong (_+ 3) po)))
                 (sym (blk-off-suc prog (fpc fs) (instr-reg-op out-nz) ft))


-- c-branch-tag-zero: cmp [rdi],0 ; je n. The condition
-- is the heap tag at *Input1 (cond-eq reduces it to sv-is-zero (SV-Tag k)
-- like sim-test-tag); the x86 cmp reads the same value via heap-eq. The
-- address is base+disp rdi 0, so effectiveAddr carries a +0.
-- RESIDENCE-GENERIC (2026-08-02 vacuity fix): the branch never cared where
-- the tag cell lives — only the ABSTRACT read (`readLoc`, both residences)
-- and the CONCRETE read (`rd`, supplied by the routing site per residence:
-- heap via `heap-eq`/`dom-written`, stack via `stack-eq` + the live-pair
-- witness). Stack-mode sums (`inl/inr Stack`) DO write their tag — into a
-- stack slot — so the old `AtDynamic`-only form was REFUTABLE (probe).
block-step-c-branch-tag-zero : ∀ {hv : HeapView} prog fs s n loc k j → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero n))
  → reg-ok (regs (floc fs)) Input1 ≡ true
  → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc
  → ExecFinal.frame-gate {FS} (falloc fs) 0 (just loc) ≡ just loc
  → readLoc (floc fs) loc ≡ just (SV-Tag k)
  → X.readMem (memory s) (X.effectiveAddr s (base+disp rdi 0)) ≡ just k
  → find-label prog n ≡ just j
  → BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
block-step-c-branch-tag-zero {hv} prog fs s n loc zero j cc h ft k1 i-eq g r-eq rd fl-eq = result
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-cmp : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (cmp (mem (base+disp rdi 0)) (imm 0))
    fetch-cmp = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    post-cmp : X.State
    post-cmp = record s { flags = mkflags (0 ≡ᵇ 0) (0 <ᵇ 0) (0 X.W.<ˢ X.W.norm 0) ; pc = pc s + 1 }
    step-cmp : X.step-not-halted (compile-trace prog) s ≡ just post-cmp
    step-cmp = step-cmp-mi {compile-trace prog} {s} {base+disp rdi 0} {0} {0} fetch-cmp rd
    fetch-je : X.fetch (compile-trace prog) (X.State.pc post-cmp) ≡ just (je (once n))
    fetch-je = trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) po)
                     (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    fl-x86 : X.find-label (compile-trace prog) (once n) ≡ just (blk-off prog j)
    fl-x86 = find-label-corr prog n 0 j fl-eq
    post-je : X.State
    post-je = record post-cmp { pc = blk-off prog j }
    step-je : X.step-not-halted (compile-trace prog) post-cmp ≡ just post-je
    step-je = step-je-taken {compile-trace prog} {post-cmp} {once n} {blk-off prog j} fetch-je refl fl-x86
    exec-eq : X.exec 2 (compile-trace prog) s ≡ just post-je
    exec-eq = trans (exec-1 {compile-trace prog} {1} {s} {post-cmp} halt-s step-cmp halt-s)
                    (exec-1 {compile-trace prog} {0} {post-cmp} {post-je} halt-s step-je halt-s)
    cond-eq : tag-test (flat-read-tag (falloc fs) (floc fs)) ≡ just true
    cond-eq = cong tag-test (trans (cong (λ b → ifRd b (flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc (readReg (regs (floc fs)) Input1))))) k1) (trans (cong (λ z → flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc z))) i-eq) (trans (cong (flat-read-at (floc fs)) g) r-eq)))
    result : BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
    result rewrite cond-eq | fl-eq = post-je , exec-eq , record
      { dataCorr = record { gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq dc ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                          ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written dc ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq dc ; head-eq = C.FlatCorrespondence.FlatCorr.head-eq dc
                      ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
      ; pc-off = refl ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
block-step-c-branch-tag-zero {hv} prog fs s n loc (suc m) j cc h ft k1 i-eq g r-eq rd fl-eq = result
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-cmp : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (cmp (mem (base+disp rdi 0)) (imm 0))
    fetch-cmp = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    post-cmp : X.State
    post-cmp = record s { flags = mkflags (suc m ≡ᵇ 0) (suc m <ᵇ 0) (suc m X.W.<ˢ X.W.norm 0) ; pc = pc s + 1 }
    step-cmp : X.step-not-halted (compile-trace prog) s ≡ just post-cmp
    step-cmp = step-cmp-mi {compile-trace prog} {s} {base+disp rdi 0} {0} {suc m} fetch-cmp rd
    fetch-je : X.fetch (compile-trace prog) (X.State.pc post-cmp) ≡ just (je (once n))
    fetch-je = trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) po)
                     (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    post-je : X.State
    post-je = record post-cmp { pc = X.State.pc post-cmp + 1 }
    step-je : X.step-not-halted (compile-trace prog) post-cmp ≡ just post-je
    step-je = step-je-not {compile-trace prog} {post-cmp} {once n} fetch-je refl
    exec-eq : X.exec 2 (compile-trace prog) s ≡ just post-je
    exec-eq = trans (exec-1 {compile-trace prog} {1} {s} {post-cmp} halt-s step-cmp halt-s)
                    (exec-1 {compile-trace prog} {0} {post-cmp} {post-je} halt-s step-je halt-s)
    cond-eq : tag-test (flat-read-tag (falloc fs) (floc fs)) ≡ just false
    cond-eq = cong tag-test (trans (cong (λ b → ifRd b (flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc (readReg (regs (floc fs)) Input1))))) k1) (trans (cong (λ z → flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc z))) i-eq) (trans (cong (flat-read-at (floc fs)) g) r-eq)))
    pco' : X.State.pc post-je ≡ blk-off prog (suc (fpc fs))
    pco' = trans (+-assoc (pc s) 1 1) (trans (cong (_+ 2) po) (sym (blk-off-suc prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)))
    result : BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
    result rewrite cond-eq = post-je , exec-eq , record
      { dataCorr = record { gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq dc ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                          ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written dc ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq dc ; head-eq = C.FlatCorrespondence.FlatCorr.head-eq dc
                      ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
      ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }

-- c-branch-tag-zero NOT TAKEN, label-free: a nonzero tag never consults the
-- label, so the fall-through needs no `find-label` premise at all — this is
-- what discharges the not-taken route of `branch-tag-label-miss` (the missing
-- label is irrelevant when the branch is not taken). Body identical to the
-- `suc` clause above minus the unused label witness.
block-step-c-branch-tag-nz : ∀ {hv : HeapView} prog fs s n loc m → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero n))
  → reg-ok (regs (floc fs)) Input1 ≡ true
  → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc
  → ExecFinal.frame-gate {FS} (falloc fs) 0 (just loc) ≡ just loc
  → tag-test (readLoc (floc fs) loc) ≡ just false
  → X.readMem (memory s) (X.effectiveAddr s (base+disp rdi 0)) ≡ just (suc m)
  → BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
block-step-c-branch-tag-nz {hv} prog fs s n loc m cc h ft k1 i-eq g r-eq rd = result
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-cmp : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (cmp (mem (base+disp rdi 0)) (imm 0))
    fetch-cmp = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    post-cmp : X.State
    post-cmp = record s { flags = mkflags (suc m ≡ᵇ 0) (suc m <ᵇ 0) (suc m X.W.<ˢ X.W.norm 0) ; pc = pc s + 1 }
    step-cmp : X.step-not-halted (compile-trace prog) s ≡ just post-cmp
    step-cmp = step-cmp-mi {compile-trace prog} {s} {base+disp rdi 0} {0} {suc m} fetch-cmp rd
    fetch-je : X.fetch (compile-trace prog) (X.State.pc post-cmp) ≡ just (je (once n))
    fetch-je = trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) po)
                     (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    post-je : X.State
    post-je = record post-cmp { pc = X.State.pc post-cmp + 1 }
    step-je : X.step-not-halted (compile-trace prog) post-cmp ≡ just post-je
    step-je = step-je-not {compile-trace prog} {post-cmp} {once n} fetch-je refl
    exec-eq : X.exec 2 (compile-trace prog) s ≡ just post-je
    exec-eq = trans (exec-1 {compile-trace prog} {1} {s} {post-cmp} halt-s step-cmp halt-s)
                    (exec-1 {compile-trace prog} {0} {post-cmp} {post-je} halt-s step-je halt-s)
    cond-eq : tag-test (flat-read-tag (falloc fs) (floc fs)) ≡ just false
    cond-eq = trans (cong (λ b → tag-test (ifRd b (flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc (readReg (regs (floc fs)) Input1)))))) k1) (trans (cong (λ z → tag-test (flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc z)))) i-eq) (trans (cong (λ z → tag-test (flat-read-at (floc fs) z)) g) r-eq))
    pco' : X.State.pc post-je ≡ blk-off prog (suc (fpc fs))
    pco' = trans (+-assoc (pc s) 1 1) (trans (cong (_+ 2) po) (sym (blk-off-suc prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)))
    result : BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
    result rewrite cond-eq = post-je , exec-eq , record
      { dataCorr = record { gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq dc ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                          ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written dc ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq dc ; head-eq = C.FlatCorrespondence.FlatCorr.head-eq dc
                      ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
      ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }

------------------------------------------------------------------------
-- D641: THE REGISTER BRANCH, `test r,r; je/jne`. The register's word is 0
-- exactly where the abstract test answers the tag 0 (the engine's `w-eq`), so
-- the machine jumps the abstract branch's way; taken, the label is there.
-- Only the pc moves, on both machines (`brr-close`).
private
  brr-close : ∀ {hv : HeapView} prog (fs : FlatState) (s : X.State) q p f → CompiledCorr hv prog fs s → p ≡ blk-off prog q
            → CompiledCorr hv prog (record fs { fpc = q }) (record s { pc = p ; flags = f })
  brr-close {hv} prog fs s q p f cc pq = record
    { dataCorr = record { gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq dc ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                        ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written dc ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq dc ; head-eq = C.FlatCorrespondence.FlatCorr.head-eq dc
                        ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
    ; pc-off = pq ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
    where dc = dataCorr cc

  s₁ : X.State → Reg → X.State
  s₁ s r = record s { pc = pc s + 1 ; flags = mkflags (xreadReg (xregs s) r ≡ᵇ 0) false false }

  mlen : ∀ r k z m → blk-len (instr-ctrl (c-branch-reg (cd-mem r k) z m)) ≡ 2
  mlen r k true  m = refl
  mlen r k false m = refl

  zlen : ∀ r z m → blk-len (instr-ctrl (c-branch-reg (cd-zf r) z m)) ≡ 1
  zlen r true  m = refl
  zlen r false m = refl

  -- the test (or the compare), then the jump to `p`: only the pc and the flags `f` move
  brr-run : ∀ prog s f p → X.State.halted s ≡ false
          → X.step-not-halted prog s ≡ just (record s { pc = pc s + 1 ; flags = f })
          → X.step-not-halted prog (record s { pc = pc s + 1 ; flags = f }) ≡ just (record s { pc = p ; flags = f })
          → X.exec 2 prog s ≡ just (record s { pc = p ; flags = f })
  brr-run prog s f p hs st1 st =
    trans (exec-1 {prog} {1} {s} {_} hs st1 hs)
          (exec-1 {prog} {0} {_} {_} hs st hs)

  brr-taken : ∀ {hv : HeapView} prog fs s c z m j f → blk-len (instr-ctrl (c-branch-reg c z m)) ≡ 2 → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
            → X.step-not-halted (compile-trace prog) s ≡ just (record s { pc = pc s + 1 ; flags = f })
            → X.step-not-halted (compile-trace prog) (record s { pc = pc s + 1 ; flags = f })
              ≡ just (record s { pc = blk-off prog j ; flags = f })
            → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) c) ≡ just true → find-label prog m ≡ just j
            → BlockStep hv prog fs s (instr-ctrl (c-branch-reg c z m))
  brr-taken {hv} prog fs s c z m j f ln cc h st1 st a-eq fl =
    _ , subst (λ k → X.exec k (compile-trace prog) s ≡ just (record s { pc = blk-off prog j ; flags = f })) (sym ln)
              (brr-run (compile-trace prog) s f (blk-off prog j) (trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h) st1 st)
      , subst (λ g → CompiledCorr hv prog g (record s { pc = blk-off prog j ; flags = f }))
              (sym (trans (cong (λ b → FlatMachine.do-branch-test {FS} b m prog fs) a-eq) (cong (λ mj → FlatMachine.do-jump {FS} mj fs) fl)))
              (brr-close prog fs s j (blk-off prog j) f cc refl)

  brr-not : ∀ {hv : HeapView} prog fs s c z m f → blk-len (instr-ctrl (c-branch-reg c z m)) ≡ 2 → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
          → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z m))
          → X.step-not-halted (compile-trace prog) s ≡ just (record s { pc = pc s + 1 ; flags = f })
          → X.step-not-halted (compile-trace prog) (record s { pc = pc s + 1 ; flags = f })
            ≡ just (record s { pc = pc s + 1 + 1 ; flags = f })
          → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) c) ≡ just false
          → BlockStep hv prog fs s (instr-ctrl (c-branch-reg c z m))
  brr-not {hv} prog fs s c z m f ln cc h ft st1 st a-eq =
    _ , subst (λ k → X.exec k (compile-trace prog) s ≡ just (record s { pc = pc s + 1 + 1 ; flags = f })) (sym ln)
              (brr-run (compile-trace prog) s f (pc s + 1 + 1) (trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h) st1 st)
      , subst (λ g → CompiledCorr hv prog g (record s { pc = pc s + 1 + 1 ; flags = f }))
              (sym (cong (λ b → FlatMachine.do-branch-test {FS} b m prog fs) a-eq))
              (brr-close prog fs s (suc (fpc fs)) (pc s + 1 + 1) f cc
                 (trans (+-assoc (pc s) 1 1) (trans (cong (_+ 2) (pc-off cc))
                   (sym (trans (blk-off-suc prog (fpc fs) (instr-ctrl (c-branch-reg c z m)) ft) (cong (blk-off prog (fpc fs) +_) ln))))))

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  not-flip : ∀ {a b} → not a ≡ b → a ≡ not b
  not-flip {true}  refl = refl
  not-flip {false} refl = refl

  jzf : Bool → Label → Once.CCC.Target.X86-64.Syntax.Instr
  jzf true  l = je l
  jzf false l = jne l

  -- the jump on ZF at the polarity, taken and not
  jzf-taken : ∀ prog s z l {j} → X.fetch prog (pc s) ≡ just (jzf z l)
            → FlatMachine.polar {FS} z (just (X.Flags.zf (flags s))) ≡ just true → X.find-label prog l ≡ just j
            → X.step-not-halted prog s ≡ just (record s { pc = j })
  jzf-taken prog s true  l ft e fl = step-je-taken {prog} {s} {l} ft (just-inj e) fl
  jzf-taken prog s false l ft e fl = step-jne-taken {prog} {s} {l} ft (not-flip (just-inj e)) fl

  jzf-not : ∀ prog s z l → X.fetch prog (pc s) ≡ just (jzf z l)
          → FlatMachine.polar {FS} z (just (X.Flags.zf (flags s))) ≡ just false
          → X.step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
  jzf-not prog s true  l ft e = step-je-not {prog} {s} {l} ft (just-inj e)
  jzf-not prog s false l ft e = step-jne-not {prog} {s} {l} ft (not-flip (just-inj e))

  -- (plan 0.159 C13) the branch on a cell's word: `cmpq $0, k(r)`, then that jump
  fm-head : ∀ {hv : HeapView} prog fs s r k z m → CompiledCorr hv prog fs s
          → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-mem r k) z m))
          → X.fetch (compile-trace prog) (pc s) ≡ just (cmp (Once.CCC.Target.X86-64.AbstractToX86.ropnd-of (ro-at r k)) (imm 0))
  fm-head prog fs s r k true  m cc ft = trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) true m)) ft)
  fm-head prog fs s r k false m cc ft = trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) false m)) ft)

  fm-2nd : ∀ {hv : HeapView} prog fs s r k z m → CompiledCorr hv prog fs s
         → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-mem r k) z m))
         → X.fetch (compile-trace prog) (pc s + 1) ≡ just (jzf z (once m))
  fm-2nd prog fs s r k true  m cc ft = trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) true m)) ft)
  fm-2nd prog fs s r k false m cc ft = trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) false m)) ft)

  memF : ℕ → X.Flags
  memF v = mkflags (v ≡ᵇ 0) (v X.<ᵇ 0) (v X.W.<ˢ 0)

  fx-head : ∀ {hv : HeapView} prog fs s r z m → CompiledCorr hv prog fs s
          → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-tag r) z m))
          → X.fetch (compile-trace prog) (pc s) ≡ just (test (reg (reg-for r)) (reg (reg-for r)))
  fx-head prog fs s r true  m cc ft = trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) true m)) ft)
  fx-head prog fs s r false m cc ft = trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) false m)) ft)

  fx-2nd : ∀ {hv : HeapView} prog fs s r z m → CompiledCorr hv prog fs s
         → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-tag r) z m))
         → X.fetch (compile-trace prog) (pc s + 1) ≡ just (jzf z (once m))
  fx-2nd prog fs s r true  m cc ft = trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) true m)) ft)
  fx-2nd prog fs s r false m cc ft = trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) false m)) ft)

  -- (decision B, plan 0.159) the compare with 0 right after the arithmetic that set the zero flag: the lone jump on it,
  -- at the opposite polarity
  fz-head : ∀ {hv : HeapView} prog fs s r z m → CompiledCorr hv prog fs s
          → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-zf r) z m))
          → X.fetch (compile-trace prog) (pc s) ≡ just (jzf (not z) (once m))
  fz-head prog fs s r true  m cc ft = trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-zf r) true m)) ft)
  fz-head prog fs s r false m cc ft = trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-zf r) false m)) ft)

  polar-not : ∀ z b → FlatMachine.polar {FS} z (just (not b)) ≡ FlatMachine.polar {FS} (not z) (just b)
  polar-not true  b     = refl
  polar-not false true  = refl
  polar-not false false = refl

  -- the engine's register (the role's) is the emitter's
  w-at : ∀ s r z t → FlatMachine.polar {FS} z (just (xreadReg (xregs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles r) ≡ᵇ 0)) ≡ just t
       → FlatMachine.polar {FS} z (just (xreadReg (xregs s) (reg-for r) ≡ᵇ 0)) ≡ just t
  w-at s r z t e = subst (λ q → FlatMachine.polar {FS} z (just (xreadReg (xregs s) q ≡ᵇ 0)) ≡ just t) (sym (C.reg-for-areg r)) e

  -- (plan 0.165 C1) THE COMPARE-AND-BRANCH: `cmpq x, r` sets ZF (equal) and SF (signed less); the jump on
  -- `ccOf o z` reads the comparison's answer at the polarity (`Arith.Machine.CmpFlags.gt-flags`, on words)
  bits-64 : Once.Spec.Numerics.TargetNum.int-bits (Once.CCC.FrameSemantics.fs-numerics FS) ≡ 64
  bits-64 = cong (8 ℕ.*_) word-eq

  -- (decision B) the compare with 0's answer is the tag test's at the opposite polarity (the literal 0 read at 64 bits)
  w-zf : ∀ s r z t → FlatMachine.polar {FS} z (CompiledCorrespondence.condM s (cd-zf r)) ≡ just t
       → FlatMachine.polar {FS} (not z) (just (xreadReg (xregs s) (reg-for r) ≡ᵇ 0)) ≡ just t
  w-zf s r z t e =
    w-at s r (not z) t
      (trans (sym (polar-not z (xreadReg (xregs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles r) ≡ᵇ 0)))
             (subst (λ B → FlatMachine.polar {FS} z (just (not (xreadReg (xregs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles r) ≡ᵇ OnceWord.Width.norm B 0))) ≡ just t)
                    bits-64 e))

  -- …which the zero flag holds (`ZeroFlag`)
  f-zf : ∀ s r z t → ZeroFlag s (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles r)
       → FlatMachine.polar {FS} z (CompiledCorrespondence.condM s (cd-zf r)) ≡ just t
       → FlatMachine.polar {FS} (not z) (just (X.Flags.zf (flags s))) ≡ just t
  f-zf s r z t zf e =
    trans (cong (λ b → FlatMachine.polar {FS} (not z) (just b)) (trans zf (cong (λ q → xreadReg (xregs s) q ≡ᵇ 0) (sym (C.reg-for-areg r)))))
          (w-zf s r z t e)

  brz : ∀ {hv : HeapView} prog fs s r z m t → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-zf r) z m))
      → FlatMachine.polar {FS} (not z) (just (X.Flags.zf (flags s))) ≡ just t
      → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) (cd-zf r)) ≡ just t
      → (t ≡ true → Σ ℕ (λ j → find-label prog m ≡ just j))
      → BlockStep hv prog fs s (instr-ctrl (c-branch-reg (cd-zf r) z m))
  brz {hv} prog fs s r z m true cc h ft e a-eq lbl =
    _ , subst (λ k → X.exec k (compile-trace prog) s ≡ just (record s { pc = blk-off prog j })) (sym (zlen r z m))
              (exec-1 {compile-trace prog} {0} {s} {_} hs
                 (jzf-taken (compile-trace prog) s (not z) (once m) (fz-head prog fs s r z m cc ft) e (find-label-corr prog m 0 j fl)) hs)
      , subst (λ g → CompiledCorr hv prog g (record s { pc = blk-off prog j }))
              (sym (trans (cong (λ b → FlatMachine.do-branch-test {FS} b m prog fs) a-eq) (cong (λ mj → FlatMachine.do-jump {FS} mj fs) fl)))
              (brr-close prog fs s j (blk-off prog j) (flags s) cc refl)
    where
      j = proj₁ (lbl refl)
      fl = proj₂ (lbl refl)
      hs = trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h
  brz {hv} prog fs s r z m false cc h ft e a-eq lbl =
    _ , subst (λ k → X.exec k (compile-trace prog) s ≡ just (record s { pc = pc s + 1 })) (sym (zlen r z m))
              (exec-1 {compile-trace prog} {0} {s} {_} hs
                 (jzf-not (compile-trace prog) s (not z) (once m) (fz-head prog fs s r z m cc ft) e) hs)
      , subst (λ g → CompiledCorr hv prog g (record s { pc = pc s + 1 }))
              (sym (cong (λ b → FlatMachine.do-branch-test {FS} b m prog fs) a-eq))
              (brr-close prog fs s (suc (fpc fs)) (pc s + 1) (flags s) cc
                 (trans (cong (_+ 1) (pc-off cc))
                   (sym (trans (blk-off-suc prog (fpc fs) (instr-ctrl (c-branch-reg (cd-zf r) z m)) ft) (cong (blk-off prog (fpc fs) +_) (zlen r z m))))))
    where
      hs = trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h

  -- the word the compare reads is the operand's, as the engine reads it
  opnd-read : ∀ s x → X.readOperand s (Once.CCC.Target.X86-64.AbstractToX86.ropnd-of x) ≡ CompiledCorrespondence.opndM s x
  opnd-read s (ro-reg r)  = cong just (cong (X.readReg (xregs s)) (C.reg-for-areg r))
  opnd-read s (ro-at r k) = cong (λ q → X.readMem (memory s) (X.readReg (xregs s) q + slot-to-disp k)) (C.reg-for-areg r)
  opnd-read s (ro-lit n)  = cong (λ B → just (OnceWord.Width.norm B n)) (sym bits-64)

  -- an answer of a compare has its operand's word
  opnd-of : ∀ z (mo : Maybe ℕ) (f : ℕ → Bool) {t} → FlatMachine.polar {FS} z (Data.Maybe.map f mo) ≡ just t → Σ ℕ (λ v → mo ≡ just v)
  opnd-of z     (just v) f e = v , refl
  opnd-of true  nothing  f ()
  opnd-of false nothing  f ()

  mem-zf : ∀ s r k z t v → CompiledCorrespondence.opndM s (ro-at r k) ≡ just v
         → FlatMachine.polar {FS} z (CompiledCorrespondence.condM s (cd-mem r k)) ≡ just t
         → FlatMachine.polar {FS} z (just (v ≡ᵇ 0)) ≡ just t
  mem-zf s r k z t v ov e = subst (λ mo → FlatMachine.polar {FS} z (Data.Maybe.map (_≡ᵇ 0) mo) ≡ just t) ov e

  cmp-mem-step : ∀ {hv : HeapView} prog fs s r k z m v → CompiledCorr hv prog fs s
               → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-mem r k) z m))
               → X.readOperand s (Once.CCC.Target.X86-64.AbstractToX86.ropnd-of (ro-at r k)) ≡ just v
               → X.step-not-halted (compile-trace prog) s ≡ just (record s { pc = pc s + 1 ; flags = memF v })
  cmp-mem-step prog fs s r k z m v cc ft rd =
    trans (fetch-exec {compile-trace prog} {s} (fm-head prog fs s r k z m cc ft))
          (exec-cmp {compile-trace prog} {s} {Once.CCC.Target.X86-64.AbstractToX86.ropnd-of (ro-at r k)} {imm 0} rd refl)

  brm : ∀ {hv : HeapView} prog fs s r k z m t v → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-mem r k) z m))
      → X.readOperand s (Once.CCC.Target.X86-64.AbstractToX86.ropnd-of (ro-at r k)) ≡ just v
      → FlatMachine.polar {FS} z (just (v ≡ᵇ 0)) ≡ just t
      → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) (cd-mem r k)) ≡ just t
      → (t ≡ true → Σ ℕ (λ j → find-label prog m ≡ just j))
      → BlockStep hv prog fs s (instr-ctrl (c-branch-reg (cd-mem r k) z m))
  brm prog fs s r k z m true v cc h ft rd e a-eq lbl =
    brr-taken prog fs s (cd-mem r k) z m (proj₁ (lbl refl)) (memF v) (mlen r k z m) cc h (cmp-mem-step prog fs s r k z m v cc ft rd)
      (jzf-taken (compile-trace prog) (record s { pc = pc s + 1 ; flags = memF v }) z (once m) (fm-2nd prog fs s r k z m cc ft) e
        (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))
      a-eq (proj₂ (lbl refl))
  brm prog fs s r k z m false v cc h ft rd e a-eq lbl =
    brr-not prog fs s (cd-mem r k) z m (memF v) (mlen r k z m) cc h ft (cmp-mem-step prog fs s r k z m v cc ft rd)
      (jzf-not (compile-trace prog) (record s { pc = pc s + 1 ; flags = memF v }) z (once m) (fm-2nd prog fs s r k z m cc ft) e) a-eq

  -- the jump's condition is the answer at the polarity
  cc-cmp : ∀ o z a v → a < X.W.modulus → v < X.W.modulus → (c : Bool)
         → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o a v)))
           ≡ just (X.ccHolds (ccOf o z) (mkflags (a ≡ᵇ v) c (a X.W.<ˢ v)))
  cc-cmp c-eq true  a v va vv c = refl
  cc-cmp c-ne true  a v va vv c = cong just (not-involutive (a ≡ᵇ v))
  cc-cmp c-lt true  a v va vv c = refl
  cc-cmp c-ge true  a v va vv c = cong just (not-involutive (a X.W.<ˢ v))
  cc-cmp c-gt true  a v va vv c = cong just (trans (cong not (Once.Arith.Machine.CmpFlags.gt-flags 64 a v va vv)) (not-involutive _))
  cc-cmp c-le true  a v va vv c = cong just (trans (not-involutive (v X.W.<ˢ a)) (Once.Arith.Machine.CmpFlags.gt-flags 64 a v va vv))
  cc-cmp c-eq false a v va vv c = cong just (not-involutive (a ≡ᵇ v))
  cc-cmp c-ne false a v va vv c = cong just (not-involutive (not (a ≡ᵇ v)))
  cc-cmp c-lt false a v va vv c = cong just (not-involutive (a X.W.<ˢ v))
  cc-cmp c-ge false a v va vv c = cong just (not-involutive (not (a X.W.<ˢ v)))
  cc-cmp c-gt false a v va vv c = cong just (trans (not-involutive (v X.W.<ˢ a)) (Once.Arith.Machine.CmpFlags.gt-flags 64 a v va vv))
  cc-cmp c-le false a v va vv c = cong just (trans (not-involutive (not (v X.W.<ˢ a))) (trans (cong not (Once.Arith.Machine.CmpFlags.gt-flags 64 a v va vv)) (not-involutive _)))

  -- the flags after the compare
  cmpF : X.State → Reg → ℕ → X.Flags
  cmpF s r v = mkflags (xreadReg (xregs s) r ≡ᵇ v) (xreadReg (xregs s) r X.<ᵇ v) (xreadReg (xregs s) r X.W.<ˢ v)

  -- both steps of the compare-and-branch, the jump's way `t`
  brc : ∀ {hv : HeapView} prog fs s o r x z m t v → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-cmp o r x) z m))
      → X.readOperand s (Once.CCC.Target.X86-64.AbstractToX86.ropnd-of x) ≡ just v
      → X.ccHolds (ccOf o z) (cmpF s (reg-for r) v) ≡ t
      → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) (cd-cmp o r x)) ≡ just t
      → (t ≡ true → Σ ℕ (λ j → find-label prog m ≡ just j))
      → BlockStep hv prog fs s (instr-ctrl (c-branch-reg (cd-cmp o r x) z m))
  brc {hv} prog fs s o r x z m true v cc h ft rd hc a-eq lbl =
    brr-taken prog fs s (cd-cmp o r x) z m (proj₁ (lbl refl)) (cmpF s (reg-for r) v) refl cc h
      (trans (fetch-exec {compile-trace prog} {s}
                (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r x) z m)) ft)))
             (exec-cmp {compile-trace prog} {s} {reg (reg-for r)} {Once.CCC.Target.X86-64.AbstractToX86.ropnd-of x} refl rd))
      (trans (fetch-exec {compile-trace prog} {record s { pc = pc s + 1 ; flags = cmpF s (reg-for r) v }}
                (trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r x) z m)) ft)))
             (cong₂ (X.jump-fwd (record s { pc = pc s + 1 ; flags = cmpF s (reg-for r) v })) hc
                    (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl)))))
      a-eq (proj₂ (lbl refl))
  brc {hv} prog fs s o r x z m false v cc h ft rd hc a-eq lbl =
    brr-not prog fs s (cd-cmp o r x) z m (cmpF s (reg-for r) v) refl cc h ft
      (trans (fetch-exec {compile-trace prog} {s}
                (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r x) z m)) ft)))
             (exec-cmp {compile-trace prog} {s} {reg (reg-for r)} {Once.CCC.Target.X86-64.AbstractToX86.ropnd-of x} refl rd))
      (trans (fetch-exec {compile-trace prog} {record s { pc = pc s + 1 ; flags = cmpF s (reg-for r) v }}
                (trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r x) z m)) ft)))
             (cong (λ b → X.jump-fwd (record s { pc = pc s + 1 ; flags = cmpF s (reg-for r) v }) b (X.find-label (compile-trace prog) (once m))) hc))
      a-eq

  -- the machine's answer, from the engine's (`condM`) and the words' bounds (`CondW`)
  brc-answer : ∀ s o r x z t v → CompiledCorrespondence.opndM s x ≡ just v
             → FlatMachine.polar {FS} z (CompiledCorrespondence.condM s (cd-cmp o r x)) ≡ just t
             → CompiledCorrespondence.CondW s (cd-cmp o r x)
             → X.ccHolds (ccOf o z) (cmpF s (reg-for r) v) ≡ t
  brc-answer s o r x z t v ov we cw =
    just-inj (trans (sym (subst (λ q → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o (xreadReg (xregs s) q) v)))
                                       ≡ just (X.ccHolds (ccOf o z) (cmpF s q v)))
                                (sym (C.reg-for-areg r))
                                (cc-cmp o z (xreadReg (xregs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles r)) v
                                   (subst (λ B → xreadReg (xregs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles r) < 2 ℕ.^ B) bits-64 (proj₁ cw))
                                   (subst (λ B → v < 2 ℕ.^ B) bits-64 (proj₁ (proj₂ cw) v ov)) _)))
                    (subst (λ q → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o (xreadReg (xregs s) q) v))) ≡ just t)
                           (sym (C.reg-for-areg r))
                    (subst (λ B → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word B o (xreadReg (xregs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles r)) v))) ≡ just t)
                           bits-64
                           (subst (λ mo → FlatMachine.polar {FS} z (Data.Maybe.map (λ w → not (Once.Arith.CmpOp.cmp-word (Once.Spec.Numerics.TargetNum.int-bits (Once.CCC.FrameSemantics.fs-numerics FS)) o (xreadReg (xregs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles r)) w)) mo) ≡ just t)
                                  ov we))))

block-step-c-branch-reg : ∀ {hv : HeapView} prog fs s c z m t → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z m))
  → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) c) ≡ just t
  → FlatMachine.polar {FS} z (CompiledCorrespondence.condM s c) ≡ just t
  → CompiledCorrespondence.CondW s c
  → CompiledCorrespondence.CondF ZeroFlag s c
  → (t ≡ true → Σ ℕ (λ j → find-label prog m ≡ just j))
  → BlockStep hv prog fs s (instr-ctrl (c-branch-reg c z m))
block-step-c-branch-reg prog fs s (cd-tag r) true m true cc h ft a-eq w-eq _ _ lbl =
  brr-taken prog fs s (cd-tag r) true m (proj₁ (lbl refl)) _ refl cc h (step-test-rr {compile-trace prog} {s} {reg-for r} (fx-head prog fs s r true m cc ft))
    (step-je-taken {compile-trace prog} {s₁ s (reg-for r)} (fx-2nd prog fs s r true m cc ft) (just-inj (w-at s r true true w-eq)) (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))
    a-eq (proj₂ (lbl refl))
block-step-c-branch-reg prog fs s (cd-tag r) true m false cc h ft a-eq w-eq _ _ lbl =
  brr-not prog fs s (cd-tag r) true m _ refl cc h ft (step-test-rr {compile-trace prog} {s} {reg-for r} (fx-head prog fs s r true m cc ft))
    (step-je-not {compile-trace prog} {s₁ s (reg-for r)} (fx-2nd prog fs s r true m cc ft) (just-inj (w-at s r true false w-eq))) a-eq
block-step-c-branch-reg prog fs s (cd-tag r) false m true cc h ft a-eq w-eq _ _ lbl =
  brr-taken prog fs s (cd-tag r) false m (proj₁ (lbl refl)) _ refl cc h (step-test-rr {compile-trace prog} {s} {reg-for r} (fx-head prog fs s r false m cc ft))
    (step-jne-taken {compile-trace prog} {s₁ s (reg-for r)} (fx-2nd prog fs s r false m cc ft) (not-flip (just-inj (w-at s r false true w-eq))) (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))
    a-eq (proj₂ (lbl refl))
block-step-c-branch-reg prog fs s (cd-tag r) false m false cc h ft a-eq w-eq _ _ lbl =
  brr-not prog fs s (cd-tag r) false m _ refl cc h ft (step-test-rr {compile-trace prog} {s} {reg-for r} (fx-head prog fs s r false m cc ft))
    (step-jne-not {compile-trace prog} {s₁ s (reg-for r)} (fx-2nd prog fs s r false m cc ft) (not-flip (just-inj (w-at s r false false w-eq)))) a-eq
block-step-c-branch-reg prog fs s (cd-zf r) z m t cc h ft a-eq w-eq _ zf lbl = brz prog fs s r z m t cc h ft (f-zf s r z t zf w-eq) a-eq lbl
block-step-c-branch-reg prog fs s (cd-mem r k) z m t cc h ft a-eq w-eq _ _ lbl =
  brm prog fs s r k z m t (proj₁ ov) cc h ft (trans (opnd-read s (ro-at r k)) (proj₂ ov)) (mem-zf s r k z t (proj₁ ov) (proj₂ ov) w-eq) a-eq lbl
  where ov = opnd-of z (CompiledCorrespondence.opndM s (ro-at r k)) _ w-eq
block-step-c-branch-reg prog fs s (cd-cmp o r x) z m t cc h ft a-eq w-eq cw _ lbl =
  let ov = opnd-of z (CompiledCorrespondence.opndM s x) _ w-eq
  in brc prog fs s o r x z m t (proj₁ ov) cc h ft (trans (opnd-read s x) (proj₂ ov))
       (brc-answer s o r x z t (proj₁ ov) (proj₂ ov) w-eq cw) a-eq lbl

-- (the stuck case, `ConcFlatSim.stuck-c-branch-reg`) a compare whose answer is the jump: the operand's word,
-- and the jump's condition on the compare's flags
brc-taken : ∀ s o r x z → FlatMachine.polar {FS} z (CompiledCorrespondence.condM s (cd-cmp o r x)) ≡ just true
          → CompiledCorrespondence.CondW s (cd-cmp o r x)
          → Σ ℕ (λ v → (X.readOperand s (Once.CCC.Target.X86-64.AbstractToX86.ropnd-of x) ≡ just v)
                     × (X.ccHolds (ccOf o z) (mkflags (xreadReg (xregs s) (reg-for r) ≡ᵇ v) (xreadReg (xregs s) (reg-for r) X.<ᵇ v)
                                                      (xreadReg (xregs s) (reg-for r) X.W.<ˢ v)) ≡ true))
brc-taken s o r x z w-eq cw =
  let ov = opnd-of z (CompiledCorrespondence.opndM s x) _ w-eq
  in proj₁ ov , trans (opnd-read s x) (proj₂ ov) , brc-answer s o r x z true (proj₁ ov) (proj₂ ov) w-eq cw

-- (the stuck case) a cell's word whose answer is the jump: the word, and its test at the polarity
mem-taken : ∀ s r k z → FlatMachine.polar {FS} z (CompiledCorrespondence.condM s (cd-mem r k)) ≡ just true
          → Σ ℕ (λ v → (X.readOperand s (Once.CCC.Target.X86-64.AbstractToX86.ropnd-of (ro-at r k)) ≡ just v)
                     × (FlatMachine.polar {FS} z (just (v ≡ᵇ 0)) ≡ just true))
mem-taken s r k z e =
  let ov = opnd-of z (CompiledCorrespondence.opndM s (ro-at r k)) _ e
  in proj₁ ov , trans (opnd-read s (ro-at r k)) (proj₂ ov) , mem-zf s r k z true (proj₁ ov) (proj₂ ov) e

-- (the stuck case) the compare with 0 whose answer is the jump: the tag test's at the opposite polarity
zf-taken : ∀ s r z → ZeroFlag s (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles r)
         → FlatMachine.polar {FS} z (CompiledCorrespondence.condM s (cd-zf r)) ≡ just true
         → FlatMachine.polar {FS} (not z) (just (X.Flags.zf (flags s))) ≡ just true
zf-taken s r z zf e = f-zf s r z true zf e

-- (plan 0.159) the scratch drop: no code; the correspondence is the generic `dead-compiled`
block-step-r-dead : ∀ {hv : HeapView} prog fs s d → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-reg-op (r-dead d))
  → BlockStep hv prog fs s (instr-reg-op (r-dead d))
block-step-r-dead {hv} prog fs s d cc h ft =
  s , refl , dead-compiled prog fs s d cc (trans (pc-off cc) (sym (trans (blk-off-suc prog (fpc fs) (instr-reg-op (r-dead d)) ft) (+-identityʳ _))))

-- (plan 0.159 C11) a comparison's answer read as a tag: no code; the generic `bit-compiled`
block-step-r-bit : ∀ {hv : HeapView} prog fs s d → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-reg-op (r-bit d))
  → C.FlatCorrespondence.RegsReal → FlatMachine.gate-ok {FS} (instr-reg-op (r-bit d)) (floc fs) (falloc fs) ≡ true
  → BlockStep hv prog fs s (instr-reg-op (r-bit d))
block-step-r-bit {hv} prog fs s d cc h ft rr gk =
  s , refl , subst (λ g → CompiledCorr hv prog g s) (sym (FlatMachine.straight-pass {FS} (instr-reg-op (r-bit d)) fs gk))
    (bit-compiled prog fs s d cc rr gk (trans (pc-off cc) (sym (trans (blk-off-suc prog (fpc fs) (instr-reg-op (r-bit d)) ft) (+-identityʳ _)))))

-- (plan 0.159 bool L1) `out-z` ↔ `test rax,rax ; sete al ; movzbq al, rax`: ZF is `rax = 0`, the `set`
-- writes it to the low byte, the `movzb` clears the rest (`StepLemmas.low-set`). Past its gate the value is a
-- tag or an `Int` word, whose machine word is itself, so the flipped tag is the machine's bit (`z-enc`).
z-enc : ∀ hv (v : StoredValue FS) → FlatMachine.z-dom {FS} v ≡ true
      → C.FlatCorrespondence.enc-sv hv (sv-z v) ≡ (if C.FlatCorrespondence.enc-sv hv v ≡ᵇ 0 then 1 else 0)
z-enc hv (SV-Tag n)            _ = refl
z-enc hv (SV-Lit fits-int w)   _ = refl
z-enc hv (SV-Lit fits-float _) ()
z-enc hv (SV-Ptr _)            ()
z-enc hv (SV-Code _)           ()

z-∧l : ∀ {a b} → (a Data.Bool.∧ b) ≡ true → a ≡ true
z-∧l {true}  _ = refl
z-∧l {false} ()

z-∧r : ∀ {a b} → (a Data.Bool.∧ b) ≡ true → b ≡ true
z-∧r {true}  e = e
z-∧r {false} ()

block-step-out-z : ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-reg-op out-z)
  → FlatMachine.gate-ok {FS} (instr-reg-op out-z) (floc fs) (falloc fs) ≡ true
  → BlockStep hv prog fs s (instr-reg-op out-z)
block-step-out-z {hv} prog fs s cc h ft gk =
  let cp = compile-trace prog
      po = pc-off cc
      x = xreadReg (xregs s) rax
      t = if x ≡ᵇ 0 then 1 else 0
      fl₁ = mkflags (x ≡ᵇ 0) false false
      halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h
      s1 = record s { pc = pc s + 1 ; flags = fl₁ }
      s2 = record s1 { regs = xwriteReg (xregs s) rax (X.setLow x (x ≡ᵇ 0)) ; pc = pc s + 1 + 1 }
      post = record s { regs = xwriteReg (xregs s) rax t ; flags = fl₁ ; pc = pc s + 1 + 1 + 1 }
      f1 = trans (cong (X.fetch cp) po) (fetch-block-head prog (fpc fs) (instr-reg-op out-z) ft)
      f2 = trans (cong (λ q → X.fetch cp (q + 1)) po) (fetch-block-2nd prog (fpc fs) (instr-reg-op out-z) ft)
      f3 = trans (cong (X.fetch cp) (trans (+-assoc (pc s) 1 1) (cong (_+ 2) po))) (fetch-block-3rd prog (fpc fs) (instr-reg-op out-z) ft)
      st1 = step-test-rr {cp} {s} {rax} f1
      st2 = fetch-exec {cp} {s1} {setcc cc-e rax} f2
      st3 = trans (fetch-exec {cp} {s2} {movzb rax rax} f3)
                  (cong (λ w → just (record s { regs = xwriteReg (xregs s) rax w ; flags = fl₁ ; pc = pc s + 1 + 1 + 1 }))
                        (low-set x (x ≡ᵇ 0)))
      exec-eq = trans (exec-1 {cp} {2} {s} {s1} halt-s st1 halt-s)
               (trans (exec-1 {cp} {1} {s1} {s2} halt-s st2 halt-s)
                      (exec-1 {cp} {0} {s2} {post} halt-s st3 halt-s))
      oo = z-∧l gk
      xv = C.FlatCorrespondence.FlatCorr.out-eq (dataCorr cc) oo
      val = trans (cong (λ y → if y ≡ᵇ 0 then 1 else 0) xv) (sym (z-enc hv (readReg (regs (floc fs)) Output) (z-∧r gk)))
      st = subst (λ w → C.FlatCorrespondence.SetsRole s post role-out w) val (C.sets-role-x86 s role-out t fl₁ (pc s + 1 + 1 + 1))
      pco = trans (trans (+-assoc (pc s + 1) 1 1) (trans (+-assoc (pc s) 1 2) (cong (_+ 3) po)))
                  (sym (blk-off-suc prog (fpc fs) (instr-reg-op out-z) ft))
      pass = straight-pass (instr-reg-op out-z) fs gk
  in post , exec-eq
   , subst (λ u → CompiledCorr hv prog u post) (sym pass)
       (record { dataCorr = subst (λ u → C.FlatCorrespondence.FlatCorr hv u post) pass (C.FlatCorrespondence.sim-out-z fs s post (dataCorr cc) gk st)
               ; pc-off = pco ; ret-eq = ret-eq cc ; code-eq = code-eq cc })

-- D642: the chain free: no code; the correspondence is the generic `chain-compiled`
-- D813/D818: THE CHAIN'S LINK, `l-link r w` ↔ `linkCode`: the record's word `w` into the link word (offset 0) of the
-- cell `r` points at — `movq %r14, 0(r)` at the head word (`recOf`), else through `%r11`. The run's no-fault gives
-- the flat step's reading (`link-view`), `sim-link` the correspondence after.
private
  link-real : ∀ (rg : Registers FS) x → C.FlatCorrespondence.ValidReg rg x
            → Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.Realised x86-64-roles (role-of x)
  link-real rg Input1 _  = tt
  link-real rg Output _  = tt
  link-real rg (Gp i) vr = proj₁ vr

block-step-link-hd : ∀ {hv : HeapView} prog fs s r w hl v → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-link r w))
  → FlatMachine.gate-ok {FS} (instr-list (l-link r w)) (floc fs) (falloc fs) ≡ true
  → heapMem (floc fs) (C.FlatCorrespondence.rec-cell w) ≡ just v → AbstractExec.reg-rd {FS} (floc fs) r ≡ true
  → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl)
  → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (falloc fs)) (AtDynamic (offsetHL hl 0)) ≡ true
  → C.FlatCorrespondence.RegsReal → (w ≡ᵇ head-reg-word) ≡ true → w ≡ head-reg-word
  → BlockStep hv prog fs s (instr-list (l-link r w))
block-step-link-hd {hv} prog fs s r w hl v cc h ft g e er ex ib rr eb q =
  post , subst (λ b → X.exec (length (linkCode (recOf b w) (mem d0))) (compile-trace prog) s ≡ just post) (sym eb) exec-eq , subst (λ z → CompiledCorr hv prog z post) (sym (FlatMachine.straight-pass {FS} i fs g))
    (record { dataCorr = dataPost ; pc-off = pco'
            ; ret-eq = subst (λ mm → C.FlatCorrespondence.RetAddrs (blk-off prog) mm (λ ad w′ → mm ad ≡ just w′) (flink fs)
                                      (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                             (cong₂ (writeMem (memory s)) (sym addr-eq) (sym r14-val))
                             (ret-heap-store prog fs s (haddr hv c) _ cc
                                (≤-trans (C.FlatCorrespondence.HeapView.dom-below hv live) (C.FlatCorrespondence.HeapView.front-lo hv)))
            ; code-eq = code-eq cc })
  where
    dc = dataCorr cc ; po = pc-off cc
    i = instr-list (l-link r w)
    c = offsetHL hl 0
    d0 = base+disp (reg-for r) (slot-to-disp 0)
    live = C.FlatCorrespondence.FlatCorr.dom-sized dc c (C.FlatCorrespondence.live-sized fs c ib)
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (mem d0) (reg r14))
    fetch-x86 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s) ≡ X.fetch (linkCode (recOf b w) (mem d0) ++ compile-trace (drop (suc (fpc fs)) prog)) 0) eb
                  (trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) i ft))
    r-val : xreadReg (xregs s) (reg-for r) ≡ haddr hv hl
    r-val = trans (reg-at dc r {C.FlatCorrespondence.reg-rd-valid rr (floc fs) r er}) (cong (C.FlatCorrespondence.enc-sv hv) ex)
    addr-eq : X.effectiveAddr s d0 ≡ haddr hv c
    addr-eq = trans (cong (_+ slot-to-disp 0) r-val) (sym (C.FlatCorrespondence.haddr-offset hv hl 0))
    r14-val : xreadReg (xregs s) r14 ≡ C.FlatCorrespondence.enc-sv hv v
    r14-val = C.FlatCorrespondence.FlatCorr.head-eq dc tt (subst (λ j → heapMem (floc fs) (heap-loc (mkHeapRef 0) j) ≡ just v) q e)
    post : X.State
    post = record s { memory = writeMem (memory s) (X.effectiveAddr s d0) (xreadReg (xregs s) r14) ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-mr {compile-trace prog} {s} {d0} {r14} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    post-eq : post ≡ mkstate (xregs s) (writeMem (memory s) (haddr hv c) (C.FlatCorrespondence.enc-sv hv v)) (flags s) (pc s + 1) (xhalted s)
    post-eq = cong (λ mm → mkstate (xregs s) mm (flags s) (pc s + 1) (xhalted s)) (cong₂ (writeMem (memory s)) addr-eq r14-val)
    dataPost : C.FlatCorrespondence.FlatCorr hv (FlatMachine.straight-go {FS} i fs) post
    dataPost = subst (C.FlatCorrespondence.FlatCorr hv (FlatMachine.straight-go {FS} i fs)) (sym post-eq)
                 (subst (λ z → C.FlatCorrespondence.FlatCorr hv z (mkstate (xregs s) (writeMem (memory s) (haddr hv c) (C.FlatCorrespondence.enc-sv hv v)) (flags s) (pc s + 1) (xhalted s)))
                    (FlatMachine.straight-pass {FS} i fs g)
                    (C.FlatCorrespondence.sim-link r w hl v fs s _ dc g e er ex ib (C.sets-mem-x86 s _ _ _ _)))
    pco' : X.State.pc post ≡ blk-off prog (suc (fpc fs))
    pco' = trans (cong (_+ 1) po) (sym (trans (blk-off-suc prog (fpc fs) i ft)
             (cong (λ b → blk-off prog (fpc fs) + length (linkCode (recOf b w) (mem d0))) eb)))

block-step-link-mem : ∀ {hv : HeapView} prog fs s r w hl v → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-link r w))
  → FlatMachine.gate-ok {FS} (instr-list (l-link r w)) (floc fs) (falloc fs) ≡ true
  → heapMem (floc fs) (C.FlatCorrespondence.rec-cell w) ≡ just v → AbstractExec.reg-rd {FS} (floc fs) r ≡ true
  → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl)
  → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (falloc fs)) (AtDynamic (offsetHL hl 0)) ≡ true
  → C.FlatCorrespondence.RegsReal → (w ≡ᵇ head-reg-word) ≡ false
  → BlockStep hv prog fs s (instr-list (l-link r w))
block-step-link-mem {hv} prog fs s r w hl v cc h ft g e er ex ib rr eb =
  post , subst (λ b → X.exec (length (linkCode (recOf b w) (mem d0))) (compile-trace prog) s ≡ just post) (sym eb) exec-eq , subst (λ z → CompiledCorr hv prog z post) (sym (FlatMachine.straight-pass {FS} i fs g))
    (record { dataCorr = dataPost ; pc-off = pco'
            ; ret-eq = subst (λ mm → C.FlatCorrespondence.RetAddrs (blk-off prog) mm (λ ad w′ → mm ad ≡ just w′) (flink fs)
                                      (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                             (cong₂ (writeMem (memory s)) (sym addr1) (sym val1))
                             (ret-heap-store prog fs s (haddr hv c) _ cc
                                (≤-trans (C.FlatCorrespondence.HeapView.dom-below hv live) (C.FlatCorrespondence.HeapView.front-lo hv)))
            ; code-eq = code-eq cc })
  where
    dc = dataCorr cc ; po = pc-off cc
    i = instr-list (l-link r w)
    c = offsetHL hl 0
    V = C.FlatCorrespondence.enc-sv hv v
    d0 = base+disp (reg-for r) (slot-to-disp 0)
    m0 = rip+sym alloc-record-symbol (slot-to-disp w)
    R = compile-trace (drop (suc (fpc fs)) prog)
    live = C.FlatCorrespondence.FlatCorr.dom-sized dc c (C.FlatCorrespondence.live-sized fs c ib)
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    f0 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg r11) (mem m0))
    f0 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s) ≡ X.fetch (linkCode (recOf b w) (mem d0) ++ R) 0) eb
           (trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) i ft))
    rd0 : X.readMem (memory s) (X.effectiveAddr s m0) ≡ just V
    rd0 = trans (cong (X.readMem (memory s)) (sym (C.FlatCorrespondence.rec-cell-addr hv w (C.FlatCorrespondence.FlatCorr.dom-written dc (C.FlatCorrespondence.rec-cell w) e))))
                (C.FlatCorrespondence.FlatCorr.heap-eq dc (C.FlatCorrespondence.rec-cell w) (rec-inmem w eb) e)
    s1 : X.State
    s1 = record s { regs = xwriteReg (xregs s) r11 V ; pc = pc s + 1 }
    st0 : X.step-not-halted (compile-trace prog) s ≡ just s1
    st0 = step-mov-rm {compile-trace prog} {s} {r11} {m0} {V} f0 rd0
    f1 : X.fetch (compile-trace prog) (X.State.pc s1) ≡ just (mov (mem d0) (reg r11))
    f1 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s1) ≡ X.fetch (drop 1 (linkCode (recOf b w) (mem d0) ++ R)) 0) eb
           (trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) po) (fetch-block-2nd prog (fpc fs) i ft))
    post : X.State
    post = record s1 { memory = writeMem (memory s1) (X.effectiveAddr s1 d0) (xreadReg (xregs s1) r11) ; pc = pc s1 + 1 }
    st1 : X.step-not-halted (compile-trace prog) s1 ≡ just post
    st1 = step-mov-mr {compile-trace prog} {s1} {d0} {r11} f1
    exec-eq : X.exec 2 (compile-trace prog) s ≡ just post
    exec-eq = trans (exec-1 {compile-trace prog} {1} {s} {s1} halt-s st0 halt-s)
                    (exec-1 {compile-trace prog} {0} {s1} {post} halt-s st1 halt-s)
    vr = C.FlatCorrespondence.reg-rd-valid rr (floc fs) r er
    r-val : xreadReg (xregs s) (reg-for r) ≡ haddr hv hl
    r-val = trans (reg-at dc r {vr}) (cong (C.FlatCorrespondence.enc-sv hv) ex)
    keep : xreadReg (xregs s1) (reg-for r) ≡ xreadReg (xregs s) (reg-for r)
    keep = subst (λ q → xreadReg (xwriteReg (xregs s) r11 V) q ≡ xreadReg (xregs s) q) (sym (C.reg-for-areg r))
             (C.FlatCorrespondence.KeepsRoles.kr-role (C.keeps-r11-x86 s V (flags s) (pc s)) (role-of r) {link-real (regs (floc fs)) r vr})
    addr1 : X.effectiveAddr s1 d0 ≡ haddr hv c
    addr1 = trans (cong (_+ slot-to-disp 0) (trans keep r-val)) (sym (C.FlatCorrespondence.haddr-offset hv hl 0))
    val1 : xreadReg (xregs s1) r11 ≡ V
    val1 = XF.F.write-hit (xregs s) r11 V refl
    sm : X.State
    sm = mkstate (xregs s) (writeMem (memory s) (haddr hv c) V) (flags s) (pc s + 1 + 1) (xhalted s)
    post-eq : post ≡ mkstate (xwriteReg (xregs s) r11 V) (writeMem (memory s) (haddr hv c) V) (flags s) (pc s + 1 + 1) (xhalted s)
    post-eq = cong₂ (λ a x → mkstate (xwriteReg (xregs s) r11 V) (writeMem (memory s) a x) (flags s) (pc s + 1 + 1) (xhalted s)) addr1 val1
    dataPost : C.FlatCorrespondence.FlatCorr hv (FlatMachine.straight-go {FS} i fs) post
    dataPost = subst (C.FlatCorrespondence.FlatCorr hv (FlatMachine.straight-go {FS} i fs)) (sym post-eq)
                 (C.FlatCorrespondence.keep-all
                    (subst (λ z → C.FlatCorrespondence.FlatCorr hv z sm) (FlatMachine.straight-pass {FS} i fs g)
                       (C.FlatCorrespondence.sim-link r w hl v fs s sm dc g e er ex ib (C.sets-mem-x86 s _ _ _ _)))
                    (C.keeps-r11-x86 sm V (flags s) (pc s + 1 + 1)))
    pco' : X.State.pc post ≡ blk-off prog (suc (fpc fs))
    pco' = trans (trans (cong (λ p → (p + 1) + 1) po) (+-assoc (blk-off prog (fpc fs)) 1 1))
                 (sym (trans (blk-off-suc prog (fpc fs) i ft)
                    (cong (λ b → blk-off prog (fpc fs) + length (linkCode (recOf b w) (mem d0))) eb)))

block-step-link : ∀ {hv : HeapView} prog fs s r w → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-link r w))
  → FlatMachine.gate-ok {FS} (instr-list (l-link r w)) (floc fs) (falloc fs) ≡ true
  → LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-list (l-link r w)) fs)) ≡ false
  → C.FlatCorrespondence.RegsReal
  → BlockStep hv prog fs s (instr-list (l-link r w))
block-step-link {hv} prog fs s r w cc h ft g nf rr = go (C.FlatCorrespondence.link-view (dataCorr cc) r w nf)
  where
    go : C.FlatCorrespondence.LinkOK fs r w → BlockStep hv prog fs s (instr-list (l-link r w))
    go (C.FlatCorrespondence.link-ok hl v e er ex ib) = by (w ≡ᵇ head-reg-word) refl
      where
        by : ∀ b → (w ≡ᵇ head-reg-word) ≡ b → BlockStep hv prog fs s (instr-list (l-link r w))
        by true  eb = block-step-link-hd prog fs s r w hl v cc h ft g e er ex ib rr eb
                        (Data.Nat.Properties.≡ᵇ⇒≡ w head-reg-word (subst T (sym eb) tt))
        by false eb = block-step-link-mem prog fs s r w hl v cc h ft g e er ex ib rr eb

-- ★ (plan 0.159, the hand-gap sweep S3) A LIST'S HEAD MOVED ON, `l-next r w` ↔ `nextCode`: the link word (offset 0) of
-- the block `r` points at into the record's word `w` — `movq 0(r), %r14` at the head word, else through `%r11`.
block-step-next-hd : ∀ {hv : HeapView} prog fs s r hl v → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-next r head-reg-word))
  → FlatMachine.gate-ok {FS} (instr-list (l-next r head-reg-word)) (floc fs) (falloc fs) ≡ true
  → AbstractExec.reg-rd {FS} (floc fs) r ≡ true → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl)
  → heapMem (floc fs) (offsetHL hl 0) ≡ just v
  → RecW head-reg-word → C.FlatCorrespondence.InMem (offsetHL hl 0) → C.FlatCorrespondence.RegsReal
  → BlockStep hv prog fs s (instr-list (l-next r head-reg-word))
block-step-next-hd {hv} prog fs s r hl v cc h ft g er ex e lt im rr =
  post , exec-eq , subst (λ z → CompiledCorr hv prog z post) (sym (FlatMachine.straight-pass {FS} i fs g))
    (record { dataCorr = dataPost ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc })
  where
    dc = dataCorr cc ; po = pc-off cc
    i = instr-list (l-next r head-reg-word)
    V = C.FlatCorrespondence.enc-sv hv v
    d0 = base+disp (reg-for r) (slot-to-disp 0)
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg r14) (mem d0))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) i ft)
    r-val : xreadReg (xregs s) (reg-for r) ≡ haddr hv hl
    r-val = trans (reg-at dc r {C.FlatCorrespondence.reg-rd-valid rr (floc fs) r er}) (cong (C.FlatCorrespondence.enc-sv hv) ex)
    rd : X.readMem (memory s) (X.effectiveAddr s d0) ≡ just V
    rd = trans (cong (X.readMem (memory s)) (trans (cong (_+ slot-to-disp 0) r-val) (sym (C.FlatCorrespondence.haddr-offset hv hl 0))))
               (C.FlatCorrespondence.FlatCorr.heap-eq dc (offsetHL hl 0) im e)
    post : X.State
    post = record s { regs = xwriteReg (xregs s) r14 V ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mov-rm {compile-trace prog} {s} {r14} {d0} {V} fetch-x86 rd
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    dataPost : C.FlatCorrespondence.FlatCorr hv (FlatMachine.straight-go {FS} i fs) post
    dataPost = subst (λ z → C.FlatCorrespondence.FlatCorr hv z post) (FlatMachine.straight-pass {FS} i fs g)
                 (C.FlatCorrespondence.sim-next-hd r hl v fs s post dc tt g er ex e lt (C.sets-role-x86 s role-hd _ _ _ {tt}))
    pco' : X.State.pc post ≡ blk-off prog (suc (fpc fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) i ft))

block-step-next-mem : ∀ {hv : HeapView} prog fs s r w hl v → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-next r w))
  → FlatMachine.gate-ok {FS} (instr-list (l-next r w)) (floc fs) (falloc fs) ≡ true
  → AbstractExec.reg-rd {FS} (floc fs) r ≡ true → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl)
  → heapMem (floc fs) (offsetHL hl 0) ≡ just v
  → RecW w → C.FlatCorrespondence.InMem (offsetHL hl 0) → C.FlatCorrespondence.RegsReal → (w ≡ᵇ head-reg-word) ≡ false
  → BlockStep hv prog fs s (instr-list (l-next r w))
block-step-next-mem {hv} prog fs s r w hl v cc h ft g er ex e lt im rr eb =
  post , subst (λ b → X.exec (length (nextCode (mem d0) (recOf b w))) (compile-trace prog) s ≡ just post) (sym eb) exec-eq
  , subst (λ z → CompiledCorr hv prog z post) (sym (FlatMachine.straight-pass {FS} i fs g))
    (record { dataCorr = dataPost ; pc-off = pco'
            ; ret-eq = subst (λ mm → C.FlatCorrespondence.RetAddrs (blk-off prog) mm (λ ad w′ → mm ad ≡ just w′) (flink fs)
                                      (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                             (cong₂ (writeMem (memory s)) (sym addr1) (sym val1))
                             (ret-heap-store prog fs s (haddr hv cell) _ cc
                                (≤-trans (C.FlatCorrespondence.HeapView.dom-below hv live) (C.FlatCorrespondence.HeapView.front-lo hv)))
            ; code-eq = code-eq cc })
  where
    dc = dataCorr cc ; po = pc-off cc
    i = instr-list (l-next r w)
    cell = C.FlatCorrespondence.rec-cell w
    live = C.FlatCorrespondence.HeapView.rec-dom hv w lt
    V = C.FlatCorrespondence.enc-sv hv v
    d0 = base+disp (reg-for r) (slot-to-disp 0)
    m0 = rip+sym alloc-record-symbol (slot-to-disp w)
    R = compile-trace (drop (suc (fpc fs)) prog)
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    f0 : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg r11) (mem d0))
    f0 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s) ≡ X.fetch (nextCode (mem d0) (recOf b w) ++ R) 0) eb
           (trans (cong (X.fetch (compile-trace prog)) po) (fetch-block-head prog (fpc fs) i ft))
    r-val : xreadReg (xregs s) (reg-for r) ≡ haddr hv hl
    r-val = trans (reg-at dc r {C.FlatCorrespondence.reg-rd-valid rr (floc fs) r er}) (cong (C.FlatCorrespondence.enc-sv hv) ex)
    rd0 : X.readMem (memory s) (X.effectiveAddr s d0) ≡ just V
    rd0 = trans (cong (X.readMem (memory s)) (trans (cong (_+ slot-to-disp 0) r-val) (sym (C.FlatCorrespondence.haddr-offset hv hl 0))))
                (C.FlatCorrespondence.FlatCorr.heap-eq dc (offsetHL hl 0) im e)
    s1 : X.State
    s1 = record s { regs = xwriteReg (xregs s) r11 V ; pc = pc s + 1 }
    st0 : X.step-not-halted (compile-trace prog) s ≡ just s1
    st0 = step-mov-rm {compile-trace prog} {s} {r11} {d0} {V} f0 rd0
    f1 : X.fetch (compile-trace prog) (X.State.pc s1) ≡ just (mov (mem m0) (reg r11))
    f1 = subst (λ b → X.fetch (compile-trace prog) (X.State.pc s1) ≡ X.fetch (drop 1 (nextCode (mem d0) (recOf b w) ++ R)) 0) eb
           (trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) po) (fetch-block-2nd prog (fpc fs) i ft))
    post : X.State
    post = record s1 { memory = writeMem (memory s1) (X.effectiveAddr s1 m0) (xreadReg (xregs s1) r11) ; pc = pc s1 + 1 }
    st1 : X.step-not-halted (compile-trace prog) s1 ≡ just post
    st1 = step-mov-mr {compile-trace prog} {s1} {m0} {r11} f1
    exec-eq : X.exec 2 (compile-trace prog) s ≡ just post
    exec-eq = trans (exec-1 {compile-trace prog} {1} {s} {s1} halt-s st0 halt-s)
                    (exec-1 {compile-trace prog} {0} {s1} {post} halt-s st1 halt-s)
    addr1 : X.effectiveAddr s1 m0 ≡ haddr hv cell
    addr1 = sym (C.FlatCorrespondence.rec-cell-addr hv w live)
    val1 : xreadReg (xregs s1) r11 ≡ V
    val1 = XF.F.write-hit (xregs s) r11 V refl
    sm : X.State
    sm = mkstate (xregs s) (writeMem (memory s) (haddr hv cell) V) (flags s) (pc s + 1 + 1) (xhalted s)
    post-eq : post ≡ mkstate (xwriteReg (xregs s) r11 V) (writeMem (memory s) (haddr hv cell) V) (flags s) (pc s + 1 + 1) (xhalted s)
    post-eq = cong₂ (λ a x → mkstate (xwriteReg (xregs s) r11 V) (writeMem (memory s) a x) (flags s) (pc s + 1 + 1) (xhalted s)) addr1 val1
    dataPost : C.FlatCorrespondence.FlatCorr hv (FlatMachine.straight-go {FS} i fs) post
    dataPost = subst (C.FlatCorrespondence.FlatCorr hv (FlatMachine.straight-go {FS} i fs)) (sym post-eq)
                 (C.FlatCorrespondence.keep-all
                    (subst (λ z → C.FlatCorrespondence.FlatCorr hv z sm) (FlatMachine.straight-pass {FS} i fs g)
                       (C.FlatCorrespondence.sim-next r w hl v fs s sm dc g er ex e lt (rec-inmem w eb) (C.sets-mem-x86 s _ _ _ _)))
                    (C.keeps-r11-x86 sm V (flags s) (pc s + 1 + 1)))
    pco' : X.State.pc post ≡ blk-off prog (suc (fpc fs))
    pco' = trans (trans (cong (λ p → (p + 1) + 1) po) (+-assoc (blk-off prog (fpc fs)) 1 1))
                 (sym (trans (blk-off-suc prog (fpc fs) i ft)
                    (cong (λ b → blk-off prog (fpc fs) + length (nextCode (mem d0) (recOf b w))) eb)))

block-step-next : ∀ {hv : HeapView} prog fs s r w → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-next r w))
  → FlatMachine.gate-ok {FS} (instr-list (l-next r w)) (floc fs) (falloc fs) ≡ true
  → LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-list (l-next r w)) fs)) ≡ false
  → RecW w → C.FlatCorrespondence.RegsOff fs → C.FlatCorrespondence.RegsReal
  → BlockStep hv prog fs s (instr-list (l-next r w))
block-step-next {hv} prog fs s r w cc h ft g nf lt off rr = go (C.FlatCorrespondence.next-view (dataCorr cc) r w nf)
  where
    go : C.FlatCorrespondence.NextOK fs r → BlockStep hv prog fs s (instr-list (l-next r w))
    go (C.FlatCorrespondence.next-ok hl v er ex e) = by (w ≡ᵇ head-reg-word) refl
      where
        hd : ∀ w → w ≡ head-reg-word → fetch prog (fpc fs) ≡ just (instr-list (l-next r w))
           → FlatMachine.gate-ok {FS} (instr-list (l-next r w)) (floc fs) (falloc fs) ≡ true → RecW w → BlockStep hv prog fs s (instr-list (l-next r w))
        hd .head-reg-word refl ft′ g′ lt′ = block-step-next-hd prog fs s r hl v cc h ft′ g′ er ex e lt′ (off r hl ex 0) rr
        by : ∀ b → (w ≡ᵇ head-reg-word) ≡ b → BlockStep hv prog fs s (instr-list (l-next r w))
        by true  eb = hd w (Data.Nat.Properties.≡ᵇ⇒≡ w head-reg-word (subst T (sym eb) tt)) ft g lt
        by false eb = block-step-next-mem prog fs s r w hl v cc h ft g er ex e lt (off r hl ex 0) rr eb

block-step-free-chain : ∀ {hv : HeapView} prog fs s n {cf cl : AbstractReg} → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-free-chain n cf cl)
  → FlatMachine.gate-ok {FS} (instr-free-chain n cf cl) (floc fs) (falloc fs) ≡ true
  → LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-free-chain n cf cl) fs)) ≡ false
  → BlockStep hv prog fs s (instr-free-chain n cf cl)
block-step-free-chain {hv} prog fs s n {cf} {cl} cc h ft g nf =
  s , refl , subst (λ z → CompiledCorr hv prog z s) (sym (FlatMachine.straight-pass {FS} (instr-free-chain n cf cl) fs g))
    (chain-compiled prog fs s n {cf} {cl} cc nf (trans (pc-off cc) (sym (trans (blk-off-suc prog (fpc fs) (instr-free-chain n cf cl) ft) (+-identityʳ _)))))

-- alloc-heap: `mov rax, r15 ; add r15, n*8` (2 steps) ↔ the abstract fresh block.
-- THE view-EXTENDING step: the post-state correspondence holds at
-- `C.FlatCorrespondence.extend-view hv (next-heap-ref …) n (dom-fresh …)`, where the fresh block sits
-- exactly at the old `%r15`. The store-WF premises (nothing references the not-yet-
-- allocated ref) and the fresh-cell premises are the routing site's obligations.
-- (no abstract register is the frontier)
alloc-not-heap : ∀ r → role-of r ≡ role-heap → ⊥
alloc-not-heap Output ()
alloc-not-heap Input1 ()
alloc-not-heap (Gp i) ()

block-step-alloc-heap : ∀ {hv : HeapView} prog fs s ar n → (cc : CompiledCorr hv prog fs s)
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-alloc-heap ar n)
  -- (plan 0.159) its destination past the gate, a register of the arch, so realised
  → FlatMachine.gate-ok {FS} (instr-alloc-heap ar n) (floc fs) (falloc fs) ≡ true
  → C.FlatCorrespondence.RegsReal
  → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) Input1)
  → sv-below (next-heap-ref (falloc fs)) (fclosure fs)   -- D097: the closure register
  → (∀ i → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) (Gp i)))   -- plan 0.159 R4 (D530): the registers
  → (∀ hl → HDom hv hl → svm-below (next-heap-ref (falloc fs)) (heapMem (floc fs) hl))
  -- over EVERY frame (D085) — the form `FlatWF.wf-stack` already has
  → (∀ (f : FrameSemantics.Frame FS) (k : Slot) → svm-below (next-heap-ref (falloc fs)) (stackMem (floc fs) f k))
  → (∀ hl → ref-id (heap-ref hl) ≡ next-heap-ref (falloc fs) → heapMem (floc fs) hl ≡ nothing)
  -- ROOM: the bump stays below `%rsp` (heap exhaustion; plan 0.123 A.4 step 4 —
  -- measured against the stack pointer itself, now that `heap-eq` claims only
  -- written cells and a fresh block owes no concrete freshness).
  → (rm : C.FlatCorrespondence.Fresh hv n (X.readReg (xregs s) rsp))
  -- THE LAYOUT FITS IN THE ADDRESS SPACE (plan 0.70 phase C). `add` computes
  -- `W.⊕` unconditionally (D054), so the bump's no-wrap is the consumer's to
  -- pay — but `rm` above already bounds the bumped frontier by `%rsp`, so the
  -- only thing missing is that `%rsp` is representable: a register's range.
  → X.readReg (xregs s) rsp < X.W.modulus
  → BlockStep (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh (dataCorr cc)) rm)
              prog fs s (instr-alloc-heap ar n)
-- (plan 0.159) `mov d, r15 ; add r15, n*8`, the destination any register: the frontier is no abstract
-- register's (`alloc-not-heap`), so the `mov` keeps `%r15` (`r15-kept`) and the bump reads the old frontier.
-- (D833 option a) THE CORE, wherever its two instructions sit: an alloc-heap's block, or past a bump's check
alloc-post : X.State → AbstractReg → ℕ → X.State
alloc-post s ar n = record s { regs = xwriteReg (xwriteReg (xregs s) (reg-for ar) v₁) r15 (v₁ + slots n)
                             ; flags = updateFlags (v₁ + slots n) v₁
                             ; pc = pc s + 1 + 1 }
  where v₁ = xreadReg (xregs s) r15

alloc-core : ∀ {hv : HeapView} (cp : Program) fs (s : X.State) ar n
  → (dc : C.FlatCorrespondence.FlatCorr hv fs s) → xhalted s ≡ false
  → X.fetch cp (X.State.pc s) ≡ just (mov (reg (reg-for ar)) (reg r15))
  → X.fetch cp (X.State.pc s + 1) ≡ just (add (reg r15) (imm (slots n)))
  → Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.Realised x86-64-roles (role-of ar)
  → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) Input1)
  → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
  → (∀ i → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) (Gp i)))
  → (∀ hl → HDom hv hl → svm-below (next-heap-ref (falloc fs)) (heapMem (floc fs) hl))
  → (∀ (f : FrameSemantics.Frame FS) (k : Slot) → svm-below (next-heap-ref (falloc fs)) (stackMem (floc fs) f k))
  → (∀ hl → ref-id (heap-ref hl) ≡ next-heap-ref (falloc fs) → heapMem (floc fs) hl ≡ nothing)
  → (rm : C.FlatCorrespondence.Fresh hv n (X.readReg (xregs s) rsp))
  → X.readReg (xregs s) rsp < X.W.modulus
  → (X.exec 2 cp s ≡ just (alloc-post s ar n))
    × C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm) (straight-go (instr-alloc-heap ar n) fs) (alloc-post s ar n)
alloc-core {hv} cp fs s ar n dc halt-s fetch-mov fetch-add re wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm sp-fits =
  exec-eq , dataPost
  where
    v₁ : ℕ
    v₁ = xreadReg (xregs s) r15
    post-mov : X.State
    post-mov = record s { regs = xwriteReg (xregs s) (reg-for ar) v₁ ; pc = pc s + 1 }
    step1 : X.step-not-halted cp s ≡ just post-mov
    step1 = step-mov-rr {cp} {s} {reg-for ar} {r15} fetch-mov
    r15-kept : xreadReg (xregs post-mov) r15 ≡ v₁
    r15-kept = C.FlatCorrespondence.SetsRole.off-role (C.sets-role-at s ar v₁ (X.State.flags s) (pc s + 1) {re}) role-heap
                 (λ e → alloc-not-heap ar (sym e))
    post-add : X.State
    post-add = record s { regs = xwriteReg (xwriteReg (xregs s) (reg-for ar) v₁) r15 (v₁ + slots n)
                        ; flags = updateFlags (v₁ + slots n) v₁
                        ; pc = pc s + 1 + 1 }
    -- `%r15` IS the frontier (`frontier-eq`), so `rm` bounds the bump by
    -- `%rsp`, and `sp-fits` carries it under the modulus.
    no-wrap : v₁ + slots n < X.W.modulus
    no-wrap = ≤-<-trans (subst (λ z → z + slots n ≤ X.readReg (xregs s) rsp)
                               (sym (C.FlatCorrespondence.FlatCorr.frontier-eq dc)) (C.FlatCorrespondence.Fresh.fr-room rm))
                        sp-fits
    wrap-free : v₁ X.W.⊕ X.W.norm (slots n) ≡ v₁ + slots n
    wrap-free = trans (X.WL.⊕-normʳ v₁ (slots n)) (X.WL.⊕≡+ v₁ (slots n) no-wrap)
    step2 : X.step-not-halted cp post-mov ≡ just post-add
    step2 = subst (λ w → X.step-not-halted cp post-mov
                         ≡ just (record post-mov { regs = xwriteReg (xregs post-mov) r15 w
                                                 ; flags = updateFlags w v₁
                                                 ; pc = pc post-mov + 1 }))
                  wrap-free
                  (subst (λ u → X.step-not-halted cp post-mov
                                ≡ just (record post-mov { regs = xwriteReg (xregs post-mov) r15 (u X.W.⊕ X.W.norm (slots n))
                                                        ; flags = updateFlags (u X.W.⊕ X.W.norm (slots n)) u
                                                        ; pc = pc post-mov + 1 }))
                         r15-kept
                         (step-add-ri {cp} {post-mov} {r15} {slots n} fetch-add))
    exec-eq : X.exec 2 cp s ≡ just post-add
    exec-eq = trans (exec-1 {cp} {1} {s} {post-mov} halt-s step1 halt-s)
                    (exec-1 {cp} {0} {post-mov} {post-add} halt-s step2 halt-s)
    two : C.FlatCorrespondence.Sets2Roles s post-add (role-of ar) role-heap v₁ (v₁ + slots n)
    two = subst (λ q → C.FlatCorrespondence.Sets2Roles s (record s { regs = xwriteReg (xwriteReg (xregs s) q v₁) r15 (v₁ + slots n)
                                                                   ; flags = updateFlags (v₁ + slots n) v₁ ; pc = pc s + 1 + 1 })
                                                       (role-of ar) role-heap v₁ (v₁ + slots n))
                (sym (C.reg-for-areg ar))
                (C.sets-2roles-x86 s (role-of ar) role-heap v₁ (v₁ + slots n) (updateFlags (v₁ + slots n) v₁) (pc s + 1 + 1) {re}
                   (alloc-not-heap ar))
    dataPost : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm) (straight-go (instr-alloc-heap ar n) fs) post-add
    dataPost = C.FlatCorrespondence.sim-alloc-heap ar n fs s _ dc wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm two

block-step-alloc-heap {hv} prog fs s ar n cc h ft gk rr wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm sp-fits =
  go (alloc-core (compile-trace prog) fs s ar n dc halt-s fetch-mov fetch-add (rr ar gk) wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm sp-fits)
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-mov : X.fetch (compile-trace prog) (X.State.pc s) ≡ just (mov (reg (reg-for ar)) (reg r15))
    fetch-mov = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-alloc-heap ar n) ft)
    fetch-add : X.fetch (compile-trace prog) (X.State.pc s + 1) ≡ just (add (reg r15) (imm (slots n)))
    fetch-add = trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) po)
                      (fetch-block-2nd prog (fpc fs) (instr-alloc-heap ar n) ft)
    post = alloc-post s ar n
    go : (X.exec 2 (compile-trace prog) s ≡ just post)
           × C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm) (straight-go (instr-alloc-heap ar n) fs) post
       → BlockStep (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm) prog fs s (instr-alloc-heap ar n)
    go (ex , d) =
      post , ex
      , subst (λ t → CompiledCorr (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm) prog t post) (sym (straight-pass (instr-alloc-heap ar n) fs gk))
          (record { dataCorr = d ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc })
      where
        pco' : X.State.pc post ≡ blk-off prog (fpc (straight-go (instr-alloc-heap ar n) fs))
        pco' = trans (trans (cong (λ p → (p + 1) + 1) po) (+-assoc (blk-off prog (fpc fs)) 1 1))
                     (sym (blk-off-suc prog (fpc fs) (instr-alloc-heap ar n) ft))

-- Plan 0.123 A.4: THE ROOM CHECK, `leaq 8k(%r15), %r11 ; cmpq %rsp, %r11 ;
-- jbe 1f ; call once_exhausted ; 1:`. The flat step is a no-op. If the sum is
-- at or below the stack pointer the skip is taken: four steps, and only `r11`
-- and the flags changed (`keeps-r11-x86`), so the correspondence carries over
-- to the instruction past `1:`. If not, three steps reach the call, running.
room-a2 : ∀ p → (p + 1) + 1 ≡ p + 2
room-a2 zero    = refl
room-a2 (suc p) = cong suc (room-a2 p)
room-a3 : ∀ p → ((p + 1) + 1) + 1 ≡ p + 3
room-a3 zero    = refl
room-a3 (suc p) = cong suc (room-a3 p)
room-a4 : ∀ p → suc (((p + 1) + 1) + 1) ≡ p + 4
room-a4 zero    = refl
room-a4 (suc p) = cong suc (room-a4 p)
room-a5 : ∀ p → suc (((p + 1) + 1) + 1) + 1 ≡ p + 5
room-a5 zero    = refl
room-a5 (suc p) = cong suc (room-a5 p)
-- the skip's flags (`jbe`: carry or zero) say below-or-equal, unsigned
be-≤ : ∀ a b → (a <ᵇ b) ∨ (a ≡ᵇ b) ≡ true → a ≤ b
be-≤ zero    b       _ = z≤n
be-≤ (suc a) zero    ()
be-≤ (suc a) (suc b) e = s≤s (be-≤ a b e)

-- D488 (a3): THE CHECK IS TWO PARTS against the limit `L`, record word 0: the
-- cells' (`frontier + 8h ≤ L`) and the stack's (`L + 8s ≤ %rsp`). Each part, run
-- from a state whose code there is the part's, either keeps every role, memory
-- and the halt flag and moves past it (and says its compare), or reaches the
-- call of `once_exhausted`.
CodeAt : Program → ℕ → Program → Set
CodeAt cp p R = ∀ n → X.fetch cp (p + n) ≡ X.fetch (drop n R) zero

kr-refl : ∀ (s : X.State) → C.FlatCorrespondence.KeepsRoles s s
kr-refl s = record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl }

kr-trans : ∀ {a b c : X.State} → C.FlatCorrespondence.KeepsRoles a b → C.FlatCorrespondence.KeepsRoles b c
         → C.FlatCorrespondence.KeepsRoles a c
kr-trans k₁ k₂ = record
  { kr-role = λ ρ {re} → trans (C.FlatCorrespondence.KeepsRoles.kr-role k₂ ρ {re}) (C.FlatCorrespondence.KeepsRoles.kr-role k₁ ρ {re})
  ; kr-mem  = trans (C.FlatCorrespondence.KeepsRoles.kr-mem k₂) (C.FlatCorrespondence.KeepsRoles.kr-mem k₁)
  ; kr-halt = trans (C.FlatCorrespondence.KeepsRoles.kr-halt k₂) (C.FlatCorrespondence.KeepsRoles.kr-halt k₁) }

-- plan 0.159: THE HOST'S `once_exhausted` REACHED: the state's instruction jumps to it from there (the room check's
-- failure, `ja once_exhausted`; the trace reads it as the call, `RunTrace.matchCall`)
ExhAt : Program → X.State → Set
ExhAt cp s = Σ Once.CCC.Target.X86-64.Syntax.Instr (λ i → (X.fetch cp (pc s) ≡ just i) × (RTx.matchCall s i ≡ just host-exhausted-symbol))

-- …at a `ja` whose compare found the first word above the second (carry and zero clear)
ja-exh : ∀ {cp s} → X.fetch cp (pc s) ≡ just (ja-sym host-exhausted-symbol)
       → (X.Flags.cf (flags s) ∨ X.Flags.zf (flags s)) ≡ false → ExhAt cp s
ja-exh {cp} {s} ft be = ja-sym host-exhausted-symbol , ft , cong (λ b → RTx.fires (not b) host-exhausted-symbol) be

-- …at a `jae` whose compare found it at or above (carry clear)
jae-exh : ∀ {cp s} → X.fetch cp (pc s) ≡ just (jae-sym host-exhausted-symbol)
        → X.Flags.cf (flags s) ≡ false → ExhAt cp s
jae-exh {cp} {s} ft be = jae-sym host-exhausted-symbol , ft , cong (λ b → RTx.fires (not b) host-exhausted-symbol) be

-- what a part's run gives: past it, roles kept, its compare (`P`) — or `once_exhausted` reached
PartRun : Program → X.State → ℕ → Set → Set
PartRun cp s len P =
    Σ ℕ (λ c → Σ X.State (λ s' → (∀ n → X.exec (c + n) cp s ≡ X.exec n cp s')
              × C.FlatCorrespondence.KeepsRoles s s' × pc s' ≡ pc s + len × P))
  ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c cp s ≡ just s') × xhalted s' ≡ false × ExhAt cp s'))

-- the limit's word, read at the record's symbol
lim-read : ∀ {hv : HeapView} {fs : FlatState} (s : X.State) → C.FlatCorrespondence.FlatCorr hv fs s
         → C.FlatCorrespondence.HeapView.hstarted hv ≡ true
         → X.readMem (memory s) (X.effectiveAddr s (rip+sym alloc-record-symbol 0)) ≡ just (C.FlatCorrespondence.HeapView.hlim hv)
lim-read {hv} s dc st = trans (cong (X.readMem (memory s)) (+-identityʳ X.heap-base)) (C.FlatCorrespondence.FlatCorr.lim-eq dc st)

heap-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : X.State) (h : ℕ) (R : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → C.FlatCorrespondence.HeapView.hstarted hv ≡ true
  → C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv → xhalted s ≡ false
  → CodeAt cp (pc s) (heap-code h ++ R)
  → PartRun cp s (length (heap-code h))
      (C.FlatCorrespondence.HeapView.hfront hv + slots h ≤ C.FlatCorrespondence.HeapView.hlim hv)
heap-part {hv} cp s zero R dc st fl halt-s code =
  inj₁ (0 , s , (λ n → refl) , kr-refl s , sym (+-identityʳ (pc s))
       , subst (_≤ C.FlatCorrespondence.HeapView.hlim hv) (sym (+-identityʳ _)) fl)
heap-part {hv} cp s h@(suc _) R dc st _ halt-s code = go (X.Flags.cf (flags s2) ∨ X.Flags.zf (flags s2)) refl
  where
    L = C.FlatCorrespondence.HeapView.hlim hv
    m = rip+sym alloc-record-symbol 0
    f0 : X.fetch cp (pc s) ≡ just (lea r11 (base+disp r15 (slots h)))
    f0 = trans (cong (X.fetch cp) (sym (+-identityʳ (pc s)))) (code 0)
    s1 : X.State
    s1 = record s { regs = xwriteReg (xregs s) r11 (X.effectiveAddr s (base+disp r15 (slots h))) ; pc = pc s + 1 }
    f1 : X.fetch cp (pc s1) ≡ just (cmp (reg r11) (mem m))
    f1 = code 1
    s2 : X.State
    s2 = record s1 { flags = mkflags (xreadReg (xregs s1) r11 ≡ᵇ L) (xreadReg (xregs s1) r11 <ᵇ L) (xreadReg (xregs s1) r11 X.W.<ˢ L)
                   ; pc = pc s1 + 1 }
    f2 : X.fetch cp (pc s2) ≡ just (ja-sym host-exhausted-symbol)
    f2 = trans (cong (X.fetch cp) (room-a2 (pc s))) (code 2)
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-lea {cp} {s} {r11} {r15} {slots h} f0
    st1 : X.step-not-halted cp s1 ≡ just s2
    st1 = step-cmp-rm {cp} {s1} {r11} {m} {L} f1 (lim-read s dc st)
    go : ∀ bb → (X.Flags.cf (flags s2) ∨ X.Flags.zf (flags s2)) ≡ bb
       → PartRun cp s (length (heap-code h)) (C.FlatCorrespondence.HeapView.hfront hv + slots h ≤ L)
    go true be = inj₁ (3 , s3 , ex , C.keeps-r11-x86 s _ _ _ , room-a3 (pc s) , le)
      where
        le : C.FlatCorrespondence.HeapView.hfront hv + slots h ≤ L
        le = subst (λ z → z + slots h ≤ L) (C.FlatCorrespondence.FlatCorr.frontier-eq dc)
                   (be-≤ (xreadReg (xregs s1) r11) L be)
        s3 : X.State
        s3 = record s2 { pc = pc s2 + 1 }
        st2 : X.step-not-halted cp s2 ≡ just s3
        st2 = step-ja-not {cp} {s2} f2 be
        ex : ∀ n → X.exec (3 + n) cp s ≡ X.exec n cp s3
        ex n = trans (exec-1 {cp} {2 + n} {s} {s1} halt-s st0 halt-s)
              (trans (exec-1 {cp} {1 + n} {s1} {s2} halt-s st1 halt-s)
                     (exec-1 {cp} {n} {s2} {s3} halt-s st2 halt-s))
    go false be = inj₂ (2 , s2 , ex2 , halt-s , ja-exh {cp} {s2} f2 be)
      where
        ex2 : X.exec 2 cp s ≡ just s2
        ex2 = trans (exec-1 {cp} {1} {s} {s1} halt-s st0 halt-s)
                    (exec-1 {cp} {0} {s1} {s2} halt-s st1 halt-s)

-- ★ (the other tree walks W4) A CHECKED PUSH'S CHECK (`push-room`): the frontier below the stack pointer
push-a3 : ∀ p → suc ((p + 1) + 1) ≡ p + 3
push-a3 zero    = refl
push-a3 (suc p) = cong suc (push-a3 p)
push-a4 : ∀ p → suc ((p + 1) + 1) + 1 ≡ p + 4
push-a4 zero    = refl
push-a4 (suc p) = cong suc (push-a4 p)
-- the skip's flag (`jb`: carry) says below, unsigned
b-< : ∀ a b → (a <ᵇ b) ≡ true → a < b
b-< zero    zero    ()
b-< zero    (suc b) _ = s≤s z≤n
b-< (suc a) zero    ()
b-< (suc a) (suc b) e = s≤s (b-< a b e)

-- …past it: the state with the compare's flags, two instructions on (every register, memory, the halt flag kept)
PushRoom : Program → X.State → Set → Set
PushRoom cp s P =
    Σ X.Flags (λ F → (∀ n → X.exec (2 + n) cp s ≡ X.exec n cp (record s { flags = F ; pc = pc s + 2 })) × P)
  ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c cp s ≡ just s') × xhalted s' ≡ false × ExhAt cp s'))

push-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : X.State) (R : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → xhalted s ≡ false
  → CodeAt cp (pc s) (push-room ++ R)
  → PushRoom cp s (C.FlatCorrespondence.HeapView.hfront hv < xreadReg (xregs s) rsp)
push-part {hv} cp s R dc halt-s code = go (X.Flags.cf (flags s1)) refl
  where
    L = xreadReg (xregs s) rsp
    f0 : X.fetch cp (pc s) ≡ just (cmp (reg r15) (reg rsp))
    f0 = trans (cong (X.fetch cp) (sym (+-identityʳ (pc s)))) (code 0)
    s1 : X.State
    s1 = record s { flags = mkflags (xreadReg (xregs s) r15 ≡ᵇ L) (xreadReg (xregs s) r15 <ᵇ L) (xreadReg (xregs s) r15 X.W.<ˢ L)
                  ; pc = pc s + 1 }
    f1 : X.fetch cp (pc s1) ≡ just (jae-sym host-exhausted-symbol)
    f1 = code 1
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-cmp-rr {cp} {s} {r15} {rsp} f0
    go : ∀ bb → X.Flags.cf (flags s1) ≡ bb → PushRoom cp s (C.FlatCorrespondence.HeapView.hfront hv < L)
    go true b = inj₁ (flags s1 , (λ n → trans (ex n) (cong (λ q → X.exec n cp (record s { flags = flags s1 ; pc = q })) (+-assoc (pc s) 1 1))) , lt)
      where
        lt : C.FlatCorrespondence.HeapView.hfront hv < L
        lt = subst (_< L) (C.FlatCorrespondence.FlatCorr.frontier-eq dc) (b-< (xreadReg (xregs s) r15) L b)
        s2 : X.State
        s2 = record s1 { pc = pc s1 + 1 }
        st1 : X.step-not-halted cp s1 ≡ just s2
        st1 = step-jae-not {cp} {s1} f1 b
        ex : ∀ n → X.exec (2 + n) cp s ≡ X.exec n cp s2
        ex n = trans (exec-1 {cp} {1 + n} {s} {s1} halt-s st0 halt-s)
                     (exec-1 {cp} {n} {s1} {s2} halt-s st1 halt-s)
    go false b = inj₂ (1 , s1 , exec-1 {cp} {0} {s} {s1} halt-s st0 halt-s , halt-s , jae-exh {cp} {s1} f1 b)

-- (plan 0.159 C3) A PUSH REGION'S CHECK (`top-room`): the frontier plus its words against the stack pointer
top-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : X.State) (h : ℕ) (R : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → xhalted s ≡ false
  → CodeAt cp (pc s) (top-room h ++ R)
  → PartRun cp s 3 (C.FlatCorrespondence.HeapView.hfront hv + slots h ≤ xreadReg (xregs s) rsp)
top-part {hv} cp s h R dc halt-s code = go (X.Flags.cf (flags s2) ∨ X.Flags.zf (flags s2)) refl
  where
    L = xreadReg (xregs s) rsp
    f0 : X.fetch cp (pc s) ≡ just (lea r11 (base+disp r15 (slots h)))
    f0 = trans (cong (X.fetch cp) (sym (+-identityʳ (pc s)))) (code 0)
    s1 : X.State
    s1 = record s { regs = xwriteReg (xregs s) r11 (X.effectiveAddr s (base+disp r15 (slots h))) ; pc = pc s + 1 }
    f1 : X.fetch cp (pc s1) ≡ just (cmp (reg r11) (reg rsp))
    f1 = code 1
    s2 : X.State
    s2 = record s1 { flags = mkflags (xreadReg (xregs s1) r11 ≡ᵇ xreadReg (xregs s1) rsp) (xreadReg (xregs s1) r11 <ᵇ xreadReg (xregs s1) rsp)
                                     (xreadReg (xregs s1) r11 X.W.<ˢ xreadReg (xregs s1) rsp)
                   ; pc = pc s1 + 1 }
    f2 : X.fetch cp (pc s2) ≡ just (ja-sym host-exhausted-symbol)
    f2 = trans (cong (X.fetch cp) (room-a2 (pc s))) (code 2)
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-lea {cp} {s} {r11} {r15} {slots h} f0
    st1 : X.step-not-halted cp s1 ≡ just s2
    st1 = step-cmp-rr {cp} {s1} {r11} {rsp} f1
    go : ∀ bb → (X.Flags.cf (flags s2) ∨ X.Flags.zf (flags s2)) ≡ bb
       → PartRun cp s 3 (C.FlatCorrespondence.HeapView.hfront hv + slots h ≤ L)
    go true be = inj₁ (3 , s3 , ex , C.keeps-r11-x86 s _ _ _ , room-a3 (pc s) , le)
      where
        le : C.FlatCorrespondence.HeapView.hfront hv + slots h ≤ L
        le = subst (λ z → z + slots h ≤ L) (C.FlatCorrespondence.FlatCorr.frontier-eq dc)
                   (be-≤ (xreadReg (xregs s1) r11) L be)
        s3 : X.State
        s3 = record s2 { pc = pc s2 + 1 }
        st2 : X.step-not-halted cp s2 ≡ just s3
        st2 = step-ja-not {cp} {s2} f2 be
        ex : ∀ n → X.exec (3 + n) cp s ≡ X.exec n cp s3
        ex n = trans (exec-1 {cp} {2 + n} {s} {s1} halt-s st0 halt-s)
              (trans (exec-1 {cp} {1 + n} {s1} {s2} halt-s st1 halt-s)
                     (exec-1 {cp} {n} {s2} {s3} halt-s st2 halt-s))
    go false be = inj₂ (2 , s2 , ex2 , halt-s , ja-exh {cp} {s2} f2 be)
      where
        ex2 : X.exec 2 cp s ≡ just s2
        ex2 = trans (exec-1 {cp} {1} {s} {s1} halt-s st0 halt-s)
                    (exec-1 {cp} {0} {s1} {s2} halt-s st1 halt-s)

private
  room-a6 : ∀ p → suc (((p + 1) + 1) + 1) + 1 + 1 ≡ p + 6
  room-a6 zero    = refl
  room-a6 (suc p) = cong suc (room-a6 p)
  sa3 : ∀ p → (((p + 1) + 1) + 1) ≡ p + 3
  sa3 = room-a3
  sa4 : ∀ p → ((((p + 1) + 1) + 1) + 1) ≡ p + 4
  sa4 zero    = refl
  sa4 (suc p) = cong suc (sa4 p)
  sa5 : ∀ p → suc ((((p + 1) + 1) + 1) + 1) ≡ p + 5
  sa5 zero    = refl
  sa5 (suc p) = cong suc (sa5 p)

stack-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : X.State) (k : ℕ) (R : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → C.FlatCorrespondence.HeapView.hstarted hv ≡ true
  → C.FlatCorrespondence.HeapView.hlim hv ≤ X.readReg (xregs s) rsp → xhalted s ≡ false
  → CodeAt cp (pc s) (stack-code k ++ R)
  → PartRun cp s (length (stack-code k))
      (C.FlatCorrespondence.HeapView.hlim hv + slots k ≤ X.readReg (xregs s) rsp)
stack-part {hv} cp s zero R dc st ls halt-s code =
  inj₁ (0 , s , (λ n → refl) , kr-refl s , sym (+-identityʳ (pc s))
       , subst (_≤ X.readReg (xregs s) rsp) (sym (+-identityʳ _)) ls)
stack-part {hv} cp s k@(suc _) R dc st ls halt-s code = go (X.Flags.cf (flags s3) ∨ X.Flags.zf (flags s3)) refl
  where
    L = C.FlatCorrespondence.HeapView.hlim hv
    m = rip+sym alloc-record-symbol 0
    f0 : X.fetch cp (pc s) ≡ just (mov (reg r11) (mem m))
    f0 = trans (cong (X.fetch cp) (sym (+-identityʳ (pc s)))) (code 0)
    s1 : X.State
    s1 = record s { regs = xwriteReg (xregs s) r11 L ; pc = pc s + 1 }
    f1 : X.fetch cp (pc s1) ≡ just (lea r11 (base+disp r11 (slots k)))
    f1 = code 1
    s2 : X.State
    s2 = record s1 { regs = xwriteReg (xregs s1) r11 (X.effectiveAddr s1 (base+disp r11 (slots k))) ; pc = pc s1 + 1 }
    f2 : X.fetch cp (pc s2) ≡ just (cmp (reg r11) (reg rsp))
    f2 = trans (cong (X.fetch cp) (room-a2 (pc s))) (code 2)
    s3 : X.State
    s3 = record s2 { flags = mkflags (xreadReg (xregs s2) r11 ≡ᵇ xreadReg (xregs s2) rsp)
                                     (xreadReg (xregs s2) r11 <ᵇ xreadReg (xregs s2) rsp) (xreadReg (xregs s2) r11 X.W.<ˢ xreadReg (xregs s2) rsp)
                   ; pc = pc s2 + 1 }
    f3 : X.fetch cp (pc s3) ≡ just (ja-sym host-exhausted-symbol)
    f3 = trans (cong (X.fetch cp) (sa3 (pc s))) (code 3)
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-mov-rm {cp} {s} {r11} {m} {L} f0 (lim-read s dc st)
    st1 : X.step-not-halted cp s1 ≡ just s2
    st1 = step-lea {cp} {s1} {r11} {r11} {slots k} f1
    st2 : X.step-not-halted cp s2 ≡ just s3
    st2 = step-cmp-rr {cp} {s2} {r11} {rsp} f2
    go : ∀ bb → (X.Flags.cf (flags s3) ∨ X.Flags.zf (flags s3)) ≡ bb
       → PartRun cp s (length (stack-code k)) (L + slots k ≤ X.readReg (xregs s) rsp)
    go true be = inj₁ (4 , s4 , ex , kr-trans (C.keeps-r11-x86 s _ _ _) (C.keeps-r11-x86 s1 _ _ _) , sa4 (pc s) , le)
      where
        le : L + slots k ≤ X.readReg (xregs s) rsp
        le = be-≤ (xreadReg (xregs s2) r11) (xreadReg (xregs s2) rsp) be
        s4 : X.State
        s4 = record s3 { pc = pc s3 + 1 }
        st3 : X.step-not-halted cp s3 ≡ just s4
        st3 = step-ja-not {cp} {s3} f3 be
        ex : ∀ n → X.exec (4 + n) cp s ≡ X.exec n cp s4
        ex n = trans (exec-1 {cp} {3 + n} {s} {s1} halt-s st0 halt-s)
              (trans (exec-1 {cp} {2 + n} {s1} {s2} halt-s st1 halt-s)
              (trans (exec-1 {cp} {1 + n} {s2} {s3} halt-s st2 halt-s)
                     (exec-1 {cp} {n} {s3} {s4} halt-s st3 halt-s)))
    go false be = inj₂ (3 , s3 , ex3 , halt-s , ja-exh {cp} {s3} f3 be)
      where
        ex3 : X.exec 3 cp s ≡ just s3
        ex3 = trans (exec-1 {cp} {2} {s} {s1} halt-s st0 halt-s)
             (trans (exec-1 {cp} {1} {s1} {s2} halt-s st1 halt-s)
                    (exec-1 {cp} {0} {s2} {s3} halt-s st2 halt-s))

private
  -- past a block's first part, the rest of it
  drop-skip : ∀ {A : Set} (H T : Data.List.List A) n → drop (length H + n) (H ++ T) ≡ drop n T
  drop-skip []      T n = refl
  drop-skip (x ∷ H) T n = drop-skip H T n

private
  -- the skip NOT taken: the compare found the first word above the second
  nbe-> : ∀ a b → (a <ᵇ b) ∨ (a ≡ᵇ b) ≡ false → b < a
  nbe-> zero    zero    ()
  nbe-> zero    (suc b) ()
  nbe-> (suc a) zero    _ = s≤s z≤n
  nbe-> (suc a) (suc b) e = s≤s (nbe-> a b e)

  -- one instruction on
  nx : ∀ {q} p k → q ≡ p + k → q + 1 ≡ p + suc k
  nx {q} p k e = trans (cong (_+ 1) e) (trans (+-assoc p k 1) (cong (p +_) (+-comm k 1)))

  -- D491: what the limit's part leaves: a view whose limit may be lower (all else the
  -- same), the correspondence there, the halt flag kept, memory kept at and above the
  -- stack mark, and the stack's words above the limit
  LowerRun : HeapView → FlatState → Program → X.State → ℕ → Set₁
  LowerRun hv fs cp s k =
    Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv)
      -- (D833 option a) the frontier below the limit, kept: the view no longer says it
      × (C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv → C.FlatCorrespondence.HeapView.hfront hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv′)
      × (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
      × Σ ℕ (λ c → Σ X.State (λ s′ → (∀ n → X.exec (c + n) cp s ≡ X.exec n cp s′)
          × C.FlatCorrespondence.FlatCorr hv′ fs s′
          × (xhalted s′ ≡ xhalted s)
          × (∀ a → C.FlatCorrespondence.HeapView.lo hv ≤ a → X.State.memory s′ a ≡ X.State.memory s a)
          × (pc s′ ≡ pc s + 11)
          × (C.FlatCorrespondence.HeapView.hlim hv′ + slots k ≤ X.readReg (xregs s) rsp))))

  -- …or it reaches `once_exhausted`
  Exhausts : Program → X.State → Set
  Exhausts cp s = Σ ℕ (λ c → Σ X.State (λ s′ → (X.exec c cp s ≡ just s′) × xhalted s′ ≡ false × ExhAt cp s′))

-- D491: THE LIMIT'S PART: on when the stack fits above the limit; else the region must
-- hold the cells and the stack below `%rsp`, and the limit moves down to `%rsp − 8k`
lower-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : X.State) (h k : ℕ) (R : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → C.FlatCorrespondence.HeapView.hstarted hv ≡ true → xhalted s ≡ false
  → xreadReg (xregs s) rsp < X.W.modulus
  → CodeAt cp (pc s) (lower-code h k ++ R)
  → LowerRun hv fs cp s k ⊎ Exhausts cp s
lower-part {hv} {fs} cp s h k R dc st halt-s rsp<mod code = go (X.Flags.cf (flags s3) ∨ X.Flags.zf (flags s3)) refl
  where
    p = pc s
    L = C.FlatCorrespondence.HeapView.hlim hv
    hf = C.FlatCorrespondence.HeapView.hfront hv
    rsp0 = X.readReg (xregs s) rsp
    m = rip+sym alloc-record-symbol 0
    at : ∀ n {q} → q ≡ p + n → X.fetch cp q ≡ X.fetch (drop n (lower-code h k ++ R)) zero
    at n e = trans (cong (X.fetch cp) e) (code n)
    s1 : X.State
    s1 = record s { regs = xwriteReg (xregs s) r11 L ; pc = p + 1 }
    s2 : X.State
    s2 = record s1 { regs = xwriteReg (xregs s1) r11 (X.effectiveAddr s1 (base+disp r11 (slots k))) ; pc = pc s1 + 1 }
    s3 : X.State
    s3 = record s2 { flags = mkflags (xreadReg (xregs s2) r11 ≡ᵇ xreadReg (xregs s2) rsp)
                                     (xreadReg (xregs s2) r11 <ᵇ xreadReg (xregs s2) rsp) (xreadReg (xregs s2) r11 X.W.<ˢ xreadReg (xregs s2) rsp)
                   ; pc = pc s2 + 1 }
    e2 = nx p 1 refl
    e3 = nx p 2 e2
    e4 = nx p 3 e3
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-mov-rm {cp} {s} {r11} {m} {L} (at 0 (sym (+-identityʳ p))) (lim-read s dc st)
    st1 : X.step-not-halted cp s1 ≡ just s2
    st1 = step-lea {cp} {s1} {r11} {r11} {slots k} (at 1 refl)
    st2 : X.step-not-halted cp s2 ≡ just s3
    st2 = step-cmp-rr {cp} {s2} {r11} {rsp} (at 2 e2)
    kr3 : C.FlatCorrespondence.KeepsRoles s s3
    kr3 = kr-trans (C.keeps-r11-x86 s _ _ _) (C.keeps-r11-x86 s1 _ _ _)
    i = pc s3 + 1
    idx : ∀ n → n + i ≡ p + (4 + n)
    idx n = trans (cong (n +_) e4) (trans (+-comm n (p + 4)) (+-assoc p 4 n))
    go : ∀ bb → (X.Flags.cf (flags s3) ∨ X.Flags.zf (flags s3)) ≡ bb → LowerRun hv fs cp s k ⊎ Exhausts cp s
    -- the stack fits above the limit: on, past the slow path
    go true be = inj₁ (hv , refl , refl , ≤-refl , (λ x → x) , (λ _ → refl) , 5 , s5 , ex , C.FlatCorrespondence.keep-all dc kr5
                      , C.FlatCorrespondence.KeepsRoles.kr-halt kr5
                      , (λ a _ → cong (λ mm → mm a) (C.FlatCorrespondence.KeepsRoles.kr-mem kr5))
                      , nx p 10 (idx 6)
                      , be-≤ (xreadReg (xregs s2) r11) (xreadReg (xregs s2) rsp) be)
      where
        s4 : X.State
        s4 = record s3 { pc = 6 + i }
        s5 : X.State
        s5 = record s4 { pc = pc s4 + 1 }
        st3 : X.step-not-halted cp s3 ≡ just s4
        st3 = step-jbe2-taken {cp} {s3} (at 3 e3) be
                (find-local-2-past-lower {cp} {i} (at 4 e4) (at 5 (idx 1)) (at 6 (idx 2)) (at 7 (idx 3)) (at 8 (idx 4))
                                          (at 9 (idx 5)) (at 10 (idx 6)))
        st4 : X.step-not-halted cp s4 ≡ just s5
        st4 = step-local-2 {cp} {s4} (at 10 (idx 6))
        kr5 : C.FlatCorrespondence.KeepsRoles s s5
        kr5 = kr-trans (C.keeps-r11-x86 s _ _ _) (C.keeps-r11-x86 s1 _ _ _)
        ex : ∀ n → X.exec (5 + n) cp s ≡ X.exec n cp s5
        ex n = trans (exec-1 {cp} {4 + n} {s} {s1} halt-s st0 halt-s)
              (trans (exec-1 {cp} {3 + n} {s1} {s2} halt-s st1 halt-s)
              (trans (exec-1 {cp} {2 + n} {s2} {s3} halt-s st2 halt-s)
              (trans (exec-1 {cp} {1 + n} {s3} {s4} halt-s st3 halt-s)
                     (exec-1 {cp} {n} {s4} {s5} halt-s st4 halt-s))))
    -- it does not: the region, then the limit moves down
    go false be = fit (X.Flags.cf (flags s6) ∨ X.Flags.zf (flags s6)) refl
      where
        below : rsp0 < L + slots k
        below = nbe-> (xreadReg (xregs s2) r11) (xreadReg (xregs s2) rsp) be
        s4 : X.State
        s4 = record s3 { pc = pc s3 + 1 }
        st3 : X.step-not-halted cp s3 ≡ just s4
        st3 = step-jbe2-not {cp} {s3} (at 3 e3) be
        s5 : X.State
        s5 = record s4 { regs = xwriteReg (xregs s4) r11 (X.effectiveAddr s4 (base+disp r15 (slots (h + k)))) ; pc = pc s4 + 1 }
        st4 : X.step-not-halted cp s4 ≡ just s5
        st4 = step-lea {cp} {s4} {r11} {r15} {slots (h + k)} (at 4 e4)
        e5 = nx p 4 e4
        s6 : X.State
        s6 = record s5 { flags = mkflags (xreadReg (xregs s5) r11 ≡ᵇ xreadReg (xregs s5) rsp)
                                         (xreadReg (xregs s5) r11 <ᵇ xreadReg (xregs s5) rsp) (xreadReg (xregs s5) r11 X.W.<ˢ xreadReg (xregs s5) rsp)
                       ; pc = pc s5 + 1 }
        st5 : X.step-not-halted cp s5 ≡ just s6
        st5 = step-cmp-rr {cp} {s5} {r11} {rsp} (at 5 e5)
        e6 = nx p 5 e5
        fit : ∀ bb → (X.Flags.cf (flags s6) ∨ X.Flags.zf (flags s6)) ≡ bb → LowerRun hv fs cp s k ⊎ Exhausts cp s
        fit false be′ = inj₂ (6 , s6 , ex6 , halt-s , ja-exh {cp} {s6} (at 6 e6) be′)
          where
            ex6 : X.exec 6 cp s ≡ just s6
            ex6 = trans (exec-1 {cp} {5} {s} {s1} halt-s st0 halt-s)
                 (trans (exec-1 {cp} {4} {s1} {s2} halt-s st1 halt-s)
                 (trans (exec-1 {cp} {3} {s2} {s3} halt-s st2 halt-s)
                 (trans (exec-1 {cp} {2} {s3} {s4} halt-s st3 halt-s)
                 (trans (exec-1 {cp} {1} {s4} {s5} halt-s st4 halt-s)
                        (exec-1 {cp} {0} {s5} {s6} halt-s st5 halt-s)))))
        fit true be′ = inj₁ (hv′ , refl , sym st , L′≤L , (λ _ → fl) , (λ _ → refl) , 11 , s11 , ex , d11 , refl , mem11 , e11 , lim11)
          where
            lf : hf + slots (h + k) ≤ rsp0
            lf = subst (λ z → z + slots (h + k) ≤ rsp0) (C.FlatCorrespondence.FlatCorr.frontier-eq dc)
                       (be-≤ (xreadReg (xregs s5) r11) (xreadReg (xregs s5) rsp) be′)
            fit′ : hf + slots k ≤ rsp0
            fit′ = ≤-trans (+-monoʳ-≤ hf (Data.Nat.Properties.*-monoˡ-≤ slot-size (m≤n+m k h))) lf
            ks : slots k ≤ rsp0
            ks = ≤-trans (m≤n+m (slots k) hf) fit′
            L′ = rsp0 ∸ slots k
            L′≤L : L′ ≤ L
            L′≤L = Data.Nat.Properties.m≤n+o⇒m∸n≤o rsp0 (slots k)
                     (subst (rsp0 ≤_) (+-comm L (slots k)) (Data.Nat.Properties.<⇒≤ below))
            fl : hf ≤ L′
            fl = m+n≤o⇒m≤o∸n hf fit′
            hv′ = C.FlatCorrespondence.start-view hv L′
            s7 : X.State
            s7 = record s6 { pc = pc s6 + 1 }
            st6 : X.step-not-halted cp s6 ≡ just s7
            st6 = step-ja-not {cp} {s6} (at 6 e6) be′
            e7 = nx p 6 e6
            s8 : X.State
            s8 = record s7 { regs = xwriteReg (xregs s7) r11 (xreadReg (xregs s7) rsp) ; pc = pc s7 + 1 }
            st7 : X.step-not-halted cp s7 ≡ just s8
            st7 = step-mov-rr {cp} {s7} {r11} {rsp} (at 7 e7)
            e8 = nx p 7 e7
            Lw = xreadReg (xregs s8) r11 X.W.⊖ X.W.norm (slots k)
            s9 : X.State
            s9 = record s8 { regs = xwriteReg (xregs s8) r11 Lw ; flags = updateFlags Lw (xreadReg (xregs s8) r11) ; pc = pc s8 + 1 }
            st8 : X.step-not-halted cp s8 ≡ just s9
            st8 = step-sub-ri {cp} {s8} {r11} {slots k} (at 8 e8)
            e9 = nx p 8 e8
            s10 : X.State
            s10 = record s9 { memory = writeMem (memory s9) (X.effectiveAddr s9 m) (xreadReg (xregs s9) r11) ; pc = pc s9 + 1 }
            st9 : X.step-not-halted cp s9 ≡ just s10
            st9 = step-mov-mr {cp} {s9} {m} {r11} (at 9 e9)
            e10 = nx p 9 e9
            s11 : X.State
            s11 = record s10 { pc = pc s10 + 1 }
            st10 : X.step-not-halted cp s10 ≡ just s11
            st10 = step-local-2 {cp} {s10} (at 10 e10)
            e11 = nx p 10 e10
            Lw-eq : Lw ≡ L′
            Lw-eq = trans (X.WL.⊖-normʳ rsp0 (slots k) (≤-<-trans ks rsp<mod)) (X.WL.⊖≡∸ rsp0 (slots k) ks rsp<mod)
            ex : ∀ n → X.exec (11 + n) cp s ≡ X.exec n cp s11
            ex n = trans (exec-1 {cp} {10 + n} {s} {s1} halt-s st0 halt-s)
                  (trans (exec-1 {cp} {9 + n} {s1} {s2} halt-s st1 halt-s)
                  (trans (exec-1 {cp} {8 + n} {s2} {s3} halt-s st2 halt-s)
                  (trans (exec-1 {cp} {7 + n} {s3} {s4} halt-s st3 halt-s)
                  (trans (exec-1 {cp} {6 + n} {s4} {s5} halt-s st4 halt-s)
                  (trans (exec-1 {cp} {5 + n} {s5} {s6} halt-s st5 halt-s)
                  (trans (exec-1 {cp} {4 + n} {s6} {s7} halt-s st6 halt-s)
                  (trans (exec-1 {cp} {3 + n} {s7} {s8} halt-s st7 halt-s)
                  (trans (exec-1 {cp} {2 + n} {s8} {s9} halt-s st8 halt-s)
                  (trans (exec-1 {cp} {1 + n} {s9} {s10} halt-s st9 halt-s)
                         (exec-1 {cp} {n} {s10} {s11} halt-s st10 halt-s))))))))))
            d9 = C.FlatCorrespondence.keep-all (C.FlatCorrespondence.keep-all (C.FlatCorrespondence.keep-all
                    (C.FlatCorrespondence.keep-all dc kr3) (C.keeps-r11-x86 s3 _ _ _)) (C.keeps-r11-x86 s5 _ _ _))
                    (C.keeps-r11-x86 s8 _ _ _)
            sm : C.FlatCorrespondence.SetsMem s9 s10 X.heap-base L′
            sm = subst₂ (λ a v → C.FlatCorrespondence.SetsMem s9 s10 a v) (+-identityʳ X.heap-base) Lw-eq (C.sets-mem-x86 s9 _ _ _ _)
            d10 = C.FlatCorrespondence.sim-set-lim fs s9 s10 L′ d9 sm
            d11 : C.FlatCorrespondence.FlatCorr hv′ fs s11
            d11 = C.FlatCorrespondence.keep-all d10 (record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl })
            mem11 : ∀ a → C.FlatCorrespondence.HeapView.lo hv ≤ a → X.State.memory s11 a ≡ X.State.memory s a
            mem11 a le = trans (C.FlatCorrespondence.SetsMem.off-addr sm a
                                (λ e → Data.Nat.Properties.<-irrefl (sym e)
                                   (<-≤-trans (<-≤-trans (C.FlatCorrespondence.HeapView.base-front hv) (C.FlatCorrespondence.HeapView.front-lo hv)) le)))
                               (cong (λ mm → mm a) (C.FlatCorrespondence.KeepsRoles.kr-mem kr3))
            lim11 : L′ + slots k ≤ rsp0
            lim11 = Data.Nat.Properties.≤-reflexive (m∸n+n≡m ks)

-- a room check's landing: at a view that keeps the frontier, a state past the whole check whose memory agrees with
-- the start's at and above the stack mark (every room's run ends so, the zero room's at once)
pc-land : ∀ {hv : HeapView} prog fs s i → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just i
  → ∀ (hv′ : HeapView) (s′ : X.State)
  → C.FlatCorrespondence.FlatCorr hv′ fs s′
  → (∀ a → C.FlatCorrespondence.HeapView.lo hv ≤ a → X.State.memory s′ a ≡ X.State.memory s a)
  → pc s′ ≡ pc s + length (compile-abstract i)
  → (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
  → CompiledCorr hv′ prog (record fs { fpc = suc (fpc fs) }) s′
pc-land {hv} prog fs s i cc ft hv′ s′ d agr pce ca = record
    { dataCorr = record
        { gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq d ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq d ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq d
        ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq d ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq d ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq d ; head-eq = C.FlatCorrespondence.FlatCorr.head-eq d
        ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq d ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq d ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh d ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written d ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized d
        ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le d ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq d ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq d ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def d }
    ; pc-off = trans pce (trans (cong (_+ length (compile-abstract i)) po) (sym (blk-off-suc prog (fpc fs) i ft)))
    ; ret-eq = C.FlatCorrespondence.ret-agree-above (blk-off prog) (X.State.memory s) (X.State.memory s′)
                 (x86-64-link-claim s) (x86-64-link-claim s′) (flink fs) (stackMem (floc fs))
                 (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                 agr (λ a v le e → trans (agr a le) e) (C.FlatCorrespondence.FlatCorr.stack-eq dc) (ret-eq cc)
    ; code-eq = λ ℓ j f → trans (ca ℓ) (code-eq cc ℓ j f) }
  where
    dc = dataCorr cc ; po = pc-off cc

room-land : ∀ {hv : HeapView} prog fs s k → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just (instr-room k)
  → ∀ (hv′ : HeapView) (s′ : X.State)
  → C.FlatCorrespondence.FlatCorr hv′ fs s′
  → (∀ a → C.FlatCorrespondence.HeapView.lo hv ≤ a → X.State.memory s′ a ≡ X.State.memory s a)
  → pc s′ ≡ pc s + length (compile-abstract (instr-room k))
  → (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
  → CompiledCorr hv′ prog (flat-exec-instr (instr-room k) prog fs) s′
room-land prog fs s k = pc-land prog fs s (instr-room k)

-- (plan 0.159 C3) A ZERO ROOM: no code, the same view (a push region's checks between its boundaries; its stack may
-- be below the limit, so the general check's `hlim ≤ rsp` is not at hand, and a zero room does not need it)
zroom-step-x86 : ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s
  → fetch prog (fpc fs) ≡ just (instr-room r0)
  → Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
        × CompiledCorr hv prog (flat-exec-instr (instr-room r0) prog fs) s'))
zroom-step-x86 {hv} prog fs s cc ft =
  0 , s , refl , room-land prog fs s r0 cc ft hv s (dataCorr cc) (λ _ _ → refl) (sym (+-identityʳ (pc s))) (λ _ → refl)

-- (plan 0.159 C3) A PUSH REGION'S `l-room n`: its check passed, past it at the same view with the frontier plus its
-- words below the stack pointer; or the call of the host's `once_exhausted`
lroom-step-x86 : ∀ {hv : HeapView} prog fs s n → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-room n))
  → Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
        × CompiledCorr hv prog (flat-exec-instr (instr-list (l-room n)) prog fs) s'
        × (C.FlatCorrespondence.HeapView.hfront hv + slots n ≤ X.readReg (xregs s) rsp)))
    ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × ExhAt (compile-trace prog) s'))
lroom-step-x86 {hv} prog fs s n cc h ft = by (top-part cp s n rest dc halt-s code-at)
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    rest = compile-trace (drop (suc (fpc fs)) prog)
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : CodeAt cp (pc s) (top-room n ++ rest)
    code-at k = trans (cong (X.fetch cp) (cong (_+ k) po)) (fetch-block-nth prog (fpc fs) k (instr-list (l-room n)) ft)
    by : PartRun cp s 3 (C.FlatCorrespondence.HeapView.hfront hv + slots n ≤ xreadReg (xregs s) rsp) → _
    by (inj₂ r) = inj₂ r
    by (inj₁ (c , s′ , ex , kr , pc′ , le)) =
      inj₁ (c , s′ , trans (cong (λ q → X.exec q cp s) (sym (+-identityʳ c))) (ex 0)
           , pc-land prog fs s (instr-list (l-room n)) cc ft hv s′ (C.FlatCorrespondence.keep-all dc kr)
               (λ a _ → cong (λ mm → mm a) (C.FlatCorrespondence.KeepsRoles.kr-mem kr)) pc′ (λ _ → refl)
           , le)

-- ★ (the other tree walks W4) PAST A CHECKED PUSH'S CHECK (`push-part`): the keep's push (`keep-core`) of a register
-- holding the word's encoding, at the descended view — its room a whole word (`room-word`: the frontier and the stack
-- pointer at whole words)
PushedAt : HeapView → AbstractTrace → FlatState → X.State → X.State → AbstractInstr → ℕ → Set₁
PushedAt hv prog fs s s4 I c =
  Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
    × (C.FlatCorrespondence.HeapView.hlim hv′ ≡ C.FlatCorrespondence.HeapView.hlim hv)
    × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
    × (C.FlatCorrespondence.HeapView.hfront hv + slots 1 ≤ X.readReg (xregs s) rsp)
    × (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
    × Σ X.State (λ post → (∀ n → X.exec (suc c + n) (compile-trace prog) s ≡ X.exec n (compile-trace prog) post) × (X.State.pc post ≡ X.State.pc s4 + 1)
        × C.FlatCorrespondence.FlatCorr hv′ (flat-exec-instr I prog fs) post
        × C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post) (flink (flat-exec-instr I prog fs))
            (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr I prog fs))) (AllocState.marks (falloc (flat-exec-instr I prog fs)))
            (fret (flat-exec-instr I prog fs))))

cpush-tail : ∀ {hv : HeapView} prog fs (s s4 : X.State) (I : AbstractInstr) (x : Reg) (v : StoredValue FS) (c : ℕ)
  → CompiledCorr hv prog fs s → flink fs ≡ nothing
  → C.FlatCorrespondence.FlatCorr hv fs s4 → X.State.memory s4 ≡ X.State.memory s → xhalted s4 ≡ false
  → X.fetch (compile-trace prog) (X.State.pc s4) ≡ just (push (reg x))
  → X.readReg (xregs s4) x ≡ C.FlatCorrespondence.enc-sv hv v
  → X.readReg (xregs s4) rsp ≡ X.readReg (xregs s) rsp
  → C.FlatCorrespondence.HeapView.hfront hv < X.readReg (xregs s) rsp
  → Σ ℕ (λ k → X.readReg (xregs s) rsp ≡ k * slot-size)
  → (∀ n → X.exec (c + n) (compile-trace prog) s ≡ X.exec n (compile-trace prog) s4)
  → flat-exec-instr I prog fs ≡ push-word v fs
  → PushedAt hv prog fs s s4 I c
cpush-tail {hv} prog fs s s4 I x v c cc no-link dc4 meq halt4 fetch4 wv sp4 lt sl ex step-eq =
  go (keep-core prog fs s4 x v dc4 ret4 halt4 fetch4 wv lo' lo'≤lo front-lo' lo'≤rsp fits4)
  where
    dc = dataCorr cc
    cp = compile-trace prog
    L = X.readReg (xregs s) rsp
    L4 = X.readReg (xregs s4) rsp
    rw : C.FlatCorrespondence.HeapView.hfront hv + slot-size ≤ L
    rw = C.FlatCorrespondence.room-word hv lt sl
    rm4 : C.FlatCorrespondence.HeapView.hfront hv + slot-size ≤ L4
    rm4 = subst (C.FlatCorrespondence.HeapView.hfront hv + slot-size ≤_) (sym sp4) rw
    fits4 : slot-size ≤ L4
    fits4 = ≤-trans (m≤n+m slot-size (C.FlatCorrespondence.HeapView.hfront hv)) rm4
    lo' : ℕ
    lo' = C.FlatCorrespondence.HeapView.lo hv ⊓ (L4 ∸ slot-size)
    lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv
    lo'≤lo = m⊓n≤m (C.FlatCorrespondence.HeapView.lo hv) (L4 ∸ slot-size)
    lo'≤rsp : lo' ≤ L4 ∸ slot-size
    lo'≤rsp = m⊓n≤n (C.FlatCorrespondence.HeapView.lo hv) (L4 ∸ slot-size)
    front-lo' : C.FlatCorrespondence.Floor hv lo'
    front-lo' = C.FlatCorrespondence.mkFloor
      (⊓-glb (C.FlatCorrespondence.HeapView.front-lo hv) (m+n≤o⇒m≤o∸n (C.FlatCorrespondence.HeapView.hfront hv) rm4))
    hv′ = C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo'
    agr : ∀ a → C.FlatCorrespondence.HeapView.lo hv ≤ a → X.State.memory s4 a ≡ X.State.memory s a
    agr a _ = cong (λ mm → mm a) meq
    ret4 : C.FlatCorrespondence.RetAddrs (blk-off prog) (memory s4) (x86-64-link-claim s4) nothing
             (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
    ret4 = subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (memory s4) (x86-64-link-claim s4) z
                          (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                 no-link
             (C.FlatCorrespondence.ret-agree-above (blk-off prog) (X.State.memory s) (X.State.memory s4)
                (x86-64-link-claim s) (x86-64-link-claim s4) (flink fs) (stackMem (floc fs))
                (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                agr (λ a v′ le e → trans (agr a le) e) (C.FlatCorrespondence.FlatCorr.stack-eq dc) (ret-eq cc))
    go : Σ X.State (λ post → (∀ n → X.exec (1 + n) cp s4 ≡ X.exec n cp post) × (X.State.pc post ≡ X.State.pc s4 + 1)
           × C.FlatCorrespondence.FlatCorr hv′ (push-word v fs) post
           × C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post) nothing
               (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs))
       → PushedAt hv prog fs s s4 I c
    go (post , ex1 , pce , dp , rp) =
      hv′ , refl , refl , refl
      , subst (λ d → C.FlatCorrespondence.HeapView.hfront hv + d ≤ L) (sym (+-identityʳ slot-size)) rw
      , (λ _ → refl)
      , post
      , (λ n → trans (cong (λ q → X.exec q cp s) (sym (+-suc c n))) (trans (ex (1 + n)) (ex1 n)))
      , pce
      , subst (λ z → C.FlatCorrespondence.FlatCorr hv′ z post) (sym step-eq) dp
      , subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post) (flink z)
                       (C.FlatCorrespondence.frames-of (falloc z)) (AllocState.marks (falloc z)) (fret z))
              (sym step-eq)
              (subst (λ lk → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post) lk
                               (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs))
                     (sym no-link) rp)

-- …a block's correspondence where the step landed
land-at : ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s → ∀ (hv′ : HeapView) fs′ (post : X.State)
  → C.FlatCorrespondence.FlatCorr hv′ fs′ post → X.State.pc post ≡ blk-off prog (fpc fs′)
  → C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory post) (x86-64-link-claim post) (flink fs′)
      (C.FlatCorrespondence.frames-of (falloc fs′)) (AllocState.marks (falloc fs′)) (fret fs′)
  → (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
  → CompiledCorr hv′ prog fs′ post
land-at prog fs s cc hv′ fs′ post d pce r ca =
  record { dataCorr = d ; pc-off = pce ; ret-eq = r ; code-eq = λ ℓ j f → trans (ca ℓ) (code-eq cc ℓ j f) }

private
  at3 : ∀ p j → j + (((p + 1) + 1) + 1) ≡ p + (3 + j)
  at3 zero    j = +-comm j 3
  at3 (suc p) j = trans (+-suc j (((p + 1) + 1) + 1)) (cong suc (at3 p j))
  at3′ : ∀ p n → (((p + 1) + 1) + 1) + n ≡ p + (3 + n)
  at3′ zero    n = refl
  at3′ (suc p) n = cong suc (at3′ p n)

-- ★ (the other tree walks W4) A CHECKED PUSH (`c-push r` ↔ `push-room ; pushq r`): the check (`push-part`), then the
-- push past it (`cpush-tail`); or the call of `once_exhausted`
cpush-step-x86 : ∀ {hv : HeapView} prog fs s r → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push r))
  → C.FlatCorrespondence.RegsReal → AbstractExec.reg-rd {FS} (floc fs) r ≡ true
  → Σ ℕ (λ k → X.readReg (xregs s) rsp ≡ k * slot-size)
  → flink fs ≡ nothing
  → Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≡ C.FlatCorrespondence.HeapView.hlim hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hfront hv + slots 1 ≤ X.readReg (xregs s) rsp)
      × Σ ℕ (λ c → Σ X.State (λ s' → (X.exec (suc c) (compile-trace prog) s ≡ just s')
                × CompiledCorr hv′ prog (flat-exec-instr (instr-ctrl (c-push r)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × ExhAt (compile-trace prog) s'))
cpush-step-x86 {hv} prog fs s r cc h ft rr er sl no-link = by (push-part cp s rest dc halt-s code-at)
  where
    I = instr-ctrl (c-push r)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    rest = push (reg (reg-for r)) ∷ compile-trace (drop (suc (fpc fs)) prog)
    v = readReg (regs (floc fs)) r
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : CodeAt cp (pc s) (push-room ++ rest)
    code-at k = trans (cong (X.fetch cp) (cong (_+ k) po)) (fetch-block-nth prog (fpc fs) k I ft)
    step-eq : flat-exec-instr I prog fs ≡ push-word v fs
    step-eq = cong (λ b → push-if (just false) (ifRd b (just v)) fs) er
    by : PushRoom cp s (C.FlatCorrespondence.HeapView.hfront hv < X.readReg (xregs s) rsp) → _
    by (inj₂ x) = inj₂ x
    by (inj₁ (F , ex , lt)) = fin (cpush-tail prog fs s s4 I (reg-for r) v 2 cc no-link dc4 refl halt-s (code-at 2)
                                     (reg-at dc r {C.FlatCorrespondence.reg-rd-valid rr (floc fs) r er}) refl lt sl ex step-eq)
      where
        s4 = record s { flags = F ; pc = pc s + 2 }
        dc4 : C.FlatCorrespondence.FlatCorr hv fs s4
        dc4 = C.FlatCorrespondence.keep-all dc (record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl })
        fin : PushedAt hv prog fs s s4 I 2 → _
        fin (hv′ , hf , hl , hs , rm , ca , post , ex′ , pce , d , rt) =
          inj₁ (hv′ , hf , hl , hs , rm , 2 , post , trans (cong (λ q → X.exec q cp s) (sym (+-identityʳ 3))) (ex′ 0)
               , land-at prog fs s cc hv′ (flat-exec-instr I prog fs) post d
                   (trans pce (trans (+-assoc (pc s) 2 1) (trans (cong (_+ 3) po)
                     (trans (sym (blk-off-suc prog (fpc fs) I ft)) (cong (λ z → blk-off prog (fpc z)) (sym step-eq))))))
                   rt ca)

-- ★ (the other tree walks W4) A CELL'S PUSH (`c-push-at r k` ↔ `movq k(r), %r11 ; testq ; je 3f ; push-room ;
-- pushq %r11 ; 3:`): a null skipped — the jump over the checked push to `3:`
cpush-at-null-x86 : ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push-at r k))
  → CompiledCorrespondence.opndM s (ro-at r k) ≡ just 0
  → flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs ≡ record fs { fpc = suc (fpc fs) }
  → Σ ℕ (λ c → Σ X.State (λ s' → (X.exec (suc c) (compile-trace prog) s ≡ just s')
        × CompiledCorr hv prog (flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs) s'))
cpush-at-null-x86 {hv} prog fs s r k cc h ft om step-eq =
  3 , s4 , ex
  , subst (λ z → CompiledCorr hv prog z s4) (sym step-eq)
      (pc-land prog fs s I cc ft hv s4 (C.FlatCorrespondence.keep-all dc (C.keeps-r11-x86 s 0 F2 pc4))
         (λ a _ → refl) (trans (cong (_+ 1) (at3 (pc s) 3)) (+-assoc (pc s) 6 1)) (λ _ → refl))
  where
    I = instr-ctrl (c-push-at r k)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : ∀ n → X.fetch cp (pc s + n) ≡ X.fetch (drop n (compile-abstract I ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    code-at n = trans (cong (X.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n I ft)
    i3 = ((pc s + 1) + 1) + 1
    s1 = record s { regs = xwriteReg (xregs s) r11 0 ; pc = pc s + 1 }
    F2 = mkflags (0 ≡ᵇ 0) false false
    s2 = record s1 { flags = F2 ; pc = pc s1 + 1 }
    s3 = record s2 { pc = 3 + i3 }
    pc4 = pc s3 + 1
    s4 = record s3 { pc = pc4 }
    f0 : X.fetch cp (pc s) ≡ just (mov (reg r11) (place-of (p-at r k)))
    f0 = trans (cong (X.fetch cp) (sym (+-identityʳ (pc s)))) (code-at 0)
    f1 : X.fetch cp (pc s1) ≡ just (test (reg r11) (reg r11))
    f1 = code-at 1
    f2 : X.fetch cp (pc s2) ≡ just je-fwd3
    f2 = trans (cong (X.fetch cp) (room-a2 (pc s))) (code-at 2)
    fj : ∀ j → X.fetch cp (j + i3) ≡ X.fetch (drop (3 + j) (compile-abstract I ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    fj j = trans (cong (X.fetch cp) (at3 (pc s) j)) (code-at (3 + j))
    tgt : X.find-local-3 cp (pc s2 + 1) ≡ just (3 + i3)
    tgt = find-local-3-past-push {cp} {i3}
            (trans (cong (X.fetch cp) (sym (+-identityˡ i3))) (fj 0)) (fj 1) (fj 2) (fj 3)
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-mov-rm {cp} {s} {r11} f0 (trans (opnd-read s (ro-at r k)) om)
    st1 : X.step-not-halted cp s1 ≡ just s2
    st1 = step-test-rr {cp} {s1} {r11} f1
    st2 : X.step-not-halted cp s2 ≡ just s3
    st2 = step-je3-taken {cp} {s2} f2 refl tgt
    st3 : X.step-not-halted cp s3 ≡ just s4
    st3 = step-local-3 {cp} {s3} (fj 3)
    ex : X.exec 4 cp s ≡ just s4
    ex = trans (exec-1 {cp} {3} {s} {s1} halt-s st0 halt-s)
        (trans (exec-1 {cp} {2} {s1} {s2} halt-s st1 halt-s)
        (trans (exec-1 {cp} {1} {s2} {s3} halt-s st2 halt-s)
               (exec-1 {cp} {0} {s3} {s4} halt-s st3 halt-s)))

-- …a word pushed: the load and its test (not 0), then the checked push of `%r11` (`push-part`, `cpush-tail`) and `3:`
cpush-at-word-x86 : ∀ {hv : HeapView} prog fs s r k v → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push-at r k))
  → CompiledCorrespondence.opndM s (ro-at r k) ≡ just (C.FlatCorrespondence.enc-sv hv v)
  → (C.FlatCorrespondence.enc-sv hv v ≡ᵇ 0) ≡ false
  → flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs ≡ push-word v fs
  → Σ ℕ (λ k → X.readReg (xregs s) rsp ≡ k * slot-size)
  → flink fs ≡ nothing
  → Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≡ C.FlatCorrespondence.HeapView.hlim hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hfront hv + slots 1 ≤ X.readReg (xregs s) rsp)
      × Σ ℕ (λ c → Σ X.State (λ s' → (X.exec (suc c) (compile-trace prog) s ≡ just s')
                × CompiledCorr hv′ prog (flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × ExhAt (compile-trace prog) s'))
cpush-at-word-x86 {hv} prog fs s r k v cc h ft om nz step-eq sl no-link = by (push-part cp s3 R dc3 halt-s code3)
  where
    I = instr-ctrl (c-push-at r k)
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    w = C.FlatCorrespondence.enc-sv hv v
    R = push (reg r11) ∷ local-3 ∷ compile-trace (drop (suc (fpc fs)) prog)
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : ∀ n → X.fetch cp (pc s + n) ≡ X.fetch (drop n (compile-abstract I ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    code-at n = trans (cong (X.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n I ft)
    s1 = record s { regs = xwriteReg (xregs s) r11 w ; pc = pc s + 1 }
    F2 = mkflags (w ≡ᵇ 0) false false
    s2 = record s1 { flags = F2 ; pc = pc s1 + 1 }
    s3 = record s2 { pc = pc s2 + 1 }
    dc3 : C.FlatCorrespondence.FlatCorr hv fs s3
    dc3 = C.FlatCorrespondence.keep-all dc (C.keeps-r11-x86 s w F2 (pc s2 + 1))
    code3 : CodeAt cp (pc s3) (push-room ++ R)
    code3 n = trans (cong (X.fetch cp) (at3′ (pc s) n)) (code-at (3 + n))
    f0 : X.fetch cp (pc s) ≡ just (mov (reg r11) (place-of (p-at r k)))
    f0 = trans (cong (X.fetch cp) (sym (+-identityʳ (pc s)))) (code-at 0)
    f1 : X.fetch cp (pc s1) ≡ just (test (reg r11) (reg r11))
    f1 = code-at 1
    f2 : X.fetch cp (pc s2) ≡ just je-fwd3
    f2 = trans (cong (X.fetch cp) (room-a2 (pc s))) (code-at 2)
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-mov-rm {cp} {s} {r11} f0 (trans (opnd-read s (ro-at r k)) om)
    st1 : X.step-not-halted cp s1 ≡ just s2
    st1 = step-test-rr {cp} {s1} {r11} f1
    st2 : X.step-not-halted cp s2 ≡ just s3
    st2 = step-je3-not {cp} {s2} f2 nz
    ex3 : ∀ n → X.exec (3 + n) cp s ≡ X.exec n cp s3
    ex3 n = trans (exec-1 {cp} {2 + n} {s} {s1} halt-s st0 halt-s)
           (trans (exec-1 {cp} {1 + n} {s1} {s2} halt-s st1 halt-s)
                  (exec-1 {cp} {n} {s2} {s3} halt-s st2 halt-s))
    by : PushRoom cp s3 (C.FlatCorrespondence.HeapView.hfront hv < X.readReg (xregs s3) rsp) → _
    by (inj₂ (c , s′ , e , hs′ , f′)) = inj₂ (3 + c , s′ , trans (ex3 c) e , hs′ , f′)
    by (inj₁ (F , ex , lt)) = fin (cpush-tail prog fs s s4 I r11 v 5 cc no-link dc4 refl halt-s (code3 2) refl refl lt sl
                                     (λ n → trans (ex3 (2 + n)) (ex n)) step-eq)
      where
        s4 = record s3 { flags = F ; pc = pc s3 + 2 }
        dc4 : C.FlatCorrespondence.FlatCorr hv fs s4
        dc4 = C.FlatCorrespondence.keep-all dc3 (record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl })
        fin : PushedAt hv prog fs s s4 I 5 → _
        fin (hv′ , hf , hl , hs , rm , ca , post , ex′ , pce , d , rt) =
          inj₁ (hv′ , hf , hl , hs , rm , 6 , post′
               , trans (cong (λ q → X.exec q cp s) (sym (+-comm 6 1))) (trans (ex′ 1) (exec-1 {cp} {0} {post} {post′} hp st-l3 hp))
               , land-at prog fs s cc hv′ (flat-exec-instr I prog fs) post′
                   (C.FlatCorrespondence.keep-all d (record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl }))
                   (trans (cong (_+ 1) (trans pce (trans (+-assoc (pc s3) 2 1) (at3′ (pc s) 3))))
                     (trans (+-assoc (pc s) 6 1) (trans (cong (_+ 7) po)
                       (trans (sym (blk-off-suc prog (fpc fs) I ft)) (cong (λ z → blk-off prog (fpc z)) (sym step-eq))))))
                   rt ca)
          where
            post′ = record post { pc = X.State.pc post + 1 }
            hp : xhalted post ≡ false
            hp = trans (C.FlatCorrespondence.FlatCorr.halt-eq d) (trans (cong (λ z → halted (floc z)) step-eq) h)
            f8 : X.fetch cp (X.State.pc post) ≡ just local-3
            f8 = trans (cong (X.fetch cp) (trans pce (+-assoc (pc s3) 2 1))) (code3 3)
            st-l3 : X.step-not-halted cp post ≡ just post′
            st-l3 = step-local-3 {cp} {post} f8

-- D491: THE CHECK, with the moving limit. A check without stack words is the cells'
-- part alone, at the same view; with them, the region's part, the limit's (which may
-- lower it) and the cells' part against the limit as it then is.
room-step-x86 : ∀ {hv : HeapView} prog fs s k → CompiledCorr hv prog fs s
  → C.FlatCorrespondence.HeapView.hstarted hv ≡ true
  → C.FlatCorrespondence.HeapView.hlim hv ≤ X.readReg (xregs s) rsp
  → C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-room k)
  → xreadReg (xregs s) rsp < X.W.modulus
  → Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv)
      × Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
                × CompiledCorr hv′ prog (flat-exec-instr (instr-room k) prog fs) s'
                × (C.FlatCorrespondence.HeapView.hfront hv′ + slots (Room.room-h k) ≤ C.FlatCorrespondence.HeapView.hlim hv′)
                × (C.FlatCorrespondence.HeapView.hlim hv′ + slots (Room.room-s k) ≤ X.readReg (xregs s) rsp))))
    ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × ExhAt (compile-trace prog) s'))
room-step-x86 {hv} prog fs s k cc st ls fl h ft rsp<mod = by-s (Room.room-s k) refl
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    i = instr-room k
    hh = Room.room-h k
    rest = compile-trace (drop (suc (fpc fs)) prog)
    H = heap-code hh
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fs₁ = flat-exec-instr i prog fs
    code-at : CodeAt cp (pc s) (compile-abstract i ++ rest)
    code-at n = trans (cong (X.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n i ft)
    Res : Set₁
    Res = Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv)
      × Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c cp s ≡ just s')
                × CompiledCorr hv′ prog fs₁ s'
                × (C.FlatCorrespondence.HeapView.hfront hv′ + slots hh ≤ C.FlatCorrespondence.HeapView.hlim hv′)
                × (C.FlatCorrespondence.HeapView.hlim hv′ + slots (Room.room-s k) ≤ X.readReg (xregs s) rsp))))
      ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c cp s ≡ just s') × xhalted s' ≡ false
                × ExhAt cp s'))
    -- the landing: at a view `hv′` that keeps the frontier, a state past the whole
    -- check whose memory agrees with the start's at and above the stack mark
    land : ∀ (hv′ : HeapView) (s′ : X.State)
         → C.FlatCorrespondence.FlatCorr hv′ fs s′
         → (∀ a → C.FlatCorrespondence.HeapView.lo hv ≤ a → X.State.memory s′ a ≡ X.State.memory s a)
         → pc s′ ≡ pc s + length (compile-abstract i)
         → (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
         → CompiledCorr hv′ prog fs₁ s′
    land = room-land prog fs s k cc ft
    by-s : ∀ q → Room.room-s k ≡ q → Res
    -- no stack words: the cells' part, at the same view
    by-s zero e = by-h (heap-part cp s hh rest dc st fl halt-s code-h)
      where
        code-h : CodeAt cp (pc s) (H ++ rest)
        code-h n = trans (code-at n) (cong (λ q → X.fetch (drop n (room-code hh q ++ rest)) zero) e)
        by-h : PartRun cp s (length H) (C.FlatCorrespondence.HeapView.hfront hv + slots hh ≤ C.FlatCorrespondence.HeapView.hlim hv) → Res
        by-h (inj₂ r) = inj₂ r
        by-h (inj₁ (c₁ , s₁ , ex₁ , kr₁ , pc₁ , lh)) =
          inj₁ (hv , refl , refl , ≤-refl , c₁ , s₁
               , trans (cong (λ q → X.exec q cp s) (sym (+-identityʳ c₁))) (ex₁ 0)
               , land hv s₁ (C.FlatCorrespondence.keep-all dc kr₁)
                   (λ a _ → cong (λ mm → mm a) (C.FlatCorrespondence.KeepsRoles.kr-mem kr₁))
                   (trans pc₁ (cong (λ q → pc s + length (room-code hh q)) (sym e))) (λ _ → refl)
               , lh
               , subst (λ q → C.FlatCorrespondence.HeapView.hlim hv + slots q ≤ X.readReg (xregs s) rsp) (sym e)
                   (subst (_≤ X.readReg (xregs s) rsp) (sym (+-identityʳ _)) ls))
    -- stack words: the limit (which may check the region and lower it), then the cells
    by-s (suc q) e = by-w (lower-part cp s hh (suc q) (H ++ rest) dc st halt-s rsp<mod code-w)
      where
        W = lower-code hh (suc q)
        code-w : CodeAt cp (pc s) (W ++ (H ++ rest))
        code-w n = trans (code-at n) (cong (λ xs → X.fetch (drop n xs) zero)
                     (trans (cong (λ r → room-code hh r ++ rest) e) (++-assoc W H rest)))
        by-w : LowerRun hv fs cp s (suc q) ⊎ Exhausts cp s → Res
        by-w (inj₂ r) = inj₂ r
        by-w (inj₁ (hv′ , hf , hs , ll , fl′ , ca₂ , c₂ , s₂ , ex₂ , d₂ , halt₂ , mem₂ , pc₂ , lim₂)) =
          by-h (heap-part cp s₂ hh rest d₂ (trans hs st) (fl′ fl) halt₂′ code-h)
          where
            halt₂′ : xhalted s₂ ≡ false
            halt₂′ = trans halt₂ halt-s
            code-h : CodeAt cp (pc s₂) (H ++ rest)
            code-h n = trans (cong (X.fetch cp) (trans (cong (_+ n) pc₂) (+-assoc (pc s) 11 n)))
                             (trans (code-w (11 + n)) (cong (λ xs → X.fetch xs zero) (drop-skip W (H ++ rest) n)))
            by-h : PartRun cp s₂ (length H) (C.FlatCorrespondence.HeapView.hfront hv′ + slots hh ≤ C.FlatCorrespondence.HeapView.hlim hv′) → Res
            by-h (inj₂ (c , s′ , ex , hs′ , f′)) = inj₂ (c₂ + c , s′ , trans (ex₂ c) ex , hs′ , f′)
            by-h (inj₁ (c₃ , s₃ , ex₃ , kr₃ , pc₃ , lh)) =
              inj₁ (hv′ , hf , hs , ll , c₂ + c₃ , s₃
                   , trans (ex₂ c₃) (trans (cong (λ x → X.exec x cp s₂) (sym (+-identityʳ c₃))) (ex₃ 0))
                   , land hv′ s₃ (C.FlatCorrespondence.keep-all d₂ kr₃)
                       (λ a le → trans (cong (λ mm → mm a) (C.FlatCorrespondence.KeepsRoles.kr-mem kr₃)) (mem₂ a le))
                       pcE ca₂
                   , lh
                   , subst (λ x → C.FlatCorrespondence.HeapView.hlim hv′ + slots x ≤ X.readReg (xregs s) rsp) (sym e) lim₂)
              where
                pcE : pc s₃ ≡ pc s + length (compile-abstract i)
                pcE = trans pc₃ (trans (cong (_+ length H) pc₂)
                        (trans (+-assoc (pc s) 11 (length H)) (cong (λ r → pc s + length (room-code hh r)) (sym e))))

------------------------------------------------------------------------
-- Plan 0.107, D488: THE START ↔ the room check for `main`'s frame and the stack
-- it reserves (the check's own four instructions at `rsv + b`),
-- `sub $8b, %rsp` (the outermost frame, as a body marker reserves its own:
-- `sim-thunk`), then the stack limit: `r11 := rsp ; r11 −= 8B ; record[0] :=
-- r11` (`sim-set-lim`). Nothing is owed at the start, so the return rows are
-- empty on both sides.
------------------------------------------------------------------------
private
  t≢f : true ≡ false → Data.Empty.⊥
  t≢f ()
  st-a6 : ∀ p → (p + 5) + 1 ≡ p + 6
  st-a6 p = +-assoc p 5 1
  st-a7 : ∀ p → (p + 6) + 1 ≡ p + 7
  st-a7 p = +-assoc p 6 1
  st-a8 : ∀ p → (p + 7) + 1 ≡ p + 8
  st-a8 p = +-assoc p 7 1
  st-a9 : ∀ p → (p + 8) + 1 ≡ p + 9
  st-a9 p = +-assoc p 8 1

start-step-x86 : ∀ {hv : HeapView} prog fs s b rsv → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-start b rsv))
  → xreadReg (xregs s) rsp < X.W.modulus
  → C.FlatCorrespondence.HeapView.hfront hv ≡ X.heap-front
  → fret fs ≡ []
  → C.FlatCorrespondence.HeapView.hstarted hv ≡ false
  → C.FlatCorrespondence.HeapView.lo hv ≡ X.readReg (xregs s) rsp
  → Σ ℕ (λ c → Σ X.State (λ s' → (X.exec (suc c) (compile-trace prog) s ≡ just s')
                × Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ true)
                    × (C.FlatCorrespondence.HeapView.hfront hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv′)
                    × (C.FlatCorrespondence.HeapView.hlim hv′ + slots rsv ≤ X.readReg (xregs s') rsp)
                    × CompiledCorr hv′ prog (flat-exec-instr (instr-ctrl (c-start b rsv)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × ExhAt (compile-trace prog) s'))
start-step-x86 {hv} prog fs s b rsv cc h ft rsp<mod _ nf nst lo-eq = go (X.Flags.cf (flags s2) ∨ X.Flags.zf (flags s2)) refl
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    i = instr-ctrl (c-start b rsv)
    B = rsv
    k = B + b
    p = pc s
    halt-s : xhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    at : ∀ n q → q ≡ pc s + n
       → X.fetch cp q ≡ X.fetch (drop n (compile-abstract i ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    at n q eq = trans (cong (X.fetch cp) (trans eq (cong (_+ n) po))) (fetch-block-nth prog (fpc fs) n i ft)
    f0 : X.fetch cp (pc s) ≡ just (lea r11 (base+disp r15 (slots k)))
    f0 = trans (cong (X.fetch cp) po) (fetch-block-head prog (fpc fs) i ft)
    s1 : X.State
    s1 = record s { regs = xwriteReg (xregs s) r11 (X.effectiveAddr s (base+disp r15 (slots k))) ; pc = pc s + 1 }
    f1 : X.fetch cp (pc s1) ≡ just (cmp (reg r11) (reg rsp))
    f1 = at 1 (pc s + 1) refl
    s2 : X.State
    s2 = record s1 { flags = mkflags (xreadReg (xregs s1) r11 ≡ᵇ xreadReg (xregs s1) rsp)
                                     (xreadReg (xregs s1) r11 <ᵇ xreadReg (xregs s1) rsp) (xreadReg (xregs s1) r11 X.W.<ˢ xreadReg (xregs s1) rsp)
                   ; pc = pc s1 + 1 }
    f2 : X.fetch cp (pc s2) ≡ just (ja-sym host-exhausted-symbol)
    f2 = at 2 (pc s2) (room-a2 (pc s))
    st0 : X.step-not-halted cp s ≡ just s1
    st0 = step-lea {cp} {s} {r11} {r15} {slots k} f0
    st1 : X.step-not-halted cp s1 ≡ just s2
    st1 = step-cmp-rr {cp} {s1} {r11} {rsp} f1
    go : ∀ bb → (X.Flags.cf (flags s2) ∨ X.Flags.zf (flags s2)) ≡ bb
       → Σ ℕ (λ c → Σ X.State (λ s' → (X.exec (suc c) cp s ≡ just s')
                × Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ true)
                    × (C.FlatCorrespondence.HeapView.hfront hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv′)
                    × (C.FlatCorrespondence.HeapView.hlim hv′ + slots rsv ≤ X.readReg (xregs s') rsp)
                    × CompiledCorr hv′ prog (flat-exec-instr i prog fs) s')))
         ⊎ Σ ℕ (λ c → Σ X.State (λ s' → (X.exec c cp s ≡ just s')
                × xhalted s' ≡ false
                × ExhAt cp s'))
    go true be = inj₁ (6 , s7 , exec7 , C.FlatCorrespondence.start-view dv L , refl , fl , lim8
                      , record { dataCorr = d7 ; pc-off = pco ; ret-eq = retPost ; code-eq = code-eq cc })
      where
        rsp0 = xreadReg (xregs s) rsp
        hf = C.FlatCorrespondence.HeapView.hfront hv
        -- THE CHECK: `frontier + 8(B + b) ≤ %rsp`
        le : hf + slots k ≤ rsp0
        le = subst (λ z → z + slots k ≤ rsp0) (C.FlatCorrespondence.FlatCorr.frontier-eq dc)
                   (be-≤ (xreadReg (xregs s1) r11) (xreadReg (xregs s1) rsp) be)
        kb : slots b ≤ slots k
        kb = subst (slots b ≤_) (sym (*-distribʳ-+ slot-size B b)) (m≤n+m (slots b) (slots B))
        hb : hf + slots b ≤ rsp0
        hb = ≤-trans (+-monoʳ-≤ hf kb) le
        fits : slots b ≤ rsp0
        fits = ≤-trans (m≤n+m (slots b) hf) hb
        front-rsp : hf ≤ rsp0 ∸ slots b
        front-rsp = m+n≤o⇒m≤o∸n hf hb
        lo′ : ℕ
        lo′ = C.FlatCorrespondence.HeapView.lo hv ⊓ (rsp0 ∸ slots b)
        lo′≤lo : lo′ ≤ C.FlatCorrespondence.HeapView.lo hv
        lo′≤lo = m⊓n≤m (C.FlatCorrespondence.HeapView.lo hv) (rsp0 ∸ slots b)
        lo′≤rsp : lo′ ≤ rsp0 ∸ slots b
        lo′≤rsp = m⊓n≤n (C.FlatCorrespondence.HeapView.lo hv) (rsp0 ∸ slots b)
        front-lo′ : C.FlatCorrespondence.Floor hv lo′
        front-lo′ = C.FlatCorrespondence.mkFloor (⊓-glb (C.FlatCorrespondence.HeapView.front-lo hv) front-rsp)
        dv = C.FlatCorrespondence.descend-view hv lo′ lo′≤lo front-lo′
        -- THE LIMIT IS `%rsp − 8b − 8B`, no borrow: the check put the frontier and the
        -- reserved stack below the frame
        a1 : hf + slots B + slots b ≤ rsp0
        a1 = subst (_≤ rsp0) (trans (cong (hf +_) (*-distribʳ-+ slot-size B b)) (sym (+-assoc hf (slots B) (slots b)))) le
        a2 : hf + slots B ≤ rsp0 ∸ slots b
        a2 = m+n≤o⇒m≤o∸n (hf + slots B) a1
        a3 : slots B ≤ rsp0 ∸ slots b
        a3 = ≤-trans (m≤n+m (slots B) hf) a2
        Lℕ = (rsp0 ∸ slots b) ∸ slots B
        sb<m : rsp0 ∸ slots b < X.W.modulus
        sb<m = ≤-<-trans (m∸n≤m rsp0 (slots b)) rsp<mod
        L₀ = (rsp0 ∸ slots b) X.W.⊖ X.W.norm (slots B)
        L-eq : L₀ ≡ Lℕ
        L-eq = trans (X.WL.⊖-normʳ (rsp0 ∸ slots b) (slots B) (≤-<-trans a3 sb<m))
                     (X.WL.⊖≡∸ (rsp0 ∸ slots b) (slots B) a3 sb<m)
        fl : hf ≤ L₀
        fl = subst (hf ≤_) (sym L-eq) (m+n≤o⇒m≤o∸n hf a2)
        ll : L₀ ≤ lo′
        ll = subst (_≤ lo′) (sym L-eq)
               (⊓-glb (subst (Lℕ ≤_) (sym lo-eq) (≤-trans (m∸n≤m (rsp0 ∸ slots b) (slots B)) (m∸n≤m rsp0 (slots b))))
                      (m∸n≤m (rsp0 ∸ slots b) (slots B)))
        -- D490: the limit is `B` words below the frame's base
        lim8 : L₀ + slots B ≤ rsp0 ∸ slots b
        lim8 = subst (λ z → z + slots B ≤ rsp0 ∸ slots b) (sym L-eq) (Data.Nat.Properties.≤-reflexive (m∸n+n≡m a3))
        -- the check passed: on past the jump
        s3 : X.State
        s3 = record s2 { pc = pc s2 + 1 }
        st2 : X.step-not-halted cp s2 ≡ just s3
        st2 = step-ja-not {cp} {s2} f2 be
        d3 = C.FlatCorrespondence.keep-all dc (C.keeps-r11-x86 s _ _ _)
        -- THE FRAME
        e4 : pc s3 + 1 ≡ p + 4
        e4 = trans (cong (_+ 1) (room-a3 p)) (+-assoc p 3 1)
        f3 : X.fetch cp (pc s3) ≡ just (sub (reg rsp) (imm (slots b)))
        f3 = at 3 (pc s3) (room-a3 p)
        in-range : slots b < X.W.modulus
        in-range = ≤-<-trans fits rsp<mod
        borrow-free : rsp0 X.W.⊖ X.W.norm (slots b) ≡ rsp0 ∸ slots b
        borrow-free = trans (X.WL.⊖-normʳ rsp0 (slots b) in-range) (X.WL.⊖≡∸ rsp0 (slots b) fits rsp<mod)
        s4 : X.State
        s4 = record s3 { regs = xwriteReg (xregs s3) rsp (rsp0 ∸ slots b)
                       ; flags = updateFlags (rsp0 ∸ slots b) rsp0 ; pc = pc s3 + 1 }
        st3 : X.step-not-halted cp s3 ≡ just s4
        st3 = subst (λ w → X.step-not-halted cp s3
                           ≡ just (record s3 { regs = xwriteReg (xregs s3) rsp w
                                             ; flags = updateFlags w rsp0 ; pc = pc s3 + 1 }))
                    borrow-free (step-sub-ri {cp} {s3} {rsp} {slots b} f3)
        fs₁ = flat-exec-instr i prog fs
        d4 : C.FlatCorrespondence.FlatCorr dv fs₁ s4
        d4 = C.FlatCorrespondence.sim-thunk b fs s3 s4 d3 lo′ lo′≤lo front-lo′ lo′≤rsp fits
               (C.sets-role-x86 s3 role-sp _ _ _)
        -- THE LIMIT
        f4 : X.fetch cp (pc s4) ≡ just (mov (reg r11) (reg rsp))
        f4 = at 4 (pc s4) e4
        s5 : X.State
        s5 = record s4 { regs = xwriteReg (xregs s4) r11 (xreadReg (xregs s4) rsp) ; pc = pc s4 + 1 }
        st4 : X.step-not-halted cp s4 ≡ just s5
        st4 = step-mov-rr {cp} {s4} {r11} {rsp} f4
        e5 : pc s4 + 1 ≡ p + 5
        e5 = trans (cong (_+ 1) e4) (+-assoc p 4 1)
        f5 : X.fetch cp (pc s5) ≡ just (sub (reg r11) (imm (slots B)))
        f5 = at 5 (pc s5) e5
        L : ℕ
        L = xreadReg (xregs s5) r11 X.W.⊖ X.W.norm (slots B)
        s6 : X.State
        s6 = record s5 { regs = xwriteReg (xregs s5) r11 L
                       ; flags = updateFlags L (xreadReg (xregs s5) r11) ; pc = pc s5 + 1 }
        st5 : X.step-not-halted cp s5 ≡ just s6
        st5 = step-sub-ri {cp} {s5} {r11} {slots B} f5
        e6 : pc s5 + 1 ≡ p + 6
        e6 = trans (cong (_+ 1) e5) (st-a6 p)
        f6 : X.fetch cp (pc s6) ≡ just (mov (mem (rip+sym alloc-record-symbol 0)) (reg r11))
        f6 = at 6 (pc s6) e6
        s7 : X.State
        s7 = record s6 { memory = writeMem (memory s6) (X.effectiveAddr s6 (rip+sym alloc-record-symbol 0))
                                           (xreadReg (xregs s6) r11)
                       ; pc = pc s6 + 1 }
        st6 : X.step-not-halted cp s6 ≡ just s7
        st6 = step-mov-mr {cp} {s6} {rip+sym alloc-record-symbol 0} {r11} f6
        e7 : pc s6 + 1 ≡ p + 7
        e7 = trans (cong (_+ 1) e6) (st-a7 p)
        exec7 : X.exec 7 cp s ≡ just s7
        exec7 = trans (exec-1 {cp} {6} {s} {s1} halt-s st0 halt-s)
               (trans (exec-1 {cp} {5} {s1} {s2} halt-s st1 halt-s)
               (trans (exec-1 {cp} {4} {s2} {s3} halt-s st2 halt-s)
               (trans (exec-1 {cp} {3} {s3} {s4} halt-s st3 halt-s)
               (trans (exec-1 {cp} {2} {s4} {s5} halt-s st4 halt-s)
               (trans (exec-1 {cp} {1} {s5} {s6} halt-s st5 halt-s)
                      (exec-1 {cp} {0} {s6} {s7} halt-s st6 halt-s))))))
        d6 = C.FlatCorrespondence.keep-all (C.FlatCorrespondence.keep-all d4 (C.keeps-r11-x86 s4 _ _ _))
                                           (C.keeps-r11-x86 s5 _ _ _)
        sm : C.FlatCorrespondence.SetsMem s6 s7 X.heap-base L
        sm = subst (λ a → C.FlatCorrespondence.SetsMem s6 s7 a L) (+-identityʳ X.heap-base) (C.sets-mem-x86 s6 _ _ _ _)
        d7 = C.FlatCorrespondence.sim-set-lim fs₁ s6 s7 L d6 sm
        pco : pc s7 ≡ blk-off prog (fpc fs₁)
        pco = trans e7 (trans (cong (_+ 7) po) (sym (blk-off-suc prog (fpc fs) i ft)))
        retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory s7) (x86-64-link-claim s7)
                    (flink fs₁) (C.FlatCorrespondence.frames-of (falloc fs₁)) (AllocState.marks (falloc fs₁)) (fret fs₁)
        retPost = subst (C.FlatCorrespondence.RetAddrs (blk-off prog) (X.State.memory s7) (x86-64-link-claim s7)
                           (flink fs₁) (C.FlatCorrespondence.frames-of (falloc fs₁)) (AllocState.marks (falloc fs₁)))
                        (sym nf) tt
    go false be = inj₂ (2 , s2 , exec2 , halt-s , ja-exh {cp} {s2} f2 be)
      where
        exec2 : X.exec 2 cp s ≡ just s2
        exec2 = trans (exec-1 {cp} {1} {s} {s1} halt-s st0 halt-s)
                      (exec-1 {cp} {0} {s1} {s2} halt-s st1 halt-s)

-- lea-slot: Output := &stack[frame, slot] ↔ `lea rax, [rsp + slot-to-disp slot]`.
-- Plan 0.61's payoff: `X.effectiveAddr s (base+disp rsp d) = readReg rsp + d`, and
-- `sp-eq` anchors %rsp to the current frame's base, so the computed address IS
-- the abstract slot's address (`sim-lea-slot`).
block-step-lea-slot : ∀ {hv : HeapView} prog fs s r slot → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-addr-slot slot) r)
  → slot < frame-slots (falloc fs)   -- B1.7b: the machine's slot gate, passed
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-addr-slot slot) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-addr-slot slot) r)
block-step-lea-slot {hv} prog fs s r slot cc h ft slot<ns rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-lea-slot r slot fs s _ dc ok slot<ns (C.sets-role-at s r _ _ _ {C.FlatCorrespondence.load-dst rr (s-addr-slot slot) r (floc fs) ok}) ; pc-off = pco' ; ret-eq = ret-at G (ret-eq cc) ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    G : flat-exec-instr (instr-load (s-addr-slot slot) r) prog fs ≡ straight-go (instr-load (s-addr-slot slot) r) fs
    G = slot-go (instr-load (s-addr-slot slot) r) prog fs refl slot<ns
    halt-s : X.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-x86 : X.fetch (compile-trace prog) (X.State.pc s)
              ≡ just (lea (reg-for r) (base+disp rsp (slot-to-disp slot)))
    fetch-x86 = trans (cong (X.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-load (s-addr-slot slot) r) ft)
    post : X.State
    post = record s { regs = xwriteReg (xregs s) (reg-for r)
                               (X.effectiveAddr s (base+disp rsp (slot-to-disp slot)))
                    ; pc = pc s + 1 }
    snh : X.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-lea {compile-trace prog} {s} {(reg-for r)} {rsp} {slot-to-disp slot} fetch-x86
    exec-eq : X.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : X.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-addr-slot slot) r) prog fs))
    pco' = trans (trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-addr-slot slot) r) ft))) (cong (λ z → blk-off prog (fpc z)) (sym G))


-- load-indirect through a STACK pointer ↔ `mov rax, [rdi]`. `in1-eq` gives
-- rdi ≡ slot-addr f k; for the CURRENT frame `sp-eq` + `slot-addr-linear` turn
-- that into `rsp + slot-to-disp k`, which is exactly the address `stack-eq`
-- speaks about — so the loaded value is the slot's. Unprovable before plan 0.61,
-- when a stack pointer encoded to the placeholder `0`.

-- load-indirect-suc through a stack pointer ↔ `mov rax, [rdi + 8]`. The x86
-- address is `slot-addr f k + 8`, which for the current frame is
-- `rsp + slot-to-disp (suc k)` — the cell `stack-eq` relates to slot `suc k`.

-- store-indirect through a stack pointer ↔ `mov [rdi], rax`, where rdi is the
-- slot's address. Same shape as `block-step-store-at-slot`, with the address
-- coming from Input1 (`in1-eq` + `slot-addr-linear` + `sp-eq`).

-- …and the SECOND cell: `mov [rdi+8], rax`, whose target is rsp+8·(suc k) —
-- exactly what `sucLoc (AtStack f k)` names abstractly. The address arithmetic is
-- `block-step-load-indirect-suc-stack`'s (rdi+8 = (rsp+8k)+8 = rsp+8·(suc k));
-- the read-back/disjointness is the non-suc store's, at slot `suc k`.

------------------------------------------------------------------------
-- THE SUPPLY RECORD (plan 0.65 G2 item 4, slice 2 — the deliverable).
--
-- x86-64 filling the core's `BlockSteps`: one field per block-step the
-- ENGINE dispatches to, and the thing slice 3's generic event layer will take
-- as its per-arch argument.
--
-- IT IS ALSO THE GATE. A `BlockSteps` field that is under-constrained relative
-- to what an arch needs typechecks perfectly on its own — the record is just a
-- type — and the engine would simply never demand the missing premise. That
-- failure mode was invisible until this value existed, because a record VALUE
-- takes its field types from the record and so cannot drift from them. From
-- here on, weakening a field breaks this line.
--
-- The four block-steps above with NO field here are not omissions: the engine
-- refutes `alloc-stack` / `dealloc-stack` / `push-frame` / `pop-frame`
-- outright (`frame-op-absurd` — `ir-to-trace` emits none of
-- them), so nothing can ever call them.
------------------------------------------------------------------------
-- (D643: the register SigOp's step from its own module, `X86-64.RSigopStep`)
x86-64-block-steps : RSigopStep → RSigopZf ZeroFlag → BlockSteps ZeroFlag
x86-64-block-steps rsig rsig-zf = record
  { bs-load-reg             = block-step-load-reg
  ; bs-r-sigop              = rsig
  ; bs-r-sigop-zf           = rsig-zf
  ; bs-load-reg-zf          = block-step-load-reg-zf
  ; bs-store-zf             = block-step-store-zf
  ; bs-c-label              = block-step-c-label
  ; bs-free-heap            = block-step-free-heap
  ; bs-free-chain           = block-step-free-chain
  ; bs-link                 = block-step-link
  ; bs-next                 = block-step-next
  -- the `RunAt` is DROPPED: x86-64 computes a slot address with `lea`, which
  -- carries no range obligation. The premise exists for riscv64's `addi`
  -- (2026-08-16 — see the field), and this arch paying nothing for it is the
  -- interface working as intended.
  ; bs-lea-slot             = λ prog fs s r slot cc h ft lt _ →
                                block-step-lea-slot prog fs s r slot cc h ft lt
  ; bs-save-closure-reg     = block-step-save-closure-reg
  ; bs-load-tag             = block-step-load-tag
  ; bs-load-slot                = block-step-load-slot
  ; bs-store-slot               = block-step-store-slot
  ; bs-load-at                  = block-step-load-at
  ; bs-store-at                 = block-step-store-at
  ; bs-load-rec                 = block-step-load-rec
  ; bs-load-rec-dead            = block-step-load-rec-dead
  ; bs-store-rec                = block-step-store-rec
  ; bs-addr-at                  = λ prog fs s r′ r k hl cc h ft i-eq live ib _ → block-step-addr-at prog fs s r′ r k hl cc h ft i-eq live ib
  ; bs-c-jmp                    = block-step-c-jmp
  ; bs-load-at-stack            = block-step-load-at-stack
  ; bs-store-at-stack           = block-step-store-at-stack
  ; bs-c-branch-tag-zero        = block-step-c-branch-tag-zero
  ; bs-c-branch-tag-nz          = block-step-c-branch-tag-nz
  ; bs-c-branch-reg             = block-step-c-branch-reg
  ; bs-out-nz                   = block-step-out-nz
  ; bs-out-z                    = block-step-out-z
  ; bs-r-dead                   = block-step-r-dead
  ; bs-r-bit                    = block-step-r-bit
  ; bs-c-thunk                  = block-step-c-thunk
  ; bs-c-ret                    = block-step-c-ret
  ; bs-load-const               = block-step-load-const
  ; bs-load-const-float         = block-step-load-const-float
  ; bs-load-code-addr           = block-step-load-code-addr
  ; bs-call                     = block-step-call
  ; bs-call-fn                  = block-step-call-fn
  ; bs-call-top                 = block-step-call-top
  ; bs-keep                     = block-step-keep
  ; bs-pop                      = block-step-pop
  ; bs-alloc-heap               = block-step-alloc-heap
  }
