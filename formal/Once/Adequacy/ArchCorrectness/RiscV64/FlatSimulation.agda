-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.FlatSimulation
--
-- riscv64's compiled correspondence — the DATA correspondence (`FlatCorr`,
-- pc-free) ⊕ the block-offset pc relation, ⊕ the pending returns and the code
-- map. Mirror of x86-64's, and the same four fields for the same reasons:
-- `pc-off`, `ret-eq` and `code-eq` live HERE rather than in `FlatCorr` because
-- each needs `prog` to translate an abstract index or label.
--
-- SCOPE: `CompiledCorr`, the two generic single-instruction helpers, and the
-- straight-line register family. The instructions with real control or memory
-- content — the branches, the call/return, the frame movers — are still ahead;
-- `beq` in particular belongs to G1d step 3's branch-block law.
--
-- It exists now for two reasons, both structural rather than opportunistic:
--
--   * `RiscV64/FlatComposition.agda` was an ISLAND — typechecked by the
--     `ccc-riscv64` target and imported by nothing. This is its first real
--     consumer (`blk-off`), so the second instance of the G1b core is now
--     wired rather than merely gated.
--   * `HeapRoom`/`StackRoom`/`CallRoom` are CONDITIONED on `CompiledCorr` —
--     unconditioned they are refutable (the 2026-07-30 vacuity lesson). So
--     riscv64 could not state its resource bounds, and therefore could not
--     thread them from the apex, until this record existed. That thread is
--     what stops G2's block-steps from inventing their own premises.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.RiscV64.Syntax using (slot-size)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst)
open import Once.Spec.Name using (CanonicalName)

-- `fmt-eq`'s type names a format, so this import must precede the header.
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Spec.Float.Decimal using (Decimal)
open import Once.Float.Word using (round)

module Once.Adequacy.ArchCorrectness.RiscV64.FlatSimulation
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

open import Data.Nat using (ℕ; suc; _+_; zero; _∸_; _<_; s≤s; z≤n; _≤_; _<ᵇ_; _*_; _≡ᵇ_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ)
open import Once.Target.SymbolFresh using (host-exhausted-symbol; alloc-record-symbol)
import Data.Nat.Properties
open import Data.Nat.Properties using (+-identityʳ; +-assoc; +-comm)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Properties using (not-involutive)
open import Once.Arith.CmpOp using (c-eq; c-ne; c-lt; c-ge; c-gt; c-le)
import Once.Arith.CmpOp
import Once.Spec.Numerics
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List using (List; []; _∷_; _++_; drop; length)
open import Data.Bool using (Bool; false; true; if_then_else_; not)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.CCC.Machine.SMCore
open AllocState using (frame-slots; current-frame; saved-frames; next-heap-ref)
open LocState using (halted; stackMem; regs; heapMem)
open import Once.CCC.Machine.Locations using (Slot; AtDynamic; AtStack)
open import Once.Memory.HeapAddress using (module HeapLocation; module HeapRef; sucHL; offsetHL; heap-loc; mkHeapRef)
open ExecFinal {FS} using (in-block?; live-size)
open AllocState using (block-size)
open HeapLocation using (heap-ref)
open HeapRef using (ref-id)
open import Data.Unit.Base using (tt)
open MemOps {FS} using (writeLoc; writeLocToHeap; readLoc)
open import Once.CCC.Machine.Flat
open FlatMachine {FS} using (push-word; push-if; pop-at; pop-mem; pop-ok; FlatState; flat-exec-instr; save-closure-at; save-keeps; flat-step-straight; straight-go; straight-pass; slot-go; do-nz; tag-test; fetch; find-label; flat-read-tag; flat-read-at; flink-do-ret; leave-frame; do-ret-pc-∷; do-ret-fret-∷; do-ret-alloc; enter-call; do-call-sv; do-call-code; do-call-at; module FlatState)
open FlatState using (falloc; fret; flink; floc; fpc; fclosure)
open import Once.CCC.Label using (once; thunk; callee; e-thunk; e-fn)

import Once.CCC.Target.RiscV64.Semantics as R
import Once.Adequacy.ArchCorrectness.RiscV64.FlatCorrespondence as FC
import Once.Adequacy.ArchCorrectness.RiscV64.RegFacts as RF
module C = FC FS word-eq
  using (keeps-t1-riscv64; keeps-t1-t2-riscv64; keeps-t2-riscv64; role-off-ra; role-off-t1; sets-2roles-riscv64; sets-mem-riscv64; sets-role-riscv64; sets-role-at; sets-out-t1-at; t1-miss; reg-for-areg; sets-out-t1-riscv64; sets-mem-t1-riscv64; module FlatCorrespondence)
open C using ()
open C.FlatCorrespondence using (HeapView)
open C.FlatCorrespondence.HeapView using (HDom; haddr)
open import Once.Adequacy.ArchCorrectness.RiscV64.FlatComposition FS
  using (module FlatComposition)
open FlatComposition using (blk-off; blk-len; fetch-block-head; blk-off-suc; fetch-block-nth; find-label-corr; fetch-block-2nd; fetch-block-3rd; find-thunk-corr)
open import Once.Adequacy.ArchCorrectness.RiscV64.StepLemmas
  using (fetch-exec; jump-to-exec; exec-1; step-mv; step-li; step-label; step-ld; step-sd; step-addi; step-sltu; step-lla; step-lla-sym; step-j-found; step-beq-taken; step-beq-not; step-bne-taken; step-bne-not; step-ret; step-jalr; step-jal-found; step-sub; step-bgeu-taken; step-bgeu-not; step-local-1; find-local-1-past-call; find-local-1-past-lower; step-bgeu2-taken; step-bgeu2-not; step-local-2; skip2; hit2)
open import Once.CCC.Target.RiscV64.Syntax using (seqz; mv; li; label; ld; sd; addi; sltu; lla; lla-sym; beq; bne; j; ret; jalr; jal; slots; sub; call-sym; bgeu-fwd; local-1; local-2)
open import Once.Target.RiscV64.PhysReg using (Reg; ra; a0; t0; sp; zero; t1; t2; t3; s2; s1)
import Data.Integer as ℤ
import Once.Spec.Word as OnceWord
module IntW = OnceWord.Width 64
  using (fromℤ)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
  using (role-sp; role-clos; role-heap; role-out; role-in1; role-gp; role-of)
open import Once.CCC.Target.RiscV64.AbstractToRiscV using (top-code; compile-trace; compile-abstract; slot-to-disp; fits-or-out; room-code; room-fits?; start-tail; part; out-code; heap-room; stack-room; heap-code; stack-code; room-code′; lower-code; lower-pick; lower-room-c; lower-out; reg-for)
open import Once.CCC.Codegen.RoomChecks using (r0)
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Data.List.Properties using (++-assoc; length-++)
import Data.List
import Data.Bool
open import Relation.Binary.PropositionalEquality.Core using (subst₂)
open import Data.Nat.Properties using (+-monoʳ-<; *-monoˡ-<; ≤-<-trans; ≤-trans; <-trans; <-≤-trans; <⇒≢
                                      ; m∸n+n≡m; m≤o∸n⇒m+n≤o; *-distribʳ-+; m≤n+m; +-monoʳ-≤; m+n≤o⇒m≤o∸n
                                      ; m⊓n≤m; m⊓n≤n; ⊓-glb; <ᵇ⇒<; +-suc; m∸n≤m)
open import Data.Empty using (⊥-elim)
import Data.Empty
open import Data.Nat using (_⊓_)
open import Data.Empty using (⊥)
open import Once.CCC.FrameSemantics using (module FrameSemantics)
open FrameSemantics using (frame-base; slot-addr; slot-addr-linear; shift-frame; shift-base)
-- …and what `block-step-alloc-heap`'s premise list needs: the store-WF
-- predicates and the heap-reference identity (plan 0.65 G2).
open import Once.CCC.Machine.FlatStoreWF FS using (sv-below; svm-below)
open import Once.Type using (fits-int; fits-float)

------------------------------------------------------------------------
-- The compiled correspondence — NOW THE CORE'S (plan 0.65 G2, item 4's first
-- slice). riscv64's copy and x86-64's were structurally identical, differing
-- only in the state type, so the record moved to
-- `FlatCore.CompiledCorrespondence` and both arches instantiate it. What was a
-- duplicated four-field record is now one statement.
------------------------------------------------------------------------
open import Once.Adequacy.ArchCorrectness.RiscV64.RegRoles using (riscv64-roles)
open import Once.CCC.Target.RiscV64.Syntax using (Program) renaming (slot-size to rv-slot-size)
open R.State using () renaming (halted to rhalted)

rreg' : R.State → Reg → ℕ
rreg' s r = R.readReg (R.State.regs s) r

-- WHERE AN UNSPILLED RETURN LIVES ON riscv64: IN A REGISTER (plan 0.65 G2).
-- `jalr` writes `ra` and touches neither the stack pointer nor memory, so
-- between a call and the callee's `sd ra` the head pending return has no cell
-- at all. The ADDRESS argument is therefore ignored — that asymmetry with
-- x86-64 (whose claim reads the very cell the address names) is the ABI
-- difference this whole parameter exists to carry.
riscv64-link-claim : R.State → ℕ → ℕ → Set
riscv64-link-claim s _ v = rreg' s ra ≡ v

import Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence
module CompiledCorrespondence = Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence
       o FS rv-slot-size word-eq Reg riscv64-roles R.State rreg' R.State.memory rhalted R.heap-base
       riscv64-link-claim
       R.State.pc Program compile-trace R.find-label blk-off blk-len R.exec
       R.W.modulus
  using (chain-compiled; dead-compiled; bit-compiled; condM; opndM; CondW; BlockStep; BlockStepAt; BlockSteps; RSigopStep; RSigopZf; CondF; NoFlags; rsigop-zf-none; move-zf-none; store-zf-none; CompiledCorr; store-guard; module CompiledCorr)
open CompiledCorrespondence
open CompiledCorrespondence.CompiledCorr using (ret-eq; code-eq; dataCorr; pc-off)

-- …and its price: a register claim must be RE-STATED at every post-state, where
-- x86-64's memory claim rides along for free on a register write. One line per
-- site, `refl` whenever the written register is concrete (the register file is
-- a record, so `readReg (writeReg rf dst v) ra` computes).
-- Stated as an IMPLICATION BETWEEN CLAIMS rather than between states: `LK`/`LK'`
-- are then plain metas that the expected type solves outright, where
-- `riscv64-link-claim ?s` would need the unifier to unfold a definition.
ret-ra : ∀ (prog : AbstractTrace) (fs′ : FlatState) (s s′ : R.State)
       → rreg' s′ ra ≡ rreg' s ra
       → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s) (riscv64-link-claim s) (flink fs′)
           (C.FlatCorrespondence.frames-of (falloc fs′)) (AllocState.marks (falloc fs′)) (fret fs′)
       → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s) (riscv64-link-claim s′) (flink fs′)
           (C.FlatCorrespondence.frames-of (falloc fs′)) (AllocState.marks (falloc fs′)) (fret fs′)
ret-ra prog fs′ s s′ e =
  C.FlatCorrespondence.ret-relk (blk-off prog) (R.State.memory s) (riscv64-link-claim s) (riscv64-link-claim s′) (flink fs′)
    (C.FlatCorrespondence.frames-of (falloc fs′)) (AllocState.marks (falloc fs′)) (fret fs′) (λ a v p → trans e p)

-- …at a flat state's own rows (the rows named, so that nothing is solved through `RetAddrs`, which computes)
ret-at-fs : ∀ (prog : AbstractTrace) (fs′ : FlatState) (mem : C.FlatCorrespondence.Memory) {LK LK' : ℕ → ℕ → Set}
          → (∀ (a v : ℕ) → LK a v → LK' a v)
          → C.FlatCorrespondence.RetAddrs (blk-off prog) mem LK (flink fs′) (C.FlatCorrespondence.frames-of (falloc fs′)) (AllocState.marks (falloc fs′)) (fret fs′)
          → C.FlatCorrespondence.RetAddrs (blk-off prog) mem LK' (flink fs′) (C.FlatCorrespondence.frames-of (falloc fs′)) (AllocState.marks (falloc fs′)) (fret fs′)
ret-at-fs prog fs′ mem {LK} {LK'} tr =
  C.FlatCorrespondence.ret-relk (blk-off prog) mem LK LK' (flink fs′) (C.FlatCorrespondence.frames-of (falloc fs′)) (AllocState.marks (falloc fs′)) (fret fs′) tr

------------------------------------------------------------------------
-- THE RETURN PICTURE IS UNTOUCHED (D093), same statement as x86-64's: the
-- generic helpers below are polymorphic in the instruction, so
-- `falloc (flat-exec-instr i prog fs)` does not reduce and they cannot see
-- that a straight-line step moves neither the frame stack nor the ghost return
-- stack. A pair of equations the caller discharges with `refl , refl`.
------------------------------------------------------------------------
RetSame : AbstractTrace → FlatState → AbstractInstr → Set
RetSame prog fs i =
  (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr i prog fs)) ≡ C.FlatCorrespondence.frames-of (falloc fs))
  × (AllocState.marks (falloc (flat-exec-instr i prog fs)) ≡ AllocState.marks (falloc fs))
  × (fret (flat-exec-instr i prog fs) ≡ fret fs)
  × (flink (flat-exec-instr i prog fs) ≡ flink fs)

ret-same : ∀ (prog : AbstractTrace) (fs : FlatState) (i : AbstractInstr)
             (mem : C.FlatCorrespondence.Memory) {LK : ℕ → ℕ → Set} (rs : RetSame prog fs i)
         → C.FlatCorrespondence.RetAddrs (blk-off prog) mem LK (flink fs) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
         → C.FlatCorrespondence.RetAddrs (blk-off prog) mem LK (flink (flat-exec-instr i prog fs))
                      (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr i prog fs))) (AllocState.marks (falloc (flat-exec-instr i prog fs)))
                      (fret (flat-exec-instr i prog fs))
ret-same prog fs i _ (fr-eq , mk-eq , rt-eq , fl-eq) r rewrite fr-eq | mk-eq | rt-eq | fl-eq = r

-- B1.7b (D458): a slot step is the plain step once its slot is in the frame
-- (`slot-go`); the return addresses and the data move along that equation
ret-at : ∀ {prog} {fs₁ fs₂ : FlatState} {mem LK} → fs₁ ≡ fs₂
       → C.FlatCorrespondence.RetAddrs (blk-off prog) mem LK (flink fs₂) (C.FlatCorrespondence.frames-of (falloc fs₂)) (AllocState.marks (falloc fs₂)) (fret fs₂)
       → C.FlatCorrespondence.RetAddrs (blk-off prog) mem LK (flink fs₁) (C.FlatCorrespondence.frames-of (falloc fs₁)) (AllocState.marks (falloc fs₁)) (fret fs₁)
ret-at refl r = r

corr-at : ∀ {hv} {fs₁ fs₂ : FlatState} {s′} → fs₁ ≡ fs₂ → C.FlatCorrespondence.FlatCorr hv fs₂ s′ → C.FlatCorrespondence.FlatCorr hv fs₁ s′
corr-at refl c = c

------------------------------------------------------------------------
-- ONE ABSTRACT STEP ↔ ITS COMPILED BLOCK.
------------------------------------------------------------------------
-- (`BlockStepAt`/`BlockStep` moved to FlatCore.CompiledCorrespondence:
--  identical on both arches but for the state type and which `exec`.)

------------------------------------------------------------------------
-- Generic single-`mv rd, rs` block-step. Assembly: fetch-block-head +
-- step-mv + exec-1, then the pc via pc-off + blk-off-suc. x86-64's
-- `block-step-mov-rr`, with `mv` where it writes `mov (reg _) (reg _)`.
------------------------------------------------------------------------
block-step-mv : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s : R.State)
    (i : AbstractInstr) (dst src : Reg)
  → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just i
  → compile-abstract i ≡ mv dst src ∷ []
  → fpc (flat-exec-instr i prog fs) ≡ suc (fpc fs)
  → RetSame prog fs i
  -- …AND THE LINK REGISTER IS NOT `dst` (plan 0.65 G2). riscv64's head-row
  -- claim reads `ra`, so a register write has to say it missed it. `refl` at
  -- every caller — `dst` is concrete there and the register file is a record.
  → R.readReg (R.writeReg (R.State.regs s) dst (R.readReg (R.State.regs s) src)) ra
    ≡ R.readReg (R.State.regs s) ra
  → C.FlatCorrespondence.FlatCorr hv (flat-exec-instr i prog fs)
               (record s { regs = R.writeReg (R.State.regs s) dst (R.readReg (R.State.regs s) src)
                         ; pc = R.State.pc s + 1 })
  → BlockStep hv prog fs s i
block-step-mv {hv} prog fs s i dst src cc h-flat ft ca fpc-eq rsame ra-keep dataPost =
  post , exec-eq-len , record { dataCorr = dataPost ; pc-off = pco'
                              ; ret-eq = ret-at-fs prog (flat-exec-instr i prog fs) (R.State.memory s) (λ a v p → trans ra-keep p) (ret-same prog fs i (R.State.memory s) rsame (ret-eq cc))
                              ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h-flat
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (mv dst src)
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (trans (fetch-block-head prog (fpc fs) i ft)
                            (cong (λ b → R.fetch (b ++ compile-trace (drop (suc (fpc fs)) prog)) 0) ca))
    post : R.State
    post = record s { regs = R.writeReg (R.State.regs s) dst (R.readReg (R.State.regs s) src)
                    ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-mv {compile-trace prog} {s} {dst} {src} fetch-rv
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    exec-eq-len : R.exec (blk-len i) (compile-trace prog) s ≡ just post
    exec-eq-len = trans (cong (λ m → R.exec m (compile-trace prog) s) (cong length ca)) exec-eq
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr i prog fs))
    pco' rewrite fpc-eq =
      trans (cong (_+ 1) po)
            (trans (sym (cong (blk-off prog (fpc fs) +_) (cong length ca)))
                   (sym (blk-off-suc prog (fpc fs) i ft)))

-- D528: what the compiler's register for an abstract one holds (its role's)
reg-at : ∀ {hv : HeapView} {fs : FlatState} {s : R.State} → C.FlatCorrespondence.FlatCorr hv fs s
       → ∀ r → {C.FlatCorrespondence.ValidReg (regs (floc fs)) r} → R.readReg (R.State.regs s) (reg-for r) ≡ C.FlatCorrespondence.enc-sv hv (readReg (regs (floc fs)) r)
reg-at dc Output {v} = C.FlatCorrespondence.FlatCorr.out-eq dc v
reg-at dc Input1 {v} = C.FlatCorrespondence.FlatCorr.in1-eq dc v
reg-at {s = s} dc (Gp i) {v} = trans (cong (R.readReg (R.State.regs s)) (C.reg-for-areg (Gp i))) (C.FlatCorrespondence.reg-eq dc (Gp i) {v})

-- …and it is not the return-address register
ra-miss : ∀ rs (r : AbstractReg) v → R.readReg (R.writeReg rs (reg-for r) v) ra ≡ R.readReg rs ra
ra-miss rs r v =
  subst (λ q → R.readReg (R.writeReg rs q v) ra ≡ R.readReg rs ra) (sym (C.reg-for-areg r))
        (RF.keep-scratch ra RF.no-ra (role-of r) rs v)

-- D528: a register's value into another — riscv64 spells it `mv`.
block-step-load-reg : ∀ {hv : HeapView} prog fs s r′ r → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-reg r′) r) → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-reg r′) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-reg r′) r)
block-step-load-reg {hv} prog fs s r′ r cc h ft rr ok =
  block-step-mv prog fs s (instr-load (s-reg r′) r) (reg-for r) (reg-for r′) cc h ft refl refl (refl , refl , refl , refl) (ra-miss (R.State.regs s) r _)
    (C.FlatCorrespondence.sim-load-reg r′ r fs s _ (dataCorr cc) ok (C.sets-role-at s r _ _ {C.FlatCorrespondence.load-dst rr (s-reg r′) r (floc fs) ok}) (λ ok′ → reg-at (dataCorr cc) r′ {C.FlatCorrespondence.mv-src-valid rr r′ r (floc fs) ok ok′}))


------------------------------------------------------------------------
-- Generic single-`li rd, +n` block-step — x86-64's `block-step-mov-ri`.
--
-- The immediate is `+ n` because that is what the emitter produces, and it is
-- `step-li` now covers BOTH signs (phase D): the old restriction existed only
-- because `execInstr` wrote `0` for a negative immediate, which was a defect
-- rather than a case. The emitter still only produces non-negative ones here.
------------------------------------------------------------------------
block-step-li : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s : R.State)
    (i : AbstractInstr) (dst : Reg) (n : ℕ)
  → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just i
  → compile-abstract i ≡ li dst (ℤ.+ n) ∷ []
  -- PLAN 0.70 PHASE D — THE IMMEDIATE FITS IN A MACHINE WORD, exactly as on
  -- x86-64. `li` reads its immediate with `W.fromℤ`, which NORMS, so reading
  -- the post-state back as a bare `n` needs `n` in range.
  → n < R.W.modulus
  → fpc (flat-exec-instr i prog fs) ≡ suc (fpc fs)
  → RetSame prog fs i
  -- …and the link register is not `dst`, as at `block-step-mv`.
  → R.readReg (R.writeReg (R.State.regs s) dst (R.offsetToℕ (ℤ.+ n))) ra
    ≡ R.readReg (R.State.regs s) ra
  → C.FlatCorrespondence.FlatCorr hv (flat-exec-instr i prog fs)
               (record s { regs = R.writeReg (R.State.regs s) dst (R.offsetToℕ (ℤ.+ n))
                         ; pc = R.State.pc s + 1 })
  → BlockStep hv prog fs s i
block-step-li {hv} prog fs s i dst n cc h-flat ft ca fits fpc-eq rsame ra-keep dataPost =
  post , exec-eq-len , record { dataCorr = dataPost ; pc-off = pco'
                              ; ret-eq = ret-at-fs prog (flat-exec-instr i prog fs) (R.State.memory s) (λ a v p → trans ra-keep p) (ret-same prog fs i (R.State.memory s) rsame (ret-eq cc))
                              ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h-flat
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (li dst (ℤ.+ n))
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (trans (fetch-block-head prog (fpc fs) i ft)
                            (cong (λ b → R.fetch (b ++ compile-trace (drop (suc (fpc fs)) prog)) 0) ca))
    post : R.State
    post = record s { regs = R.writeReg (R.State.regs s) dst (R.offsetToℕ (ℤ.+ n))
                    ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = subst (λ w → R.step-not-halted (compile-trace prog) s
                       ≡ just (record s { regs = R.writeReg (R.State.regs s) dst w
                                        ; pc = R.State.pc s + 1 }))
                (R.WL.norm-id fits)
                (step-li {compile-trace prog} {s} {dst} {ℤ.+ n} fetch-rv)
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    exec-eq-len : R.exec (blk-len i) (compile-trace prog) s ≡ just post
    exec-eq-len = trans (cong (λ m → R.exec m (compile-trace prog) s) (cong length ca)) exec-eq
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr i prog fs))
    pco' rewrite fpc-eq =
      trans (cong (_+ 1) po)
            (trans (sym (cong ((blk-off prog (fpc fs)) +_) (cong length ca)))
                   (sym (blk-off-suc prog (fpc fs) i ft)))

-- PHASE D: the tag literal must fit in a machine word; propagated, since `n` is
-- this lemma's own parameter (x86-64's `block-step-load-tag` does the same).
block-step-load-tag : ∀ {hv : HeapView} prog fs s r n → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-tag n) r) → n < R.W.modulus
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-tag n) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-tag n) r)
block-step-load-tag {hv} prog fs s r n cc h ft fits rr ok =
  block-step-li prog fs s (instr-load (s-tag n) r) (reg-for r) n cc h ft refl fits refl (refl , refl , refl , refl) (ra-miss (R.State.regs s) r _)
    (C.FlatCorrespondence.sim-load-tag r n fs s _ (dataCorr cc) ok (C.sets-role-at s r _ _ {C.FlatCorrespondence.load-dst rr (s-tag n) r (floc fs) ok}))


------------------------------------------------------------------------
-- `c-label`: the pc passes through and nothing else moves. riscv64's `label`
-- is a no-op at runtime exactly as x86-64's is, so the whole content is
-- copying `FlatCorr` across and shifting the pc by one block.
--
-- The data correspondence is rebuilt field by field rather than reused
-- wholesale because the flat step changes `fpc`, so the two `FlatCorr`s are at
-- different flat states even though every field's PROOF is the same one.
------------------------------------------------------------------------
block-step-c-label : ∀ {hv : HeapView} prog fs s n → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-label n)) → BlockStep hv prog fs s (instr-ctrl (c-label n))
block-step-c-label {hv} prog fs s n cc h ft = post , exec-eq , record
  { dataCorr = record { head-eq = (λ ()) ; gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq (dataCorr cc) ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq (dataCorr cc)
                      ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq (dataCorr cc)
                      ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq (dataCorr cc)
                      ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc) ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq (dataCorr cc)
                      ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq (dataCorr cc) ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq (dataCorr cc)
                      ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh (dataCorr cc) ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written (dataCorr cc)
                      ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized (dataCorr cc) ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le (dataCorr cc)
                      ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq (dataCorr cc) ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq (dataCorr cc) ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def (dataCorr cc) }
  ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (label (once n))
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-ctrl (c-label n)) ft)
    post : R.State
    post = record s { pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-label {compile-trace prog} {s} {once n} fetch-rv
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-ctrl (c-label n)) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-ctrl (c-label n)) ft))

------------------------------------------------------------------------
-- THE SLOT ACCESSES — riscv64's first MEMORY-touching block-steps (0.65 G2).
--
-- Mirrors x86-64's three exactly, which is the point: `stack-eq-cur` already
-- states the read address as `rreg s sp-reg + slot-to-disp k`, and riscv64's
-- `effectiveAddr rf base off` IS `readReg rf base + off`, so the generic
-- correspondence lands on `ld`/`sd` with no adapter. The two helpers below are
-- copied from x86-64 for the same reason (`elfs-frames` is abstract-side only
-- and is a candidate for the core; `ret-slot-store` differs only by the state
-- type).
------------------------------------------------------------------------

-- A STACK STORE MISSES EVERY PENDING RETURN (D093) — x86-64's `ret-slot-store`,
-- at riscv64's state type.
ret-slot-store : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s : R.State)
                   (slot : Slot) (v : R.Word)
               → CompiledCorr hv prog fs s
               → slot < frame-slots (falloc fs)
               → C.FlatCorrespondence.RetAddrs (blk-off prog)
                   (R.writeMem (R.State.memory s)
                      (R.readReg (R.State.regs s) sp + slot-to-disp slot) v)
                   (riscv64-link-claim s) (flink fs)
                   (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
ret-slot-store {hv} prog fs s slot v cc slot<b =
  C.FlatCorrespondence.ret-write-in-frame (blk-off prog) (R.State.memory s)
    (riscv64-link-claim s) (riscv64-link-claim s) (flink fs) (stackMem (floc fs))
    (R.readReg (R.State.regs s) sp + slot-to-disp slot) v (C.FlatCorrespondence.HeapView.lo hv)
    (current-frame (falloc fs)) (frame-slots (falloc fs))
    (saved-frames (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
    w<end
    -- the head row is a REGISTER claim: a memory write cannot touch it
    (λ c w lt p → p)
    (C.FlatCorrespondence.FlatCorr.stack-eq (dataCorr cc)) (ret-eq cc)
  where
    w<end : R.readReg (R.State.regs s) sp + slot-to-disp slot
          < frame-base FS (current-frame (falloc fs)) + slots (frame-slots (falloc fs))
    w<end rewrite C.FlatCorrespondence.FlatCorr.sp-eq (dataCorr cc) =
      +-monoʳ-< (frame-base FS (current-frame (falloc fs))) (*-monoˡ-< slot-size slot<b)

-- load-from-slot: Output := stack[slot] ↔ `ld a0, slot*8(sp)`.
block-step-load-slot : ∀ {hv : HeapView} prog fs s r slot w → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-slot slot)) r)
  → slot < frame-slots (falloc fs)
  → stackMem (floc fs) (current-frame (falloc fs)) slot ≡ just w
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-slot slot)) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-word (p-slot slot)) r)
block-step-load-slot {hv} prog fs s r slot w cc h ft slot<ns st-eq rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-slot r slot w fs s _ dc ok slot<ns st-eq (C.sets-role-at s r _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-slot slot)) r (floc fs) ok}) ; pc-off = pco'
                          ; ret-eq = ret-at-fs prog (flat-exec-instr (instr-load (s-word (p-slot slot)) r) prog fs) (R.State.memory s) (λ a v p → trans (ra-miss (R.State.regs s) r _) p) (ret-same prog fs (instr-load (s-word (p-slot slot)) r) (R.State.memory s)
                                       (cong (λ z → C.FlatCorrespondence.frames-of (falloc z)) G , cong (λ z → AllocState.marks (falloc z)) G , cong fret G , cong flink G) (ret-eq cc))
                          ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    G : flat-exec-instr (instr-load (s-word (p-slot slot)) r) prog fs ≡ straight-go (instr-load (s-word (p-slot slot)) r) fs
    G = slot-go (instr-load (s-word (p-slot slot)) r) prog fs refl slot<ns
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s)
             ≡ just (ld (reg-for r) sp (slot-to-disp slot))
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-load (s-word (p-slot slot)) r) ft)
    rd : R.readMem (R.State.memory s)
           (R.effectiveAddr (R.State.regs s) sp (slot-to-disp slot))
       ≡ just (C.FlatCorrespondence.enc-sv hv w)
    rd = C.FlatCorrespondence.stack-eq-cur dc slot slot<ns _ st-eq
    post : R.State
    post = record s { regs = R.writeReg (R.State.regs s) (reg-for r) (C.FlatCorrespondence.enc-sv hv w)
                    ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-ld {compile-trace prog} {s} {(reg-for r)} {sp} {slot-to-disp slot} {C.FlatCorrespondence.enc-sv hv w} fetch-rv rd
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-slot slot)) r) prog fs))
    pco' = trans (trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-slot slot)) r) ft))) (cong (λ z → blk-off prog (fpc z)) (sym G))

-- store-at-slot: stack[slot] := Output ↔ `sd a0, slot*8(sp)`.
block-step-store-slot : ∀ {hv : HeapView} prog fs s r slot → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-store r (p-slot slot))
  → slot < frame-slots (falloc fs)
  → (∀ hl' → HDom hv hl' → (R.readReg (R.State.regs s) sp + slot-to-disp slot ≡ haddr hv hl') → ⊥)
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
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s)
             ≡ just (sd (reg-for r) sp (slot-to-disp slot))
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-store r (p-slot slot)) ft)
    post : R.State
    post = record s { memory = R.writeMem (R.State.memory s)
                                 (R.effectiveAddr (R.State.regs s) sp (slot-to-disp slot))
                                 (R.readReg (R.State.regs s) (reg-for r))
                    ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-sd {compile-trace prog} {s} {(reg-for r)} {sp} {slot-to-disp slot} fetch-rv
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    post-eq : post ≡ R.mkstate (R.State.regs s)
                        (R.writeMem (R.State.memory s)
                           (R.readReg (R.State.regs s) sp + slot-to-disp slot)
                           (C.FlatCorrespondence.enc-sv hv (readReg (regs (floc fs)) r)))
                        (R.State.pc s + 1) (R.State.halted s)
    post-eq = cong (λ v → R.mkstate (R.State.regs s)
                            (R.writeMem (R.State.memory s)
                               (R.readReg (R.State.regs s) sp + slot-to-disp slot) v)
                            (R.State.pc s + 1) (R.State.halted s))
                   (reg-at dc r {C.FlatCorrespondence.store-val-valid rr r (p-slot slot) (floc fs) ok refl})
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-slot slot)) prog fs) post
    dataPost = subst (C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-slot slot)) prog fs)) (sym post-eq)
                     (C.FlatCorrespondence.sim-store-slot r slot fs s _ dc ok slot<ns disj (C.sets-mem-riscv64 s _ _ _))
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-store r (p-slot slot)) prog fs))
    pco' = trans (trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-store r (p-slot slot)) ft))) (cong (λ z → blk-off prog (fpc z)) (sym G))

-- Plan 0.123 A.4 (D378): THE ROOM CHECK, `sub t1, sp, s2 ; li t2, 8k ;
-- bgeu t1, t2, 1f ; call once_exhausted ; 1:`. The flat step is a no-op. The
-- room `sp − s2` does not borrow (the frontier is at or below the stack
-- pointer, `sep`) and `8k` is a word (`room-fits`), so the unsigned compare is
-- the exact one. If the room holds the need, the skip is taken: four steps,
-- only `t1` and `t2` changed (`keeps-t1-t2-riscv64`), and the skip says
-- `frontier + 8k ≤ sp`, which re-arms the budget. If not, three steps reach the
-- call, running.
-- the skip (`bgeu`: not below) says at-or-above, unsigned
nlt-≥ : ∀ a b → (a <ᵇ b) ≡ false → b ≤ a
nlt-≥ a       zero    _ = z≤n
nlt-≥ zero    (suc b) ()
nlt-≥ (suc a) (suc b) e = s≤s (nlt-≥ a b e)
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

-- D488 (a3): THE CHECK IS TWO PARTS against the limit `L`, record word 0, each in
-- `t1`/`t2` (no role's): the room (no borrow) against the need. Each part, run from
-- a state whose code there is the part's, either keeps every role, memory and the
-- halt flag and moves past it (and says its compare), or reaches the call.
CodeAt : Program → ℕ → Program → Set
CodeAt cp p R′ = ∀ n → R.fetch cp (p + n) ≡ R.fetch (drop n R′) zero

kr-refl : ∀ (s : R.State) → C.FlatCorrespondence.KeepsRoles s s
kr-refl s = record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl }

kr-trans : ∀ {a b c : R.State} → C.FlatCorrespondence.KeepsRoles a b → C.FlatCorrespondence.KeepsRoles b c
         → C.FlatCorrespondence.KeepsRoles a c
kr-trans k₁ k₂ = record
  { kr-role = λ ρ {re} → trans (C.FlatCorrespondence.KeepsRoles.kr-role k₂ ρ {re}) (C.FlatCorrespondence.KeepsRoles.kr-role k₁ ρ {re})
  ; kr-mem  = trans (C.FlatCorrespondence.KeepsRoles.kr-mem k₂) (C.FlatCorrespondence.KeepsRoles.kr-mem k₁)
  ; kr-halt = trans (C.FlatCorrespondence.KeepsRoles.kr-halt k₂) (C.FlatCorrespondence.KeepsRoles.kr-halt k₁) }

PartRun : Program → R.State → ℕ → Set → Set
PartRun cp s len P =
    Σ ℕ (λ c → Σ R.State (λ s' → (∀ n → R.exec (c + n) cp s ≡ R.exec n cp s')
              × C.FlatCorrespondence.KeepsRoles s s' × (rreg' s' ra ≡ rreg' s ra) × R.State.pc s' ≡ R.State.pc s + len × P))
  ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c cp s ≡ just s') × rhalted s' ≡ false
              × R.fetch cp (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))

nx : ∀ {q} p k → q ≡ p + k → q + 1 ≡ p + suc k
nx {q} p k e = trans (cong (_+ 1) e) (trans (+-assoc p k 1) (cong (p +_) (+-comm k 1)))

heap-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : R.State) (k : ℕ) (R′ : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → C.FlatCorrespondence.HeapView.hstarted hv ≡ true
  → C.FlatCorrespondence.HeapView.hlim hv ≤ R.readReg (R.State.regs s) sp → C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv → rhalted s ≡ false
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → CodeAt cp (R.State.pc s) (heap-code k ++ R′)
  → PartRun cp s (length (heap-code k)) (C.FlatCorrespondence.HeapView.hfront hv + slots k ≤ C.FlatCorrespondence.HeapView.hlim hv)
heap-part {hv} cp s zero R′ dc st ls fl halt-s sp<m code =
  inj₁ (0 , s , (λ n → refl) , kr-refl s , refl , sym (+-identityʳ (R.State.pc s)) , subst (_≤ C.FlatCorrespondence.HeapView.hlim hv) (sym (+-identityʳ _)) fl)
heap-part {hv} cp s k@(suc _) R′ dc st ls fl halt-s sp<m code = fit (room-fits? k) refl
  where
    p = R.State.pc s
    L = C.FlatCorrespondence.HeapView.hlim hv
    fr = R.readReg (R.State.regs s) s2
    fr≤L : fr ≤ L
    fr≤L = subst (_≤ L) (sym (C.FlatCorrespondence.FlatCorr.frontier-eq dc)) fl
    L<m : L < R.W.modulus
    -- (D837) the stack above the limit, the room step's
    L<m = ≤-<-trans ls sp<m
    Goal = PartRun cp s (length (heap-code k)) (C.FlatCorrespondence.HeapView.hfront hv + slots k ≤ C.FlatCorrespondence.HeapView.hlim hv)
    q1 : R.State
    q1 = record s { regs = R.writeReg (R.State.regs s) t1 R.heap-base ; pc = p + 1 }
    ld-eq : R.readMem (R.State.memory q1) (R.effectiveAddr (R.State.regs q1) t1 0) ≡ just L
    ld-eq = trans (cong (R.readMem (R.State.memory s)) (+-identityʳ R.heap-base)) (C.FlatCorrespondence.FlatCorr.lim-eq dc st)
    fit : ∀ c → room-fits? k ≡ c → Goal
    fit false e = inj₂ (1 , q1 , exec-1 {cp} {0} {s} {q1} halt-s st0 halt-s , halt-s , f1)
      where
        at : ∀ n → R.fetch cp (p + n) ≡ R.fetch (drop n (out-code ++ R′)) zero
        at n = trans (code n) (cong (λ c → R.fetch (drop n (part c (heap-room k) ++ R′)) zero) e)
        f0 : R.fetch cp p ≡ just (lla-sym t1 alloc-record-symbol)
        f0 = trans (cong (R.fetch cp) (sym (+-identityʳ p))) (at 0)
        st0 : R.step-not-halted cp s ≡ just q1
        st0 = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f0
        f1 : R.fetch cp (R.State.pc q1) ≡ just (call-sym host-exhausted-symbol)
        f1 = at 1
    fit true e = go (R.readReg (R.State.regs q4) t1 <ᵇ R.readReg (R.State.regs q4) t2) refl
      where
        at : ∀ n → R.fetch cp (p + n) ≡ R.fetch (drop n (heap-room k ++ R′)) zero
        at n = trans (code n) (cong (λ c → R.fetch (drop n (part c (heap-room k) ++ R′)) zero) e)
        k<m : slots k < R.W.modulus
        k<m = <ᵇ⇒< (slots k) R.W.modulus (subst Data.Bool.T (sym e) tt)
        q2 : R.State
        q2 = record q1 { regs = R.writeReg (R.State.regs q1) t1 L ; pc = R.State.pc q1 + 1 }
        q3 : R.State
        q3 = record q2 { regs = R.writeReg (R.State.regs q2) t1 (L R.W.⊖ fr) ; pc = R.State.pc q2 + 1 }
        q4 : R.State
        q4 = record q3 { regs = R.writeReg (R.State.regs q3) t2 (R.W.fromℤ (ℤ.+ slots k)) ; pc = R.State.pc q3 + 1 }
        e2 = nx p 1 refl
        e3 = nx p 2 e2
        e4 = nx p 3 e3
        e5 = nx p 4 e4
        f0 : R.fetch cp p ≡ just (lla-sym t1 alloc-record-symbol)
        f0 = trans (cong (R.fetch cp) (sym (+-identityʳ p))) (at 0)
        f1 : R.fetch cp (R.State.pc q1) ≡ just (ld t1 t1 0)
        f1 = at 1
        f2 : R.fetch cp (R.State.pc q2) ≡ just (sub t1 t1 s2)
        f2 = trans (cong (R.fetch cp) e2) (at 2)
        f3 : R.fetch cp (R.State.pc q3) ≡ just (li t2 (ℤ.+ slots k))
        f3 = trans (cong (R.fetch cp) e3) (at 3)
        f4 : R.fetch cp (R.State.pc q4) ≡ just (bgeu-fwd t1 t2)
        f4 = trans (cong (R.fetch cp) e4) (at 4)
        f5 : R.fetch cp (R.State.pc q4 + 1) ≡ just (call-sym host-exhausted-symbol)
        f5 = trans (cong (R.fetch cp) e5) (at 5)
        f6 : R.fetch cp (suc (R.State.pc q4 + 1)) ≡ just local-1
        f6 = trans (cong (R.fetch cp) (trans (cong suc e5) (sym (+-suc p 5)))) (at 6)
        st0 : R.step-not-halted cp s ≡ just q1
        st0 = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f0
        st1 : R.step-not-halted cp q1 ≡ just q2
        st1 = step-ld {cp} {q1} {t1} {t1} {0} {L} f1 ld-eq
        st2 : R.step-not-halted cp q2 ≡ just q3
        st2 = step-sub {cp} {q2} {t1} {t1} {s2} f2
        st3 : R.step-not-halted cp q3 ≡ just q4
        st3 = step-li {cp} {q3} {t2} {ℤ.+ slots k} f3
        room-eq : R.readReg (R.State.regs q4) t1 ≡ L ∸ fr
        room-eq = R.WL.⊖≡∸ L fr fr≤L L<m
        need-eq : R.readReg (R.State.regs q4) t2 ≡ slots k
        need-eq = R.WL.norm-id k<m
        go : ∀ c → (R.readReg (R.State.regs q4) t1 <ᵇ R.readReg (R.State.regs q4) t2) ≡ c → Goal
        go false lt = inj₁ (6 , q6 , ex , kr , refl , trans (nx p 6 (trans (cong suc e5) (sym (+-suc p 5))))
                                                     (sym (cong (λ c → p + length (part c (heap-room k))) e))
                           , subst (λ z → z + slots k ≤ L) (C.FlatCorrespondence.FlatCorr.frontier-eq dc) (subst (_≤ L) (+-comm (slots k) fr) (m≤o∸n⇒m+n≤o (slots k) fr≤L fitsk)))
          where
            fitsk : slots k ≤ L ∸ fr
            fitsk = subst₂ _≤_ need-eq room-eq (nlt-≥ _ _ lt)
            q5 : R.State
            q5 = record q4 { pc = suc (R.State.pc q4 + 1) }
            q6 : R.State
            q6 = record q5 { pc = R.State.pc q5 + 1 }
            st4 : R.step-not-halted cp q4 ≡ just q5
            st4 = step-bgeu-taken {cp} {q4} {t1} {t2} f4 lt (find-local-1-past-call {cp} {R.State.pc q4 + 1} f5 f6)
            st5 : R.step-not-halted cp q5 ≡ just q6
            st5 = step-local-1 {cp} {q5} f6
            kr : C.FlatCorrespondence.KeepsRoles s q6
            kr = kr-trans (C.keeps-t1-riscv64 s R.heap-base L _) (C.keeps-t1-t2-riscv64 q2 (L R.W.⊖ fr) (R.W.fromℤ (ℤ.+ slots k)) _)
            ex : ∀ n → R.exec (6 + n) cp s ≡ R.exec n cp q6
            ex n = trans (exec-1 {cp} {5 + n} {s} {q1} halt-s st0 halt-s)
                  (trans (exec-1 {cp} {4 + n} {q1} {q2} halt-s st1 halt-s)
                  (trans (exec-1 {cp} {3 + n} {q2} {q3} halt-s st2 halt-s)
                  (trans (exec-1 {cp} {2 + n} {q3} {q4} halt-s st3 halt-s)
                  (trans (exec-1 {cp} {1 + n} {q4} {q5} halt-s st4 halt-s)
                         (exec-1 {cp} {n} {q5} {q6} halt-s st5 halt-s)))))
        go true lt = inj₂ (5 , q5 , ex5 , halt-s , f5)
          where
            q5 : R.State
            q5 = record q4 { pc = R.State.pc q4 + 1 }
            st4 : R.step-not-halted cp q4 ≡ just q5
            st4 = step-bgeu-not {cp} {q4} {t1} {t2} f4 lt
            ex5 : R.exec 5 cp s ≡ just q5
            ex5 = trans (exec-1 {cp} {4} {s} {q1} halt-s st0 halt-s)
                 (trans (exec-1 {cp} {3} {q1} {q2} halt-s st1 halt-s)
                 (trans (exec-1 {cp} {2} {q2} {q3} halt-s st2 halt-s)
                 (trans (exec-1 {cp} {1} {q3} {q4} halt-s st3 halt-s)
                        (exec-1 {cp} {0} {q4} {q5} halt-s st4 halt-s))))

stack-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : R.State) (k : ℕ) (R′ : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → C.FlatCorrespondence.HeapView.hstarted hv ≡ true
  → C.FlatCorrespondence.HeapView.hlim hv ≤ R.readReg (R.State.regs s) sp → rhalted s ≡ false
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → CodeAt cp (R.State.pc s) (stack-code k ++ R′)
  → PartRun cp s (length (stack-code k)) (C.FlatCorrespondence.HeapView.hlim hv + slots k ≤ R.readReg (R.State.regs s) sp)
stack-part {hv} cp s zero R′ dc st ls halt-s sp<m code =
  inj₁ (0 , s , (λ n → refl) , kr-refl s , refl , sym (+-identityʳ (R.State.pc s)) , subst (_≤ R.readReg (R.State.regs s) sp) (sym (+-identityʳ _)) ls)
stack-part {hv} cp s k@(suc _) R′ dc st ls halt-s sp<m code = fit (room-fits? k) refl
  where
    p = R.State.pc s
    L = C.FlatCorrespondence.HeapView.hlim hv
    spv = R.readReg (R.State.regs s) sp
    L≤sp : L ≤ spv
    L≤sp = ls
    Goal = PartRun cp s (length (stack-code k)) (C.FlatCorrespondence.HeapView.hlim hv + slots k ≤ R.readReg (R.State.regs s) sp)
    q1 : R.State
    q1 = record s { regs = R.writeReg (R.State.regs s) t1 R.heap-base ; pc = p + 1 }
    ld-eq : R.readMem (R.State.memory q1) (R.effectiveAddr (R.State.regs q1) t1 0) ≡ just L
    ld-eq = trans (cong (R.readMem (R.State.memory s)) (+-identityʳ R.heap-base)) (C.FlatCorrespondence.FlatCorr.lim-eq dc st)
    fit : ∀ c → room-fits? k ≡ c → Goal
    fit false e = inj₂ (1 , q1 , exec-1 {cp} {0} {s} {q1} halt-s st0 halt-s , halt-s , f1)
      where
        at : ∀ n → R.fetch cp (p + n) ≡ R.fetch (drop n (out-code ++ R′)) zero
        at n = trans (code n) (cong (λ c → R.fetch (drop n (part c (stack-room k) ++ R′)) zero) e)
        f0 : R.fetch cp p ≡ just (lla-sym t1 alloc-record-symbol)
        f0 = trans (cong (R.fetch cp) (sym (+-identityʳ p))) (at 0)
        st0 : R.step-not-halted cp s ≡ just q1
        st0 = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f0
        f1 : R.fetch cp (R.State.pc q1) ≡ just (call-sym host-exhausted-symbol)
        f1 = at 1
    fit true e = go (R.readReg (R.State.regs q4) t1 <ᵇ R.readReg (R.State.regs q4) t2) refl
      where
        at : ∀ n → R.fetch cp (p + n) ≡ R.fetch (drop n (stack-room k ++ R′)) zero
        at n = trans (code n) (cong (λ c → R.fetch (drop n (part c (stack-room k) ++ R′)) zero) e)
        k<m : slots k < R.W.modulus
        k<m = <ᵇ⇒< (slots k) R.W.modulus (subst Data.Bool.T (sym e) tt)
        q2 : R.State
        q2 = record q1 { regs = R.writeReg (R.State.regs q1) t1 L ; pc = R.State.pc q1 + 1 }
        q3 : R.State
        q3 = record q2 { regs = R.writeReg (R.State.regs q2) t1 (spv R.W.⊖ L) ; pc = R.State.pc q2 + 1 }
        q4 : R.State
        q4 = record q3 { regs = R.writeReg (R.State.regs q3) t2 (R.W.fromℤ (ℤ.+ slots k)) ; pc = R.State.pc q3 + 1 }
        e2 = nx p 1 refl
        e3 = nx p 2 e2
        e4 = nx p 3 e3
        e5 = nx p 4 e4
        f0 : R.fetch cp p ≡ just (lla-sym t1 alloc-record-symbol)
        f0 = trans (cong (R.fetch cp) (sym (+-identityʳ p))) (at 0)
        f1 : R.fetch cp (R.State.pc q1) ≡ just (ld t1 t1 0)
        f1 = at 1
        f2 : R.fetch cp (R.State.pc q2) ≡ just (sub t1 sp t1)
        f2 = trans (cong (R.fetch cp) e2) (at 2)
        f3 : R.fetch cp (R.State.pc q3) ≡ just (li t2 (ℤ.+ slots k))
        f3 = trans (cong (R.fetch cp) e3) (at 3)
        f4 : R.fetch cp (R.State.pc q4) ≡ just (bgeu-fwd t1 t2)
        f4 = trans (cong (R.fetch cp) e4) (at 4)
        f5 : R.fetch cp (R.State.pc q4 + 1) ≡ just (call-sym host-exhausted-symbol)
        f5 = trans (cong (R.fetch cp) e5) (at 5)
        f6 : R.fetch cp (suc (R.State.pc q4 + 1)) ≡ just local-1
        f6 = trans (cong (R.fetch cp) (trans (cong suc e5) (sym (+-suc p 5)))) (at 6)
        st0 : R.step-not-halted cp s ≡ just q1
        st0 = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f0
        st1 : R.step-not-halted cp q1 ≡ just q2
        st1 = step-ld {cp} {q1} {t1} {t1} {0} {L} f1 ld-eq
        st2 : R.step-not-halted cp q2 ≡ just q3
        st2 = step-sub {cp} {q2} {t1} {sp} {t1} f2
        st3 : R.step-not-halted cp q3 ≡ just q4
        st3 = step-li {cp} {q3} {t2} {ℤ.+ slots k} f3
        room-eq : R.readReg (R.State.regs q4) t1 ≡ spv ∸ L
        room-eq = R.WL.⊖≡∸ spv L L≤sp sp<m
        need-eq : R.readReg (R.State.regs q4) t2 ≡ slots k
        need-eq = R.WL.norm-id k<m
        go : ∀ c → (R.readReg (R.State.regs q4) t1 <ᵇ R.readReg (R.State.regs q4) t2) ≡ c → Goal
        go false lt = inj₁ (6 , q6 , ex , kr , refl , trans (nx p 6 (trans (cong suc e5) (sym (+-suc p 5))))
                                                     (sym (cong (λ c → p + length (part c (stack-room k))) e))
                           , subst (_≤ spv) (+-comm (slots k) L) (m≤o∸n⇒m+n≤o (slots k) L≤sp fitsk))
          where
            fitsk : slots k ≤ spv ∸ L
            fitsk = subst₂ _≤_ need-eq room-eq (nlt-≥ _ _ lt)
            q5 : R.State
            q5 = record q4 { pc = suc (R.State.pc q4 + 1) }
            q6 : R.State
            q6 = record q5 { pc = R.State.pc q5 + 1 }
            st4 : R.step-not-halted cp q4 ≡ just q5
            st4 = step-bgeu-taken {cp} {q4} {t1} {t2} f4 lt (find-local-1-past-call {cp} {R.State.pc q4 + 1} f5 f6)
            st5 : R.step-not-halted cp q5 ≡ just q6
            st5 = step-local-1 {cp} {q5} f6
            kr : C.FlatCorrespondence.KeepsRoles s q6
            kr = kr-trans (C.keeps-t1-riscv64 s R.heap-base L _) (C.keeps-t1-t2-riscv64 q2 (spv R.W.⊖ L) (R.W.fromℤ (ℤ.+ slots k)) _)
            ex : ∀ n → R.exec (6 + n) cp s ≡ R.exec n cp q6
            ex n = trans (exec-1 {cp} {5 + n} {s} {q1} halt-s st0 halt-s)
                  (trans (exec-1 {cp} {4 + n} {q1} {q2} halt-s st1 halt-s)
                  (trans (exec-1 {cp} {3 + n} {q2} {q3} halt-s st2 halt-s)
                  (trans (exec-1 {cp} {2 + n} {q3} {q4} halt-s st3 halt-s)
                  (trans (exec-1 {cp} {1 + n} {q4} {q5} halt-s st4 halt-s)
                         (exec-1 {cp} {n} {q5} {q6} halt-s st5 halt-s)))))
        go true lt = inj₂ (5 , q5 , ex5 , halt-s , f5)
          where
            q5 : R.State
            q5 = record q4 { pc = R.State.pc q4 + 1 }
            st4 : R.step-not-halted cp q4 ≡ just q5
            st4 = step-bgeu-not {cp} {q4} {t1} {t2} f4 lt
            ex5 : R.exec 5 cp s ≡ just q5
            ex5 = trans (exec-1 {cp} {4} {s} {q1} halt-s st0 halt-s)
                 (trans (exec-1 {cp} {3} {q1} {q2} halt-s st1 halt-s)
                 (trans (exec-1 {cp} {2} {q2} {q3} halt-s st2 halt-s)
                 (trans (exec-1 {cp} {1} {q3} {q4} halt-s st3 halt-s)
                        (exec-1 {cp} {0} {q4} {q5} halt-s st4 halt-s))))

drop-skip : ∀ {A : Set} (H T : Data.List.List A) n → drop (length H + n) (H ++ T) ≡ drop n T
drop-skip []      T n = refl
drop-skip (x ∷ H) T n = drop-skip H T n

private
  -- D492: what the limit's part leaves (as on x86-64; and the link register kept)
  LowerRun : HeapView → FlatState → Program → R.State → ℕ → ℕ → Set₁
  LowerRun hv fs cp s h k =
    Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv)
      -- (D834 option a) the frontier below the limit, kept: the view no longer says it
      × (C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv → C.FlatCorrespondence.HeapView.hfront hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv′)
      × (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
      × Σ ℕ (λ c → Σ R.State (λ s′ → (∀ n → R.exec (c + n) cp s ≡ R.exec n cp s′)
          × C.FlatCorrespondence.FlatCorr hv′ fs s′
          × (rhalted s′ ≡ rhalted s)
          × (rreg' s′ ra ≡ rreg' s ra)
          × (∀ a → C.FlatCorrespondence.HeapView.lo hv ≤ a → R.State.memory s′ a ≡ R.State.memory s a)
          × (R.State.pc s′ ≡ R.State.pc s + length (lower-code h k))
          × (C.FlatCorrespondence.HeapView.hlim hv′ + slots k ≤ R.readReg (R.State.regs s) sp))))

  Exhausts : Program → R.State → Set
  Exhausts cp s = Σ ℕ (λ c → Σ R.State (λ s′ → (R.exec c cp s ≡ just s′) × rhalted s′ ≡ false
                    × R.fetch cp (R.State.pc s′) ≡ just (call-sym host-exhausted-symbol)))

-- D492: THE LIMIT'S PART: on when the room `sp − L` holds `8k`; else the region must hold
-- the cells and the stack, and the limit moves down to `sp − 8k`
lower-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : R.State) (h k : ℕ) (R′ : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → C.FlatCorrespondence.HeapView.hstarted hv ≡ true
  → C.FlatCorrespondence.HeapView.hlim hv ≤ R.readReg (R.State.regs s) sp → rhalted s ≡ false
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → CodeAt cp (R.State.pc s) (lower-code h k ++ R′)
  → LowerRun hv fs cp s h k ⊎ Exhausts cp s
lower-part {hv} {fs} cp s h k R′ dc st ls halt-s sp<m code = by (room-fits? k) refl
  where
    p = R.State.pc s
    L = C.FlatCorrespondence.HeapView.hlim hv
    hf = C.FlatCorrespondence.HeapView.hfront hv
    spv = R.readReg (R.State.regs s) sp
    fr₀ = R.readReg (R.State.regs s) s2
    L≤sp : L ≤ spv
    L≤sp = ls
    q1 : R.State
    q1 = record s { regs = R.writeReg (R.State.regs s) t1 R.heap-base ; pc = p + 1 }
    st0 : R.fetch cp p ≡ just (lla-sym t1 alloc-record-symbol) → R.step-not-halted cp s ≡ just q1
    st0 f = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f
    by : ∀ c → room-fits? k ≡ c → LowerRun hv fs cp s h k ⊎ Exhausts cp s
    -- no word holds the stack's words: the call
    by false e = inj₂ (1 , q1 , exec-1 {cp} {0} {s} {q1} halt-s (st0 (at 0 (sym (+-identityʳ p)))) halt-s , halt-s , at 1 refl)
      where
        at : ∀ n {q} → q ≡ p + n → R.fetch cp q ≡ R.fetch (drop n (lower-out ++ R′)) zero
        at n eq = trans (cong (R.fetch cp) eq) (trans (code n) (cong (λ c → R.fetch (drop n (lower-pick c h k ++ R′)) zero) e))
    by true e = with-fit (room-fits? (h + k)) refl
      where
        k<m : slots k < R.W.modulus
        k<m = <ᵇ⇒< (slots k) R.W.modulus (subst Data.Bool.T (sym e) tt)
        ld-eq : R.readMem (R.State.memory q1) (R.effectiveAddr (R.State.regs q1) t1 0) ≡ just L
        ld-eq = trans (cong (R.readMem (R.State.memory s)) (+-identityʳ R.heap-base)) (C.FlatCorrespondence.FlatCorr.lim-eq dc st)
        q2 : R.State
        q2 = record q1 { regs = R.writeReg (R.State.regs q1) t1 L ; pc = R.State.pc q1 + 1 }
        q3 : R.State
        q3 = record q2 { regs = R.writeReg (R.State.regs q2) t1 (spv R.W.⊖ L) ; pc = R.State.pc q2 + 1 }
        q4 : R.State
        q4 = record q3 { regs = R.writeReg (R.State.regs q3) t2 (R.W.fromℤ (ℤ.+ slots k)) ; pc = R.State.pc q3 + 1 }
        e2 = nx p 1 refl
        e3 = nx p 2 e2
        e4 = nx p 3 e3
        e5 = nx p 4 e4
        room-eq : R.readReg (R.State.regs q4) t1 ≡ spv ∸ L
        room-eq = R.WL.⊖≡∸ spv L L≤sp sp<m
        need-eq : R.readReg (R.State.regs q4) t2 ≡ slots k
        need-eq = R.WL.norm-id k<m
        kr4 : C.FlatCorrespondence.KeepsRoles s q4
        kr4 = kr-trans (C.keeps-t1-riscv64 s R.heap-base L _) (C.keeps-t1-t2-riscv64 q2 (spv R.W.⊖ L) (R.W.fromℤ (ℤ.+ slots k)) _)
        module WF (c : Data.Bool.Bool) (ec : room-fits? (h + k) ≡ c) where
            at : ∀ n {q} → q ≡ p + n → R.fetch cp q ≡ R.fetch (drop n (lower-room-c c h k ++ R′)) zero
            at n eq = trans (cong (R.fetch cp) eq)
                        (trans (code n) (trans (cong (λ d → R.fetch (drop n (lower-pick d h k ++ R′)) zero) e)
                                               (cong (λ d → R.fetch (drop n (lower-room-c d h k ++ R′)) zero) ec)))
            len : length (lower-code h k) ≡ length (lower-room-c c h k)
            len = trans (cong (λ d → length (lower-pick d h k)) e) (cong (λ d → length (lower-room-c d h k)) ec)
            st1 : R.step-not-halted cp q1 ≡ just q2
            st1 = step-ld {cp} {q1} {t1} {t1} {0} {L} (at 1 refl) ld-eq
            st2 : R.step-not-halted cp q2 ≡ just q3
            st2 = step-sub {cp} {q2} {t1} {sp} {t1} (at 2 e2)
            st3 : R.step-not-halted cp q3 ≡ just q4
            st3 = step-li {cp} {q3} {t2} {ℤ.+ slots k} (at 3 e3)
            ex4 : ∀ n → R.exec (4 + n) cp s ≡ R.exec n cp q4
            ex4 n = trans (exec-1 {cp} {3 + n} {s} {q1} halt-s (st0 (at 0 (sym (+-identityʳ p)))) halt-s)
                   (trans (exec-1 {cp} {2 + n} {q1} {q2} halt-s st1 halt-s)
                   (trans (exec-1 {cp} {1 + n} {q2} {q3} halt-s st2 halt-s)
                          (exec-1 {cp} {n} {q3} {q4} halt-s st3 halt-s)))
            fast : ∀ t → R.find-local-2 cp (R.State.pc q4 + 1) ≡ just (p + t) → R.fetch cp (p + t) ≡ just local-2
                 → p + t + 1 ≡ p + length (lower-room-c c h k)
                 → (R.readReg (R.State.regs q4) t1 <ᵇ R.readReg (R.State.regs q4) t2) ≡ false → LowerRun hv fs cp s h k
            fast t fl f2 lt nl = hv , refl , refl , ≤-refl′ , (λ x → x) , (λ _ → refl) , 6 , q6 , ex
                               , C.FlatCorrespondence.keep-all dc kr6 , C.FlatCorrespondence.KeepsRoles.kr-halt kr6 , refl
                               , (λ a′ _ → cong (λ mm → mm a′) (C.FlatCorrespondence.KeepsRoles.kr-mem kr6))
                               , trans lt (cong (p +_) (sym len))
                               , subst (_≤ spv) (+-comm (slots k) L) (m≤o∸n⇒m+n≤o (slots k) L≤sp fitsk)
              where
                ≤-refl′ = Data.Nat.Properties.≤-refl
                fitsk : slots k ≤ spv ∸ L
                fitsk = subst₂ _≤_ need-eq room-eq (nlt-≥ _ _ nl)
                q5′ : R.State
                q5′ = record q4 { pc = p + t }
                q6 : R.State
                q6 = record q5′ { pc = R.State.pc q5′ + 1 }
                st4 : R.step-not-halted cp q4 ≡ just q5′
                st4 = step-bgeu2-taken {cp} {q4} {t1} {t2} (at 4 e4) nl fl
                st5 : R.step-not-halted cp q5′ ≡ just q6
                st5 = step-local-2 {cp} {q5′} f2
                kr6 : C.FlatCorrespondence.KeepsRoles s q6
                kr6 = kr-trans (C.keeps-t1-riscv64 s R.heap-base L _) (C.keeps-t1-t2-riscv64 q2 (spv R.W.⊖ L) (R.W.fromℤ (ℤ.+ slots k)) _)
                ex : ∀ n → R.exec (6 + n) cp s ≡ R.exec n cp q6
                ex n = trans (ex4 (2 + n)) (trans (exec-1 {cp} {1 + n} {q4} {q5′} halt-s st4 halt-s)
                                                 (exec-1 {cp} {n} {q5′} {q6} halt-s st5 halt-s))
            q5 : R.State
            q5 = record q4 { pc = R.State.pc q4 + 1 }
            ex5 : (R.readReg (R.State.regs q4) t1 <ᵇ R.readReg (R.State.regs q4) t2) ≡ true → ∀ n → R.exec (5 + n) cp s ≡ R.exec n cp q5
            ex5 lt n = trans (ex4 (1 + n)) (exec-1 {cp} {n} {q4} {q5} halt-s (step-bgeu2-not {cp} {q4} {t1} {t2} (at 4 e4) lt) halt-s)

        with-fit : ∀ c → room-fits? (h + k) ≡ c → LowerRun hv fs cp s h k ⊎ Exhausts cp s
        -- the region's need is no word: its part is the call
        with-fit false ec = go (R.readReg (R.State.regs q4) t1 <ᵇ R.readReg (R.State.regs q4) t2) refl
          where
            open WF false ec
            scan : R.find-local-2 cp (R.State.pc q4 + 1) ≡ just (p + 10)
            scan = trans (cong (R.find-local-2 cp) e5) (trans (trans (skip2 {cp} {p + 5} (at 5 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 5)))) (trans (trans (skip2 {cp} {p + 6} (at 6 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 6)))) (trans (trans (skip2 {cp} {p + 7} (at 7 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 7)))) (trans (trans (skip2 {cp} {p + 8} (at 8 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 8)))) (trans (trans (skip2 {cp} {p + 9} (at 9 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 9)))) (hit2 {cp} {p + 10} (at 10 refl)))))))
            go : ∀ bb → (R.readReg (R.State.regs q4) t1 <ᵇ R.readReg (R.State.regs q4) t2) ≡ bb → LowerRun hv fs cp s h k ⊎ Exhausts cp s
            go false nl = inj₁ (fast 10 scan (at 10 refl) (+-assoc p 10 1) nl)
            go true  lt = inj₂ (5 , q5 , trans (cong (λ x → R.exec x cp s) (sym (+-identityʳ 5))) (ex5 lt 0) , halt-s , at 5 e5)
        -- the region's need is a word: the room `sp − frontier` against `8(h+k)`, then the store
        with-fit true ec = go (R.readReg (R.State.regs q4) t1 <ᵇ R.readReg (R.State.regs q4) t2) refl
          where
            open WF true ec
            n = h + k
            n<m : slots n < R.W.modulus
            n<m = <ᵇ⇒< (slots n) R.W.modulus (subst Data.Bool.T (sym ec) tt)
            scan : R.find-local-2 cp (R.State.pc q4 + 1) ≡ just (p + 14)
            scan = trans (cong (R.find-local-2 cp) e5) (trans (trans (skip2 {cp} {p + 5} (at 5 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 5)))) (trans (trans (skip2 {cp} {p + 6} (at 6 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 6)))) (trans (trans (skip2 {cp} {p + 7} (at 7 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 7)))) (trans (trans (skip2 {cp} {p + 8} (at 8 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 8)))) (trans (trans (skip2 {cp} {p + 9} (at 9 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 9)))) (trans (trans (skip2 {cp} {p + 10} (at 10 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 10)))) (trans (trans (skip2 {cp} {p + 11} (at 11 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 11)))) (trans (trans (skip2 {cp} {p + 12} (at 12 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 12)))) (trans (trans (skip2 {cp} {p + 13} (at 13 refl) refl) (cong (R.find-local-2 cp) (sym (Data.Nat.Properties.+-suc p 13)))) (hit2 {cp} {p + 14} (at 14 refl)))))))))))
            e6 = nx p 5 e5
            e7 = nx p 6 e6
            go : ∀ bb → (R.readReg (R.State.regs q4) t1 <ᵇ R.readReg (R.State.regs q4) t2) ≡ bb → LowerRun hv fs cp s h k ⊎ Exhausts cp s
            go false nl = inj₁ (fast 14 scan (at 14 refl) (+-assoc p 14 1) nl)
            go true  lt = region (R.readReg (R.State.regs q7) t1 <ᵇ R.readReg (R.State.regs q7) t2) refl
              where
                short : spv ∸ L < slots k
                short = subst₂ _<_ room-eq need-eq (<ᵇ⇒< _ _ (subst Data.Bool.T (sym lt) tt))
                below : spv < L + slots k
                below = subst (_< L + slots k) (Data.Nat.Properties.m+[n∸m]≡n L≤sp) (+-monoʳ-< L short)
                q6 : R.State
                q6 = record q5 { regs = R.writeReg (R.State.regs q5) t1 (spv R.W.⊖ fr₀) ; pc = R.State.pc q5 + 1 }
                st5 : R.step-not-halted cp q5 ≡ just q6
                st5 = step-sub {cp} {q5} {t1} {sp} {s2} (at 5 e5)
                q7 : R.State
                q7 = record q6 { regs = R.writeReg (R.State.regs q6) t2 (R.W.fromℤ (ℤ.+ slots n)) ; pc = R.State.pc q6 + 1 }
                st6 : R.step-not-halted cp q6 ≡ just q7
                st6 = step-li {cp} {q6} {t2} {ℤ.+ slots n} (at 6 e6)
                fr≤sp : fr₀ ≤ spv
                fr≤sp = subst (_≤ spv) (sym (C.FlatCorrespondence.FlatCorr.frontier-eq dc)) (C.FlatCorrespondence.sep dc)
                room7 : R.readReg (R.State.regs q7) t1 ≡ spv ∸ fr₀
                room7 = R.WL.⊖≡∸ spv fr₀ fr≤sp sp<m
                need7 : R.readReg (R.State.regs q7) t2 ≡ slots n
                need7 = R.WL.norm-id n<m
                ex7 : ∀ n′ → R.exec (7 + n′) cp s ≡ R.exec n′ cp q7
                ex7 n′ = trans (ex5 lt (2 + n′)) (trans (exec-1 {cp} {1 + n′} {q5} {q6} halt-s st5 halt-s) (exec-1 {cp} {n′} {q6} {q7} halt-s st6 halt-s))
                e8 = nx p 7 e7
                e9 : suc (R.State.pc q7 + 1) ≡ p + 9
                e9 = trans (cong suc e8) (sym (Data.Nat.Properties.+-suc p 8))
                region : ∀ bb → (R.readReg (R.State.regs q7) t1 <ᵇ R.readReg (R.State.regs q7) t2) ≡ bb → LowerRun hv fs cp s h k ⊎ Exhausts cp s
                region true lt′ = inj₂ (8 , q8 , trans (cong (λ x → R.exec x cp s) (sym (+-identityʳ 8)))
                                                   (trans (ex7 1) (exec-1 {cp} {0} {q7} {q8} halt-s (step-bgeu-not {cp} {q7} {t1} {t2} (at 7 e7) lt′) halt-s))
                                       , halt-s , at 8 e8)
                  where
                    q8 : R.State
                    q8 = record q7 { pc = R.State.pc q7 + 1 }
                region false nl′ = inj₁ (hv′ , refl , sym st , L′≤L , (λ _ → fl) , (λ _ → refl) , 14 , q14 , ex , d14 , refl , refl , mem14
                                        , trans e15 (cong (p +_) (sym len)) , lim14)
                  where
                    hf′ = hf
                    fitsn : slots n ≤ spv ∸ fr₀
                    fitsn = subst₂ _≤_ need7 room7 (nlt-≥ _ _ nl′)
                    lf : hf + slots n ≤ spv
                    lf = subst (λ z → z + slots n ≤ spv) (C.FlatCorrespondence.FlatCorr.frontier-eq dc)
                           (subst (_≤ spv) (+-comm (slots n) fr₀) (m≤o∸n⇒m+n≤o (slots n) fr≤sp fitsn))
                    fit′ : hf + slots k ≤ spv
                    fit′ = ≤-trans (+-monoʳ-≤ hf (Data.Nat.Properties.*-monoˡ-≤ slot-size (m≤n+m k h))) lf
                    ks : slots k ≤ spv
                    ks = ≤-trans (m≤n+m (slots k) hf) fit′
                    L′ = spv ∸ slots k
                    L′≤L : L′ ≤ L
                    L′≤L = Data.Nat.Properties.m≤n+o⇒m∸n≤o spv (slots k)
                             (subst (spv ≤_) (+-comm L (slots k)) (Data.Nat.Properties.<⇒≤ below))
                    fl : hf ≤ L′
                    fl = m+n≤o⇒m≤o∸n hf fit′
                    hv′ = C.FlatCorrespondence.start-view hv L′
                    q8 : R.State
                    q8 = record q7 { pc = suc (R.State.pc q7 + 1) }
                    st7 : R.step-not-halted cp q7 ≡ just q8
                    st7 = step-bgeu-taken {cp} {q7} {t1} {t2} (at 7 e7) nl′ (find-local-1-past-call {cp} {R.State.pc q7 + 1} (at 8 e8) (at 9 e9))
                    q9 : R.State
                    q9 = record q8 { pc = R.State.pc q8 + 1 }
                    st8 : R.step-not-halted cp q8 ≡ just q9
                    st8 = step-local-1 {cp} {q8} (at 9 e9)
                    e10 = nx p 9 e9
                    q10 : R.State
                    q10 = record q9 { regs = R.writeReg (R.State.regs q9) t2 (R.W.fromℤ (ℤ.+ slots k)) ; pc = R.State.pc q9 + 1 }
                    st9 : R.step-not-halted cp q9 ≡ just q10
                    st9 = step-li {cp} {q9} {t2} {ℤ.+ slots k} (at 10 e10)
                    e11 = nx p 10 e10
                    Lw = R.readReg (R.State.regs q10) sp R.W.⊖ R.readReg (R.State.regs q10) t2
                    q11 : R.State
                    q11 = record q10 { regs = R.writeReg (R.State.regs q10) t2 Lw ; pc = R.State.pc q10 + 1 }
                    st10 : R.step-not-halted cp q10 ≡ just q11
                    st10 = step-sub {cp} {q10} {t2} {sp} {t2} (at 11 e11)
                    e12 = nx p 11 e11
                    q12 : R.State
                    q12 = record q11 { regs = R.writeReg (R.State.regs q11) t1 R.heap-base ; pc = R.State.pc q11 + 1 }
                    st11 : R.step-not-halted cp q11 ≡ just q12
                    st11 = step-lla-sym {cp} {q11} {t1} {alloc-record-symbol} (at 12 e12)
                    e13 = nx p 12 e12
                    q13 : R.State
                    q13 = record q12 { memory = R.writeMem (R.State.memory q12) (R.effectiveAddr (R.State.regs q12) t1 0) (R.readReg (R.State.regs q12) t2)
                                     ; pc = R.State.pc q12 + 1 }
                    st12 : R.step-not-halted cp q12 ≡ just q13
                    st12 = step-sd {cp} {q12} {t2} {t1} {0} (at 13 e13)
                    e14 = nx p 13 e13
                    q14 : R.State
                    q14 = record q13 { pc = R.State.pc q13 + 1 }
                    st13 : R.step-not-halted cp q13 ≡ just q14
                    st13 = step-local-2 {cp} {q13} (at 14 e14)
                    e15 : R.State.pc q14 ≡ p + 15
                    e15 = nx p 14 e14
                    Lw-eq : Lw ≡ L′
                    Lw-eq = trans (cong (spv R.W.⊖_) (R.WL.norm-id k<m)) (R.WL.⊖≡∸ spv (slots k) ks sp<m)
                    ex : ∀ n′ → R.exec (14 + n′) cp s ≡ R.exec n′ cp q14
                    ex n′ = trans (ex7 (7 + n′))
                           (trans (exec-1 {cp} {6 + n′} {q7} {q8} halt-s st7 halt-s)
                           (trans (exec-1 {cp} {5 + n′} {q8} {q9} halt-s st8 halt-s)
                           (trans (exec-1 {cp} {4 + n′} {q9} {q10} halt-s st9 halt-s)
                           (trans (exec-1 {cp} {3 + n′} {q10} {q11} halt-s st10 halt-s)
                           (trans (exec-1 {cp} {2 + n′} {q11} {q12} halt-s st11 halt-s)
                           (trans (exec-1 {cp} {1 + n′} {q12} {q13} halt-s st12 halt-s)
                                  (exec-1 {cp} {n′} {q13} {q14} halt-s st13 halt-s)))))))
                    d11 = C.FlatCorrespondence.keep-all (C.FlatCorrespondence.keep-all (C.FlatCorrespondence.keep-all dc kr4)
                            (C.keeps-t1-t2-riscv64 q4 (spv R.W.⊖ fr₀) (R.W.fromℤ (ℤ.+ slots n)) _))
                            (C.keeps-t2-riscv64 q9 (R.W.fromℤ (ℤ.+ slots k)) Lw _)
                    sm : C.FlatCorrespondence.SetsMem q11 q13 R.heap-base L′
                    sm = subst₂ (λ a′ v → C.FlatCorrespondence.SetsMem q11 q13 a′ v) (+-identityʳ R.heap-base) Lw-eq
                           (C.sets-mem-t1-riscv64 q11 R.heap-base _ _ _)
                    d13 = C.FlatCorrespondence.sim-set-lim fs q11 q13 L′ d11 sm
                    d14 : C.FlatCorrespondence.FlatCorr hv′ fs q14
                    d14 = C.FlatCorrespondence.keep-all d13 (record { kr-role = λ _ → refl ; kr-mem = refl ; kr-halt = refl })
                    mem14 : ∀ a′ → C.FlatCorrespondence.HeapView.lo hv ≤ a′ → R.State.memory q14 a′ ≡ R.State.memory s a′
                    mem14 a′ le = trans (C.FlatCorrespondence.SetsMem.off-addr sm a′
                                   (λ e′ → Data.Nat.Properties.<-irrefl (sym e′)
                                      (<-≤-trans (<-≤-trans (C.FlatCorrespondence.HeapView.base-front hv) (C.FlatCorrespondence.HeapView.front-lo hv)) le)))
                                 (cong (λ mm → mm a′) (C.FlatCorrespondence.KeepsRoles.kr-mem kr4))
                    lim14 : L′ + slots k ≤ spv
                    lim14 = Data.Nat.Properties.≤-reflexive (m∸n+n≡m ks)


-- a landing past a code that moves the pc alone (a room check's, every room's run ends so, the zero room's at once):
-- at a view that keeps the frontier, a state whose memory agrees with the start's at and above the stack mark, and
-- whose `ra` is the start's (as on x86-64, which has no link register)
pc-land : ∀ {hv : HeapView} prog fs s i → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just i
  → ∀ (hv′ : HeapView) (s′ : R.State)
  → C.FlatCorrespondence.FlatCorr hv′ fs s′
  → (∀ a → C.FlatCorrespondence.HeapView.lo hv ≤ a → R.State.memory s′ a ≡ R.State.memory s a)
  → rreg' s′ ra ≡ rreg' s ra
  → R.State.pc s′ ≡ R.State.pc s + length (compile-abstract i)
  → (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
  → CompiledCorr hv′ prog (record fs { fpc = suc (fpc fs) }) s′
pc-land {hv} prog fs s i cc ft hv′ s′ d agr rae pce ca = record
    { dataCorr = record
        { head-eq = C.FlatCorrespondence.FlatCorr.head-eq d ; gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq d ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq d ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq d
        ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq d ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq d ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq d
        ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq d ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq d ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh d ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written d ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized d
        ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le d ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq d ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq d ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def d }
    ; pc-off = trans pce (trans (cong (_+ length (compile-abstract i)) (pc-off cc)) (sym (blk-off-suc prog (fpc fs) i ft)))
    ; ret-eq = C.FlatCorrespondence.ret-agree-above (blk-off prog) (R.State.memory s) (R.State.memory s′)
                 (riscv64-link-claim s) (riscv64-link-claim s′) (flink fs) (stackMem (floc fs))
                 (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                 agr (λ a v le e → trans rae e) (C.FlatCorrespondence.FlatCorr.stack-eq (dataCorr cc)) (ret-eq cc)
    ; code-eq = λ ℓ j f → trans (ca ℓ) (code-eq cc ℓ j f) }

-- (plan 0.159 C3) A ZERO ROOM: no code, the same view (a push region's checks between its boundaries; its stack may
-- be below the limit, and a zero room does not need it)
zroom-step-riscv64 : ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s
  → fetch prog (fpc fs) ≡ just (instr-room r0)
  → Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
        × CompiledCorr hv prog (flat-exec-instr (instr-room r0) prog fs) s'))
zroom-step-riscv64 {hv} prog fs s cc ft =
  0 , s , refl , pc-land prog fs s (instr-room r0) cc ft hv s (dataCorr cc) (λ _ _ → refl) refl (sym (+-identityʳ (R.State.pc s))) (λ _ → refl)

-- (plan 0.159 C3) A PUSH REGION'S CHECK, `l-room h`: the room `sp − frontier` (no borrow: the frontier is below the
-- stack, `sep`) against `8h`; or, its need no word, the call
top-part : ∀ {hv : HeapView} {fs : FlatState} (cp : Program) (s : R.State) (h : ℕ) (R′ : Program)
  → C.FlatCorrespondence.FlatCorr hv fs s → rhalted s ≡ false
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → CodeAt cp (R.State.pc s) (top-code h ++ R′)
  → PartRun cp s (length (top-code h)) (C.FlatCorrespondence.HeapView.hfront hv + slots h ≤ R.readReg (R.State.regs s) sp)
top-part {hv} cp s h R′ dc halt-s sp<m code = fit (room-fits? h) refl
  where
    p = R.State.pc s
    spv = R.readReg (R.State.regs s) sp
    fr = R.readReg (R.State.regs s) s2
    T : Program
    T = sub t1 sp s2 ∷ li t2 (ℤ.+ slots h) ∷ bgeu-fwd t1 t2 ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ []
    fr≤sp : fr ≤ spv
    fr≤sp = subst (_≤ spv) (sym (C.FlatCorrespondence.FlatCorr.frontier-eq dc)) (C.FlatCorrespondence.sep dc)
    Goal = PartRun cp s (length (top-code h)) (C.FlatCorrespondence.HeapView.hfront hv + slots h ≤ spv)
    fit : ∀ c → room-fits? h ≡ c → Goal
    fit false e = inj₂ (1 , q1 , exec-1 {cp} {0} {s} {q1} halt-s st0 halt-s , halt-s , f1)
      where
        q1 : R.State
        q1 = record s { regs = R.writeReg (R.State.regs s) t1 R.heap-base ; pc = p + 1 }
        at : ∀ n → R.fetch cp (p + n) ≡ R.fetch (drop n (out-code ++ R′)) zero
        at n = trans (code n) (cong (λ c → R.fetch (drop n (part c T ++ R′)) zero) e)
        f0 : R.fetch cp p ≡ just (lla-sym t1 alloc-record-symbol)
        f0 = trans (cong (R.fetch cp) (sym (+-identityʳ p))) (at 0)
        st0 : R.step-not-halted cp s ≡ just q1
        st0 = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f0
        f1 : R.fetch cp (R.State.pc q1) ≡ just (call-sym host-exhausted-symbol)
        f1 = at 1
    fit true e = go (R.readReg (R.State.regs q2) t1 <ᵇ R.readReg (R.State.regs q2) t2) refl
      where
        at : ∀ n → R.fetch cp (p + n) ≡ R.fetch (drop n (T ++ R′)) zero
        at n = trans (code n) (cong (λ c → R.fetch (drop n (part c T ++ R′)) zero) e)
        h<m : slots h < R.W.modulus
        h<m = <ᵇ⇒< (slots h) R.W.modulus (subst Data.Bool.T (sym e) tt)
        q1 : R.State
        q1 = record s { regs = R.writeReg (R.State.regs s) t1 (spv R.W.⊖ fr) ; pc = p + 1 }
        q2 : R.State
        q2 = record q1 { regs = R.writeReg (R.State.regs q1) t2 (R.W.fromℤ (ℤ.+ slots h)) ; pc = R.State.pc q1 + 1 }
        e2 = nx p 1 refl
        e3 = nx p 2 e2
        f0 : R.fetch cp p ≡ just (sub t1 sp s2)
        f0 = trans (cong (R.fetch cp) (sym (+-identityʳ p))) (at 0)
        f1 : R.fetch cp (R.State.pc q1) ≡ just (li t2 (ℤ.+ slots h))
        f1 = at 1
        f2 : R.fetch cp (R.State.pc q2) ≡ just (bgeu-fwd t1 t2)
        f2 = trans (cong (R.fetch cp) e2) (at 2)
        f3 : R.fetch cp (R.State.pc q2 + 1) ≡ just (call-sym host-exhausted-symbol)
        f3 = trans (cong (R.fetch cp) e3) (at 3)
        f4 : R.fetch cp (suc (R.State.pc q2 + 1)) ≡ just local-1
        f4 = trans (cong (R.fetch cp) (trans (cong suc e3) (sym (+-suc p 3)))) (at 4)
        st0 : R.step-not-halted cp s ≡ just q1
        st0 = step-sub {cp} {s} {t1} {sp} {s2} f0
        st1 : R.step-not-halted cp q1 ≡ just q2
        st1 = step-li {cp} {q1} {t2} {ℤ.+ slots h} f1
        room-eq : R.readReg (R.State.regs q2) t1 ≡ spv ∸ fr
        room-eq = R.WL.⊖≡∸ spv fr fr≤sp sp<m
        need-eq : R.readReg (R.State.regs q2) t2 ≡ slots h
        need-eq = R.WL.norm-id h<m
        go : ∀ c → (R.readReg (R.State.regs q2) t1 <ᵇ R.readReg (R.State.regs q2) t2) ≡ c → Goal
        go false lt = inj₁ (4 , q4 , ex , kr , refl , trans (nx p 4 (trans (cong suc e3) (sym (+-suc p 3))))
                                                     (sym (cong (λ c → p + length (part c T)) e))
                           , subst (λ z → z + slots h ≤ spv) (C.FlatCorrespondence.FlatCorr.frontier-eq dc)
                               (subst (_≤ spv) (+-comm (slots h) fr) (m≤o∸n⇒m+n≤o (slots h) fr≤sp fitsh)))
          where
            fitsh : slots h ≤ spv ∸ fr
            fitsh = subst₂ _≤_ need-eq room-eq (nlt-≥ _ _ lt)
            q3 : R.State
            q3 = record q2 { pc = suc (R.State.pc q2 + 1) }
            q4 : R.State
            q4 = record q3 { pc = R.State.pc q3 + 1 }
            st2 : R.step-not-halted cp q2 ≡ just q3
            st2 = step-bgeu-taken {cp} {q2} {t1} {t2} f2 lt (find-local-1-past-call {cp} {R.State.pc q2 + 1} f3 f4)
            st3 : R.step-not-halted cp q3 ≡ just q4
            st3 = step-local-1 {cp} {q3} f4
            kr : C.FlatCorrespondence.KeepsRoles s q4
            kr = C.keeps-t1-t2-riscv64 s (spv R.W.⊖ fr) (R.W.fromℤ (ℤ.+ slots h)) _
            ex : ∀ n → R.exec (4 + n) cp s ≡ R.exec n cp q4
            ex n = trans (exec-1 {cp} {3 + n} {s} {q1} halt-s st0 halt-s)
                  (trans (exec-1 {cp} {2 + n} {q1} {q2} halt-s st1 halt-s)
                  (trans (exec-1 {cp} {1 + n} {q2} {q3} halt-s st2 halt-s)
                         (exec-1 {cp} {n} {q3} {q4} halt-s st3 halt-s)))
        go true lt = inj₂ (3 , q3 , ex3 , halt-s , f3)
          where
            q3 : R.State
            q3 = record q2 { pc = R.State.pc q2 + 1 }
            st2 : R.step-not-halted cp q2 ≡ just q3
            st2 = step-bgeu-not {cp} {q2} {t1} {t2} f2 lt
            ex3 : R.exec 3 cp s ≡ just q3
            ex3 = trans (exec-1 {cp} {2} {s} {q1} halt-s st0 halt-s)
                 (trans (exec-1 {cp} {1} {q1} {q2} halt-s st1 halt-s)
                        (exec-1 {cp} {0} {q2} {q3} halt-s st2 halt-s))

-- (plan 0.159 C3) A PUSH REGION'S `l-room n`: its check passed, past it at the same view with the frontier plus its
-- words below the stack pointer; or the call of the host's `once_exhausted`
lroom-step-riscv64 : ∀ {hv : HeapView} prog fs s n → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-room n))
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
        × CompiledCorr hv prog (flat-exec-instr (instr-list (l-room n)) prog fs) s'
        × (C.FlatCorrespondence.HeapView.hfront hv + slots n ≤ R.readReg (R.State.regs s) sp)))
    ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
                × rhalted s' ≡ false
                × R.fetch (compile-trace prog) (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))
lroom-step-riscv64 {hv} prog fs s n cc h ft sp<m = by (top-part cp s n rest dc halt-s sp<m code-at)
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    rest = compile-trace (drop (suc (fpc fs)) prog)
    halt-s : rhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    code-at : CodeAt cp (R.State.pc s) (top-code n ++ rest)
    code-at k = trans (cong (R.fetch cp) (cong (_+ k) po)) (fetch-block-nth prog (fpc fs) k (instr-list (l-room n)) ft)
    by : PartRun cp s (length (top-code n)) (C.FlatCorrespondence.HeapView.hfront hv + slots n ≤ R.readReg (R.State.regs s) sp) → _
    by (inj₂ r) = inj₂ r
    by (inj₁ (c , s′ , ex , kr , ra′ , pc′ , le)) =
      inj₁ (c , s′ , trans (cong (λ q → R.exec q cp s) (sym (+-identityʳ c))) (ex 0)
           , pc-land prog fs s (instr-list (l-room n)) cc ft hv s′ (C.FlatCorrespondence.keep-all dc kr)
               (λ a _ → cong (λ mm → mm a) (C.FlatCorrespondence.KeepsRoles.kr-mem kr)) ra′ pc′ (λ _ → refl)
           , le)

-- D492: THE CHECK, with the moving limit (as on x86-64)
room-step-riscv64 : ∀ {hv : HeapView} prog fs s k → CompiledCorr hv prog fs s
  → C.FlatCorrespondence.HeapView.hstarted hv ≡ true
  → C.FlatCorrespondence.HeapView.hlim hv ≤ R.readReg (R.State.regs s) sp
  → C.FlatCorrespondence.HeapView.hfront hv ≤ C.FlatCorrespondence.HeapView.hlim hv
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-room k)
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv)
      × Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
                × CompiledCorr hv′ prog (flat-exec-instr (instr-room k) prog fs) s'
                × (C.FlatCorrespondence.HeapView.hfront hv′ + slots (Room.room-h k) ≤ C.FlatCorrespondence.HeapView.hlim hv′)
                × (C.FlatCorrespondence.HeapView.hlim hv′ + slots (Room.room-s k) ≤ R.readReg (R.State.regs s) sp))))
    ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
                × rhalted s' ≡ false
                × R.fetch (compile-trace prog) (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))
room-step-riscv64 {hv} prog fs s k cc st ls fl h ft sp<m = by-s (Room.room-s k) refl
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    i = instr-room k
    hh = Room.room-h k
    rest = compile-trace (drop (suc (fpc fs)) prog)
    H = heap-code hh
    halt-s : rhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fs₁ = flat-exec-instr i prog fs
    code-at : CodeAt cp (R.State.pc s) (compile-abstract i ++ rest)
    code-at n = trans (cong (R.fetch cp) (cong (_+ n) po)) (fetch-block-nth prog (fpc fs) n i ft)
    Res : Set₁
    Res = Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hfront hv′ ≡ C.FlatCorrespondence.HeapView.hfront hv)
      × (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ C.FlatCorrespondence.HeapView.hstarted hv)
      × (C.FlatCorrespondence.HeapView.hlim hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv)
      × Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c cp s ≡ just s')
                × CompiledCorr hv′ prog fs₁ s'
                × (C.FlatCorrespondence.HeapView.hfront hv′ + slots hh ≤ C.FlatCorrespondence.HeapView.hlim hv′)
                × (C.FlatCorrespondence.HeapView.hlim hv′ + slots (Room.room-s k) ≤ R.readReg (R.State.regs s) sp))))
      ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c cp s ≡ just s') × rhalted s' ≡ false
                × R.fetch cp (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))
    land : ∀ (hv′ : HeapView) (s′ : R.State)
         → C.FlatCorrespondence.FlatCorr hv′ fs s′
         → (∀ a → C.FlatCorrespondence.HeapView.lo hv ≤ a → R.State.memory s′ a ≡ R.State.memory s a)
         → rreg' s′ ra ≡ rreg' s ra
         → R.State.pc s′ ≡ R.State.pc s + length (compile-abstract i)
         → (∀ ℓ → C.FlatCorrespondence.HeapView.caddr hv′ ℓ ≡ C.FlatCorrespondence.HeapView.caddr hv ℓ)
         → CompiledCorr hv′ prog fs₁ s′
    land hv′ s′ d agr rae pce ca = record
      { dataCorr = record
          { head-eq = (λ ()) ; gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq d ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq d ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq d
          ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq d ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq d ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq d
          ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq d ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq d ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh d ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written d ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized d
          ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le d ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq d ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq d ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def d }
      ; pc-off = trans pce (trans (cong (_+ length (compile-abstract i)) po) (sym (blk-off-suc prog (fpc fs) i ft)))
      ; ret-eq = C.FlatCorrespondence.ret-agree-above (blk-off prog) (R.State.memory s) (R.State.memory s′)
                   (riscv64-link-claim s) (riscv64-link-claim s′) (flink fs) (stackMem (floc fs))
                   (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                   agr (λ a v le e → trans rae e) (C.FlatCorrespondence.FlatCorr.stack-eq dc) (ret-eq cc)
      ; code-eq = λ ℓ j f → trans (ca ℓ) (code-eq cc ℓ j f) }
    by-s : ∀ q → Room.room-s k ≡ q → Res
    by-s zero e = by-h (heap-part cp s hh rest dc st ls fl halt-s sp<m code-h)
      where
        code-h : CodeAt cp (R.State.pc s) (H ++ rest)
        code-h n = trans (code-at n) (cong (λ q → R.fetch (drop n (room-code′ hh q ++ rest)) zero) e)
        by-h : PartRun cp s (length H) (C.FlatCorrespondence.HeapView.hfront hv + slots hh ≤ C.FlatCorrespondence.HeapView.hlim hv) → Res
        by-h (inj₂ r) = inj₂ r
        by-h (inj₁ (c₁ , s₁ , ex₁ , kr₁ , ra₁ , pc₁ , lh)) =
          inj₁ (hv , refl , refl , Data.Nat.Properties.≤-refl , c₁ , s₁
               , trans (cong (λ q → R.exec q cp s) (sym (+-identityʳ c₁))) (ex₁ 0)
               , land hv s₁ (C.FlatCorrespondence.keep-all dc kr₁)
                   (λ a _ → cong (λ mm → mm a) (C.FlatCorrespondence.KeepsRoles.kr-mem kr₁)) ra₁
                   (trans pc₁ (cong (λ q → R.State.pc s + length (room-code′ hh q)) (sym e))) (λ _ → refl)
               , lh
               , subst (λ q → C.FlatCorrespondence.HeapView.hlim hv + slots q ≤ R.readReg (R.State.regs s) sp) (sym e)
                   (subst (_≤ R.readReg (R.State.regs s) sp) (sym (+-identityʳ _))
                     ls))
    by-s (suc q) e = by-w (lower-part cp s hh (suc q) (H ++ rest) dc st ls halt-s sp<m code-w)
      where
        W = lower-code hh (suc q)
        code-w : CodeAt cp (R.State.pc s) (W ++ (H ++ rest))
        code-w n = trans (code-at n) (cong (λ xs → R.fetch (drop n xs) zero)
                     (trans (cong (λ r → room-code′ hh r ++ rest) e) (++-assoc W H rest)))
        by-w : LowerRun hv fs cp s hh (suc q) ⊎ Exhausts cp s → Res
        by-w (inj₂ r) = inj₂ r
        by-w (inj₁ (hv′ , hf , hs , ll , fl′ , ca₂ , c₂ , s₂ , ex₂ , d₂ , halt₂ , ra₂ , mem₂ , pc₂ , lim₂)) =
          by-h (heap-part cp s₂ hh rest d₂ (trans hs st) ls₂ (fl′ fl) halt₂′ sp₂<m code-h)
          where
            halt₂′ : rhalted s₂ ≡ false
            halt₂′ = trans halt₂ halt-s
            -- the limit as the region's part left it, below the stack pointer, which it kept
            ls₂ : C.FlatCorrespondence.HeapView.hlim hv′ ≤ R.readReg (R.State.regs s₂) sp
            ls₂ = subst (C.FlatCorrespondence.HeapView.hlim hv′ ≤_)
                    (sym (trans (C.FlatCorrespondence.FlatCorr.sp-eq d₂) (sym (C.FlatCorrespondence.FlatCorr.sp-eq dc))))
                    (≤-trans (Data.Nat.Properties.m≤m+n _ _) lim₂)
            sp₂<m : R.readReg (R.State.regs s₂) sp < R.W.modulus
            sp₂<m = subst (_< R.W.modulus)
                      (sym (trans (C.FlatCorrespondence.FlatCorr.sp-eq d₂) (sym (C.FlatCorrespondence.FlatCorr.sp-eq dc)))) sp<m
            code-h : CodeAt cp (R.State.pc s₂) (H ++ rest)
            code-h n = trans (cong (R.fetch cp) (trans (cong (_+ n) pc₂) (+-assoc (R.State.pc s) (length W) n)))
                             (trans (code-w (length W + n)) (cong (λ xs → R.fetch xs zero) (drop-skip W (H ++ rest) n)))
            by-h : PartRun cp s₂ (length H) (C.FlatCorrespondence.HeapView.hfront hv′ + slots hh ≤ C.FlatCorrespondence.HeapView.hlim hv′) → Res
            by-h (inj₂ (c , s′ , ex , hs′ , f′)) = inj₂ (c₂ + c , s′ , trans (ex₂ c) ex , hs′ , f′)
            by-h (inj₁ (c₃ , s₃ , ex₃ , kr₃ , ra₃ , pc₃ , lh)) =
              inj₁ (hv′ , hf , hs , ll , c₂ + c₃ , s₃
                   , trans (ex₂ c₃) (trans (cong (λ x → R.exec x cp s₂) (sym (+-identityʳ c₃))) (ex₃ 0))
                   , land hv′ s₃ (C.FlatCorrespondence.keep-all d₂ kr₃)
                       (λ a le → trans (cong (λ mm → mm a) (C.FlatCorrespondence.KeepsRoles.kr-mem kr₃)) (mem₂ a le))
                       (trans ra₃ ra₂) pcE ca₂
                   , lh
                   , subst (λ x → C.FlatCorrespondence.HeapView.hlim hv′ + slots x ≤ R.readReg (R.State.regs s) sp) (sym e) lim₂)
              where
                pcE : R.State.pc s₃ ≡ R.State.pc s + length (compile-abstract i)
                pcE = trans pc₃ (trans (cong (_+ length H) pc₂)
                        (trans (+-assoc (R.State.pc s) (length W) (length H))
                          (cong (R.State.pc s +_) (trans (sym (length-++ W)) (cong (λ r → length (room-code′ hh r)) (sym e))))))
------------------------------------------------------------------------
-- Plan 0.107, D488: THE START ↔ the room check for `main`'s frame and the stack
-- it reserves (the check's own five instructions at `rsv + b`),
-- `addi sp, sp, -8b` (the outermost frame: `sim-thunk`, WITHOUT the spill —
-- nothing called the program), then the stack limit: `li t2, 8B ; sub t2, sp,
-- t2 ; lla t1, record ; sd t2, 0(t1)` (`sim-set-lim`). Nothing is owed at the
-- start, so the return rows are empty on both sides.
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
  st-a10 : ∀ p → (p + 9) + 1 ≡ p + 10
  st-a10 p = +-assoc p 9 1

start-step-riscv64 : ∀ {hv : HeapView} prog fs s bf rsv → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-start bf rsv))
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → fret fs ≡ []
  → C.FlatCorrespondence.HeapView.hstarted hv ≡ false
  → C.FlatCorrespondence.HeapView.lo hv ≡ R.readReg (R.State.regs s) sp
  → Σ ℕ (λ c → Σ R.State (λ s' → (R.exec (suc c) (compile-trace prog) s ≡ just s')
                × Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ true)
                    × (C.FlatCorrespondence.HeapView.hfront hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv′)
                    × (C.FlatCorrespondence.HeapView.hlim hv′ + slots rsv ≤ R.readReg (R.State.regs s') sp)
                    × CompiledCorr hv′ prog (flat-exec-instr (instr-ctrl (c-start bf rsv)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
                × rhalted s' ≡ false
                × R.fetch (compile-trace prog) (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))
-- the start's code, when its need is a word
start-fits-step : ∀ {hv : HeapView} prog fs s bf rsv → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-start bf rsv))
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → fret fs ≡ []
  → C.FlatCorrespondence.HeapView.hstarted hv ≡ false
  → C.FlatCorrespondence.HeapView.lo hv ≡ R.readReg (R.State.regs s) sp
  → room-fits? (rsv + bf) ≡ true
  → Σ ℕ (λ c → Σ R.State (λ s' → (R.exec (suc c) (compile-trace prog) s ≡ just s')
                × Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ true)
                    × (C.FlatCorrespondence.HeapView.hfront hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv′)
                    × (C.FlatCorrespondence.HeapView.hlim hv′ + slots rsv ≤ R.readReg (R.State.regs s') sp)
                    × CompiledCorr hv′ prog (flat-exec-instr (instr-ctrl (c-start bf rsv)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
                × rhalted s' ≡ false
                × R.fetch (compile-trace prog) (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))
-- D488: the need is a word (`room-fits?`), or the start's check is the call itself
start-step-riscv64 {hv} prog fs s bf rsv cc h ft sp<m nf nst lo-eq = fit (room-fits? (rsv + bf)) refl
  where
    fit : ∀ c → room-fits? (rsv + bf) ≡ c
        → Σ ℕ (λ c → Σ R.State (λ s' → (R.exec (suc c) (compile-trace prog) s ≡ just s')
                × Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ true)
                    × (C.FlatCorrespondence.HeapView.hfront hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv′)
                    × (C.FlatCorrespondence.HeapView.hlim hv′ + slots rsv ≤ R.readReg (R.State.regs s') sp)
                    × CompiledCorr hv′ prog (flat-exec-instr (instr-ctrl (c-start bf rsv)) prog fs) s')))
          ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c (compile-trace prog) s ≡ just s')
                × rhalted s' ≡ false
                × R.fetch (compile-trace prog) (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))
    fit true  e = start-fits-step {hv} prog fs s bf rsv cc h ft sp<m nf nst lo-eq e
    fit false e = inj₂ (0 , s , refl , trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h
                       , trans (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-start bf rsv)) ft))
                               (cong (λ c → R.fetch ((fits-or-out c (room-code (rsv + bf)) ++ start-tail bf rsv)
                                                      ++ compile-trace (drop (suc (fpc fs)) prog)) zero) e))

start-fits-step {hv} prog fs s bf rsv cc h ft sp<m nf nst lo-eq e =
  go (R.readReg (R.State.regs q2) t1 <ᵇ R.readReg (R.State.regs q2) t2) refl
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    i = instr-ctrl (c-start bf rsv)
    B = rsv
    k = B + bf
    p = R.State.pc s
    k<m : slots k < R.W.modulus
    k<m = <ᵇ⇒< (slots k) R.W.modulus (subst Data.Bool.T (sym e) tt)
    halt-s : rhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    at : ∀ n q → q ≡ p + n
       → R.fetch cp q ≡ R.fetch (drop n ((room-code k ++ start-tail bf rsv) ++ compile-trace (drop (suc (fpc fs)) prog))) zero
    at n q eq = trans (trans (cong (R.fetch cp) (trans eq (cong (_+ n) po))) (fetch-block-nth prog (fpc fs) n i ft))
                      (cong (λ c → R.fetch (drop n ((fits-or-out c (room-code k) ++ start-tail bf rsv) ++ compile-trace (drop (suc (fpc fs)) prog))) zero) e)
    sp₀ = R.readReg (R.State.regs s) sp
    fr₀ = R.readReg (R.State.regs s) s2
    f0 : R.fetch cp p ≡ just (sub t1 sp s2)
    f0 = at 0 p (sym (+-identityʳ p))
    q1 : R.State
    q1 = record s { regs = R.writeReg (R.State.regs s) t1 (sp₀ R.W.⊖ fr₀) ; pc = p + 1 }
    f1 : R.fetch cp (R.State.pc q1) ≡ just (li t2 (ℤ.+ slots k))
    f1 = at 1 (p + 1) refl
    q2 : R.State
    q2 = record q1 { regs = R.writeReg (R.State.regs q1) t2 (R.W.fromℤ (ℤ.+ slots k))
                   ; pc = R.State.pc q1 + 1 }
    f2 : R.fetch cp (R.State.pc q2) ≡ just (bgeu-fwd t1 t2)
    f2 = at 2 (R.State.pc q2) (room-a2 p)
    fr≤sp : fr₀ ≤ sp₀
    fr≤sp = subst (_≤ sp₀) (sym (C.FlatCorrespondence.FlatCorr.frontier-eq dc)) (C.FlatCorrespondence.sep dc)
    room-eq : R.readReg (R.State.regs q2) t1 ≡ sp₀ ∸ fr₀
    room-eq = R.WL.⊖≡∸ sp₀ fr₀ fr≤sp sp<m
    need-eq : R.readReg (R.State.regs q2) t2 ≡ slots k
    need-eq = R.WL.norm-id k<m
    f3 : R.fetch cp (R.State.pc q2 + 1) ≡ just (call-sym host-exhausted-symbol)
    f3 = at 3 (R.State.pc q2 + 1) (room-a3 p)
    f4 : R.fetch cp (suc (R.State.pc q2 + 1)) ≡ just local-1
    f4 = at 4 (suc (R.State.pc q2 + 1)) (room-a4 p)
    st0 : R.step-not-halted cp s ≡ just q1
    st0 = step-sub {cp} {s} {t1} {sp} {s2} f0
    st1 : R.step-not-halted cp q1 ≡ just q2
    st1 = step-li {cp} {q1} {t2} {ℤ.+ slots k} f1
    go : ∀ bb → (R.readReg (R.State.regs q2) t1 <ᵇ R.readReg (R.State.regs q2) t2) ≡ bb
       → Σ ℕ (λ c → Σ R.State (λ s' → (R.exec (suc c) cp s ≡ just s')
                × Σ HeapView (λ hv′ → (C.FlatCorrespondence.HeapView.hstarted hv′ ≡ true)
                    × (C.FlatCorrespondence.HeapView.hfront hv′ ≤ C.FlatCorrespondence.HeapView.hlim hv′)
                    × (C.FlatCorrespondence.HeapView.hlim hv′ + slots rsv ≤ R.readReg (R.State.regs s') sp)
                    × CompiledCorr hv′ prog (flat-exec-instr i prog fs) s')))
         ⊎ Σ ℕ (λ c → Σ R.State (λ s' → (R.exec c cp s ≡ just s')
                × rhalted s' ≡ false
                × R.fetch cp (R.State.pc s') ≡ just (call-sym host-exhausted-symbol)))
    go false lt = inj₁ (8 , q9 , exec9 , C.FlatCorrespondence.start-view dv L , refl , fl , limS
                       , record { dataCorr = d9 ; pc-off = pco ; ret-eq = retPost ; code-eq = code-eq cc })
      where
        hf = C.FlatCorrespondence.HeapView.hfront hv
        fitsk : slots k ≤ sp₀ ∸ fr₀
        fitsk = subst₂ _≤_ need-eq room-eq (nlt-≥ _ _ lt)
        le : hf + slots k ≤ sp₀
        le = subst (λ z → z + slots k ≤ sp₀) (C.FlatCorrespondence.FlatCorr.frontier-eq dc)
                   (subst (_≤ sp₀) (+-comm (slots k) fr₀) (m≤o∸n⇒m+n≤o (slots k) fr≤sp fitsk))
        q3 : R.State
        q3 = record q2 { pc = suc (R.State.pc q2 + 1) }
        q4 : R.State
        q4 = record q3 { pc = R.State.pc q3 + 1 }
        st2 : R.step-not-halted cp q2 ≡ just q3
        st2 = step-bgeu-taken {cp} {q2} {t1} {t2} f2 lt (find-local-1-past-call {cp} {R.State.pc q2 + 1} f3 f4)
        st3 : R.step-not-halted cp q3 ≡ just q4
        st3 = step-local-1 {cp} {q3} f4
        d4 = C.FlatCorrespondence.keep-all dc (C.keeps-t1-t2-riscv64 s (sp₀ R.W.⊖ fr₀) (R.W.fromℤ (ℤ.+ slots k)) _)
        -- THE FRAME
        kb : slots bf ≤ slots k
        kb = subst (slots bf ≤_) (sym (*-distribʳ-+ slot-size B bf)) (m≤n+m (slots bf) (slots B))
        hb : hf + slots bf ≤ sp₀
        hb = ≤-trans (+-monoʳ-≤ hf kb) le
        fits : slots bf ≤ sp₀
        fits = ≤-trans (m≤n+m (slots bf) hf) hb
        front-rsp : hf ≤ sp₀ ∸ slots bf
        front-rsp = m+n≤o⇒m≤o∸n hf hb
        lo′ : ℕ
        lo′ = C.FlatCorrespondence.HeapView.lo hv ⊓ (sp₀ ∸ slots bf)
        lo′≤lo : lo′ ≤ C.FlatCorrespondence.HeapView.lo hv
        lo′≤lo = m⊓n≤m (C.FlatCorrespondence.HeapView.lo hv) (sp₀ ∸ slots bf)
        lo′≤rsp : lo′ ≤ sp₀ ∸ slots bf
        lo′≤rsp = m⊓n≤n (C.FlatCorrespondence.HeapView.lo hv) (sp₀ ∸ slots bf)
        front-lo′ : C.FlatCorrespondence.Floor hv lo′
        front-lo′ = C.FlatCorrespondence.mkFloor (⊓-glb (C.FlatCorrespondence.HeapView.front-lo hv) front-rsp)
        dv = C.FlatCorrespondence.descend-view hv lo′ lo′≤lo front-lo′
        -- THE LIMIT IS `sp − 8b − 8B`, no borrow (the check put the frontier and the
        -- reserved stack below the frame)
        a1 : hf + slots B + slots bf ≤ sp₀
        a1 = subst (_≤ sp₀) (trans (cong (hf +_) (*-distribʳ-+ slot-size B bf)) (sym (+-assoc hf (slots B) (slots bf)))) le
        a2 : hf + slots B ≤ sp₀ ∸ slots bf
        a2 = m+n≤o⇒m≤o∸n (hf + slots B) a1
        a3 : slots B ≤ sp₀ ∸ slots bf
        a3 = ≤-trans (m≤n+m (slots B) hf) a2
        Lℕ = (sp₀ ∸ slots bf) ∸ slots B
        sb<m : sp₀ ∸ slots bf < R.W.modulus
        sb<m = ≤-<-trans (m∸n≤m sp₀ (slots bf)) sp<m
        L₀ = (sp₀ ∸ slots bf) R.W.⊖ R.W.fromℤ (ℤ.+ slots B)
        L-eq : L₀ ≡ Lℕ
        L-eq = trans (cong ((sp₀ ∸ slots bf) R.W.⊖_) (R.WL.norm-id (≤-<-trans a3 sb<m)))
                     (R.WL.⊖≡∸ (sp₀ ∸ slots bf) (slots B) a3 sb<m)
        fl : hf ≤ L₀
        fl = subst (hf ≤_) (sym L-eq) (m+n≤o⇒m≤o∸n hf a2)
        -- D491: the limit is `B` words below the frame's base
        limS : L₀ + slots B ≤ sp₀ ∸ slots bf
        limS = subst (λ z → z + slots B ≤ sp₀ ∸ slots bf) (sym L-eq) (Data.Nat.Properties.≤-reflexive (m∸n+n≡m a3))
        ll : L₀ ≤ lo′
        ll = subst (_≤ lo′) (sym L-eq)
               (⊓-glb (subst (Lℕ ≤_) (sym lo-eq) (≤-trans (m∸n≤m (sp₀ ∸ slots bf) (slots B)) (m∸n≤m sp₀ (slots bf))))
                      (m∸n≤m (sp₀ ∸ slots bf) (slots B)))
        e5 : R.State.pc q4 ≡ p + 5
        e5 = room-a5 p
        f5 : R.fetch cp (R.State.pc q4) ≡ just (addi sp sp (ℤ.-_ (ℤ.+ (slots bf))))
        f5 = at 5 (R.State.pc q4) e5
        q5 : R.State
        q5 = record q4 { regs = R.writeReg (R.State.regs q4) sp (sp₀ ∸ slots bf) ; pc = R.State.pc q4 + 1 }
        st4 : R.step-not-halted cp q4 ≡ just q5
        st4 = subst (λ w → R.step-not-halted cp q4
                           ≡ just (record q4 { regs = R.writeReg (R.State.regs q4) sp w
                                             ; pc = R.State.pc q4 + 1 }))
                    (R.WL.⊕-neg sp₀ (slots bf) fits sp<m)
                    (step-addi {cp} {q4} {sp} {sp} {ℤ.-_ (ℤ.+ (slots bf))} f5)
        fs₁ = flat-exec-instr i prog fs
        d5 : C.FlatCorrespondence.FlatCorr dv fs₁ q5
        d5 = C.FlatCorrespondence.sim-thunk bf fs q4 q5 d4 lo′ lo′≤lo front-lo′ lo′≤rsp fits
               (C.sets-role-riscv64 q4 role-sp _ _)
        -- THE LIMIT
        e6 : R.State.pc q4 + 1 ≡ p + 6
        e6 = trans (cong (_+ 1) e5) (st-a6 p)
        f6 : R.fetch cp (R.State.pc q5) ≡ just (li t2 (ℤ.+ slots B))
        f6 = at 6 (R.State.pc q5) e6
        q6 : R.State
        q6 = record q5 { regs = R.writeReg (R.State.regs q5) t2 (R.W.fromℤ (ℤ.+ slots B)) ; pc = R.State.pc q5 + 1 }
        st5 : R.step-not-halted cp q5 ≡ just q6
        st5 = step-li {cp} {q5} {t2} {ℤ.+ slots B} f6
        e7 : R.State.pc q5 + 1 ≡ p + 7
        e7 = trans (cong (_+ 1) e6) (st-a7 p)
        f7 : R.fetch cp (R.State.pc q6) ≡ just (sub t2 sp t2)
        f7 = at 7 (R.State.pc q6) e7
        L : ℕ
        L = R.readReg (R.State.regs q6) sp R.W.⊖ R.readReg (R.State.regs q6) t2
        q7 : R.State
        q7 = record q6 { regs = R.writeReg (R.State.regs q6) t2 L ; pc = R.State.pc q6 + 1 }
        st6 : R.step-not-halted cp q6 ≡ just q7
        st6 = step-sub {cp} {q6} {t2} {sp} {t2} f7
        e8 : R.State.pc q6 + 1 ≡ p + 8
        e8 = trans (cong (_+ 1) e7) (st-a8 p)
        f8 : R.fetch cp (R.State.pc q7) ≡ just (lla-sym t1 alloc-record-symbol)
        f8 = at 8 (R.State.pc q7) e8
        q8 : R.State
        q8 = record q7 { regs = R.writeReg (R.State.regs q7) t1 R.heap-base ; pc = R.State.pc q7 + 1 }
        st7 : R.step-not-halted cp q7 ≡ just q8
        st7 = step-lla-sym {cp} {q7} {t1} {alloc-record-symbol} f8
        e9 : R.State.pc q7 + 1 ≡ p + 9
        e9 = trans (cong (_+ 1) e8) (st-a9 p)
        f9 : R.fetch cp (R.State.pc q8) ≡ just (sd t2 t1 0)
        f9 = at 9 (R.State.pc q8) e9
        q9 : R.State
        q9 = record q8 { memory = R.writeMem (R.State.memory q8) (R.effectiveAddr (R.State.regs q8) t1 0)
                                    (R.readReg (R.State.regs q8) t2)
                       ; pc = R.State.pc q8 + 1 }
        st8 : R.step-not-halted cp q8 ≡ just q9
        st8 = step-sd {cp} {q8} {t2} {t1} {0} f9
        e10 : R.State.pc q8 + 1 ≡ p + 10
        e10 = trans (cong (_+ 1) e9) (st-a10 p)
        exec9 : R.exec 9 cp s ≡ just q9
        exec9 = trans (exec-1 {cp} {8} {s} {q1} halt-s st0 halt-s)
               (trans (exec-1 {cp} {7} {q1} {q2} halt-s st1 halt-s)
               (trans (exec-1 {cp} {6} {q2} {q3} halt-s st2 halt-s)
               (trans (exec-1 {cp} {5} {q3} {q4} halt-s st3 halt-s)
               (trans (exec-1 {cp} {4} {q4} {q5} halt-s st4 halt-s)
               (trans (exec-1 {cp} {3} {q5} {q6} halt-s st5 halt-s)
               (trans (exec-1 {cp} {2} {q6} {q7} halt-s st6 halt-s)
               (trans (exec-1 {cp} {1} {q7} {q8} halt-s st7 halt-s)
                      (exec-1 {cp} {0} {q8} {q9} halt-s st8 halt-s))))))))
        d7 = C.FlatCorrespondence.keep-all d5 (C.keeps-t2-riscv64 q5 (R.W.fromℤ (ℤ.+ slots B)) L _)
        sm : C.FlatCorrespondence.SetsMem q7 q9 R.heap-base L
        sm = subst (λ a′ → C.FlatCorrespondence.SetsMem q7 q9 a′ L) (+-identityʳ R.heap-base)
                   (C.sets-mem-t1-riscv64 q7 R.heap-base _ _ _)
        d9 = C.FlatCorrespondence.sim-set-lim fs₁ q7 q9 L d7 sm
        pco : R.State.pc q9 ≡ blk-off prog (fpc fs₁)
        pco = trans e10 (trans (cong (_+ 10) po)
                (sym (trans (blk-off-suc prog (fpc fs) i ft)
                            (cong (λ c → blk-off prog (fpc fs) + length (fits-or-out c (room-code k) ++ start-tail bf rsv)) e))))
        retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory q9) (riscv64-link-claim q9)
                    (flink fs₁) (C.FlatCorrespondence.frames-of (falloc fs₁)) (AllocState.marks (falloc fs₁)) (fret fs₁)
        retPost = subst (C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory q9) (riscv64-link-claim q9)
                           (flink fs₁) (C.FlatCorrespondence.frames-of (falloc fs₁)) (AllocState.marks (falloc fs₁)))
                        (sym nf) tt
    go true lt = inj₂ (3 , q3 , exec3 , halt-s , f3)
      where
        q3 : R.State
        q3 = record q2 { pc = R.State.pc q2 + 1 }
        st2 : R.step-not-halted cp q2 ≡ just q3
        st2 = step-bgeu-not {cp} {q2} {t1} {t2} f2 lt
        exec3 : R.exec 3 cp s ≡ just q3
        exec3 = trans (exec-1 {cp} {2} {s} {q1} halt-s st0 halt-s)
               (trans (exec-1 {cp} {1} {q1} {q2} halt-s st1 halt-s)
                      (exec-1 {cp} {0} {q2} {q3} halt-s st2 halt-s))

-- lea-slot: Output := &stack[slot] ↔ `addi a0, sp, slot*8`.
--
-- THE ONE PLACE riscv64 DIFFERS FROM x86-64 HERE, and it is plan 0.70's doing
-- rather than the ISA's: x86-64 computes this address with `lea`, which is not
-- an arithmetic instruction and so was never made modular. riscv64 has no `lea`
-- — it computes the address with `addi`, a real add — so the block-step needs
-- the ADDRESS NO-WRAP fact that x86-64's `lea` route never had to state. Same
-- class as `AddrNoWrap` (D087); a premise here until riscv64 has a
-- `ConcFlatSim` to supply it.
block-step-lea-slot : ∀ {hv : HeapView} prog fs s r slot → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-addr-slot slot) r)
  → slot < frame-slots (falloc fs)   -- B1.7b: the machine's slot gate, passed
  → R.readReg (R.State.regs s) sp + slot-to-disp slot < R.W.modulus
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-addr-slot slot) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-addr-slot slot) r)
block-step-lea-slot {hv} prog fs s r slot cc h ft slot<ns no-wrap rr ok =
  post , exec-eq , record { dataCorr = dataPost ; pc-off = pco' ; ret-eq = ret-ra prog (flat-exec-instr (instr-load (s-addr-slot slot) r) prog fs) s post (ra-miss (R.State.regs s) r _) (ret-at {prog} {mem = R.State.memory s} {LK = riscv64-link-claim s} G (ret-eq cc)) ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    G : flat-exec-instr (instr-load (s-addr-slot slot) r) prog fs ≡ straight-go (instr-load (s-addr-slot slot) r) fs
    G = slot-go (instr-load (s-addr-slot slot) r) prog fs refl slot<ns
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s)
             ≡ just (addi (reg-for r) sp (ℤ.+ (slot-to-disp slot)))
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-load (s-addr-slot slot) r) ft)
    -- `addi` computes `⊕` on a NORMED immediate; peel the norm (unconditional
    -- for `⊕`) and then the modularity (the no-wrap premise).
    addr-eq : R.readReg (R.State.regs s) sp R.W.⊕ R.W.fromℤ (ℤ.+ (slot-to-disp slot))
            ≡ R.readReg (R.State.regs s) sp + slot-to-disp slot
    addr-eq = trans (R.WL.⊕-normʳ (R.readReg (R.State.regs s) sp) (slot-to-disp slot))
                    (R.WL.⊕≡+ (R.readReg (R.State.regs s) sp) (slot-to-disp slot) no-wrap)
    post : R.State
    post = record s { regs = R.writeReg (R.State.regs s) (reg-for r)
                               (R.readReg (R.State.regs s) sp + slot-to-disp slot)
                    ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = subst (λ w → R.step-not-halted (compile-trace prog) s
                       ≡ just (record s { regs = R.writeReg (R.State.regs s) (reg-for r) w
                                        ; pc = R.State.pc s + 1 }))
                addr-eq
                (step-addi {compile-trace prog} {s} {(reg-for r)} {sp} {ℤ.+ (slot-to-disp slot)} fetch-rv)
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-load (s-addr-slot slot) r) prog fs) post
    dataPost = C.FlatCorrespondence.sim-lea-slot r slot fs s _ dc ok slot<ns (C.sets-role-at s r _ _ {C.FlatCorrespondence.load-dst rr (s-addr-slot slot) r (floc fs) ok})
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-addr-slot slot) r) prog fs))
    pco' = trans (trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-addr-slot slot) r) ft))) (cong (λ z → blk-off prog (fpc z)) (sym G))

------------------------------------------------------------------------
-- THE CONSTANT OPS (0.65 G2).
--
-- FLOATS ARE NO LONGER ABSENT HERE. `instr-load-const fits-float` used to emit
-- `unimp` — a TRAP — so there was no correspondence to state and riscv64 sat
-- below x86-64 on this route. That is D079's exact situation one arch over
-- (x86-64's clause was `ud2` until 2026-08-03), and it is fixed the same way:
-- a float constant is a 64-bit PATTERN, so it loads as an ordinary immediate.
------------------------------------------------------------------------

-- load-const (int): Output := SV-Lit fits-int v ↔ `li a0, v`. Shares
-- `block-step-li` with the tag/reg-op loads, so the phase-D range obligation
-- arrives the same way.
-- D115: the payload is a `ℤ` and the machine MATERIALISES it at its own
-- width. No new premise: `word-eq` already pins it.
bits-eq : 8 * FrameSemantics.frame-word FS ≡ 64
bits-eq = cong (8 *_) word-eq

block-step-load-const : ∀ {hv : HeapView} prog fs s r (v : ℤ.ℤ) → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-const fits-int v) r)
  → AbstractExec.lit-value {FS} fits-int v < R.W.modulus
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-const fits-int v) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-const fits-int v) r)
block-step-load-const {hv} prog fs s r v cc h ft fits rr ok =
  block-step-li prog fs s (instr-load (s-const fits-int v) r) (reg-for r) (IntW.fromℤ v) cc h ft refl fits64 refl (refl , refl , refl , refl) (ra-miss (R.State.regs s) r _)
    (C.FlatCorrespondence.sim-load-const r v fs s _ (dataCorr cc) ok sr)
  where
    -- Convert the WORD once, then transport only that. Generalising over the
    -- width instead would abstract the post-state too — riscv64's post state
    -- mentions the materialised value — and the metas become unsolvable.
    lv-eq : AbstractExec.lit-value {FS} fits-int v ≡ IntW.fromℤ v
    lv-eq = cong (λ b → OnceWord.Width.fromℤ b v) bits-eq
    fits64 : IntW.fromℤ v < R.W.modulus
    fits64 = subst (_< R.W.modulus) lv-eq fits
    sr : C.FlatCorrespondence.SetsRole s _ (role-of r) (C.FlatCorrespondence.lit-word (AbstractExec.lit-value {FS} fits-int v))
    sr = subst (λ w → C.FlatCorrespondence.SetsRole s _ (role-of r) (C.FlatCorrespondence.lit-word w))
               (sym lv-eq)
               (C.sets-role-at s r _ _ {C.FlatCorrespondence.load-dst rr (s-const fits-int v) r (floc fs) ok})

-- load-code-addr: Output := SV-Code n ↔ `lla a0, .L_thunk_n`. D103's FIRST
-- instance was here: `lla` used to write 0, so this block-step could not have
-- been stated truthfully before plan 0.70.
-- (`jix`, not `j`: `j` is RISC-V's unconditional-jump CONSTRUCTOR, and a bound
-- variable of that name shadows it into a pattern-match error.)
block-step-load-code-addr : ∀ {hv : HeapView} prog fs s r n jix → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-code n) r)
  → R.find-label (compile-trace prog) (thunk n) ≡ just jix
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-code n) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-code n) r)
block-step-load-code-addr {hv} prog fs s r n jix cc h ft fl rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-code-addr r n jix fs s _ dc ok (code-eq cc n jix fl) (C.sets-role-at s r _ _ {C.FlatCorrespondence.load-dst rr (s-code n) r (floc fs) ok})
                          ; pc-off = pco' ; ret-eq = ret-ra prog fs s post (ra-miss (R.State.regs s) r _) (ret-eq cc) ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (lla (reg-for r) n)
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-load (s-code n) r) ft)
    post : R.State
    post = record s { regs = R.writeReg (R.State.regs s) (reg-for r) jix ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-lla {compile-trace prog} {s} {(reg-for r)} {n} {jix} fetch-rv fl
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-code n) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-code n) r) ft))

-- plan 0.108: `out-nz` ↔ `sltu a0, zero, a0` (`snez a0, a0`): `0 <u a0` is
-- exactly `a0 ≠ 0`.
block-step-out-nz : ∀ {hv : HeapView} prog fs s w → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-reg-op out-nz)
  → readReg (regs (floc fs)) Output ≡ SV-Lit fits-int w
  → nz-gate (regs (floc fs)) ≡ true
  → R.readReg (R.State.regs s) a0 < R.W.modulus
  → BlockStep hv prog fs s (instr-reg-op out-nz)
block-step-out-nz {hv} prog fs s w cc h ft o-eq ok rng =
  -- D367: `out-nz` steps only on an `Int` word — `o-eq` says this is one.
  post , exec-eq , subst (λ fs' → CompiledCorr hv prog fs' post) (sym nz-eq) (record
    { dataCorr = subst (λ t → C.FlatCorrespondence.FlatCorr hv t post) (straight-pass (instr-reg-op out-nz) fs ok)
                       (C.FlatCorrespondence.sim-out-nz w fs s _ dc ok o-eq (C.sets-role-riscv64 s role-out _ _))
    ; pc-off = pco' ; ret-eq = ret-eq cc ; code-eq = code-eq cc })
  where
    nz-eq : flat-exec-instr (instr-reg-op out-nz) prog fs ≡ straight-go (instr-reg-op out-nz) fs
    nz-eq = trans (cong (λ v → do-nz v fs) o-eq) (straight-pass (instr-reg-op out-nz) fs ok)
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    x≡w : R.readReg (R.State.regs s) a0 ≡ w
    x≡w = trans (C.FlatCorrespondence.FlatCorr.out-eq dc (nz-out (regs (floc fs)) ok)) (cong (C.FlatCorrespondence.enc-sv hv) o-eq)
    t : ℕ
    t = if w Data.Nat.≡ᵇ 0 then 0 else 1
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (sltu a0 zero a0)
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-reg-op out-nz) ft)
    nz : ∀ (y : ℕ) → (if 0 Data.Nat.<ᵇ y then 1 else 0) ≡ (if y Data.Nat.≡ᵇ 0 then 0 else 1)
    nz zero    = refl
    nz (suc k) = refl
    val : (if 0 Data.Nat.<ᵇ R.readReg (R.State.regs s) a0 then 1 else 0) ≡ t
    val = trans (cong (λ y → if 0 Data.Nat.<ᵇ y then 1 else 0) x≡w) (nz w)
    post : R.State
    post = record s { regs = R.writeReg (R.State.regs s) a0 t ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = subst (λ z → R.step-not-halted (compile-trace prog) s
                       ≡ just (record s { regs = R.writeReg (R.State.regs s) a0 z
                                        ; pc = R.State.pc s + 1 }))
                val
                (step-sltu {compile-trace prog} {s} {a0} {zero} {a0} fetch-rv)
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : R.State.pc post ≡ blk-off prog (suc (fpc fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-reg-op out-nz) ft))


-- load-const (float): Output := SV-Lit fits-float v ↔ `li a0, <bits>`.
-- D079 applied to riscv64 (0.65 G2). Shares `block-step-li` with the int case,
-- so the phase-D range obligation arrives identically — and here it is TRUE BY
-- CONSTRUCTION (`float-bits` (as it was) is `primWord64ToNat` of a `Word64`), assumed only
-- because `Data.Word.Properties` states no such bound.
block-step-load-const-float : ∀ {hv : HeapView} prog fs s r (v : Decimal) → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-const fits-float v) r)
  -- Stated in the INTERFACE's language (`lit-value`, the machine's own
  -- materialisation) rather than the emitter's, so `BlockSteps` needs no
  -- adapter. `fmt-eq` converts, once, below.
  → AbstractExec.lit-value {FS} fits-float v < R.W.modulus
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-const fits-float v) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-const fits-float v) r)
block-step-load-const-float {hv} prog fs s r v cc h ft fits rr ok =
  block-step-li prog fs s (instr-load (s-const fits-float v) r) (reg-for r) (round binary64 v) cc h ft refl fits64 refl (refl , refl , refl , refl) (ra-miss (R.State.regs s) r _)
    (C.FlatCorrespondence.sim-load-const-float r v fs s _ (dataCorr cc) ok sr)
  where
    -- The premise speaks of `float-format FS`; `block-step-li` needs the
    -- emitter's concrete format. One `subst` each way, and `fmt-eq` is spent.
    -- (`subst`, not `rewrite`: `rewrite` would generalise `float-format FS`
    -- over the whole type and the abstraction fails.)
    fits64 : (round binary64) v < R.W.modulus
    fits64 = subst (λ F → round F v < R.W.modulus) fmt-eq fits
    sr : C.FlatCorrespondence.SetsRole s _ (role-of r) (C.FlatCorrespondence.lit-word (AbstractExec.lit-value {FS} fits-float v))
    sr = subst (λ F → C.FlatCorrespondence.SetsRole s _ (role-of r) (C.FlatCorrespondence.lit-word (round F v)))
               (sym fmt-eq)
               (C.sets-role-at s r _ _ {C.FlatCorrespondence.load-dst rr (s-const fits-float v) r (floc fs) ok})

------------------------------------------------------------------------
-- THE HEAP-INDIRECT ACCESSES (0.65 G2).
--
-- riscv64's `ld a0, 0(t0)` against x86-64's `mov rax, [rdi]`: the ONE textual
-- difference is that riscv64's addressing always carries a displacement, so the
-- base case reads `readReg t0 + 0` where x86-64's `base` mode reads `readReg
-- rdi` outright. `+-identityʳ` is the whole adapter.
------------------------------------------------------------------------

-- A HEAP STORE MISSES EVERY PENDING RETURN — x86-64's `ret-heap-store` at
-- riscv64's state type. Every return cell is at or above `lo`; the heap is
-- strictly below it.
ret-heap-store : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s : R.State)
                   (a : ℕ) (v : R.Word)
               → CompiledCorr hv prog fs s
               → a < C.FlatCorrespondence.HeapView.lo hv
               → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.writeMem (R.State.memory s) a v)
                            (riscv64-link-claim s) (flink fs)
                            (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
ret-heap-store {hv} prog fs s a v cc a<lo =
  C.FlatCorrespondence.ret-agree-above (blk-off prog) (R.State.memory s) (R.writeMem (R.State.memory s) a v)
    (riscv64-link-claim s) (riscv64-link-claim s) (flink fs)
    (stackMem (floc fs)) (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
    (λ c le → C.FlatCorrespondence.read-write-miss (R.State.memory s) a v c (λ eq → <⇒≢ (<-≤-trans a<lo le) (sym eq)))
    (λ c w le p → p)
    (C.FlatCorrespondence.FlatCorr.stack-eq (dataCorr cc)) (ret-eq cc)

-- load-indirect: Output := *Input1 ↔ `ld a0, 0(t0)`.

-- load-indirect-suc: Output := *(sucLoc Input1) ↔ `ld a0, 8(t0)`.

-- store-indirect: *Input1 := Output ↔ `sd a0, 0(t0)`.

-- store-indirect-suc: *(sucLoc Input1) := Output ↔ `sd a0, 8(t0)`.

-- plan 0.123 B.4 α: load-at k ↔ `ld a0, 8k(t0)`; the address is the slot law
-- iterated (`C.FlatCorrespondence.haddr-offset`).
block-step-load-at : ∀ {hv : HeapView} prog fs s r′ r k hl w → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-at r′ k)) r)
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
  → HDom hv (offsetHL hl k)
  → C.FlatCorrespondence.InMem (offsetHL hl k)
  → heapMem (floc fs) (offsetHL hl k) ≡ just w
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-at r′ k)) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-word (p-at r′ k)) r)
block-step-load-at {hv} prog fs s r′ r k hl w cc h ft i-eq live im h-eq rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-at r′ r k hl w fs s _ dc ok i-eq h-eq (C.sets-role-at s r _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-at r′ k)) r (floc fs) ok})
                          ; pc-off = pco' ; ret-eq = ret-ra prog fs s post (ra-miss (R.State.regs s) r _) (ret-eq cc) ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (ld (reg-for r) (reg-for r′) (slot-to-disp k))
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-load (s-word (p-at r′ k)) r) ft)
    t0-val : R.readReg (R.State.regs s) (reg-for r′) ≡ haddr hv hl
    t0-val = trans (reg-at dc r′ {C.FlatCorrespondence.load-src-valid rr (s-word (p-at r′ k)) r (floc fs) ok r′ refl}) (cong (C.FlatCorrespondence.enc-sv hv) i-eq)
    addr-eq : R.effectiveAddr (R.State.regs s) (reg-for r′) (slot-to-disp k) ≡ haddr hv (offsetHL hl k)
    addr-eq = trans (cong (_+ slot-to-disp k) t0-val) (sym (C.FlatCorrespondence.haddr-offset hv hl k))
    rd : R.readMem (R.State.memory s) (R.effectiveAddr (R.State.regs s) (reg-for r′) (slot-to-disp k))
       ≡ just (C.FlatCorrespondence.enc-sv hv w)
    rd = trans (cong (R.readMem (R.State.memory s)) addr-eq)
               (C.FlatCorrespondence.FlatCorr.heap-eq dc (offsetHL hl k) im h-eq)
    post : R.State
    post = record s { regs = R.writeReg (R.State.regs s) (reg-for r) (C.FlatCorrespondence.enc-sv hv w) ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-ld {compile-trace prog} {s} {(reg-for r)} {(reg-for r′)} {slot-to-disp k} {C.FlatCorrespondence.enc-sv hv w} fetch-rv rd
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-at r′ k)) r) ft))

-- plan 0.123 B.4 α: addr-at k ↔ `addi a0, t0, 8k` — a real add, so (as
-- `lea-slot`) the block-step takes the ADDRESS NO-WRAP fact; the arch's
-- `ConcFlatSim` supplies it (the address is a mapped cell's, below the frontier).
block-step-addr-at : ∀ {hv : HeapView} prog fs s r′ r k hl → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-addr-at r′ k) r)
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
  → in-block? (block-size (falloc fs)) (AtDynamic (offsetHL hl k)) ≡ true
  → R.readReg (R.State.regs s) (reg-for r′) + slot-to-disp k < R.W.modulus
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-addr-at r′ k) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-addr-at r′ k) r)
block-step-addr-at {hv} prog fs s r′ r k hl cc h ft i-eq ib no-wrap rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-addr-at r′ r k hl fs s post dc ok i-eq ib (C.sets-role-at s r _ _ {C.FlatCorrespondence.load-dst rr (s-addr-at r′ k) r (floc fs) ok})
                          ; pc-off = pco' ; ret-eq = ret-ra prog fs s post (ra-miss (R.State.regs s) r _) (ret-eq cc) ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s)
             ≡ just (addi (reg-for r) (reg-for r′) (ℤ.+ (slot-to-disp k)))
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-load (s-addr-at r′ k) r) ft)
    t0-val : R.readReg (R.State.regs s) (reg-for r′) ≡ haddr hv hl
    t0-val = trans (reg-at dc r′ {C.FlatCorrespondence.load-src-valid rr (s-addr-at r′ k) r (floc fs) ok r′ refl}) (cong (C.FlatCorrespondence.enc-sv hv) i-eq)
    addr-eq : R.readReg (R.State.regs s) (reg-for r′) R.W.⊕ R.W.fromℤ (ℤ.+ (slot-to-disp k))
            ≡ haddr hv (offsetHL hl k)
    addr-eq = trans (R.WL.⊕-normʳ (R.readReg (R.State.regs s) (reg-for r′)) (slot-to-disp k))
                    (trans (R.WL.⊕≡+ (R.readReg (R.State.regs s) (reg-for r′)) (slot-to-disp k) no-wrap)
                           (trans (cong (_+ slot-to-disp k) t0-val) (sym (C.FlatCorrespondence.haddr-offset hv hl k))))
    post : R.State
    post = record s { regs = R.writeReg (R.State.regs s) (reg-for r) (haddr hv (offsetHL hl k))
                    ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = subst (λ w → R.step-not-halted (compile-trace prog) s
                       ≡ just (record s { regs = R.writeReg (R.State.regs s) (reg-for r) w
                                        ; pc = R.State.pc s + 1 }))
                addr-eq
                (step-addi {compile-trace prog} {s} {(reg-for r)} {(reg-for r′)} {ℤ.+ (slot-to-disp k)} fetch-rv)
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-addr-at r′ k) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-addr-at r′ k) r) ft))

-- …and the no-wrap fact, from what the run already gives: the address is a
-- mapped cell's (`HDom`), so it is below the frontier, which is a register's
-- value, so a word (D766: `CompiledCorrespondence.InSpace.heap-range`, below `sp`, a frame base).
addr-at-no-wrap : ∀ {hv : HeapView} prog fs s r′ k hl → {vr : C.FlatCorrespondence.ValidReg (regs (floc fs)) r′} → CompiledCorr hv prog fs s
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
  → HDom hv (offsetHL hl k)
  → R.readReg (R.State.regs s) s2 < R.W.modulus
  → R.readReg (R.State.regs s) (reg-for r′) + slot-to-disp k < R.W.modulus
addr-at-no-wrap {hv} prog fs s r′ k hl {vr} cc i-eq live rr =
  subst (_< R.W.modulus) (sym eq) (<-trans (C.FlatCorrespondence.HeapView.dom-below hv live) fr)
  where
    dc = dataCorr cc
    t0-val : R.readReg (R.State.regs s) (reg-for r′) ≡ haddr hv hl
    t0-val = trans (reg-at dc r′ {vr}) (cong (C.FlatCorrespondence.enc-sv hv) i-eq)
    eq : R.readReg (R.State.regs s) (reg-for r′) + slot-to-disp k ≡ haddr hv (offsetHL hl k)
    eq = trans (cong (_+ slot-to-disp k) t0-val) (sym (C.FlatCorrespondence.haddr-offset hv hl k))
    fr : C.FlatCorrespondence.HeapView.hfront hv < R.W.modulus
    fr = subst (_< R.W.modulus) (C.FlatCorrespondence.FlatCorr.frontier-eq dc) rr

-- plan 0.123 B.4 α: store-at k ↔ `sd a0, 8k(t0)`, a cell of its block.
block-step-store-at : ∀ {hv : HeapView} prog fs s r r′ k hl → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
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
                                                    (riscv64-link-claim s) (flink fs)
                                                    (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                                           (cong₂ (R.writeMem (R.State.memory s)) (sym addr-eq) refl)
                                           (ret-heap-store prog fs s (haddr hv (offsetHL hl k)) _ cc
                                              (≤-trans (C.FlatCorrespondence.HeapView.dom-below hv live) (C.FlatCorrespondence.HeapView.front-lo hv)))
                          ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (sd (reg-for r) (reg-for r′) (slot-to-disp k))
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-store r (p-at r′ k)) ft)
    t0-val : R.readReg (R.State.regs s) (reg-for r′) ≡ haddr hv hl
    t0-val = trans (reg-at dc r′ {C.FlatCorrespondence.store-at-valid rr r r′ k (floc fs) ok}) (cong (C.FlatCorrespondence.enc-sv hv) i-eq)
    addr-eq : R.effectiveAddr (R.State.regs s) (reg-for r′) (slot-to-disp k) ≡ haddr hv (offsetHL hl k)
    addr-eq = trans (cong (_+ slot-to-disp k) t0-val) (sym (C.FlatCorrespondence.haddr-offset hv hl k))
    post : R.State
    post = record s { memory = R.writeMem (R.State.memory s)
                                 (R.effectiveAddr (R.State.regs s) (reg-for r′) (slot-to-disp k))
                                 (R.readReg (R.State.regs s) (reg-for r))
                    ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-sd {compile-trace prog} {s} {(reg-for r)} {(reg-for r′)} {slot-to-disp k} fetch-rv
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    post-eq : post ≡ R.mkstate (R.State.regs s)
                        (R.writeMem (R.State.memory s) (haddr hv (offsetHL hl k))
                           (C.FlatCorrespondence.enc-sv hv (readReg (regs (floc fs)) r)))
                        (R.State.pc s + 1) (R.State.halted s)
    post-eq = cong (λ m → R.mkstate (R.State.regs s) m (R.State.pc s + 1) (R.State.halted s))
                   (cong₂ (R.writeMem (R.State.memory s)) addr-eq (reg-at dc r {C.FlatCorrespondence.store-val-valid rr r (p-at r′ k) (floc fs) ok refl}))
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-at r′ k)) prog fs) post
    dataPost = subst (C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-at r′ k)) prog fs)) (sym post-eq)
                     (C.FlatCorrespondence.sim-store-at r r′ k hl fs s _ dc ok i-eq live ib guard im (C.sets-mem-riscv64 s _ _ _))
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-store r (p-at r′ k)) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-store r (p-at r′ k)) ft))

-- D470/D472: the allocator record's word k ↔ `lla t1, once_alloc_record ; ld a0, 8k(t1)`
-- / `… ; sd a0, 8k(t1)`: the record's symbol is `heap-base` in the model, where the record
-- is (`rec-cell-addr`); `t1` is no role's.
block-step-load-rec : ∀ {hv : HeapView} prog fs s r k w → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-rec k)) r)
  → heapMem (floc fs) (heap-loc (mkHeapRef 0) k) ≡ just w
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-rec k)) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
block-step-load-rec {hv} prog fs s r k w cc h ft h-eq rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-rec r k w fs s _ dc ok h-eq (C.sets-out-t1-at s r R.heap-base _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-rec k)) r (floc fs) ok})
                          ; pc-off = pco' ; ret-eq = ret-ra prog fs s post (ra-miss (R.writeReg (R.State.regs s) t1 R.heap-base) r _) (ret-eq cc) ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    f1 : R.fetch cp (R.State.pc s) ≡ just (lla-sym t1 alloc-record-symbol)
    f1 = trans (cong (R.fetch cp) po) (fetch-block-head prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft)
    q1 : R.State
    q1 = record s { regs = R.writeReg (R.State.regs s) t1 R.heap-base ; pc = R.State.pc s + 1 }
    f2 : R.fetch cp (R.State.pc q1) ≡ just (ld (reg-for r) t1 (slot-to-disp k))
    f2 = trans (cong (λ p → R.fetch cp (p + 1)) po) (fetch-block-2nd prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft)
    rd : R.readMem (R.State.memory q1) (R.effectiveAddr (R.State.regs q1) t1 (slot-to-disp k))
       ≡ just (C.FlatCorrespondence.enc-sv hv w)
    rd = trans (cong (R.readMem (R.State.memory s)) (sym (C.FlatCorrespondence.rec-cell-addr hv k (C.FlatCorrespondence.FlatCorr.dom-written dc (C.FlatCorrespondence.rec-cell k) h-eq))))
               (C.FlatCorrespondence.FlatCorr.heap-eq dc (C.FlatCorrespondence.rec-cell k) (λ ()) h-eq)
    post : R.State
    post = record q1 { regs = R.writeReg (R.State.regs q1) (reg-for r) (C.FlatCorrespondence.enc-sv hv w) ; pc = R.State.pc q1 + 1 }
    st1 : R.step-not-halted cp s ≡ just q1
    st1 = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f1
    st2 : R.step-not-halted cp q1 ≡ just post
    st2 = step-ld {cp} {q1} {(reg-for r)} {t1} {slot-to-disp k} {C.FlatCorrespondence.enc-sv hv w} f2 rd
    exec-eq : R.exec 2 cp s ≡ just post
    exec-eq = trans (exec-1 {cp} {1} {s} {q1} halt-s st1 halt-s) (exec-1 {cp} {0} {q1} {post} halt-s st2 halt-s)
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-rec k)) r) prog fs))
    pco' = trans (trans (cong (λ p → (p + 1) + 1) po) (+-assoc (blk-off prog (fpc fs)) 1 1))
                 (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft))

-- D770: …a word stored dead: the arch reads the word its store left (`rdead-def`)
block-step-load-rec-dead : ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-rec k)) r)
  → heapMem (floc fs) (heap-loc (mkHeapRef 0) k) ≡ nothing
  → LocState.rdead (floc fs) k ≡ true
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-rec k)) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
block-step-load-rec-dead {hv} prog fs s r k cc h ft h-eq d rr ok = go (C.FlatCorrespondence.FlatCorr.rdead-def dc k (λ ()) d)
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    f1 : R.fetch cp (R.State.pc s) ≡ just (lla-sym t1 alloc-record-symbol)
    f1 = trans (cong (R.fetch cp) po) (fetch-block-head prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft)
    q1 : R.State
    q1 = record s { regs = R.writeReg (R.State.regs s) t1 R.heap-base ; pc = R.State.pc s + 1 }
    f2 : R.fetch cp (R.State.pc q1) ≡ just (ld (reg-for r) t1 (slot-to-disp k))
    f2 = trans (cong (λ p → R.fetch cp (p + 1)) po) (fetch-block-2nd prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft)
    st1 : R.step-not-halted cp s ≡ just q1
    st1 = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f1
    go : C.FlatCorrespondence.RecDef (R.State.memory s) k → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
    go (rw , w′ , rd) =
      post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-rec-dead r k fs s _ dc ok h-eq d (C.sets-out-t1-at s r R.heap-base _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-rec k)) r (floc fs) ok})
                              ; pc-off = pco' ; ret-eq = ret-ra prog fs s post (ra-miss (R.writeReg (R.State.regs s) t1 R.heap-base) r _) (ret-eq cc) ; code-eq = code-eq cc }
      where
        post : R.State
        post = record q1 { regs = R.writeReg (R.State.regs q1) (reg-for r) w′ ; pc = R.State.pc q1 + 1 }
        st2 : R.step-not-halted cp q1 ≡ just post
        st2 = step-ld {cp} {q1} {(reg-for r)} {t1} {slot-to-disp k} {w′} f2 rd
        exec-eq : R.exec 2 cp s ≡ just post
        exec-eq = trans (exec-1 {cp} {1} {s} {q1} halt-s st1 halt-s) (exec-1 {cp} {0} {q1} {post} halt-s st2 halt-s)
        pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-rec k)) r) prog fs))
        pco' = trans (trans (cong (λ p → (p + 1) + 1) po) (+-assoc (blk-off prog (fpc fs)) 1 1))
                     (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-rec k)) r) ft))

block-step-store-rec : ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-store r (p-rec k))
  → RecW k
  → C.FlatCorrespondence.RegsReal → AbstractExec.store-ok? {FS} r (p-rec k) (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-store r (p-rec k))
block-step-store-rec {hv} prog fs s r k cc h ft lt rr ok =
  post , exec-eq , record { dataCorr = dataPost ; pc-off = pco'
                          ; ret-eq = subst (λ m → C.FlatCorrespondence.RetAddrs (blk-off prog) m
                                                    (riscv64-link-claim s) (flink fs)
                                                    (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                                           (cong₂ (R.writeMem (R.State.memory s)) (sym addr-eq) refl)
                                           (ret-heap-store prog fs s (haddr hv cell) _ cc
                                              (≤-trans (C.FlatCorrespondence.HeapView.dom-below hv live) (C.FlatCorrespondence.HeapView.front-lo hv)))
                          ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    cell = C.FlatCorrespondence.rec-cell k
    live = C.FlatCorrespondence.HeapView.rec-dom hv k lt
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    f1 : R.fetch cp (R.State.pc s) ≡ just (lla-sym t1 alloc-record-symbol)
    f1 = trans (cong (R.fetch cp) po) (fetch-block-head prog (fpc fs) (instr-store r (p-rec k)) ft)
    q1 : R.State
    q1 = record s { regs = R.writeReg (R.State.regs s) t1 R.heap-base ; pc = R.State.pc s + 1 }
    f2 : R.fetch cp (R.State.pc q1) ≡ just (sd (reg-for r) t1 (slot-to-disp k))
    f2 = trans (cong (λ p → R.fetch cp (p + 1)) po) (fetch-block-2nd prog (fpc fs) (instr-store r (p-rec k)) ft)
    addr-eq : R.effectiveAddr (R.State.regs q1) t1 (slot-to-disp k) ≡ haddr hv cell
    addr-eq = sym (C.FlatCorrespondence.rec-cell-addr hv k live)
    post : R.State
    post = record q1 { memory = R.writeMem (R.State.memory q1) (R.effectiveAddr (R.State.regs q1) t1 (slot-to-disp k))
                                  (R.readReg (R.State.regs q1) (reg-for r))
                     ; pc = R.State.pc q1 + 1 }
    st1 : R.step-not-halted cp s ≡ just q1
    st1 = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f1
    st2 : R.step-not-halted cp q1 ≡ just post
    st2 = step-sd {cp} {q1} {(reg-for r)} {t1} {slot-to-disp k} f2
    exec-eq : R.exec 2 cp s ≡ just post
    exec-eq = trans (exec-1 {cp} {1} {s} {q1} halt-s st1 halt-s) (exec-1 {cp} {0} {q1} {post} halt-s st2 halt-s)
    -- (D770: a written register stores its value's word, an unwritten one some word, stored dead)
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-rec k)) prog fs) post
    dataPost = by (reg-ok (regs (floc fs)) r) refl
      where
        by : ∀ b → reg-ok (regs (floc fs)) r ≡ b → C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-rec k)) prog fs) post
        by true e = subst (C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-rec k)) prog fs)) (sym post-eq)
                      (C.FlatCorrespondence.sim-store-rec r k fs s _ dc ok e lt (λ ()) (store-guard fs r cell) (C.sets-mem-t1-riscv64 s R.heap-base _ _ _))
          where
            post-eq : post ≡ R.mkstate (R.writeReg (R.State.regs s) t1 R.heap-base)
                                (R.writeMem (R.State.memory s) (haddr hv cell)
                                   (C.FlatCorrespondence.enc-sv hv (readReg (regs (floc fs)) r)))
                                ((R.State.pc s + 1) + 1) (R.State.halted s)
            post-eq = cong (λ m → R.mkstate (R.writeReg (R.State.regs s) t1 R.heap-base) m ((R.State.pc s + 1) + 1) (R.State.halted s))
                           (cong₂ (R.writeMem (R.State.memory s)) addr-eq (trans (C.t1-miss (R.State.regs s) r R.heap-base) (reg-at dc r {C.FlatCorrespondence.rec-val-valid rr r k (floc fs) ok e})))
        by false e = subst (C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-rec k)) prog fs)) (sym post-eq)
                       (C.FlatCorrespondence.sim-store-rec-dead r k fs s _ dc ok e lt (λ ()) (C.sets-mem-t1-riscv64 s R.heap-base _ _ _))
          where
            post-eq : post ≡ R.mkstate (R.writeReg (R.State.regs s) t1 R.heap-base)
                                (R.writeMem (R.State.memory s) (haddr hv cell) (R.readReg (R.State.regs q1) (reg-for r)))
                                ((R.State.pc s + 1) + 1) (R.State.halted s)
            post-eq = cong (λ m → R.mkstate (R.writeReg (R.State.regs s) t1 R.heap-base) m ((R.State.pc s + 1) + 1) (R.State.halted s))
                           (cong₂ (R.writeMem (R.State.memory s)) addr-eq refl)
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-store r (p-rec k)) prog fs))
    pco' = trans (trans (cong (λ p → (p + 1) + 1) po) (+-assoc (blk-off prog (fpc fs)) 1 1))
                 (sym (blk-off-suc prog (fpc fs) (instr-store r (p-rec k)) ft))

-- D454: a load and a store through a STACK pointer — the same instruction,
-- the slot of a live frame's window (the gate's outcome) in place of a cell
block-step-load-at-stack : ∀ {hv : HeapView} prog fs s r′ r k f q w → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-at r′ k)) r)
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtStack f q)
  → ExecFinal.frame-gate {FS} (falloc fs) k (just (AtStack f q)) ≡ just (AtStack f q)
  → LocState.stackMem (floc fs) f (k + q) ≡ just w
  → C.FlatCorrespondence.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-at r′ k)) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-word (p-at r′ k)) r)
block-step-load-at-stack {hv} prog fs s r′ r k f q w cc h ft i-eq g h-eq rr ok =
  post , exec-eq , record { dataCorr = C.FlatCorrespondence.sim-load-at-stack r′ r k f q w fs s _ dc ok i-eq g h-eq (C.sets-role-at s r _ _ {C.FlatCorrespondence.load-dst rr (s-word (p-at r′ k)) r (floc fs) ok})
                          ; pc-off = pco' ; ret-eq = ret-ra prog fs s post (ra-miss (R.State.regs s) r _) (ret-eq cc) ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (ld (reg-for r) (reg-for r′) (slot-to-disp k))
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-load (s-word (p-at r′ k)) r) ft)
    rd : R.readMem (R.State.memory s) (R.effectiveAddr (R.State.regs s) (reg-for r′) (slot-to-disp k))
       ≡ just (C.FlatCorrespondence.enc-sv hv w)
    rd = trans (cong (λ a → R.readMem (R.State.memory s) (a + slot-to-disp k)) (cong (R.readReg (R.State.regs s)) (C.reg-for-areg r′)))
               (C.FlatCorrespondence.stack-read r′ {C.FlatCorrespondence.load-src-valid rr (s-word (p-at r′ k)) r (floc fs) ok r′ refl} k f q w dc i-eq g h-eq)
    post : R.State
    post = record s { regs = R.writeReg (R.State.regs s) (reg-for r) (C.FlatCorrespondence.enc-sv hv w) ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-ld {compile-trace prog} {s} {(reg-for r)} {(reg-for r′)} {slot-to-disp k} {C.FlatCorrespondence.enc-sv hv w} fetch-rv rd
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-load (s-word (p-at r′ k)) r) ft))

block-step-store-at-stack : ∀ {hv : HeapView} prog fs s r r′ k f q → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-store r (p-at r′ k))
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtStack f q)
  → ExecFinal.frame-gate {FS} (falloc fs) k (just (AtStack f q)) ≡ just (AtStack f q)
  → C.FlatCorrespondence.RegsReal → AbstractExec.store-ok? {FS} r (p-at r′ k) (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-store r (p-at r′ k))
block-step-store-at-stack {hv} prog fs s r r′ k f q cc h ft i-eq g rr ok =
  post , exec-eq , record { dataCorr = dataPost ; pc-off = pco'
                          ; ret-eq = subst (λ m → C.FlatCorrespondence.RetAddrs (blk-off prog) m
                                                    (riscv64-link-claim s) (flink fs)
                                                    (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                                           (cong₂ (R.writeMem (R.State.memory s)) (sym addr-eq) refl)
                                           (C.FlatCorrespondence.ret-write-in-window (blk-off prog) (R.State.memory s)
                                              (riscv64-link-claim s) (riscv64-link-claim s)
                                              (flink fs) (LocState.stackMem (floc fs)) _ (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs) f (k + q)
                                              (C.FlatCorrespondence.gate-win (falloc fs) k f q g)
                                              -- the head row is a REGISTER claim: a memory write cannot touch it
                                              (λ c w ne p → p)
                                              (C.FlatCorrespondence.FlatCorr.stack-eq dc) (ret-eq cc))
                          ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (sd (reg-for r) (reg-for r′) (slot-to-disp k))
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-store r (p-at r′ k)) ft)
    addr-eq : R.effectiveAddr (R.State.regs s) (reg-for r′) (slot-to-disp k) ≡ frame-base FS f + slot-to-disp (k + q)
    addr-eq = trans (cong (λ a → a + slot-to-disp k) (cong (R.readReg (R.State.regs s)) (C.reg-for-areg r′))) (C.FlatCorrespondence.stack-addr r′ {C.FlatCorrespondence.store-at-valid rr r r′ k (floc fs) ok} k f q dc i-eq)
    post : R.State
    post = record s { memory = R.writeMem (R.State.memory s)
                                 (R.effectiveAddr (R.State.regs s) (reg-for r′) (slot-to-disp k))
                                 (R.readReg (R.State.regs s) (reg-for r))
                    ; pc = R.State.pc s + 1 }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    snh = step-sd {compile-trace prog} {s} {(reg-for r)} {(reg-for r′)} {slot-to-disp k} fetch-rv
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    post-eq : post ≡ R.mkstate (R.State.regs s)
                        (R.writeMem (R.State.memory s) (frame-base FS f + slot-to-disp (k + q))
                           (C.FlatCorrespondence.enc-sv hv (readReg (regs (floc fs)) r)))
                        (R.State.pc s + 1) (R.State.halted s)
    post-eq = cong (λ m → R.mkstate (R.State.regs s) m (R.State.pc s + 1) (R.State.halted s))
                   (cong₂ (R.writeMem (R.State.memory s)) addr-eq (reg-at dc r {C.FlatCorrespondence.store-val-valid rr r (p-at r′ k) (floc fs) ok refl}))
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-at r′ k)) prog fs) post
    dataPost = subst (C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-store r (p-at r′ k)) prog fs)) (sym post-eq)
                     (C.FlatCorrespondence.sim-store-at-stack r r′ k f q fs s _ dc ok i-eq g (C.sets-mem-riscv64 s _ _ _))
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr (instr-store r (p-at r′ k)) prog fs))
    pco' = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-store r (p-at r′ k)) ft))

------------------------------------------------------------------------
-- THE FRAME MOVERS (0.65 G2) — the three that touch no stack pointer.
------------------------------------------------------------------------

-- save-closure-reg: Closure := Input1 ↔ `mv s1, t0`.
block-step-save-closure-reg : ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just instr-save-closure-reg
  → reg-ok (regs (floc fs)) Input1 ≡ true
  → BlockStep hv prog fs s instr-save-closure-reg
block-step-save-closure-reg {hv} prog fs s cc h ft ok =
  block-step-mv prog fs s instr-save-closure-reg s1 t0 cc h ft refl (cong (λ b → fpc (save-closure-at b fs)) ok)
    (save-keeps (λ t → (C.FlatCorrespondence.frames-of (falloc t) ≡ C.FlatCorrespondence.frames-of (falloc fs)) × (AllocState.marks (falloc t) ≡ AllocState.marks (falloc fs)) × (fret t ≡ fret fs) × (flink t ≡ flink fs))
                (regRd (floc fs) Input1) fs (refl , refl , refl , refl) (refl , refl , refl , refl)) refl
    (C.FlatCorrespondence.sim-save-closure-reg fs s _ (dataCorr cc) ok (C.sets-role-riscv64 s role-clos _ _))

-- reclaim-to: EMITS NOTHING on either arch — it changes `next-slot`, not
-- `frame-slots`, so the machine does not move and every field is carried
-- across unchanged.

-- free: EMITS NOTHING (the bump allocator does not reuse the block), and the
-- flat step is the identity mod fpc: every field carried across unchanged.
block-step-free-heap : ∀ {hv : HeapView} prog fs s n → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-free-heap n)
  → (FlatMachine.block-base? {FS} n (readReg (regs (floc fs)) Input1) (falloc fs) Data.Bool.∧ reg-ok (regs (floc fs)) Input1) ≡ true
  → BlockStep hv prog fs s (instr-free-heap n)
block-step-free-heap {hv} prog fs s n cc h ft g =
  s , refl , subst (λ z → CompiledCorr hv prog z s) (sym (FlatMachine.straight-pass {FS} (instr-free-heap n) fs g)) (record
  { dataCorr = record { head-eq = (λ ()) ; gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq dc ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                      ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc
                      ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc
                      ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = λ hl e → C.FlatCorrespondence.FlatCorr.dom-written dc hl (AbstractExec.freeMem-just {FS} (readReg (regs (floc fs)) Input1) (heapMem (floc fs)) hl e) ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc
                      ; heap-eq = λ hl im e → C.FlatCorrespondence.FlatCorr.heap-eq dc hl im (AbstractExec.freeMem-just {FS} (readReg (regs (floc fs)) Input1) (heapMem (floc fs)) hl e)
                      ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
  ; pc-off = trans (pc-off cc)
             (sym (trans (blk-off-suc prog (fpc fs) (instr-free-heap n) ft) (+-identityʳ _)))
  ; ret-eq = ret-eq cc ; code-eq = code-eq cc })
  where dc = dataCorr cc

------------------------------------------------------------------------
-- THE WORKLIST OPS (0.65 G2). `init`/`check` EMIT NOTHING on both arches (the
-- simplified model: the proofs use Star-based reasoning, not loop mechanics);
-- `push`/`pop` are `store-at-slot`/`load-from-slot` under another name, and
-- reuse those sims exactly as x86-64 does.
------------------------------------------------------------------------


-- worklist-push ↔ `sd a0, slot*8(sp)` — `store-at-slot` under another name.

-- worklist-pop ↔ `ld a0, slot*8(sp)` — `load-from-slot` under another name.

------------------------------------------------------------------------
-- CONTROL FLOW (0.65 G2 / G1d step 3) — THE BRANCH-BLOCK LAW.
--
-- This is riscv64's real structural difference from x86-64, and it shows up as
-- a BLOCK LENGTH — or did: the (since deleted, plan 0.135) scratch branch was ONE
-- instruction here (`beq s3, zero, L`) against x86-64's `cmp rbx, 0 ; je L`
-- pair. `c-branch-tag-zero` is two on BOTH arches, but for different
-- reasons: x86-64 compares memory directly (`cmp [rdi], 0`), while RISC-V
-- must load first (`ld t1, 0(t0)`) because its compare takes registers.
--
-- That the generic `BlockStep` type absorbs a per-arch block length without
-- adaptation is exactly what plan 0.65's structural-difference #2 predicted.
------------------------------------------------------------------------

-- c-jmp ↔ `j L`.
block-step-c-jmp : ∀ {hv : HeapView} prog fs s n j₀ → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-jmp n))
  -- (the CONCRETE scan is no longer a premise: `find-label-corr` derives it
  -- from the abstract one, which is what the engine passes. Plan 0.65 G2.)
  → find-label prog n ≡ just j₀
  → BlockStep hv prog fs s (instr-ctrl (c-jmp n))
block-step-c-jmp {hv} prog fs s n j₀ cc h ft fl-eq = block-step
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-rv : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (j (once n))
    fetch-rv = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-ctrl (c-jmp n)) ft)
    post : R.State
    post = record s { pc = blk-off prog j₀ }
    snh : R.step-not-halted (compile-trace prog) s ≡ just post
    -- the CONCRETE scan agrees with the abstract one: a THEOREM
    -- (`FlatComposition.find-label-corr`), not a premise.
    fl-rv : R.find-label (compile-trace prog) (once n) ≡ just (blk-off prog j₀)
    fl-rv = find-label-corr prog n 0 j₀ fl-eq
    snh = step-j-found {compile-trace prog} {s} {once n} {blk-off prog j₀} fetch-rv fl-rv
    exec-eq : R.exec 1 (compile-trace prog) s ≡ just post
    exec-eq = exec-1 {compile-trace prog} {0} {s} {post} halt-s snh halt-s
    block-step : BlockStep hv prog fs s (instr-ctrl (c-jmp n))
    block-step rewrite fl-eq = post , exec-eq , record
      { dataCorr = record { head-eq = (λ ()) ; gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq dc ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                          ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc
                          ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc
                          ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written dc ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc
                          ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq dc
                          ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
      ; pc-off = refl ; ret-eq = ret-eq cc ; code-eq = code-eq cc }


-- c-branch-tag-zero ↔ `ld t1, 0(t0) ; beq t1, zero, L` — TWO instructions, as
-- on x86-64, but for a different reason: x86-64 compares memory in place
-- (`cmp [rdi], 0`); RISC-V's compare takes registers, so the tag is loaded
-- first.
block-step-c-branch-tag-zero : ∀ {hv : HeapView} prog fs s n loc k j₀ → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero n))
  → reg-ok (regs (floc fs)) Input1 ≡ true
  → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc
  → ExecFinal.frame-gate {FS} (falloc fs) 0 (just loc) ≡ just loc
  → readLoc (floc fs) loc ≡ just (SV-Tag k)
  → R.readMem (R.State.memory s) (R.effectiveAddr (R.State.regs s) t0 0) ≡ just k
  -- (the CONCRETE scan is no longer a premise: `find-label-corr` derives it
  -- from the abstract one, which is what the engine passes. Plan 0.65 G2.)
  → find-label prog n ≡ just j₀
  → BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
block-step-c-branch-tag-zero {hv} prog fs s n loc zero j₀ cc h ft k1 i-eq g r-eq rd fl-eq = result
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-ld : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (ld t1 t0 0)
    fetch-ld = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    post-ld : R.State
    post-ld = record s { regs = R.writeReg (R.State.regs s) t1 0 ; pc = R.State.pc s + 1 }
    step-ld' : R.step-not-halted (compile-trace prog) s ≡ just post-ld
    step-ld' = step-ld {compile-trace prog} {s} {t1} {t0} {0} {0} fetch-ld rd
    fetch-beq : R.fetch (compile-trace prog) (R.State.pc post-ld) ≡ just (beq t1 zero (once n))
    fetch-beq = trans (cong (λ p → R.fetch (compile-trace prog) (p + 1)) po)
                      (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    post : R.State
    post = record post-ld { pc = blk-off prog j₀ }
    step-b : R.step-not-halted (compile-trace prog) post-ld ≡ just post
    -- the CONCRETE scan agrees with the abstract one: a THEOREM
    -- (`FlatComposition.find-label-corr`), not a premise.
    fl-rv : R.find-label (compile-trace prog) (once n) ≡ just (blk-off prog j₀)
    fl-rv = find-label-corr prog n 0 j₀ fl-eq
    step-b = step-beq-taken {compile-trace prog} {post-ld} {t1} {zero} {once n} {blk-off prog j₀} fetch-beq refl fl-rv
    exec-eq : R.exec 2 (compile-trace prog) s ≡ just post
    exec-eq = trans (exec-1 {compile-trace prog} {1} {s} {post-ld} halt-s step-ld' halt-s)
                    (exec-1 {compile-trace prog} {0} {post-ld} {post} halt-s step-b halt-s)
    cond-eq : tag-test (flat-read-tag (falloc fs) (floc fs)) ≡ just true
    cond-eq = cong tag-test (trans (cong (λ b → ifRd b (flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc (readReg (regs (floc fs)) Input1))))) k1) (trans (cong (λ z → flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc z))) i-eq) (trans (cong (flat-read-at (floc fs)) g) r-eq)))
    result : BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
    result rewrite cond-eq | fl-eq = post , exec-eq , record
      { dataCorr = record { head-eq = (λ ()) ; gp-eq = (λ i re ok → trans (C.role-off-t1 s (role-gp i) 0) (C.FlatCorrespondence.FlatCorr.gp-eq dc i re ok)) ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                          ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc
                          ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc
                          ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written dc ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc
                          ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq dc
                          ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
      ; pc-off = refl ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
block-step-c-branch-tag-zero {hv} prog fs s n loc (suc m) j₀ cc h ft k1 i-eq g r-eq rd fl-eq = result
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-ld : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (ld t1 t0 0)
    fetch-ld = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    post-ld : R.State
    post-ld = record s { regs = R.writeReg (R.State.regs s) t1 (suc m) ; pc = R.State.pc s + 1 }
    step-ld' : R.step-not-halted (compile-trace prog) s ≡ just post-ld
    step-ld' = step-ld {compile-trace prog} {s} {t1} {t0} {0} {suc m} fetch-ld rd
    fetch-beq : R.fetch (compile-trace prog) (R.State.pc post-ld) ≡ just (beq t1 zero (once n))
    fetch-beq = trans (cong (λ p → R.fetch (compile-trace prog) (p + 1)) po)
                      (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    post : R.State
    post = record post-ld { pc = R.State.pc post-ld + 1 }
    step-b : R.step-not-halted (compile-trace prog) post-ld ≡ just post
    step-b = step-beq-not {compile-trace prog} {post-ld} {t1} {zero} {once n} fetch-beq refl
    exec-eq : R.exec 2 (compile-trace prog) s ≡ just post
    exec-eq = trans (exec-1 {compile-trace prog} {1} {s} {post-ld} halt-s step-ld' halt-s)
                    (exec-1 {compile-trace prog} {0} {post-ld} {post} halt-s step-b halt-s)
    cond-eq : tag-test (flat-read-tag (falloc fs) (floc fs)) ≡ just false
    cond-eq = cong tag-test (trans (cong (λ b → ifRd b (flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc (readReg (regs (floc fs)) Input1))))) k1) (trans (cong (λ z → flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc z))) i-eq) (trans (cong (flat-read-at (floc fs)) g) r-eq)))
    result : BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
    result rewrite cond-eq = post , exec-eq , record
      { dataCorr = record { head-eq = (λ ()) ; gp-eq = (λ i re ok → trans (C.role-off-t1 s (role-gp i) _) (C.FlatCorrespondence.FlatCorr.gp-eq dc i re ok)) ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                          ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc
                          ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc
                          ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written dc ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc
                          ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq dc
                          ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
      ; pc-off = trans (+-assoc (R.State.pc s) 1 1)
                       (trans (cong (_+ 2) po)
                              (sym (blk-off-suc prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)))
      ; ret-eq = ret-eq cc ; code-eq = code-eq cc }

------------------------------------------------------------------------
-- THE STACK-POINTER VARIANTS (0.65 G2). Same INSTRUCTIONS as the heap-indirect
-- four — the abstract `Input1` points at a stack slot rather than a heap cell,
-- so the address arrives through `slot-addr-linear` and `sp-eq` instead of
-- through `haddr`. riscv64's extra `+ 0` on the base case is again the only
-- textual difference.
------------------------------------------------------------------------


------------------------------------------------------------------------
-- THE STACK-POINTER MOVES AND THE HEAP BUMP (0.65 G2).
--
-- RISC-V has no `sub`-with-immediate and no `add`-with-immediate distinct from
-- `addi`, so BOTH directions are `addi sp, sp, ±slots n` — the negative one
-- reaching `⊖` through `⊕-neg-suc`. x86-64 needs
-- two different opcodes for the same pair.
------------------------------------------------------------------------

-- alloc-stack ↔ `addi sp, sp, -(slots n)`. The negative immediate reaches the
-- ℕ view through `⊕-neg`, which handles `slots n ≡ 0` and `suc _` uniformly —
-- worth having in `Once.Word` rather than at each site, since every riscv64
-- decrement goes this way.

-- dealloc-stack ↔ `addi sp, sp, +(slots n)` — the other direction, one opcode
-- on RISC-V where x86-64 needs `add` against `sub`.

------------------------------------------------------------------------
-- THE NOT-TAKEN FALL-THROUGH (plan 0.65 G2).
--
-- A branch whose label is MISSING but which is NOT TAKEN never consults the
-- label, so it is an ordinary step and the engine dispatches it to a
-- LABEL-FREE block-step. That is why `BlockSteps` has this field at all.
--
-- The proof is the not-taken clause above with the label parameters
-- dropped — `beq` falls through on a non-zero tag whether or not the target
-- resolves, which is exactly the content.
------------------------------------------------------------------------

block-step-c-branch-tag-nz : ∀ {hv : HeapView} prog fs s n loc m → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero n))
  → reg-ok (regs (floc fs)) Input1 ≡ true
  → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc
  → ExecFinal.frame-gate {FS} (falloc fs) 0 (just loc) ≡ just loc
  → tag-test (readLoc (floc fs) loc) ≡ just false
  → R.readMem (R.State.memory s) (R.effectiveAddr (R.State.regs s) t0 0) ≡ just (suc m)
  → BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
block-step-c-branch-tag-nz {hv} prog fs s n loc m cc h ft k1 i-eq g r-eq rd = result
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-ld : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (ld t1 t0 0)
    fetch-ld = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    post-ld : R.State
    post-ld = record s { regs = R.writeReg (R.State.regs s) t1 (suc m) ; pc = R.State.pc s + 1 }
    step-ld' : R.step-not-halted (compile-trace prog) s ≡ just post-ld
    step-ld' = step-ld {compile-trace prog} {s} {t1} {t0} {0} {suc m} fetch-ld rd
    fetch-beq : R.fetch (compile-trace prog) (R.State.pc post-ld) ≡ just (beq t1 zero (once n))
    fetch-beq = trans (cong (λ p → R.fetch (compile-trace prog) (p + 1)) po)
                      (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)
    post : R.State
    post = record post-ld { pc = R.State.pc post-ld + 1 }
    step-b : R.step-not-halted (compile-trace prog) post-ld ≡ just post
    step-b = step-beq-not {compile-trace prog} {post-ld} {t1} {zero} {once n} fetch-beq refl
    exec-eq : R.exec 2 (compile-trace prog) s ≡ just post
    exec-eq = trans (exec-1 {compile-trace prog} {1} {s} {post-ld} halt-s step-ld' halt-s)
                    (exec-1 {compile-trace prog} {0} {post-ld} {post} halt-s step-b halt-s)
    cond-eq : tag-test (flat-read-tag (falloc fs) (floc fs)) ≡ just false
    cond-eq = trans (cong (λ b → tag-test (ifRd b (flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc (readReg (regs (floc fs)) Input1)))))) k1) (trans (cong (λ z → tag-test (flat-read-at (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc z)))) i-eq) (trans (cong (λ z → tag-test (flat-read-at (floc fs) z)) g) r-eq))
    result : BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
    result rewrite cond-eq = post , exec-eq , record
      { dataCorr = record { head-eq = (λ ()) ; gp-eq = (λ i re ok → trans (C.role-off-t1 s (role-gp i) _) (C.FlatCorrespondence.FlatCorr.gp-eq dc i re ok)) ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                          ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc
                          ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc
                          ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written dc ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc
                          ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq dc
                          ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
      ; pc-off = trans (+-assoc (R.State.pc s) 1 1)
                       (trans (cong (_+ 2) po)
                              (sym (blk-off-suc prog (fpc fs) (instr-ctrl (c-branch-tag-zero n)) ft)))
      ; ret-eq = ret-eq cc ; code-eq = code-eq cc }

------------------------------------------------------------------------
-- D642: THE REGISTER BRANCH, `beq/bne r, zero`. The register's word is 0
-- exactly where the abstract test answers the tag 0 (the engine's `w-eq`; `zero`
-- reads 0), so the machine jumps the abstract branch's way; taken, the label is
-- there. Only the pc moves, on both machines (`brr-close`).
private
  brr-close : ∀ {hv : HeapView} prog (fs : FlatState) (s : R.State) q p → CompiledCorr hv prog fs s → p ≡ blk-off prog q
            → CompiledCorr hv prog (record fs { fpc = q }) (record s { pc = p })
  brr-close {hv} prog fs s q p cc pq = record
    { dataCorr = record { head-eq = (λ ()) ; gp-eq = C.FlatCorrespondence.FlatCorr.gp-eq dc ; in1-eq = C.FlatCorrespondence.FlatCorr.in1-eq dc ; out-eq = C.FlatCorrespondence.FlatCorr.out-eq dc
                        ; clos-eq = C.FlatCorrespondence.FlatCorr.clos-eq dc ; halt-eq = C.FlatCorrespondence.FlatCorr.halt-eq dc ; sp-eq = C.FlatCorrespondence.FlatCorr.sp-eq dc ; frontier-eq = C.FlatCorrespondence.FlatCorr.frontier-eq dc ; dom-fresh = C.FlatCorrespondence.FlatCorr.dom-fresh dc ; dom-written = C.FlatCorrespondence.FlatCorr.dom-written dc ; dom-sized = C.FlatCorrespondence.FlatCorr.dom-sized dc ; heap-eq = C.FlatCorrespondence.FlatCorr.heap-eq dc
                        ; lo-le = C.FlatCorrespondence.FlatCorr.lo-le dc ; stack-eq = C.FlatCorrespondence.FlatCorr.stack-eq dc ; lim-eq = C.FlatCorrespondence.FlatCorr.lim-eq dc ; rdead-def = C.FlatCorrespondence.FlatCorr.rdead-def dc }
    ; pc-off = pq ; ret-eq = ret-eq cc ; code-eq = code-eq cc }
    where dc = dataCorr cc

  brr-taken : ∀ {hv : HeapView} prog fs s c z m jt → blk-len (instr-ctrl (c-branch-reg c z m)) ≡ 1 → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
            → R.step-not-halted (compile-trace prog) s ≡ just (record s { pc = blk-off prog jt })
            → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) c) ≡ just true → find-label prog m ≡ just jt
            → BlockStep hv prog fs s (instr-ctrl (c-branch-reg c z m))
  brr-taken {hv} prog fs s c z m jt bl cc h st a-eq fl =
    _ , subst (λ k → R.exec k (compile-trace prog) s ≡ just (record s { pc = blk-off prog jt })) (sym bl)
          (exec-1 {compile-trace prog} {0} {s} {record s { pc = blk-off prog jt }} halt-s st halt-s)
      , subst (λ f → CompiledCorr hv prog f (record s { pc = blk-off prog jt })) (sym flat-eq) (brr-close prog fs s jt (blk-off prog jt) cc refl)
    where
      halt-s : R.State.halted s ≡ false
      halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h
      flat-eq : flat-exec-instr (instr-ctrl (c-branch-reg c z m)) prog fs ≡ record fs { fpc = jt }
      flat-eq = trans (cong (λ b → FlatMachine.do-branch-test {FS} b m prog fs) a-eq) (cong (λ mj → FlatMachine.do-jump {FS} mj fs) fl)

  brr-not : ∀ {hv : HeapView} prog fs s c z m → blk-len (instr-ctrl (c-branch-reg c z m)) ≡ 1 → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
          → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z m))
          → R.step-not-halted (compile-trace prog) s ≡ just (record s { pc = R.State.pc s + 1 })
          → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) c) ≡ just false
          → BlockStep hv prog fs s (instr-ctrl (c-branch-reg c z m))
  brr-not {hv} prog fs s c z m bl cc h ft st a-eq =
    _ , subst (λ k → R.exec k (compile-trace prog) s ≡ just (record s { pc = R.State.pc s + 1 })) (sym bl)
          (exec-1 {compile-trace prog} {0} {s} {record s { pc = R.State.pc s + 1 }} halt-s st halt-s)
      , subst (λ f → CompiledCorr hv prog f (record s { pc = R.State.pc s + 1 })) (sym flat-eq) (brr-close prog fs s (suc (fpc fs)) (R.State.pc s + 1) cc pco)
    where
      halt-s : R.State.halted s ≡ false
      halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h
      flat-eq : flat-exec-instr (instr-ctrl (c-branch-reg c z m)) prog fs ≡ record fs { fpc = suc (fpc fs) }
      flat-eq = cong (λ b → FlatMachine.do-branch-test {FS} b m prog fs) a-eq
      pco : R.State.pc s + 1 ≡ blk-off prog (suc (fpc fs))
      pco = trans (cong (_+ 1) (pc-off cc)) (sym (trans (blk-off-suc prog (fpc fs) (instr-ctrl (c-branch-reg c z m)) ft) (cong (blk-off prog (fpc fs) +_) bl)))

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  not-flip : ∀ {a b} → not a ≡ b → a ≡ not b
  not-flip {true}  refl = refl
  not-flip {false} refl = refl

  -- (plan 0.159 C13) the branch on a cell's word: `ld t3, 8k(r)`, then `beq`/`bne t3, zero`; `t3` is
  -- no role's (`corr-regs-agree`), and the return addresses read `ra` and memory, neither written
  mlen : ∀ r k z m → blk-len (instr-ctrl (c-branch-reg (cd-mem r k) z m)) ≡ 2
  mlen r k true  m = refl
  mlen r k false m = refl

  sm : R.State → ℕ → R.State
  sm s v = record s { regs = R.writeReg (R.State.regs s) t3 v ; pc = R.State.pc s + 1 }

  brm-close : ∀ {hv : HeapView} prog (fs : FlatState) (s : R.State) q v p → CompiledCorr hv prog fs s → p ≡ blk-off prog q
            → CompiledCorr hv prog (record fs { fpc = q }) (record (sm s v) { pc = p })
  brm-close {hv} prog fs s q v p cc pq = record
    { dataCorr = C.FlatCorrespondence.corr-regs-agree (record fs { fpc = q }) (record s { pc = p }) (record (sm s v) { pc = p })
                   (dataCorr (brr-close prog fs s q p cc pq)) (λ ρ → RF.keep-any t3 RF.no-t3 ρ (R.State.regs s) v) refl refl
    ; pc-off = pq ; ret-eq = ret-eq cc ; code-eq = code-eq cc }

  fm-head : ∀ {hv : HeapView} prog fs s r k z m → CompiledCorr hv prog fs s
          → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-mem r k) z m))
          → R.fetch (compile-trace prog) (R.State.pc s) ≡ just (ld t3 (reg-for r) (slot-to-disp k))
  fm-head prog fs s r k true  m cc ft = trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) true m)) ft)
  fm-head prog fs s r k false m cc ft = trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) false m)) ft)

  fm-b : ∀ {hv : HeapView} prog fs s r k m → CompiledCorr hv prog fs s
       → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-mem r k) true m))
       → R.fetch (compile-trace prog) (R.State.pc s + 1) ≡ just (beq t3 zero (once m))
  fm-b prog fs s r k m cc ft = trans (cong (λ p → R.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) true m)) ft)

  fm-n : ∀ {hv : HeapView} prog fs s r k m → CompiledCorr hv prog fs s
       → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-mem r k) false m))
       → R.fetch (compile-trace prog) (R.State.pc s + 1) ≡ just (bne t3 zero (once m))
  fm-n prog fs s r k m cc ft = trans (cong (λ p → R.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) false m)) ft)

  -- the load, then the jump to `p`
  brm-run : ∀ prog s v p → R.State.halted s ≡ false
          → R.step-not-halted prog s ≡ just (sm s v)
          → R.step-not-halted prog (sm s v) ≡ just (record (sm s v) { pc = p })
          → R.exec 2 prog s ≡ just (record (sm s v) { pc = p })
  brm-run prog s v p hs st1 st = trans (exec-1 {prog} {1} {s} {_} hs st1 hs) (exec-1 {prog} {0} {_} {_} hs st hs)

  -- (a two-instruction branch: a word into `t3`, then the jump; the cell-word test's, and a compare with a literal's, D918)
  brm-taken : ∀ {hv : HeapView} prog fs s c z m jt v → blk-len (instr-ctrl (c-branch-reg c z m)) ≡ 2 → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
            → R.step-not-halted (compile-trace prog) s ≡ just (sm s v)
            → R.step-not-halted (compile-trace prog) (sm s v) ≡ just (record (sm s v) { pc = blk-off prog jt })
            → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) c) ≡ just true → find-label prog m ≡ just jt
            → BlockStep hv prog fs s (instr-ctrl (c-branch-reg c z m))
  brm-taken {hv} prog fs s c z m jt v bl cc h st1 st a-eq fl =
    _ , subst (λ n → R.exec n (compile-trace prog) s ≡ just (record (sm s v) { pc = blk-off prog jt })) (sym bl)
              (brm-run (compile-trace prog) s v (blk-off prog jt) (trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h) st1 st)
      , subst (λ g → CompiledCorr hv prog g (record (sm s v) { pc = blk-off prog jt }))
              (sym (trans (cong (λ b → FlatMachine.do-branch-test {FS} b m prog fs) a-eq) (cong (λ mj → FlatMachine.do-jump {FS} mj fs) fl)))
              (brm-close prog fs s jt v (blk-off prog jt) cc refl)

  brm-not : ∀ {hv : HeapView} prog fs s c z m v → blk-len (instr-ctrl (c-branch-reg c z m)) ≡ 2 → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
          → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z m))
          → R.step-not-halted (compile-trace prog) s ≡ just (sm s v)
          → R.step-not-halted (compile-trace prog) (sm s v) ≡ just (record (sm s v) { pc = R.State.pc s + 1 + 1 })
          → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) c) ≡ just false
          → BlockStep hv prog fs s (instr-ctrl (c-branch-reg c z m))
  brm-not {hv} prog fs s c z m v bl cc h ft st1 st a-eq =
    _ , subst (λ n → R.exec n (compile-trace prog) s ≡ just (record (sm s v) { pc = R.State.pc s + 1 + 1 })) (sym bl)
              (brm-run (compile-trace prog) s v (R.State.pc s + 1 + 1) (trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h) st1 st)
      , subst (λ g → CompiledCorr hv prog g (record (sm s v) { pc = R.State.pc s + 1 + 1 }))
              (sym (cong (λ b → FlatMachine.do-branch-test {FS} b m prog fs) a-eq))
              (brm-close prog fs s (suc (fpc fs)) v (R.State.pc s + 1 + 1) cc
                 (trans (+-assoc (R.State.pc s) 1 1) (trans (cong (_+ 2) (pc-off cc))
                   (sym (trans (blk-off-suc prog (fpc fs) (instr-ctrl (c-branch-reg c z m)) ft) (cong (blk-off prog (fpc fs) +_) bl))))))

  brm : ∀ {hv : HeapView} prog fs s r k z m t v → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-mem r k) z m))
      → R.readMem (R.State.memory s) (R.readReg (R.State.regs s) (reg-for r) + slot-to-disp k) ≡ just v
      → FlatMachine.polar {FS} z (just (v ≡ᵇ 0)) ≡ just t
      → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) (cd-mem r k)) ≡ just t
      → (t ≡ true → Σ ℕ (λ jt → find-label prog m ≡ just jt))
      → BlockStep hv prog fs s (instr-ctrl (c-branch-reg (cd-mem r k) z m))
  brm prog fs s r k true m true v cc h ft rd e a-eq lbl =
    brm-taken prog fs s (cd-mem r k) true m (proj₁ (lbl refl)) v (mlen r k true m) cc h (step-ld {compile-trace prog} {s} {t3} {reg-for r} {slot-to-disp k} {v} (fm-head prog fs s r k true m cc ft) rd)
      (step-beq-taken {compile-trace prog} {sm s v} (fm-b prog fs s r k m cc ft) (just-inj e) (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))
      a-eq (proj₂ (lbl refl))
  brm prog fs s r k false m true v cc h ft rd e a-eq lbl =
    brm-taken prog fs s (cd-mem r k) false m (proj₁ (lbl refl)) v (mlen r k false m) cc h (step-ld {compile-trace prog} {s} {t3} {reg-for r} {slot-to-disp k} {v} (fm-head prog fs s r k false m cc ft) rd)
      (step-bne-taken {compile-trace prog} {sm s v} (fm-n prog fs s r k m cc ft) (not-flip (just-inj e)) (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))
      a-eq (proj₂ (lbl refl))
  brm prog fs s r k true m false v cc h ft rd e a-eq lbl =
    brm-not prog fs s (cd-mem r k) true m v (mlen r k true m) cc h ft (step-ld {compile-trace prog} {s} {t3} {reg-for r} {slot-to-disp k} {v} (fm-head prog fs s r k true m cc ft) rd)
      (step-beq-not {compile-trace prog} {sm s v} (fm-b prog fs s r k m cc ft) (just-inj e)) a-eq
  brm prog fs s r k false m false v cc h ft rd e a-eq lbl =
    brm-not prog fs s (cd-mem r k) false m v (mlen r k false m) cc h ft (step-ld {compile-trace prog} {s} {t3} {reg-for r} {slot-to-disp k} {v} (fm-head prog fs s r k false m cc ft) rd)
      (step-bne-not {compile-trace prog} {sm s v} (fm-n prog fs s r k m cc ft) (not-flip (just-inj e))) a-eq

  -- an answer of the test has the word read
  opnd-of : ∀ z (mo : Maybe ℕ) (f : ℕ → Bool) {t} → FlatMachine.polar {FS} z (Data.Maybe.Base.map f mo) ≡ just t → Σ ℕ (λ v → mo ≡ just v)
  opnd-of z     (just v) f e = v , refl
  opnd-of true  nothing  f ()
  opnd-of false nothing  f ()

  fx-b : ∀ {hv : HeapView} prog fs s r m → CompiledCorr hv prog fs s
       → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-tag r) true m))
       → R.fetch (compile-trace prog) (R.State.pc s) ≡ just (beq (reg-for r) zero (once m))
  fx-b prog fs s r m cc ft = trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) true m)) ft)

  fx-n : ∀ {hv : HeapView} prog fs s r m → CompiledCorr hv prog fs s
       → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-tag r) false m))
       → R.fetch (compile-trace prog) (R.State.pc s) ≡ just (bne (reg-for r) zero (once m))
  fx-n prog fs s r m cc ft = trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) false m)) ft)

  -- the engine's register (the role's) is the emitter's
  w-at : ∀ s r z t → FlatMachine.polar {FS} z (just (R.readReg (R.State.regs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg riscv64-roles r) ≡ᵇ 0)) ≡ just t
       → FlatMachine.polar {FS} z (just (R.readReg (R.State.regs s) (reg-for r) ≡ᵇ 0)) ≡ just t
  w-at s r z t e = subst (λ q → FlatMachine.polar {FS} z (just (R.readReg (R.State.regs s) q ≡ᵇ 0)) ≡ just t) (sym (C.reg-for-areg r)) e

-- (plan 0.165 C1) THE COMPARE-AND-BRANCH, one `b<cc>` on two registers (`cmpBr`): riscv64 branches on the
-- signed order and on equality directly, so the jump's condition is the engine's answer at the polarity, by
-- `not`'s involution alone (no flags, no bounds)
rgw : R.State → Reg → ℕ
rgw s a = R.readReg (R.State.regs s) a

ff : false ≡ true → ⊥
ff ()

if-swap : ∀ {A : Set} (c : Bool) (x y : A) → (if c then y else x) ≡ (if not c then x else y)
if-swap true  x y = refl
if-swap false x y = refl

nn : ∀ c {t} → just (not (not c)) ≡ just t → c ≡ t
nn c e = trans (sym (not-involutive c)) (just-inj e)

n1 : ∀ c {t} → just (not c) ≡ just t → not c ≡ t
n1 c e = just-inj e

nnn : ∀ c {t} → just (not (not (not c))) ≡ just t → not c ≡ t
nnn c e = trans (sym (not-involutive (not c))) (just-inj e)

brlen : ∀ o z a b ℓ → Data.List.foldr (λ _ → suc) 0 (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBr o z a b ℓ) ≡ 1
brlen c-eq true a b ℓ = refl
brlen c-eq false a b ℓ = refl
brlen c-ne true a b ℓ = refl
brlen c-ne false a b ℓ = refl
brlen c-lt true a b ℓ = refl
brlen c-lt false a b ℓ = refl
brlen c-ge true a b ℓ = refl
brlen c-ge false a b ℓ = refl
brlen c-gt true a b ℓ = refl
brlen c-gt false a b ℓ = refl
brlen c-le true a b ℓ = refl
brlen c-le false a b ℓ = refl

br-step : ∀ prog s o z a b ℓ rest t
        → R.fetch prog (R.State.pc s) ≡ R.fetch (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBr o z a b ℓ ++ rest) 0
        → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o (rgw s a) (rgw s b)))) ≡ just t
        → R.step-not-halted prog s ≡ (if t then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 }))
br-step prog s c-eq false a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (nn ((rgw s a) ≡ᵇ (rgw s b)) e))
br-step prog s c-ne false a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (trans (if-swap ((rgw s a) ≡ᵇ (rgw s b)) (R.jump-to prog s ℓ) (just (record s { pc = R.State.pc s + 1 }))) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (nnn ((rgw s a) ≡ᵇ (rgw s b)) e)))
br-step prog s c-lt false a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (nn ((rgw s a) R.W.<ˢ (rgw s b)) e))
br-step prog s c-ge false a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (trans (if-swap ((rgw s a) R.W.<ˢ (rgw s b)) (R.jump-to prog s ℓ) (just (record s { pc = R.State.pc s + 1 }))) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (nnn ((rgw s a) R.W.<ˢ (rgw s b)) e)))
br-step prog s c-gt false a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (nn ((rgw s b) R.W.<ˢ (rgw s a)) e))
br-step prog s c-le false a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (trans (if-swap ((rgw s b) R.W.<ˢ (rgw s a)) (R.jump-to prog s ℓ) (just (record s { pc = R.State.pc s + 1 }))) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (nnn ((rgw s b) R.W.<ˢ (rgw s a)) e)))
br-step prog s c-eq true a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (trans (if-swap ((rgw s a) ≡ᵇ (rgw s b)) (R.jump-to prog s ℓ) (just (record s { pc = R.State.pc s + 1 }))) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (n1 ((rgw s a) ≡ᵇ (rgw s b)) e)))
br-step prog s c-ne true a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (nn ((rgw s a) ≡ᵇ (rgw s b)) e))
br-step prog s c-lt true a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (trans (if-swap ((rgw s a) R.W.<ˢ (rgw s b)) (R.jump-to prog s ℓ) (just (record s { pc = R.State.pc s + 1 }))) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (n1 ((rgw s a) R.W.<ˢ (rgw s b)) e)))
br-step prog s c-ge true a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (nn ((rgw s a) R.W.<ˢ (rgw s b)) e))
br-step prog s c-gt true a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (trans (if-swap ((rgw s b) R.W.<ˢ (rgw s a)) (R.jump-to prog s ℓ) (just (record s { pc = R.State.pc s + 1 }))) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (n1 ((rgw s b) R.W.<ˢ (rgw s a)) e)))
br-step prog s c-le true a b ℓ rest t ft e = trans (fetch-exec {prog} {s} ft) (cong (λ q → if q then R.jump-to prog s ℓ else just (record s { pc = R.State.pc s + 1 })) (nn ((rgw s b) R.W.<ˢ (rgw s a)) e))

bits-64 : Once.Spec.Numerics.TargetNum.int-bits (Once.CCC.FrameSemantics.fs-numerics FS) ≡ 64
bits-64 = cong (8 *_) word-eq

-- (decision B) THE COMPARE WITH 0: `beqz`/`bnez` (the zero register), the tag test's code at the opposite
-- polarity; its answer the tag test's (the literal 0 read at 64 bits)
fz-b : ∀ {hv : HeapView} prog fs s r m → CompiledCorr hv prog fs s
     → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-zf r) false m))
     → R.fetch (compile-trace prog) (R.State.pc s) ≡ just (beq (reg-for r) zero (once m))
fz-b prog fs s r m cc ft = trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-zf r) false m)) ft)

fz-n : ∀ {hv : HeapView} prog fs s r m → CompiledCorr hv prog fs s
     → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-zf r) true m))
     → R.fetch (compile-trace prog) (R.State.pc s) ≡ just (bne (reg-for r) zero (once m))
fz-n prog fs s r m cc ft = trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-zf r) true m)) ft)

polar-not : ∀ z b → FlatMachine.polar {FS} z (just (not b)) ≡ FlatMachine.polar {FS} (not z) (just b)
polar-not true  b     = refl
polar-not false true  = refl
polar-not false false = refl

w-zf : ∀ s r z t → FlatMachine.polar {FS} z (condM s (cd-zf r)) ≡ just t
     → FlatMachine.polar {FS} (not z) (just (R.readReg (R.State.regs s) (reg-for r) ≡ᵇ 0)) ≡ just t
w-zf s r z t e =
  w-at s r (not z) t
    (trans (sym (polar-not z (R.readReg (R.State.regs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg riscv64-roles r) ≡ᵇ 0)))
           (subst (λ B → FlatMachine.polar {FS} z (just (not (R.readReg (R.State.regs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg riscv64-roles r) ≡ᵇ OnceWord.Width.norm B 0))) ≡ just t)
                  bits-64 e))

-- the engine's answer over the emitter's registers
w-cmp : ∀ s o r r′ z t → FlatMachine.polar {FS} z (condM s (cd-cmp o r (ro-reg r′))) ≡ just t
      → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o (rgw s (reg-for r)) (rgw s (reg-for r′))))) ≡ just t
w-cmp s o r r′ z t e =
  subst₂ (λ p q → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o (rgw s p) (rgw s q)))) ≡ just t)
         (sym (C.reg-for-areg r)) (sym (C.reg-for-areg r′))
         (subst (λ B → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word B o (rgw s (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg riscv64-roles r))
                                                                                        (rgw s (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg riscv64-roles r′))))) ≡ just t)
                bits-64 e)

-- (D918) …over a literal, read at 64 bits
w-lit : ∀ s o r n z t → FlatMachine.polar {FS} z (condM s (cd-cmp o r (ro-lit n))) ≡ just t
      → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o (rgw s (reg-for r)) (OnceWord.Width.norm 64 n)))) ≡ just t
w-lit s o r n z t e =
  subst (λ p → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o (rgw s p) (OnceWord.Width.norm 64 n)))) ≡ just t)
        (sym (C.reg-for-areg r))
        (subst (λ B → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word B o (rgw s (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg riscv64-roles r))
                                                                                       (OnceWord.Width.norm B n)))) ≡ just t)
               bits-64 e)

private
  brc : ∀ {hv : HeapView} prog fs s o r r′ z m t → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-cmp o r (ro-reg r′)) z m))
      → R.step-not-halted (compile-trace prog) s ≡ (if t then R.jump-to (compile-trace prog) s (once m) else just (record s { pc = R.State.pc s + 1 }))
      → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) (cd-cmp o r (ro-reg r′))) ≡ just t
      → (t ≡ true → Σ ℕ (λ jt → find-label prog m ≡ just jt))
      → BlockStep hv prog fs s (instr-ctrl (c-branch-reg (cd-cmp o r (ro-reg r′)) z m))
  brc prog fs s o r r′ z m true cc h ft st a-eq lbl =
    brr-taken prog fs s (cd-cmp o r (ro-reg r′)) z m (proj₁ (lbl refl)) (brlen o z (reg-for r) (reg-for r′) (once m)) cc h
      (trans st (trans (jump-to-exec {compile-trace prog} {s} {once m}) (cong (Once.Adequacy.ArchCorrectness.RiscV64.StepLemmas.land s) (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))))
      a-eq (proj₂ (lbl refl))
  brc prog fs s o r r′ z m false cc h ft st a-eq lbl =
    brr-not prog fs s (cd-cmp o r (ro-reg r′)) z m (brlen o z (reg-for r) (reg-for r′) (once m)) cc h ft st a-eq

  -- (D918) THE COMPARE WITH A LITERAL: 0 against the zero register, one `cmpBr`
  brc0 : ∀ {hv : HeapView} prog fs s o r z m t → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
       → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit 0)) z m))
       → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o (rgw s (reg-for r)) (OnceWord.Width.norm 64 0)))) ≡ just t
       → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) (cd-cmp o r (ro-lit 0))) ≡ just t
       → (t ≡ true → Σ ℕ (λ jt → find-label prog m ≡ just jt))
       → BlockStep hv prog fs s (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit 0)) z m))
  brc0 prog fs s o r z m true cc h ft e a-eq lbl =
    brr-taken prog fs s (cd-cmp o r (ro-lit 0)) z m (proj₁ (lbl refl)) (brlen o z (reg-for r) zero (once m)) cc h
      (trans (br-step (compile-trace prog) s o z (reg-for r) zero (once m) _ true
                (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit 0)) z m)) ft)) e)
         (trans (jump-to-exec {compile-trace prog} {s} {once m}) (cong (Once.Adequacy.ArchCorrectness.RiscV64.StepLemmas.land s) (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))))
      a-eq (proj₂ (lbl refl))
  brc0 prog fs s o r z m false cc h ft e a-eq lbl =
    brr-not prog fs s (cd-cmp o r (ro-lit 0)) z m (brlen o z (reg-for r) zero (once m)) cc h ft
      (br-step (compile-trace prog) s o z (reg-for r) zero (once m) _ false
         (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit 0)) z m)) ft)) e)
      a-eq

  -- …another: `li t3, n` (no role's register), then `cmpBr` on `t3`
  llen : ∀ o r k z m → blk-len (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit (suc k))) z m)) ≡ 2
  llen o r k z m = cong suc (brlen o z (reg-for r) t3 (once m))

  lit-v : ℕ → ℕ
  lit-v k = R.W.fromℤ (ℤ.+ suc k)

  lit-st1 : ∀ {hv : HeapView} prog fs s o r k z m → CompiledCorr hv prog fs s
          → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit (suc k))) z m))
          → R.step-not-halted (compile-trace prog) s ≡ just (sm s (lit-v k))
  lit-st1 prog fs s o r k z m cc ft =
    step-li {compile-trace prog} {s} {t3} {ℤ.+ suc k}
      (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit (suc k))) z m)) ft))

  lit-st2 : ∀ {hv : HeapView} prog fs s o r k z m t → CompiledCorr hv prog fs s
          → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit (suc k))) z m))
          → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o (rgw s (reg-for r)) (OnceWord.Width.norm 64 (suc k))))) ≡ just t
          → R.step-not-halted (compile-trace prog) (sm s (lit-v k))
            ≡ (if t then R.jump-to (compile-trace prog) (sm s (lit-v k)) (once m) else just (record (sm s (lit-v k)) { pc = R.State.pc s + 1 + 1 }))
  lit-st2 prog fs s o r k z m t cc ft e =
    br-step (compile-trace prog) (sm s (lit-v k)) o z (reg-for r) t3 (once m) _ t
      (trans (cong (λ p → R.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit (suc k))) z m)) ft))
      (subst₂ (λ a b → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o a b))) ≡ just t)
              (sym keepR) (sym (RF.write-hit (R.State.regs s) t3 (lit-v k) (λ ()))) e)
    where
      keepR : rgw (sm s (lit-v k)) (reg-for r) ≡ rgw s (reg-for r)
      keepR = subst (λ q → rgw (sm s (lit-v k)) q ≡ rgw s q) (sym (C.reg-for-areg r))
                (RF.keep-any t3 RF.no-t3 (role-of r) (R.State.regs s) (lit-v k))

  brl : ∀ {hv : HeapView} prog fs s o r k z m t → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit (suc k))) z m))
      → FlatMachine.polar {FS} z (just (not (Once.Arith.CmpOp.cmp-word 64 o (rgw s (reg-for r)) (OnceWord.Width.norm 64 (suc k))))) ≡ just t
      → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) (cd-cmp o r (ro-lit (suc k)))) ≡ just t
      → (t ≡ true → Σ ℕ (λ jt → find-label prog m ≡ just jt))
      → BlockStep hv prog fs s (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit (suc k))) z m))
  brl prog fs s o r k z m true cc h ft e a-eq lbl =
    brm-taken prog fs s (cd-cmp o r (ro-lit (suc k))) z m (proj₁ (lbl refl)) (lit-v k) (llen o r k z m) cc h (lit-st1 prog fs s o r k z m cc ft)
      (trans (lit-st2 prog fs s o r k z m true cc ft e)
             (trans (jump-to-exec {compile-trace prog} {sm s (lit-v k)} {once m})
                    (cong (Once.Adequacy.ArchCorrectness.RiscV64.StepLemmas.land (sm s (lit-v k))) (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))))
      a-eq (proj₂ (lbl refl))
  brl prog fs s o r k z m false cc h ft e a-eq lbl =
    brm-not prog fs s (cd-cmp o r (ro-lit (suc k))) z m (lit-v k) (llen o r k z m) cc h ft (lit-st1 prog fs s o r k z m cc ft)
      (lit-st2 prog fs s o r k z m false cc ft e) a-eq

block-step-c-branch-reg : FrameSemantics.fs-memop FS ≡ false
  → ∀ {hv : HeapView} prog fs s c z m t → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z m))
  → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) c) ≡ just t
  → FlatMachine.polar {FS} z (condM s c) ≡ just t
  → CondW s c
  → (t ≡ true → Σ ℕ (λ jt → find-label prog m ≡ just jt))
  → BlockStep hv prog fs s (instr-ctrl (c-branch-reg c z m))
block-step-c-branch-reg me prog fs s (cd-tag r) true m true cc h ft a-eq w-eq _ lbl =
  brr-taken prog fs s (cd-tag r) true m (proj₁ (lbl refl)) refl cc h
    (step-beq-taken {compile-trace prog} {s} (fx-b prog fs s r m cc ft) (just-inj (w-at s r true true w-eq)) (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))
    a-eq (proj₂ (lbl refl))
block-step-c-branch-reg me prog fs s (cd-tag r) true m false cc h ft a-eq w-eq _ lbl =
  brr-not prog fs s (cd-tag r) true m refl cc h ft (step-beq-not {compile-trace prog} {s} (fx-b prog fs s r m cc ft) (just-inj (w-at s r true false w-eq))) a-eq
block-step-c-branch-reg me prog fs s (cd-tag r) false m true cc h ft a-eq w-eq _ lbl =
  brr-taken prog fs s (cd-tag r) false m (proj₁ (lbl refl)) refl cc h
    (step-bne-taken {compile-trace prog} {s} (fx-n prog fs s r m cc ft) (not-flip (just-inj (w-at s r false true w-eq))) (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))
    a-eq (proj₂ (lbl refl))
block-step-c-branch-reg me prog fs s (cd-tag r) false m false cc h ft a-eq w-eq _ lbl =
  brr-not prog fs s (cd-tag r) false m refl cc h ft (step-bne-not {compile-trace prog} {s} (fx-n prog fs s r m cc ft) (not-flip (just-inj (w-at s r false false w-eq)))) a-eq
block-step-c-branch-reg me prog fs s (cd-zf r) false m true cc h ft a-eq w-eq _ lbl =
  brr-taken prog fs s (cd-zf r) false m (proj₁ (lbl refl)) refl cc h
    (step-beq-taken {compile-trace prog} {s} (fz-b prog fs s r m cc ft) (just-inj (w-zf s r false true w-eq)) (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))
    a-eq (proj₂ (lbl refl))
block-step-c-branch-reg me prog fs s (cd-zf r) false m false cc h ft a-eq w-eq _ lbl =
  brr-not prog fs s (cd-zf r) false m refl cc h ft (step-beq-not {compile-trace prog} {s} (fz-b prog fs s r m cc ft) (just-inj (w-zf s r false false w-eq))) a-eq
block-step-c-branch-reg me prog fs s (cd-zf r) true m true cc h ft a-eq w-eq _ lbl =
  brr-taken prog fs s (cd-zf r) true m (proj₁ (lbl refl)) refl cc h
    (step-bne-taken {compile-trace prog} {s} (fz-n prog fs s r m cc ft) (not-flip (just-inj (w-zf s r true true w-eq))) (find-label-corr prog m 0 (proj₁ (lbl refl)) (proj₂ (lbl refl))))
    a-eq (proj₂ (lbl refl))
block-step-c-branch-reg me prog fs s (cd-zf r) true m false cc h ft a-eq w-eq _ lbl =
  brr-not prog fs s (cd-zf r) true m refl cc h ft (step-bne-not {compile-trace prog} {s} (fz-n prog fs s r m cc ft) (not-flip (just-inj (w-zf s r true false w-eq)))) a-eq
block-step-c-branch-reg me prog fs s (cd-cmp o r (ro-reg r′)) z m t cc h ft a-eq w-eq cw lbl =
  brc prog fs s o r r′ z m t cc h ft
    (br-step (compile-trace prog) s o z (reg-for r) (reg-for r′) (once m) _ t
       (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r (ro-reg r′)) z m)) ft))
       (w-cmp s o r r′ z t w-eq))
    a-eq lbl
block-step-c-branch-reg me prog fs s (cd-mem r k) z m t cc h ft a-eq w-eq cw lbl =
  brm prog fs s r k z m t (proj₁ ov) cc h ft
    (trans (cong (λ q → R.readMem (R.State.memory s) (R.readReg (R.State.regs s) q + slot-to-disp k)) (C.reg-for-areg r)) (proj₂ ov))
    (subst (λ mo → FlatMachine.polar {FS} z (Data.Maybe.Base.map (_≡ᵇ 0) mo) ≡ just t) (proj₂ ov) w-eq) a-eq lbl
  where ov = opnd-of z _ (_≡ᵇ 0) w-eq
-- (D918) a literal: 0 the zero register, another formed in `t3`
block-step-c-branch-reg me prog fs s (cd-cmp o r (ro-lit zero)) z m t cc h ft a-eq w-eq cw lbl =
  brc0 prog fs s o r z m t cc h ft (w-lit s o r 0 z t w-eq) a-eq lbl
block-step-c-branch-reg me prog fs s (cd-cmp o r (ro-lit (suc k))) z m t cc h ft a-eq w-eq cw lbl =
  brl prog fs s o r k z m t cc h ft (w-lit s o r (suc k) z t w-eq) a-eq lbl
-- (D647) riscv64 reads no operand from memory: the run's fit check
block-step-c-branch-reg me prog fs s (cd-cmp o r (ro-at r′ k)) z m t cc h ft a-eq w-eq cw lbl =
  ⊥-elim (ff (subst (λ b → FlatMachine.opnds-fit {FS} b (FrameSemantics.fs-immop FS) (ro-at r′ k ∷ []) ≡ true) me (proj₂ (proj₂ cw))))

-- (D918) the literal compare's jump, after its `li t3` (the run's stuck case reads it, `ConcFlatSim`)
cmp-lit-step : ∀ {hv : HeapView} prog fs s o r k z m t → CompiledCorr hv prog fs s
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit (suc k))) z m))
  → FlatMachine.polar {FS} z (condM s (cd-cmp o r (ro-lit (suc k)))) ≡ just t
  → R.step-not-halted (compile-trace prog) (record s { regs = R.writeReg (R.State.regs s) t3 (R.W.fromℤ (ℤ.+ suc k)) ; pc = R.State.pc s + 1 })
    ≡ (if t then R.jump-to (compile-trace prog) (record s { regs = R.writeReg (R.State.regs s) t3 (R.W.fromℤ (ℤ.+ suc k)) ; pc = R.State.pc s + 1 }) (once m)
       else just (record s { regs = R.writeReg (R.State.regs s) t3 (R.W.fromℤ (ℤ.+ suc k)) ; pc = R.State.pc s + 1 + 1 }))
cmp-lit-step prog fs s o r k z m t cc ft e = lit-st2 prog fs s o r k z m t cc ft (w-lit s o r (suc k) z t e)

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

-- (plan 0.159 bool L1) `out-z` ↔ `seqz a0, a0`. Past its gate the value is a tag or an `Int` word, whose
-- machine word is itself, so the flipped tag is the machine's bit (`z-enc`).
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
      x = R.readReg (R.State.regs s) a0
      t = if x ≡ᵇ 0 then 1 else 0
      halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h
      post = record s { regs = R.writeReg (R.State.regs s) a0 t ; pc = R.State.pc s + 1 }
      f1 = trans (cong (R.fetch cp) po) (fetch-block-head prog (fpc fs) (instr-reg-op out-z) ft)
      st1 = fetch-exec {cp} {s} {seqz a0 a0} f1
      exec-eq = exec-1 {cp} {0} {s} {post} halt-s st1 halt-s
      xv = C.FlatCorrespondence.FlatCorr.out-eq (dataCorr cc) (z-∧l gk)
      val = trans (cong (λ y → if y ≡ᵇ 0 then 1 else 0) xv) (sym (z-enc hv (readReg (regs (floc fs)) Output) (z-∧r gk)))
      sr = subst (λ w → C.FlatCorrespondence.SetsRole s post role-out w) val (C.sets-role-riscv64 s role-out t (R.State.pc s + 1))
      pco = trans (cong (_+ 1) po) (sym (blk-off-suc prog (fpc fs) (instr-reg-op out-z) ft))
      pass = straight-pass (instr-reg-op out-z) fs gk
  in post , exec-eq
   , subst (λ u → CompiledCorr hv prog u post) (sym pass)
       (record { dataCorr = subst (λ u → C.FlatCorrespondence.FlatCorr hv u post) pass (C.FlatCorrespondence.sim-out-z fs s post (dataCorr cc) gk sr)
               ; pc-off = pco ; ret-eq = ret-eq cc ; code-eq = code-eq cc })

-- D643: the chain free: no code; the correspondence is the generic `chain-compiled`
block-step-free-chain : ∀ {hv : HeapView} prog fs s n {cf cl : AbstractReg} → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-free-chain n cf cl)
  → FlatMachine.gate-ok {FS} (instr-free-chain n cf cl) (floc fs) (falloc fs) ≡ true
  → LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-free-chain n cf cl) fs)) ≡ false
  → BlockStep hv prog fs s (instr-free-chain n cf cl)
block-step-free-chain {hv} prog fs s n {cf} {cl} cc h ft g nf =
  s , refl , subst (λ z → CompiledCorr hv prog z s) (sym (FlatMachine.straight-pass {FS} (instr-free-chain n cf cl) fs g))
    (chain-compiled prog fs s n {cf} {cl} cc nf (trans (pc-off cc) (sym (trans (blk-off-suc prog (fpc fs) (instr-free-chain n cf cl) ft) (+-identityʳ _)))))

------------------------------------------------------------------------
-- ALLOCATION (plan 0.65 G2) — `mv a0, s2 ; addi s2, s2, n*8`.
--
-- x86-64's `block-step-alloc-heap` with `s2` where it writes `%r15`, and one
-- field fewer in the post-state because riscv64 has no flags. The premise list
-- is the field's, verbatim: a view EXTENSION has to know the new block's
-- references are fresh and its cells unwritten, and `room` measures the bump
-- against the stack's HIGH-WATER MARK rather than the live `sp` — which is
-- what makes those cells provably unwritten (D085/D097).
--
-- The link register is untouched: both writes name a concrete register, so the
-- head row's claim carries by computation.
------------------------------------------------------------------------
-- (no abstract register is the frontier)
alloc-not-heap : ∀ r → role-of r ≡ role-heap → ⊥
alloc-not-heap Output ()
alloc-not-heap Input1 ()
alloc-not-heap (Gp i) ()

-- (plan 0.159) `mv d, s2 ; addi s2, s2, n*8`, the destination any register: the frontier is no abstract
-- register's (`alloc-not-heap`), so the `mv` keeps `s2` and the bump reads the old frontier.
-- (D834 option a, as on x86-64) THE CORE, wherever its two instructions sit: an alloc-heap's block, or past a bump's check
alloc-post : R.State → AbstractReg → ℕ → R.State
alloc-post s ar n = record s { regs = R.writeReg (R.writeReg (R.State.regs s) (reg-for ar) v₁) s2 (v₁ + slots n)
                             ; pc = R.State.pc s + 1 + 1 }
  where v₁ = R.readReg (R.State.regs s) s2

alloc-core : ∀ {hv : HeapView} (cp : Program) fs (s : R.State) ar n
  → (dc : C.FlatCorrespondence.FlatCorr hv fs s) → rhalted s ≡ false
  → R.fetch cp (R.State.pc s) ≡ just (mv (reg-for ar) s2)
  → R.fetch cp (R.State.pc s + 1) ≡ just (addi s2 s2 (ℤ.+ (slots n)))
  → Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.Realised riscv64-roles (role-of ar)
  → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) Input1)
  → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
  → (∀ i → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) (Gp i)))
  → (∀ hl → HDom hv hl → svm-below (next-heap-ref (falloc fs)) (heapMem (floc fs) hl))
  → (∀ (f : FrameSemantics.Frame FS) (k : Slot) → svm-below (next-heap-ref (falloc fs)) (stackMem (floc fs) f k))
  → (∀ hl → ref-id (heap-ref hl) ≡ next-heap-ref (falloc fs) → heapMem (floc fs) hl ≡ nothing)
  → (rm : C.FlatCorrespondence.Fresh hv n (R.readReg (R.State.regs s) sp))
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → (R.exec 2 cp s ≡ just (alloc-post s ar n))
    × C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm) (straight-go (instr-alloc-heap ar n) fs) (alloc-post s ar n)
alloc-core {hv} cp fs s ar n dc halt-s fetch-mv fetch-addi re wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm sp-fits =
  exec-eq , C.FlatCorrespondence.sim-alloc-heap ar n fs s _ dc wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm two
  where
    v₁ : ℕ
    v₁ = R.readReg (R.State.regs s) s2
    post-mv : R.State
    post-mv = record s { regs = R.writeReg (R.State.regs s) (reg-for ar) v₁ ; pc = R.State.pc s + 1 }
    step1 : R.step-not-halted cp s ≡ just post-mv
    step1 = step-mv {cp} {s} {reg-for ar} {s2} fetch-mv
    kept : R.readReg (R.State.regs post-mv) s2 ≡ v₁
    kept = C.FlatCorrespondence.SetsRole.off-role (C.sets-role-at s ar v₁ (R.State.pc s + 1) {re}) role-heap
             (λ e → alloc-not-heap ar (sym e))
    no-wrap : v₁ + slots n < R.W.modulus
    no-wrap = ≤-<-trans (subst (λ z → z + slots n ≤ R.readReg (R.State.regs s) sp)
                               (sym (C.FlatCorrespondence.FlatCorr.frontier-eq dc)) (C.FlatCorrespondence.Fresh.fr-room rm))
                        sp-fits
    wrap-free : v₁ R.W.⊕ R.W.fromℤ (ℤ.+ (slots n)) ≡ v₁ + slots n
    wrap-free = trans (R.WL.⊕-normʳ v₁ (slots n)) (R.WL.⊕≡+ v₁ (slots n) no-wrap)
    step2 : R.step-not-halted cp post-mv ≡ just (alloc-post s ar n)
    step2 = subst (λ w → R.step-not-halted cp post-mv
                         ≡ just (record post-mv { regs = R.writeReg (R.State.regs post-mv) s2 w ; pc = R.State.pc post-mv + 1 }))
                  wrap-free
                  (subst (λ u → R.step-not-halted cp post-mv
                                ≡ just (record post-mv { regs = R.writeReg (R.State.regs post-mv) s2 (u R.W.⊕ R.W.fromℤ (ℤ.+ (slots n)))
                                                       ; pc = R.State.pc post-mv + 1 }))
                         kept
                         (step-addi {cp} {post-mv} {s2} {s2} {ℤ.+ (slots n)} fetch-addi))
    exec-eq : R.exec 2 cp s ≡ just (alloc-post s ar n)
    exec-eq = trans (exec-1 {cp} {1} {s} {post-mv} halt-s step1 halt-s)
                    (exec-1 {cp} {0} {post-mv} {alloc-post s ar n} halt-s step2 halt-s)
    two : C.FlatCorrespondence.Sets2Roles s (alloc-post s ar n) (role-of ar) role-heap v₁ (v₁ + slots n)
    two = subst (λ q → C.FlatCorrespondence.Sets2Roles s (record s { regs = R.writeReg (R.writeReg (R.State.regs s) q v₁) s2 (v₁ + slots n)
                                                                   ; pc = R.State.pc s + 1 + 1 })
                                                       (role-of ar) role-heap v₁ (v₁ + slots n))
                (sym (C.reg-for-areg ar))
                (C.sets-2roles-riscv64 s (role-of ar) role-heap v₁ (v₁ + slots n) (R.State.pc s + 1 + 1) {re}
                   (alloc-not-heap ar))

block-step-alloc-heap : ∀ {hv : HeapView} prog fs s ar n → (cc : CompiledCorr hv prog fs s)
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-alloc-heap ar n)
  -- (plan 0.159) its destination past the gate, a register of the arch, so realised
  → FlatMachine.gate-ok {FS} (instr-alloc-heap ar n) (floc fs) (falloc fs) ≡ true
  → C.FlatCorrespondence.RegsReal
  → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) Input1)
  → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
  → (∀ i → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) (Gp i)))   -- plan 0.159 R4 (D531): the registers
  → (∀ hl → HDom hv hl → svm-below (next-heap-ref (falloc fs)) (heapMem (floc fs) hl))
  → (∀ (f : FrameSemantics.Frame FS) (k : Slot)
       → svm-below (next-heap-ref (falloc fs)) (stackMem (floc fs) f k))
  → (∀ hl → ref-id (heap-ref hl) ≡ next-heap-ref (falloc fs) → heapMem (floc fs) hl ≡ nothing)
  -- ROOM: the bump stays below `sp` (plan 0.123 A.4 step 4, as on x86-64).
  → (rm : C.FlatCorrespondence.Fresh hv n (R.readReg (R.State.regs s) sp))
  -- THE LAYOUT FITS IN THE ADDRESS SPACE (plan 0.70 phase C): `sp` is representable
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → BlockStep (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh (dataCorr cc)) rm)
              prog fs s (instr-alloc-heap ar n)
block-step-alloc-heap {hv} prog fs s ar n cc h ft gk rr wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm sp-fits =
  go (alloc-core cp fs s ar n dc halt-s fetch-mv fetch-addi (rr ar gk) wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm sp-fits)
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    I = instr-alloc-heap ar n
    halt-s : rhalted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    fetch-mv : R.fetch cp (R.State.pc s) ≡ just (mv (reg-for ar) s2)
    fetch-mv = trans (cong (R.fetch cp) po) (fetch-block-head prog (fpc fs) I ft)
    fetch-addi : R.fetch cp (R.State.pc s + 1) ≡ just (addi s2 s2 (ℤ.+ (slots n)))
    fetch-addi = trans (cong (λ p → R.fetch cp (p + 1)) po) (fetch-block-2nd prog (fpc fs) I ft)
    post = alloc-post s ar n
    go : (R.exec 2 cp s ≡ just post) × C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm) (straight-go I fs) post
       → BlockStep (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm) prog fs s I
    go (ex , d) = post , ex
      , subst (λ t → CompiledCorr (C.FlatCorrespondence.extend-view hv (next-heap-ref (falloc fs)) n (C.FlatCorrespondence.FlatCorr.dom-fresh dc) rm) prog t post) (sym (straight-pass I fs gk))
          (record { dataCorr = d
                  ; pc-off = trans (trans (cong (λ p → (p + 1) + 1) po) (+-assoc (blk-off prog (fpc fs)) 1 1))
                               (sym (blk-off-suc prog (fpc fs) I ft))
                  ; ret-eq = ret-ra prog fs s post (ra-miss (R.State.regs s) ar (R.readReg (R.State.regs s) s2)) (ret-eq cc)
                  ; code-eq = code-eq cc })

------------------------------------------------------------------------
-- THE BODY MARKER (plan 0.65 G2) — `label (thunk n) ; addi sp,sp,-8b ;
-- sd ra, 8b(sp)`, and THE SPILL is the third instruction.
--
-- x86-64's marker is two instructions and writes no memory: its `call` already
-- put the return address in the cell, so its head-row conversion (`just` to
-- `nothing`) is the identity. RISC-V's `jalr` left the address in `ra`, so the
-- conversion here is a REAL STORE, and it lands on the head pending return's
-- own cell — the slot D086 gave the call.
--
-- That store is legal for one reason and it is worth naming: the CALLER'S BASE
-- IS ONE SLOT ABOVE IT. That is `GapNext`, which lives in `RetAddrs` and not in
-- `StackWindows` — the windows thread their floor as a `≤`, so from them alone
-- the caller could start exactly on the cell being written. The premises
-- `no-link` and `pend` are what put the head row within reach; the engine
-- proves both from the run (`thunk-entry-link` / `thunk-entry-ret`: the ONLY
-- way to a body entry is a call).
------------------------------------------------------------------------
block-step-c-thunk : ∀ {hv : HeapView} prog fs s n b r rpc rest → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-entry n b))
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ R.readReg (R.State.regs s) sp ∸ slots b
  → slots b ≤ R.readReg (R.State.regs s) sp
  → frame-slots (falloc fs) ≡ 0
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → flink fs ≡ just r
  → fret fs ≡ rpc ∷ rest
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s (instr-ctrl (c-entry n b))
block-step-c-thunk {hv} prog fs s n b r rpc rest cc h ft lo' lo'≤lo front-lo' lo'≤sp fits
                   empty-frame sp<mod no-link pend =
  post-sd , exec-eq , record { dataCorr = dataPost ; pc-off = pco'
                             ; ret-eq = retPost ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    -- step 1: the body-entry label (pc only)
    fetch-lab : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (label (callee n))
    fetch-lab = trans (cong (R.fetch (compile-trace prog)) po)
                      (fetch-block-head prog (fpc fs) (instr-ctrl (c-entry n b)) ft)
    post-lab : R.State
    post-lab = record s { pc = R.State.pc s + 1 }
    step-lab : R.step-not-halted (compile-trace prog) s ≡ just post-lab
    step-lab = step-label {compile-trace prog} {s} {callee n} fetch-lab
    -- step 2: the reservation
    fetch-addi : R.fetch (compile-trace prog) (R.State.pc post-lab)
               ≡ just (addi sp sp (ℤ.-_ (ℤ.+ (slots b))))
    fetch-addi = trans (cong (λ q → R.fetch (compile-trace prog) (q + 1)) po)
                       (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-entry n b)) ft)
    post-addi : R.State
    post-addi = record s { regs = R.writeReg (R.State.regs s) sp
                                    (R.readReg (R.State.regs s) sp ∸ slots b)
                         ; pc = R.State.pc s + 1 + 1 }
    step-addi' : R.step-not-halted (compile-trace prog) post-lab ≡ just post-addi
    step-addi' = subst (λ w → R.step-not-halted (compile-trace prog) post-lab
                              ≡ just (record s { regs = R.writeReg (R.State.regs s) sp w
                                               ; pc = R.State.pc s + 1 + 1 }))
                       (R.WL.⊕-neg (R.readReg (R.State.regs s) sp) (slots b) fits sp<mod)
                       (step-addi {compile-trace prog} {post-lab} {sp} {sp}
                                  {ℤ.-_ (ℤ.+ (slots b))} fetch-addi)
    -- step 3: THE SPILL. `sp` is back where the abstract frame's window ends —
    -- `m∸n+n≡m fits` — which is the cell the call reserved.
    fetch-sd : R.fetch (compile-trace prog) (R.State.pc post-addi)
             ≡ just (sd ra sp (slots b))
    fetch-sd = trans (cong (R.fetch (compile-trace prog))
                           (trans (+-assoc (R.State.pc s) 1 1) (cong (_+ 2) po)))
                     (fetch-block-3rd prog (fpc fs) (instr-ctrl (c-entry n b)) ft)
    waddr : ℕ
    waddr = R.effectiveAddr (R.State.regs post-addi) sp (slots b)
    post-sd : R.State
    post-sd = record post-addi
                { memory = R.writeMem (R.State.memory post-addi) waddr
                             (R.readReg (R.State.regs post-addi) ra)
                ; pc = R.State.pc post-addi + 1 }
    step-sd' : R.step-not-halted (compile-trace prog) post-addi ≡ just post-sd
    step-sd' = step-sd {compile-trace prog} {post-addi} {ra} {sp} {slots b} fetch-sd
    exec-eq : R.exec 3 (compile-trace prog) s ≡ just post-sd
    exec-eq = trans (exec-1 {compile-trace prog} {2} {s} {post-lab} halt-s step-lab halt-s)
              (trans (exec-1 {compile-trace prog} {1} {post-lab} {post-addi} halt-s step-addi' halt-s)
                     (exec-1 {compile-trace prog} {0} {post-addi} {post-sd} halt-s step-sd' halt-s))
    -- WHERE THE STORE LANDS: `(sp ∸ 8b) + 8b`, i.e. the pre-state's `sp`, which
    -- `sp-eq` puts at the current frame's base — and `empty-frame` makes that
    -- base the frame's window END.
    waddr-eq : waddr ≡ frame-base FS (current-frame (falloc fs))
             + slots (frame-slots (falloc fs))
    waddr-eq = trans (m∸n+n≡m fits)
               (trans (C.FlatCorrespondence.FlatCorr.sp-eq dc)
                      (trans (sym (+-identityʳ (frame-base FS (current-frame (falloc fs)))))
                             (cong (λ z → frame-base FS (current-frame (falloc fs)) + slots z)
                                   (sym empty-frame))))
    -- THE HEAD ROW, at the pre-state: `flink` is live, so it is the arch's
    -- claim — `ra` holds the return address — and its `GapNext` is what makes
    -- the store miss the caller's window.
    head : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s) (riscv64-link-claim s)
                      (just r)
                      ((current-frame (falloc fs) , frame-slots (falloc fs))
                       ∷ saved-frames (falloc fs))
                      (AllocState.marks (falloc fs)) (rpc ∷ rest)
    head = subst₂ (λ lk rs' → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s)
                                (riscv64-link-claim s) lk (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) rs')
                  no-link pend (ret-eq cc)
    -- (D834) a pushed frame under the link claim is impossible: the head row is a call's
    gap-of : ∀ m → C.FlatCorrespondence.RowAt m (blk-off prog) (R.State.memory s) (riscv64-link-claim s) (just r)
                     (current-frame (falloc fs)) (frame-slots (falloc fs)) (saved-frames (falloc fs))
                     (C.FlatCorrespondence.mtl (AllocState.marks (falloc fs))) rpc rest
           → C.FlatCorrespondence.GapNext (frame-base FS (current-frame (falloc fs))
                     + slots (frame-slots (falloc fs))) (saved-frames (falloc fs))
    gap-of true  p = proj₁ (proj₂ p)
    gap-of false ()
    gap : C.FlatCorrespondence.GapNext (frame-base FS (current-frame (falloc fs))
                     + slots (frame-slots (falloc fs))) (saved-frames (falloc fs))
    gap = gap-of (C.FlatCorrespondence.mhd (AllocState.marks (falloc fs))) head
    -- the abstract post-state's frame is the SHIFTED one, and its window end is
    -- the same cell (D093's re-anchoring, `empty-frame` again)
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
    -- the data correspondence at the RESERVATION, then across the spill
    dataAddi : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo')
                          (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs) post-addi
    dataAddi = C.FlatCorrespondence.sim-thunk b fs s _ dc lo' lo'≤lo front-lo' lo'≤sp fits
                           (C.sets-role-riscv64 s role-sp _ _)
    dataPost : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo')
                          (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs) post-sd
    dataPost = C.FlatCorrespondence.corr-store-gap (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs)
                 post-addi post-sd (R.readReg (R.State.regs post-addi) ra) dataAddi
                 (λ _ → refl) refl
                 (cong (λ z → R.writeMem (R.State.memory post-addi) z
                                (R.readReg (R.State.regs post-addi) ra))
                       (trans waddr-eq (sym addr-eq)))
                 (subst (λ z → C.FlatCorrespondence.GapNext z (saved-frames (falloc fs))) (sym addr-eq) gap)
    pco' : R.State.pc post-sd
         ≡ blk-off prog (fpc (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs))
    pco' = trans (trans (+-assoc (R.State.pc s + 1) 1 1)
                        (trans (+-assoc (R.State.pc s) 1 2) (cong (_+ 3) po)))
                 (sym (blk-off-suc prog (fpc fs) (instr-ctrl (c-entry n b)) ft))
    -- THE ROW CONVERSION, WHICH ON THIS ARCH IS THE STORE: the head cell now
    -- holds what `ra` held, and `head` says that was the return address. Every
    -- older row rides across by `GapNext` — the caller's base is one slot up.
    val-ra : ℕ
    val-ra = R.readReg (R.State.regs post-addi) ra
    spilled : C.FlatCorrespondence.RetAddrs (blk-off prog)
                (R.writeMem (R.State.memory s)
                   (frame-base FS (current-frame (falloc fs))
                    + slots (frame-slots (falloc fs))) val-ra)
                (riscv64-link-claim post-sd) nothing
                (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
    spilled = subst (λ rs' → C.FlatCorrespondence.RetAddrs (blk-off prog)
                               (R.writeMem (R.State.memory s)
                                  (frame-base FS (current-frame (falloc fs))
                                   + slots (frame-slots (falloc fs))) val-ra)
                               (riscv64-link-claim post-sd) nothing
                               (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) rs')
                    (sym pend)
                    (C.FlatCorrespondence.ret-spill (blk-off prog) (R.State.memory s)
                       (riscv64-link-claim s) (riscv64-link-claim post-sd)
                       (stackMem (floc fs)) r
                       (current-frame (falloc fs)) (frame-slots (falloc fs)) val-ra
                       (saved-frames (falloc fs)) (AllocState.marks (falloc fs)) (rpc ∷ rest)
                       (proj₂ (proj₂ (C.FlatCorrespondence.FlatCorr.stack-eq dc)))
                       -- WHAT IS SPILLED IS WHAT THE CLAIM SAID: the `addi` wrote
                       -- `sp`, so `ra` still holds the value the head row is about.
                       (λ w p → p)
                       head)
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post-sd) (riscv64-link-claim post-sd)
                         (flink (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs))
                         (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs)))
                         (AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs)))
                         (fret (flat-exec-instr (instr-ctrl (c-entry n b)) prog fs))
    retPost = C.FlatCorrespondence.ret-head (blk-off prog) (R.State.memory post-sd)
                         (riscv64-link-claim post-sd) nothing
                         (current-frame (falloc fs))
                         (shift-frame FS (current-frame (falloc fs)) b)
                         (frame-slots (falloc fs)) b
                         (saved-frames (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                         addr-eq
                         (subst (λ m → C.FlatCorrespondence.RetAddrs (blk-off prog) m (riscv64-link-claim post-sd)
                                         nothing (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                                (cong (λ z → R.writeMem (R.State.memory s) z val-ra)
                                      (sym waddr-eq))
                                spilled)


------------------------------------------------------------------------
-- THE RETURN (D095) — `ld ra, 8b(sp) ; addi sp, sp, 8(b+1) ; ret`.
--
-- THREE instructions where x86-64 needs two, and the extra one is the mirror
-- of the marker's spill: RISC-V has no pop, so the return address must come
-- BACK into `ra` before `ret` can jump through it. That first `ld` writes a
-- register that is nobody's ROLE, which is what `corr-regs-agree` is for.
--
-- It is also why `ret-no-wrap` had to say `suc b`: this arch reaches the
-- caller's base in ONE `addi`, so the x86-64-shaped bound (which stopped at the
-- frame, the `ret` supplying the last slot) was short by exactly one slot.
--
-- Everything else is x86-64's proof: the address from `sp-eq` plus the bracket
-- premise `b ≡ frame-slots`, the value from `RetAddrs`' head, the new `sp` from
-- `GapNext`.
------------------------------------------------------------------------
block-step-c-ret : ∀ {hv : HeapView} prog fs s b rpc rest f₀ b₀ frs
  → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-ret b))
  → fret fs ≡ rpc ∷ rest
  → Once.CCC.Machine.Flat.FlatMachine.by-call {FS} (AllocState.marks (falloc fs)) ≡ true
  → b ≡ frame-slots (falloc fs)
  → saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs
  → R.readReg (R.State.regs s) sp + slots (suc b) < R.W.modulus
  → flink fs ≡ nothing
  → BlockStep hv prog fs s (instr-ctrl (c-ret b))
block-step-c-ret {hv} prog fs s b rpc rest f₀ b₀ frs cc h ft req ceq bslots feq no-wrap no-link =
  post-ret , exec-eq , record { dataCorr = dataPost ; pc-off = pco'
                              ; ret-eq = retPost ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    -- THE COMPONENT, at the cons shape of `fret` and with the head row already
    -- the MEMORY row (`no-link`).
    -- (plan 0.159) the frame a return leaves was a call's (`by-call`), so its row is a return's
    comp : C.FlatCorrespondence.RowAt true (blk-off prog) (R.State.memory s) (riscv64-link-claim s) nothing
                      (current-frame (falloc fs)) (frame-slots (falloc fs)) (saved-frames (falloc fs))
                      (C.FlatCorrespondence.mtl (AllocState.marks (falloc fs))) rpc rest
    comp = subst (λ c → C.FlatCorrespondence.RowAt c (blk-off prog) (R.State.memory s) (riscv64-link-claim s) nothing
                          (current-frame (falloc fs)) (frame-slots (falloc fs)) (saved-frames (falloc fs))
                          (C.FlatCorrespondence.mtl (AllocState.marks (falloc fs))) rpc rest)
                 (C.FlatCorrespondence.call-mhd (AllocState.marks (falloc fs)) ceq)
                 (subst₂ (λ lk rl → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s)
                                      (riscv64-link-claim s) lk (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) rl)
                         no-link req (ret-eq cc))
    -- step 1: THE RELOAD. `sp` is the frame's base and `8b` its window end, so
    -- the address is exactly the cell the call reserved.
    addr-eq : R.effectiveAddr (R.State.regs s) sp (slots b)
            ≡ frame-base FS (current-frame (falloc fs)) + slots (frame-slots (falloc fs))
    addr-eq = trans (cong (_+ slots b) (C.FlatCorrespondence.FlatCorr.sp-eq dc))
                    (cong (λ z → frame-base FS (current-frame (falloc fs)) + slots z) bslots)
    fetch-ld : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (ld ra sp (slots b))
    fetch-ld = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) (instr-ctrl (c-ret b)) ft)
    rd : R.readMem (R.State.memory s) (R.effectiveAddr (R.State.regs s) sp (slots b))
       ≡ just (blk-off prog rpc)
    rd = trans (cong (R.readMem (R.State.memory s)) addr-eq) (proj₁ comp)
    post-ld : R.State
    post-ld = record s { regs = R.writeReg (R.State.regs s) ra (blk-off prog rpc)
                       ; pc = R.State.pc s + 1 }
    step-ld' : R.step-not-halted (compile-trace prog) s ≡ just post-ld
    step-ld' = step-ld {compile-trace prog} {s} {ra} {sp} {slots b} {blk-off prog rpc}
                       fetch-ld rd
    -- the link register is nobody's role, so the data correspondence rides
    -- across the reload untouched
    dc-ld : C.FlatCorrespondence.FlatCorr hv fs post-ld
    dc-ld = C.FlatCorrespondence.corr-regs-agree fs s post-ld dc
              (λ ρ → C.role-off-ra s ρ (blk-off prog rpc)) refl refl
    -- step 2: the release, frame AND reserved slot in one instruction
    fetch-addi : R.fetch (compile-trace prog) (R.State.pc post-ld)
               ≡ just (addi sp sp (ℤ.+ (slots (suc b))))
    fetch-addi = trans (cong (λ q → R.fetch (compile-trace prog) (q + 1)) po)
                       (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-ret b)) ft)
    suc-slots : slots (suc b) ≡ slots b + slot-size
    suc-slots = +-comm slot-size (slots b)
    -- WRITTEN IN `sim-ret`'S SHAPE, not the instruction's: the emitter adds
    -- `slots (suc b)` in one go, the model reaches the same address as
    -- "frame, then the call's slot". Converting here rather than at the
    -- correspondence keeps the post-state literal the one `SetsRole` describes.
    newsp : ℕ
    newsp = R.readReg (R.State.regs post-ld) sp + slots b + slot-size
    wrap-free : R.readReg (R.State.regs post-ld) sp R.W.⊕ R.W.fromℤ (ℤ.+ (slots (suc b)))
              ≡ newsp
    wrap-free = trans (R.WL.⊕-normʳ (R.readReg (R.State.regs s) sp) (slots (suc b)))
                (trans (R.WL.⊕≡+ (R.readReg (R.State.regs s) sp) (slots (suc b)) no-wrap)
                (trans (cong (R.readReg (R.State.regs s) sp +_) suc-slots)
                       (sym (+-assoc (R.readReg (R.State.regs s) sp) (slots b) slot-size))))
    post-addi : R.State
    post-addi = record post-ld
                  { regs = R.writeReg (R.State.regs post-ld) sp newsp
                  ; pc = R.State.pc post-ld + 1 }
    step-addi' : R.step-not-halted (compile-trace prog) post-ld ≡ just post-addi
    step-addi' = subst (λ w → R.step-not-halted (compile-trace prog) post-ld
                              ≡ just (record post-ld
                                        { regs = R.writeReg (R.State.regs post-ld) sp w
                                        ; pc = R.State.pc post-ld + 1 }))
                       wrap-free
                       (step-addi {compile-trace prog} {post-ld} {sp} {sp}
                                  {ℤ.+ (slots (suc b))} fetch-addi)
    -- step 3: the jump through the reloaded link
    fetch-ret : R.fetch (compile-trace prog) (R.State.pc post-addi) ≡ just ret
    fetch-ret = trans (cong (R.fetch (compile-trace prog))
                            (trans (+-assoc (R.State.pc s) 1 1) (cong (_+ 2) po)))
                      (fetch-block-3rd prog (fpc fs) (instr-ctrl (c-ret b)) ft)
    post-ret : R.State
    post-ret = record post-addi { pc = R.readReg (R.State.regs post-addi) ra }
    step-ret' : R.step-not-halted (compile-trace prog) post-addi ≡ just post-ret
    step-ret' = step-ret {compile-trace prog} {post-addi} fetch-ret
    exec-eq : R.exec 3 (compile-trace prog) s ≡ just post-ret
    exec-eq = trans (exec-1 {compile-trace prog} {2} {s} {post-ld} halt-s step-ld' halt-s)
              (trans (exec-1 {compile-trace prog} {1} {post-ld} {post-addi} halt-s step-addi' halt-s)
                     (exec-1 {compile-trace prog} {0} {post-addi} {post-ret} halt-s step-ret' halt-s))
    -- THE CALLER'S BASE is one slot above the cell — `GapNext`, read through the
    -- frame list's shape — and that is where the `addi` lands `sp`.
    gap : frame-base FS (current-frame (falloc fs)) + slots (frame-slots (falloc fs))
          + slot-size
        ≡ frame-base FS f₀
    gap = subst (λ fr → C.FlatCorrespondence.GapNext (frame-base FS (current-frame (falloc fs))
                                   + slots (frame-slots (falloc fs))) fr)
                feq (proj₁ (proj₂ comp))
    base-leave : saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs
               → frame-base FS (current-frame (leave-frame (falloc fs))) ≡ frame-base FS f₀
    base-leave e rewrite e = refl
    restores : R.readReg (R.State.regs post-ld) sp + slots b + slot-size
             ≡ frame-base FS (current-frame (leave-frame (falloc fs)))
    restores = trans (cong (_+ slot-size) addr-eq) (trans gap (sym (base-leave feq)))
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) post-ret
    dataPost = C.FlatCorrespondence.sim-ret b rpc rest fs post-ld post-ret dc-ld req ceq bslots restores
                 (C.sets-role-riscv64 post-ld role-sp _ _)
    pco' : R.State.pc post-ret ≡ blk-off prog (fpc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))
    pco' = cong (blk-off prog) (sym (do-ret-pc-∷ b fs rpc rest req ceq bslots))
    -- THE TAIL IS THE POST-STATE'S COMPONENT. Memory never moved; only `ra` and
    -- `sp` did, and the rows below the head are memory reads.
    lk-post : flink (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) ≡ nothing
    lk-post = trans (flink-do-ret b (fret fs) fs) no-link
    frames-leave : saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs
                 → (C.FlatCorrespondence.frames-of (leave-frame (falloc fs)) ≡ saved-frames (falloc fs))
                   × (AllocState.marks (leave-frame (falloc fs)) ≡ C.FlatCorrespondence.mtl (AllocState.marks (falloc fs)))
    frames-leave e rewrite e = refl , refl
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post-ret) (riscv64-link-claim post-ret)
                         (flink (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))
                         (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))) (AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)))
                         (fret (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))
    retPost = subst (λ lk → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s)
                              (riscv64-link-claim post-ret) lk
                              (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))) (AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)))
                              (fret (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)))
                    (sym lk-post)
                    (subst (C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s) (riscv64-link-claim post-ret) nothing
                              (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))) (AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))))
                           (sym (do-ret-fret-∷ b fs rpc rest req ceq bslots))
                      (subst (λ a → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s) (riscv64-link-claim post-ret) nothing
                                      (C.FlatCorrespondence.frames-of a) (AllocState.marks a) rest)
                             (sym (do-ret-alloc b fs rpc rest req ceq bslots))
                        (subst₂ (λ fr ms → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s) (riscv64-link-claim post-ret) nothing fr ms rest)
                                (sym (proj₁ (frames-leave feq))) (sym (proj₂ (frames-leave feq)))
                            -- `ra` changed, so the CLAIM changed — but at a
                            -- `nothing`-headed component it is never read.
                            (C.FlatCorrespondence.ret-agree-nothing (blk-off prog)
                               (R.State.memory s) (R.State.memory s)
                               (riscv64-link-claim s) (riscv64-link-claim post-ret)
                               (stackMem (floc fs))
                               (frame-base FS (current-frame (falloc fs))
                                + slots (frame-slots (falloc fs)))
                               (saved-frames (falloc fs)) (C.FlatCorrespondence.mtl (AllocState.marks (falloc fs))) rest
                               (λ _ _ → refl)
                               (proj₂ (proj₂ (C.FlatCorrespondence.FlatCorr.stack-eq dc)))
                               (proj₂ (proj₂ comp))))))

------------------------------------------------------------------------
-- THE CALL (D098) — `ld t1, 8(s1) ; addi sp, sp, -8 ; jalr ra, t1, 0`.
--
-- The middle instruction is the one added 2026-08-16, and it is the whole of
-- why `sp-eq` holds inside the call window: RISC-V's `jalr` does not move the
-- stack pointer, so the CALLER reserves the slot D086 gave it, exactly where
-- the abstract `enter-call` does.
--
-- What no emitter change can erase is the third instruction: `jalr` puts the
-- return address in `ra` and writes NO memory. So the post-state's head row is
-- the arch's link claim, and it stays that way until the callee's marker
-- spills. That is `flink`, and this is where it is set.
--
-- `t1`, not `t0`: `t0` is Input1, which the callee reads.
------------------------------------------------------------------------
block-step-call : ∀ {hv : HeapView} prog fs s hl ℓ jx → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just instr-call-closure
  → fclosure fs ≡ SV-Ptr (AtDynamic hl)
  → R.readReg (R.State.regs s) s1 ≡ C.FlatCorrespondence.enc-sv hv (fclosure fs)   -- D925: the closure's register holds it
  → heapMem (floc fs) (sucHL hl) ≡ just (SV-Code ℓ)
  → HDom hv (sucHL hl)
  → C.FlatCorrespondence.InMem (sucHL hl)
  → FlatMachine.find-thunk {FS} prog ℓ ≡ just jx
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ R.readReg (R.State.regs s) sp ∸ slot-size
  → slot-size ≤ R.readReg (R.State.regs s) sp
  -- THE MACHINE IS FINITE: the caller's `addi sp, sp, -8` is a real subtract,
  -- so it needs the no-borrow range fact x86-64's hardware push never did.
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → flink fs ≡ nothing
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s instr-call-closure
block-step-call {hv} prog fs s hl ℓ jx cc h ft ceq cl heq live im fteq lo' lo'≤lo front-lo' lo'≤sp
                fits sp<mod no-link =
  post-jalr , exec-eq , record { dataCorr = dataPost ; pc-off = pco'
                               ; ret-eq = retPost ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    -- step 1: THE TARGET. `s1` is the closure pointer, its second cell the code
    -- address, and that address is the body's index (D096/D097).
    s1-val : R.readReg (R.State.regs s) s1 ≡ haddr hv hl
    s1-val = trans cl (cong (C.FlatCorrespondence.enc-sv hv) ceq)
    cell-addr : R.effectiveAddr (R.State.regs s) s1 slot-size ≡ haddr hv (sucHL hl)
    cell-addr = trans (cong (_+ slot-size) s1-val) (sym (C.FlatCorrespondence.HeapView.haddr-suc hv hl))
    conc-res : R.find-label (compile-trace prog) (thunk ℓ) ≡ just (blk-off prog jx)
    conc-res = find-thunk-corr prog (e-thunk ℓ) 0 jx fteq
    rd : R.readMem (R.State.memory s) (R.effectiveAddr (R.State.regs s) s1 slot-size)
       ≡ just (blk-off prog jx)
    rd = trans (cong (R.readMem (R.State.memory s)) cell-addr)
        (trans (C.FlatCorrespondence.FlatCorr.heap-eq dc (sucHL hl) im heq)
               (cong just (code-eq cc ℓ (blk-off prog jx) conc-res)))
    fetch-ld : R.fetch (compile-trace prog) (R.State.pc s) ≡ just (ld t1 s1 slot-size)
    fetch-ld = trans (cong (R.fetch (compile-trace prog)) po)
                     (fetch-block-head prog (fpc fs) instr-call-closure ft)
    post-ld : R.State
    post-ld = record s { regs = R.writeReg (R.State.regs s) t1 (blk-off prog jx)
                       ; pc = R.State.pc s + 1 }
    step-ld' : R.step-not-halted (compile-trace prog) s ≡ just post-ld
    step-ld' = step-ld {compile-trace prog} {s} {t1} {s1} {slot-size} {blk-off prog jx}
                       fetch-ld rd
    dc-ld : C.FlatCorrespondence.FlatCorr hv fs post-ld
    dc-ld = C.FlatCorrespondence.corr-regs-agree fs s post-ld dc
              (λ ρ → C.role-off-t1 s ρ (blk-off prog jx)) refl refl
    -- step 2: THE CALLER RESERVES THE SLOT
    fetch-addi : R.fetch (compile-trace prog) (R.State.pc post-ld)
               ≡ just (addi sp sp (ℤ.-_ (ℤ.+ slot-size)))
    fetch-addi = trans (cong (λ q → R.fetch (compile-trace prog) (q + 1)) po)
                       (fetch-block-2nd prog (fpc fs) instr-call-closure ft)
    post-addi : R.State
    post-addi = record post-ld
                  { regs = R.writeReg (R.State.regs post-ld) sp
                             (R.readReg (R.State.regs post-ld) sp ∸ slot-size)
                  ; pc = R.State.pc post-ld + 1 }
    step-addi' : R.step-not-halted (compile-trace prog) post-ld ≡ just post-addi
    step-addi' = subst (λ w → R.step-not-halted (compile-trace prog) post-ld
                              ≡ just (record post-ld
                                        { regs = R.writeReg (R.State.regs post-ld) sp w
                                        ; pc = R.State.pc post-ld + 1 }))
                       (R.WL.⊕-neg (R.readReg (R.State.regs post-ld) sp) slot-size fits sp<mod)
                       (step-addi {compile-trace prog} {post-ld} {sp} {sp}
                                  {ℤ.-_ (ℤ.+ slot-size)} fetch-addi)
    -- step 3: the transfer, and the LINK
    fetch-jalr : R.fetch (compile-trace prog) (R.State.pc post-addi) ≡ just (jalr ra t1 0)
    fetch-jalr = trans (cong (R.fetch (compile-trace prog))
                             (trans (+-assoc (R.State.pc s) 1 1) (cong (_+ 2) po)))
                       (fetch-block-3rd prog (fpc fs) instr-call-closure ft)
    post-jalr : R.State
    post-jalr = record post-addi
                  { regs = R.writeReg (R.State.regs post-addi) ra (R.State.pc post-addi + 1)
                  ; pc = R.effectiveAddr (R.State.regs post-addi) t1 0 }
    step-jalr' : R.step-not-halted (compile-trace prog) post-addi ≡ just post-jalr
    step-jalr' = step-jalr {compile-trace prog} {post-addi} {ra} {t1} {0} fetch-jalr
    exec-eq : R.exec 3 (compile-trace prog) s ≡ just post-jalr
    exec-eq = trans (exec-1 {compile-trace prog} {2} {s} {post-ld} halt-s step-ld' halt-s)
              (trans (exec-1 {compile-trace prog} {1} {post-ld} {post-addi} halt-s step-addi' halt-s)
                     (exec-1 {compile-trace prog} {0} {post-addi} {post-jalr} halt-s step-jalr' halt-s))
    absPost : FlatState
    absPost = record fs { falloc = enter-call (falloc fs)
                        ; fret   = suc (fpc fs) ∷ fret fs
                        ; flink  = just (suc (fpc fs))
                        ; fpc    = jx }
    step-eq : flat-exec-instr instr-call-closure prog fs ≡ absPost
    step-eq = trans (cong (λ z → do-call-sv prog z fs) ceq)
             (trans (cong (λ z → do-call-code prog z fs) heq)
                    (cong (λ z → do-call-at z fs) fteq))
    dataAddi : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') absPost post-addi
    dataAddi = C.FlatCorrespondence.sim-call-frame jx fs post-ld post-addi dc-ld lo' lo'≤lo front-lo' lo'≤sp fits
                 (C.sets-role-riscv64 post-ld role-sp _ _)
    dataPost : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo')
                          (flat-exec-instr instr-call-closure prog fs) post-jalr
    dataPost = subst (λ z → C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') z post-jalr)
                     (sym step-eq)
                     (C.FlatCorrespondence.corr-regs-agree absPost post-addi post-jalr dataAddi
                        (λ ρ → C.role-off-ra post-addi ρ (R.State.pc post-addi + 1))
                        refl refl)
    pco' : R.State.pc post-jalr ≡ blk-off prog (fpc (flat-exec-instr instr-call-closure prog fs))
    pco' = trans (+-identityʳ (R.readReg (R.State.regs post-addi) t1))
                 (cong (λ z → blk-off prog (fpc z)) (sym step-eq))
    -- THE LINK, which is what the head row now claims
    ret-val : R.State.pc post-addi + 1 ≡ blk-off prog (suc (fpc fs))
    ret-val = trans (trans (+-assoc (R.State.pc s + 1) 1 1)
                           (trans (+-assoc (R.State.pc s) 1 2) (cong (_+ 3) po)))
                    (sym (blk-off-suc prog (fpc fs) instr-call-closure ft))
    newbase : R.readReg (R.State.regs post-ld) sp ∸ slot-size
            ≡ frame-base FS (shift-frame FS (current-frame (falloc fs)) 1)
    newbase = trans (cong (_∸ slot-size) (C.FlatCorrespondence.FlatCorr.sp-eq dc-ld))
                    (trans (cong (λ w → frame-base FS (current-frame (falloc fs)) ∸ 1 * w)
                                 (sym word-eq))
                           (sym (shift-base FS (current-frame (falloc fs)) 1)))
    gap-post : C.FlatCorrespondence.GapNext (frame-base FS (shift-frame FS (current-frame (falloc fs)) 1) + slots 0)
                         (C.FlatCorrespondence.frames-of (falloc fs))
    gap-post = trans (cong (_+ slot-size) (trans (+-identityʳ _) (sym newbase)))
                     (trans (m∸n+n≡m fits) (C.FlatCorrespondence.FlatCorr.sp-eq dc-ld))
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post-jalr)
                         (riscv64-link-claim post-jalr)
                         (flink (flat-exec-instr instr-call-closure prog fs))
                         (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr instr-call-closure prog fs))) (AllocState.marks (falloc (flat-exec-instr instr-call-closure prog fs)))
                         (fret (flat-exec-instr instr-call-closure prog fs))
    retPost = subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post-jalr)
                             (riscv64-link-claim post-jalr) (flink z)
                             (C.FlatCorrespondence.frames-of (falloc z)) (AllocState.marks (falloc z)) (fret z))
                    (sym step-eq)
                    ( ret-val , gap-post , tail )
      where
        tail : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post-jalr)
                          (riscv64-link-claim post-jalr) nothing
                          (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
        tail = C.FlatCorrespondence.ret-agree-nothing (blk-off prog) (R.State.memory s) (R.State.memory s)
                 (riscv64-link-claim s) (riscv64-link-claim post-jalr)
                 (stackMem (floc fs)) (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                 (λ _ _ → refl) (C.FlatCorrespondence.FlatCorr.stack-eq dc)
                 (subst (λ lk → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s)
                                  (riscv64-link-claim s) lk
                                  (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                        no-link (ret-eq cc))

------------------------------------------------------------------------
-- D245: THE DIRECT CALL, `c-call-fn f` ↔ `addi sp, sp, -8 ; jal ra, once_f`.
-- `block-step-call` without its first step: the target is named statically,
-- so there is no closure record to load through. The caller still reserves the
-- return-address slot (the `addi`), and `jal` writes the link and transfers to
-- the label the abstract entry scan resolves (`find-thunk-corr` at `e-fn f`).
------------------------------------------------------------------------
block-step-fncall : ∀ {hv : HeapView} prog fs s {i : AbstractInstr} (f : CanonicalName) jx → FnCall i f → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just i
  → FlatMachine.find-fn {FS} prog f ≡ just jx
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ R.readReg (R.State.regs s) sp ∸ slot-size
  → slot-size ≤ R.readReg (R.State.regs s) sp
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → flink fs ≡ nothing
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s i
block-step-fncall {hv} prog fs s {i} f jx fc cc h ft fteq lo' lo'≤lo front-lo' lo'≤sp fits sp<mod no-link =
  post-jal , subst (λ n → R.exec n (compile-trace prog) s ≡ just post-jal) (sym (fc-len fc)) exec-eq , record { dataCorr = dataPost ; pc-off = pco'
                              ; ret-eq = retPost ; code-eq = code-eq cc }
  where
    dc = dataCorr cc ; po = pc-off cc
    -- (plan 0.159 C3) a function's call and a push function's own top call: one code, one flat step
    fc-head : ∀ {i′} → FnCall i′ f → fetch prog (fpc fs) ≡ just i′
            → R.fetch (compile-trace prog) (blk-off prog (fpc fs)) ≡ just (addi sp sp (ℤ.-_ (ℤ.+ slot-size)))
    fc-head fc-fn  ft′ = fetch-block-head prog (fpc fs) (instr-ctrl (c-call-fn f)) ft′
    fc-head fc-top ft′ = fetch-block-head prog (fpc fs) (instr-ctrl (c-call-top f)) ft′
    fc-2nd : ∀ {i′} → FnCall i′ f → fetch prog (fpc fs) ≡ just i′
           → R.fetch (compile-trace prog) (blk-off prog (fpc fs) + 1) ≡ just (jal ra (callee (e-fn f)))
    fc-2nd fc-fn  ft′ = fetch-block-2nd prog (fpc fs) (instr-ctrl (c-call-fn f)) ft′
    fc-2nd fc-top ft′ = fetch-block-2nd prog (fpc fs) (instr-ctrl (c-call-top f)) ft′
    fc-len : ∀ {i′} → FnCall i′ f → blk-len i′ ≡ 2
    fc-len fc-fn  = refl
    fc-len fc-top = refl
    fc-step : ∀ {i′} → FnCall i′ f → flat-exec-instr i′ prog fs ≡ do-call-at (FlatMachine.find-fn {FS} prog f) fs
    fc-step fc-fn  = refl
    fc-step fc-top = refl
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    conc-res : R.find-label (compile-trace prog) (callee (e-fn f)) ≡ just (blk-off prog jx)
    conc-res = find-thunk-corr prog (e-fn f) 0 jx fteq
    -- step 1: THE CALLER RESERVES THE SLOT
    fetch-addi : R.fetch (compile-trace prog) (R.State.pc s)
               ≡ just (addi sp sp (ℤ.-_ (ℤ.+ slot-size)))
    fetch-addi = trans (cong (R.fetch (compile-trace prog)) po) (fc-head fc ft)
    post-addi : R.State
    post-addi = record s
                  { regs = R.writeReg (R.State.regs s) sp
                             (R.readReg (R.State.regs s) sp ∸ slot-size)
                  ; pc = R.State.pc s + 1 }
    step-addi' : R.step-not-halted (compile-trace prog) s ≡ just post-addi
    step-addi' = subst (λ w → R.step-not-halted (compile-trace prog) s
                              ≡ just (record s
                                        { regs = R.writeReg (R.State.regs s) sp w
                                        ; pc = R.State.pc s + 1 }))
                       (R.WL.⊕-neg (R.readReg (R.State.regs s) sp) slot-size fits sp<mod)
                       (step-addi {compile-trace prog} {s} {sp} {sp}
                                  {ℤ.-_ (ℤ.+ slot-size)} fetch-addi)
    -- step 2: the transfer, and the LINK
    fetch-jal : R.fetch (compile-trace prog) (R.State.pc post-addi) ≡ just (jal ra (callee (e-fn f)))
    fetch-jal = trans (cong (λ q → R.fetch (compile-trace prog) (q + 1)) po) (fc-2nd fc ft)
    post-jal : R.State
    post-jal = record post-addi
                 { regs = R.writeReg (R.State.regs post-addi) ra (R.State.pc post-addi + 1)
                 ; pc = blk-off prog jx }
    step-jal' : R.step-not-halted (compile-trace prog) post-addi ≡ just post-jal
    step-jal' = step-jal-found {compile-trace prog} {post-addi} {ra} {callee (e-fn f)} {blk-off prog jx}
                               fetch-jal conc-res
    exec-eq : R.exec 2 (compile-trace prog) s ≡ just post-jal
    exec-eq = trans (exec-1 {compile-trace prog} {1} {s} {post-addi} halt-s step-addi' halt-s)
                    (exec-1 {compile-trace prog} {0} {post-addi} {post-jal} halt-s step-jal' halt-s)
    absPost : FlatState
    absPost = record fs { falloc = enter-call (falloc fs)
                        ; fret   = suc (fpc fs) ∷ fret fs
                        ; flink  = just (suc (fpc fs))
                        ; fpc    = jx }
    step-eq : flat-exec-instr i prog fs ≡ absPost
    step-eq = trans (fc-step fc) (cong (λ z → do-call-at z fs) fteq)
    dataAddi : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') absPost post-addi
    dataAddi = C.FlatCorrespondence.sim-call-frame jx fs s post-addi dc lo' lo'≤lo front-lo' lo'≤sp fits
                 (C.sets-role-riscv64 s role-sp _ _)
    dataPost : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo')
                          (flat-exec-instr i prog fs) post-jal
    dataPost = subst (λ z → C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') z post-jal)
                     (sym step-eq)
                     (C.FlatCorrespondence.corr-regs-agree absPost post-addi post-jal dataAddi
                        (λ ρ → C.role-off-ra post-addi ρ (R.State.pc post-addi + 1))
                        refl refl)
    pco' : R.State.pc post-jal ≡ blk-off prog (fpc (flat-exec-instr i prog fs))
    pco' = cong (λ z → blk-off prog (fpc z)) (sym step-eq)
    -- THE LINK, which is what the head row now claims
    ret-val : R.State.pc post-addi + 1 ≡ blk-off prog (suc (fpc fs))
    ret-val = trans (trans (+-assoc (R.State.pc s) 1 1) (cong (_+ 2) po))
                    (sym (trans (blk-off-suc prog (fpc fs) i ft) (cong (blk-off prog (fpc fs) +_) (fc-len fc))))
    newbase : R.readReg (R.State.regs s) sp ∸ slot-size
            ≡ frame-base FS (shift-frame FS (current-frame (falloc fs)) 1)
    newbase = trans (cong (_∸ slot-size) (C.FlatCorrespondence.FlatCorr.sp-eq dc))
                    (trans (cong (λ w → frame-base FS (current-frame (falloc fs)) ∸ 1 * w)
                                 (sym word-eq))
                           (sym (shift-base FS (current-frame (falloc fs)) 1)))
    gap-post : C.FlatCorrespondence.GapNext (frame-base FS (shift-frame FS (current-frame (falloc fs)) 1) + slots 0)
                         (C.FlatCorrespondence.frames-of (falloc fs))
    gap-post = trans (cong (_+ slot-size) (trans (+-identityʳ _) (sym newbase)))
                     (trans (m∸n+n≡m fits) (C.FlatCorrespondence.FlatCorr.sp-eq dc))
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post-jal)
                         (riscv64-link-claim post-jal)
                         (flink (flat-exec-instr i prog fs))
                         (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr i prog fs))) (AllocState.marks (falloc (flat-exec-instr i prog fs)))
                         (fret (flat-exec-instr i prog fs))
    retPost = subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post-jal)
                             (riscv64-link-claim post-jal) (flink z)
                             (C.FlatCorrespondence.frames-of (falloc z)) (AllocState.marks (falloc z)) (fret z))
                    (sym step-eq)
                    ( ret-val , gap-post , tail )
      where
        tail : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post-jal)
                          (riscv64-link-claim post-jal) nothing
                          (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
        tail = C.FlatCorrespondence.ret-agree-nothing (blk-off prog) (R.State.memory s) (R.State.memory s)
                 (riscv64-link-claim s) (riscv64-link-claim post-jal)
                 (stackMem (floc fs)) (C.FlatCorrespondence.HeapView.lo hv) (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                 (λ _ _ → refl) (C.FlatCorrespondence.FlatCorr.stack-eq dc)
                 (subst (λ lk → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s)
                                  (riscv64-link-claim s) lk
                                  (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                        no-link (ret-eq cc))

block-step-call-fn : ∀ {hv : HeapView} prog fs s (f : CanonicalName) jx → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-call-fn f))
  → FlatMachine.find-fn {FS} prog f ≡ just jx
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ R.readReg (R.State.regs s) sp ∸ slot-size
  → slot-size ≤ R.readReg (R.State.regs s) sp
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → flink fs ≡ nothing
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s (instr-ctrl (c-call-fn f))
block-step-call-fn prog fs s f jx = block-step-fncall prog fs s f jx fc-fn

-- (plan 0.159 C3) …and a push function's own top call: the same `addi ; jal`, the same flat call step
block-step-call-top : ∀ {hv : HeapView} prog fs s (f : CanonicalName) jx → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-call-top f))
  → FlatMachine.find-fn {FS} prog f ≡ just jx
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ R.readReg (R.State.regs s) sp ∸ slot-size
  → slot-size ≤ R.readReg (R.State.regs s) sp
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → flink fs ≡ nothing
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s (instr-ctrl (c-call-top f))
block-step-call-top prog fs s f jx = block-step-fncall prog fs s f jx fc-top

------------------------------------------------------------------------
-- (plan 0.159 C3/C9) A WORD PUSHED AND POPPED: `c-keep r` ↔ `addi sp, sp, -8 ; sd r, 0(sp)`, `c-pop r` ↔
-- `ld r, 0(sp) ; addi sp, sp, 8`. x86-64's `pushq`/`popq` in two instructions: the push is the call's descent with
-- the word where the call writes its return (`sim-push-word`); the pop its inverse (`sim-pop-word`), the frame under
-- the pushed one a slot up (`restores`, from the push region's chain). `addi` computes `⊕`, so each owes its no-wrap
-- fact, the stack pointer's range (the keep) and the frame base it returns to (the pop).
------------------------------------------------------------------------
Real = Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.Realised riscv64-roles

real-of : ∀ rg r → C.FlatCorrespondence.ValidReg rg r → Real (role-of r)
real-of rg Input1 _ = tt
real-of rg Output _ = tt
real-of rg (Gp i) v = proj₁ v

not-sp : ∀ r → role-of r ≡ role-sp → ⊥
not-sp Input1 ()
not-sp Output ()
not-sp (Gp _) ()

-- an abstract register's machine register is not `sp`: a write of `sp` keeps it
r-after : ∀ (s : R.State) r a p → Real (role-of r)
        → R.readReg (R.State.regs (record s { regs = R.writeReg (R.State.regs s) sp a ; pc = p })) (reg-for r) ≡ R.readReg (R.State.regs s) (reg-for r)
r-after s r a p re =
  subst (λ q → R.readReg (R.writeReg (R.State.regs s) sp a) q ≡ R.readReg (R.State.regs s) q) (sym (C.reg-for-areg r))
        (C.FlatCorrespondence.SetsRole.off-role (C.sets-role-riscv64 s role-sp a p) (role-of r) {re} (not-sp r))

-- (plan 0.159, as on x86-64) THE PUSH'S CORE, `addi sp, sp, -8 ; sd x, 0(sp)` wherever its two instructions sit (a
-- keep's block, or past a checked push's check): `x` holds the word's encoding once `sp` is moved
keep-core : ∀ {hv : HeapView} prog fs (s : R.State) (x : Reg) (v : StoredValue FS)
  → C.FlatCorrespondence.FlatCorr hv fs s
  → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s) (riscv64-link-claim s) nothing
      (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
  → rhalted s ≡ false
  → R.fetch (compile-trace prog) (R.State.pc s) ≡ just (addi sp sp (ℤ.-_ (ℤ.+ slot-size)))
  → R.fetch (compile-trace prog) (R.State.pc s + 1) ≡ just (sd x sp 0)
  → R.readReg (R.writeReg (R.State.regs s) sp (R.readReg (R.State.regs s) sp ∸ slot-size)) x ≡ C.FlatCorrespondence.enc-sv hv v
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ R.readReg (R.State.regs s) sp ∸ slot-size
  → slot-size ≤ R.readReg (R.State.regs s) sp
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → Σ R.State (λ post → (∀ n → R.exec (2 + n) (compile-trace prog) s ≡ R.exec n (compile-trace prog) post) × (R.State.pc post ≡ R.State.pc s + 1 + 1)
      × C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') (push-word v fs) post
      × C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post) (riscv64-link-claim post) nothing
      (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs))
keep-core {hv} prog fs s x v dc ret0 halt-s f1 f2 r-val lo' lo'≤lo front-lo' lo'≤sp fits sp<mod =
  post , exec-eq , refl , dataPost , retPost
  where
    cp = compile-trace prog
    a = R.readReg (R.State.regs s) sp ∸ slot-size
    mid : R.State
    mid = record s { regs = R.writeReg (R.State.regs s) sp a ; pc = R.State.pc s + 1 }
    w = R.readReg (R.State.regs mid) x
    post : R.State
    post = record mid { memory = R.writeMem (R.State.memory s) (a + 0) w ; pc = R.State.pc mid + 1 }
    st1 : R.step-not-halted cp s ≡ just mid
    st1 = subst (λ x → R.step-not-halted cp s ≡ just (record s { regs = R.writeReg (R.State.regs s) sp x ; pc = R.State.pc s + 1 }))
            (R.WL.⊕-neg (R.readReg (R.State.regs s) sp) slot-size fits sp<mod)
            (step-addi {cp} {s} {sp} {sp} {ℤ.-_ (ℤ.+ slot-size)} f1)
    st2 : R.step-not-halted cp mid ≡ just post
    st2 = step-sd {cp} {mid} {x} {sp} {0} f2
    exec-eq : ∀ n → R.exec (2 + n) cp s ≡ R.exec n cp post
    exec-eq n = trans (exec-1 {cp} {1 + n} {s} {mid} halt-s st1 halt-s) (exec-1 {cp} {n} {mid} {post} halt-s st2 halt-s)
    smw : C.FlatCorrespondence.SetsMem mid post a (C.FlatCorrespondence.enc-sv hv v)
    smw = subst₂ (λ x y → C.FlatCorrespondence.SetsMem mid post x y) (+-identityʳ a) r-val
           (C.sets-mem-riscv64 mid (a + 0) w (R.State.pc mid + 1))
    dataPost : C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') (push-word v fs) post
    dataPost = C.FlatCorrespondence.sim-push-word v fs s mid post dc lo' lo'≤lo front-lo' lo'≤sp fits
                 (C.sets-role-riscv64 s role-sp _ _) smw
    w<base : a + 0 < frame-base FS (current-frame (falloc fs))
    w<base = subst (_< frame-base FS (current-frame (falloc fs))) (sym (+-identityʳ a))
               (subst (a <_) (C.FlatCorrespondence.FlatCorr.sp-eq dc)
                      (subst (suc a ≤_) (m∸n+n≡m fits) (Data.Nat.Properties.m<m+n a (s≤s z≤n))))
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post) (riscv64-link-claim post) nothing
      (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs)
    retPost = C.FlatCorrespondence.ret-push (blk-off prog) (R.State.memory post) (riscv64-link-claim post)
                (shift-frame FS (current-frame (falloc fs)) 1) 1 (C.FlatCorrespondence.frames-of (falloc fs))
                (AllocState.marks (falloc fs)) (fret fs) tail
      where
        tail : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post) (riscv64-link-claim post)
                 nothing (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
        tail = C.FlatCorrespondence.ret-agree-above (blk-off prog) (R.State.memory s) (R.State.memory post)
                 (riscv64-link-claim s) (riscv64-link-claim post) nothing
                 (stackMem (floc fs)) (frame-base FS (current-frame (falloc fs)))
                 (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
                 (λ a′ le → C.FlatCorrespondence.read-write-miss (R.State.memory s) (a + 0) w a′
                             (λ eq → <⇒≢ (<-≤-trans w<base le) (sym eq)))
                 (λ a′ v′ le p → p)
                 (C.FlatCorrespondence.windows-reanchor (C.FlatCorrespondence.HeapView.lo hv) (frame-base FS (current-frame (falloc fs)))
                    (current-frame (falloc fs)) (frame-slots (falloc fs))
                    (saved-frames (falloc fs)) Data.Nat.Properties.≤-refl (C.FlatCorrespondence.FlatCorr.stack-eq dc))
                 ret0

block-step-keep : ∀ {hv : HeapView} prog fs s r → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-keep r))
  → C.FlatCorrespondence.RegsReal → AbstractExec.reg-rd {FS} (floc fs) r ≡ true
  → (lo' : ℕ) (lo'≤lo : lo' ≤ C.FlatCorrespondence.HeapView.lo hv) (front-lo' : C.FlatCorrespondence.Floor hv lo')
  → lo' ≤ R.readReg (R.State.regs s) sp ∸ slot-size
  → slot-size ≤ R.readReg (R.State.regs s) sp
  → flink fs ≡ nothing
  → R.readReg (R.State.regs s) sp < R.W.modulus
  → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s (instr-ctrl (c-keep r))
block-step-keep {hv} prog fs s r cc h ft rr er lo' lo'≤lo front-lo' lo'≤sp fits no-link sp<mod =
  go (keep-core prog fs s (reg-for r) v dc ret0 halt-s f1 f2
        (trans (r-after s r (R.readReg (R.State.regs s) sp ∸ slot-size) (R.State.pc s + 1) (real-of (regs (floc fs)) r vr)) (reg-at dc r {vr}))
        lo' lo'≤lo front-lo' lo'≤sp fits sp<mod)
  where
    I = instr-ctrl (c-keep r)
    cp = compile-trace prog
    dc = dataCorr cc ; po = pc-off cc
    v = readReg (regs (floc fs)) r
    vr = C.FlatCorrespondence.reg-rd-valid rr (floc fs) r er
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    f1 : R.fetch cp (R.State.pc s) ≡ just (addi sp sp (ℤ.-_ (ℤ.+ slot-size)))
    f1 = trans (cong (R.fetch cp) po) (fetch-block-head prog (fpc fs) I ft)
    f2 : R.fetch cp (R.State.pc s + 1) ≡ just (sd (reg-for r) sp 0)
    f2 = trans (cong (λ q → R.fetch cp (q + 1)) po) (fetch-block-2nd prog (fpc fs) I ft)
    step-eq : flat-exec-instr I prog fs ≡ push-word v fs
    step-eq = cong (λ b → push-if (just false) (ifRd b (just v)) fs) er
    ret0 : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s) (riscv64-link-claim s) nothing
      (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
    ret0 = subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s) (riscv64-link-claim s) z
      (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                 no-link (ret-eq cc)
    go : Σ R.State (λ post → (∀ n → R.exec (2 + n) cp s ≡ R.exec n cp post) × (R.State.pc post ≡ R.State.pc s + 1 + 1)
           × C.FlatCorrespondence.FlatCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') (push-word v fs) post
           × C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post) (riscv64-link-claim post) nothing
      (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs))
       → BlockStepAt hv (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog fs s I
    go (post , ex , pce , dp , rp) =
      post , ex 0 , subst (λ z → CompiledCorr (C.FlatCorrespondence.descend-view hv lo' lo'≤lo front-lo') prog z post) (sym step-eq)
        (record { dataCorr = dp
                ; pc-off = trans pce (trans (+-assoc (R.State.pc s) 1 1) (trans (cong (_+ 2) po) (sym (blk-off-suc prog (fpc fs) I ft))))
                ; ret-eq = subst (λ lk → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post) (riscv64-link-claim post) lk
      (C.FlatCorrespondence.frames-of (falloc (push-word v fs))) (AllocState.marks (falloc (push-word v fs))) (fret fs))
                                 (sym no-link) rp
                ; code-eq = code-eq cc })

block-step-pop : ∀ {hv : HeapView} prog fs s r v → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-pop r))
  → C.FlatCorrespondence.RegsReal → pop-ok r (falloc fs) ≡ true
  → stackMem (floc fs) (current-frame (falloc fs)) 0 ≡ just v
  → R.readReg (R.State.regs s) sp + slot-size ≡ frame-base FS (current-frame (leave-frame (falloc fs)))
  → R.readReg (R.State.regs s) sp + slot-size < R.W.modulus
  → BlockStep hv prog fs s (instr-ctrl (c-pop r))
block-step-pop {hv} prog fs s r v cc h ft rr ok st-eq restores nw =
  post , exec-eq , record { dataCorr = dataPost ; pc-off = pco' ; ret-eq = retPost ; code-eq = code-eq cc }
  where
    I = instr-ctrl (c-pop r)
    cp = compile-trace prog
    dc = dataCorr cc ; po = pc-off cc
    ev = C.FlatCorrespondence.enc-sv hv v
    re = rr r (C.FlatCorrespondence.pop-reg r (falloc fs) ok)
    spv = R.readReg (R.State.regs s) sp
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    one : 0 < frame-slots (falloc fs)
    one = subst (0 <_) (sym (C.FlatCorrespondence.pop-one r (falloc fs) ok)) (s≤s z≤n)
    rd : R.readMem (R.State.memory s) (spv + 0) ≡ just ev
    rd = C.FlatCorrespondence.stack-eq-cur dc 0 one v st-eq
    mid : R.State
    mid = record s { regs = R.writeReg (R.State.regs s) (reg-for r) ev ; pc = R.State.pc s + 1 }
    sr1 = C.sets-role-at s r ev (R.State.pc s + 1) {re}
    sp-mid : R.readReg (R.State.regs mid) sp ≡ spv
    sp-mid = C.FlatCorrespondence.SetsRole.off-role sr1 role-sp {tt} (λ e → not-sp r (sym e))
    post : R.State
    post = record mid { regs = R.writeReg (R.State.regs mid) sp (spv + slot-size) ; pc = R.State.pc mid + 1 }
    f1 : R.fetch cp (R.State.pc s) ≡ just (ld (reg-for r) sp 0)
    f1 = trans (cong (R.fetch cp) po) (fetch-block-head prog (fpc fs) I ft)
    f2 : R.fetch cp (R.State.pc mid) ≡ just (addi sp sp (ℤ.+ slot-size))
    f2 = trans (cong (λ q → R.fetch cp (q + 1)) po) (fetch-block-2nd prog (fpc fs) I ft)
    st1 : R.step-not-halted cp s ≡ just mid
    st1 = step-ld {cp} {s} {reg-for r} {sp} {0} {ev} f1 rd
    wrap-free : R.readReg (R.State.regs mid) sp R.W.⊕ R.W.fromℤ (ℤ.+ slot-size) ≡ spv + slot-size
    wrap-free = subst (λ x → x R.W.⊕ R.W.fromℤ (ℤ.+ slot-size) ≡ spv + slot-size) (sym sp-mid)
                  (trans (R.WL.⊕-normʳ spv slot-size) (R.WL.⊕≡+ spv slot-size nw))
    st2 : R.step-not-halted cp mid ≡ just post
    st2 = subst (λ x → R.step-not-halted cp mid ≡ just (record mid { regs = R.writeReg (R.State.regs mid) sp x ; pc = R.State.pc mid + 1 }))
            wrap-free (step-addi {cp} {mid} {sp} {sp} {ℤ.+ slot-size} f2)
    exec-eq : R.exec 2 cp s ≡ just post
    exec-eq = trans (exec-1 {cp} {1} {s} {mid} halt-s st1 halt-s) (exec-1 {cp} {0} {mid} {post} halt-s st2 halt-s)
    dataPost : C.FlatCorrespondence.FlatCorr hv (flat-exec-instr I prog fs) post
    dataPost = C.FlatCorrespondence.sim-pop-word r v fs s mid post dc ok st-eq sr1 restores (C.sets-role-riscv64 mid role-sp _ _)
    step-eq : flat-exec-instr I prog fs ≡ record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) r v }
                                                    ; falloc = leave-frame (falloc fs) ; fpc = suc (fpc fs) }
    step-eq = trans (cong (λ b → pop-at b r fs) ok)
                    (cong (λ mv → record fs { floc = pop-mem r mv (floc fs) ; falloc = leave-frame (falloc fs) ; fpc = suc (fpc fs) }) st-eq)
    pco' : R.State.pc post ≡ blk-off prog (fpc (flat-exec-instr I prog fs))
    pco' = trans (trans (trans (+-assoc (R.State.pc s) 1 1) (cong (_+ 2) po)) (sym (blk-off-suc prog (fpc fs) I ft)))
                 (cong (λ z → blk-off prog (fpc z)) (sym step-eq))
    retPost : C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory post) (riscv64-link-claim post)
                (flink (flat-exec-instr I prog fs))
                (C.FlatCorrespondence.frames-of (falloc (flat-exec-instr I prog fs))) (AllocState.marks (falloc (flat-exec-instr I prog fs)))
                (fret (flat-exec-instr I prog fs))
    retPost = ret-ra prog (flat-exec-instr I prog fs) s post (ra-miss (R.State.regs s) r ev)
                (subst (λ z → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.State.memory s) (riscv64-link-claim s) (flink z)
                                (C.FlatCorrespondence.frames-of (falloc z)) (AllocState.marks (falloc z)) (fret z))
                       (sym step-eq)
                       (C.FlatCorrespondence.ret-pop-at (blk-off prog) (R.State.memory s) (riscv64-link-claim s) (flink fs) (falloc fs) (fret fs)
                          (C.FlatCorrespondence.pop-push r (falloc fs) ok) (ret-eq cc)))

-- D814: A BLOCK LINKED TO A LIST, `l-link r w` ↔ `lla t1, once_alloc_record ; ld t2, 8w(t1) ; sd t2, 0(r)`: the
-- record's word into the block's link word (`sim-link`). riscv64 keeps no record word in a register (`hd-on` false), so
-- the word is memory's (x86-64's `block-step-link-mem`), and `t1`, `t2` are no role's.
block-step-link-mem : ∀ {hv : HeapView} prog fs s r w hl v → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-link r w))
  → FlatMachine.gate-ok {FS} (instr-list (l-link r w)) (floc fs) (falloc fs) ≡ true
  → heapMem (floc fs) (C.FlatCorrespondence.rec-cell w) ≡ just v → AbstractExec.reg-rd {FS} (floc fs) r ≡ true
  → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl)
  → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (falloc fs)) (AtDynamic (offsetHL hl 0)) ≡ true
  → C.FlatCorrespondence.RegsReal
  → BlockStep hv prog fs s (instr-list (l-link r w))
block-step-link-mem {hv} prog fs s r w hl v cc h ft g e er ex ib rr =
  post , exec-eq , subst (λ z → CompiledCorr hv prog z post) (sym (FlatMachine.straight-pass {FS} i fs g))
    (record { dataCorr = dataPost ; pc-off = pco'
            ; ret-eq = subst (λ a → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.writeMem (R.State.memory s) a V) (riscv64-link-claim s) (flink fs)
                                      (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                             (sym addr1)
                             (ret-heap-store prog fs s (haddr hv c) V cc
                                (≤-trans (C.FlatCorrespondence.HeapView.dom-below hv live) (C.FlatCorrespondence.HeapView.front-lo hv)))
            ; code-eq = code-eq cc })
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    i = instr-list (l-link r w)
    c = offsetHL hl 0
    V = C.FlatCorrespondence.enc-sv hv v
    live = C.FlatCorrespondence.FlatCorr.dom-sized dc c (C.FlatCorrespondence.live-sized fs c ib)
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    u1 : R.State
    u1 = record s { regs = R.writeReg (R.State.regs s) t1 R.heap-base ; pc = R.State.pc s + 1 }
    u2 : R.State
    u2 = record u1 { regs = R.writeReg (R.State.regs u1) t2 V ; pc = R.State.pc u1 + 1 }
    f0 : R.fetch cp (R.State.pc s) ≡ just (lla-sym t1 alloc-record-symbol)
    f0 = trans (cong (R.fetch cp) po) (fetch-block-head prog (fpc fs) i ft)
    f1 : R.fetch cp (R.State.pc u1) ≡ just (ld t2 t1 (slot-to-disp w))
    f1 = trans (cong (λ p → R.fetch cp (p + 1)) po) (fetch-block-2nd prog (fpc fs) i ft)
    f2 : R.fetch cp (R.State.pc u2) ≡ just (sd t2 (reg-for r) (slot-to-disp free-link))
    f2 = trans (cong (R.fetch cp) (trans (+-assoc (R.State.pc s) 1 1) (cong (_+ 2) po))) (fetch-block-3rd prog (fpc fs) i ft)
    rd : R.readMem (R.State.memory u1) (R.effectiveAddr (R.State.regs u1) t1 (slot-to-disp w)) ≡ just V
    rd = trans (cong (R.readMem (R.State.memory s)) (sym (C.FlatCorrespondence.rec-cell-addr hv w (C.FlatCorrespondence.FlatCorr.dom-written dc (C.FlatCorrespondence.rec-cell w) e))))
               (C.FlatCorrespondence.FlatCorr.heap-eq dc (C.FlatCorrespondence.rec-cell w) (λ ()) e)
    post : R.State
    post = record u2 { memory = R.writeMem (R.State.memory u2) (R.effectiveAddr (R.State.regs u2) (reg-for r) (slot-to-disp free-link)) V
                     ; pc = R.State.pc u2 + 1 }
    st0 : R.step-not-halted cp s ≡ just u1
    st0 = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f0
    st1 : R.step-not-halted cp u1 ≡ just u2
    st1 = step-ld {cp} {u1} {t2} {t1} {slot-to-disp w} {V} f1 rd
    st2 : R.step-not-halted cp u2 ≡ just post
    st2 = step-sd {cp} {u2} {t2} {reg-for r} {slot-to-disp free-link} f2
    exec-eq : R.exec 3 cp s ≡ just post
    exec-eq = trans (exec-1 {cp} {2} {s} {u1} halt-s st0 halt-s)
              (trans (exec-1 {cp} {1} {u1} {u2} halt-s st1 halt-s)
                     (exec-1 {cp} {0} {u2} {post} halt-s st2 halt-s))
    vr = C.FlatCorrespondence.reg-rd-valid rr (floc fs) r er
    r-val : R.readReg (R.State.regs s) (reg-for r) ≡ haddr hv hl
    r-val = trans (reg-at dc r {vr}) (cong (C.FlatCorrespondence.enc-sv hv) ex)
    keep : R.readReg (R.State.regs u2) (reg-for r) ≡ R.readReg (R.State.regs s) (reg-for r)
    keep = subst (λ q → R.readReg (R.State.regs u2) q ≡ R.readReg (R.State.regs s) q) (sym (C.reg-for-areg r))
             (C.FlatCorrespondence.KeepsRoles.kr-role (C.keeps-t1-t2-riscv64 s R.heap-base V (R.State.pc u2)) (role-of r) {real-of (regs (floc fs)) r vr})
    addr1 : R.effectiveAddr (R.State.regs u2) (reg-for r) (slot-to-disp free-link) ≡ haddr hv c
    addr1 = trans (cong (_+ slot-to-disp free-link) (trans keep r-val)) (sym (C.FlatCorrespondence.haddr-offset hv hl 0))
    smk : R.State
    smk = R.mkstate (R.State.regs s) (R.writeMem (R.State.memory s) (haddr hv c) V) (R.State.pc s + 1 + 1 + 1) (R.State.halted s)
    post-eq : post ≡ R.mkstate (R.writeReg (R.writeReg (R.State.regs s) t1 R.heap-base) t2 V) (R.writeMem (R.State.memory s) (haddr hv c) V)
                                (R.State.pc s + 1 + 1 + 1) (R.State.halted s)
    post-eq = cong (λ a → R.mkstate (R.writeReg (R.writeReg (R.State.regs s) t1 R.heap-base) t2 V) (R.writeMem (R.State.memory s) a V)
                                    (R.State.pc s + 1 + 1 + 1) (R.State.halted s)) addr1
    dataPost : C.FlatCorrespondence.FlatCorr hv (FlatMachine.straight-go {FS} i fs) post
    dataPost = subst (C.FlatCorrespondence.FlatCorr hv (FlatMachine.straight-go {FS} i fs)) (sym post-eq)
                 (C.FlatCorrespondence.keep-all
                    (subst (λ z → C.FlatCorrespondence.FlatCorr hv z smk) (FlatMachine.straight-pass {FS} i fs g)
                       (C.FlatCorrespondence.sim-link r w hl v fs s smk dc g e er ex ib (C.sets-mem-riscv64 s _ _ _)))
                    (C.keeps-t1-t2-riscv64 smk R.heap-base V (R.State.pc s + 1 + 1 + 1)))
    pco' : R.State.pc post ≡ blk-off prog (suc (fpc fs))
    pco' = trans (cong (λ p → p + 1 + 1 + 1) po)
                 (trans (+-assoc (blk-off prog (fpc fs) + 1) 1 1)
                 (trans (+-assoc (blk-off prog (fpc fs)) 1 2) (sym (blk-off-suc prog (fpc fs) i ft))))

block-step-link : ∀ {hv : HeapView} prog fs s r w → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-link r w))
  → FlatMachine.gate-ok {FS} (instr-list (l-link r w)) (floc fs) (falloc fs) ≡ true
  → LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-list (l-link r w)) fs)) ≡ false
  → C.FlatCorrespondence.RegsReal
  → BlockStep hv prog fs s (instr-list (l-link r w))
block-step-link {hv} prog fs s r w cc h ft g nf rr = go (C.FlatCorrespondence.link-view (dataCorr cc) r w nf)
  where
    go : C.FlatCorrespondence.LinkOK fs r w → BlockStep hv prog fs s (instr-list (l-link r w))
    go (C.FlatCorrespondence.link-ok hl v e er ex ib) = block-step-link-mem prog fs s r w hl v cc h ft g e er ex ib rr

-- ★ (plan 0.159, the hand-gap sweep S3) A LIST'S HEAD MOVED ON, `l-next r w` ↔ `lla t1, once_alloc_record ; ld t2, 0(r) ;
-- sd t2, 8w(t1)`: the block's link word into the record's word (`sim-next`)
block-step-next-mem : ∀ {hv : HeapView} prog fs s r w hl v → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-next r w))
  → FlatMachine.gate-ok {FS} (instr-list (l-next r w)) (floc fs) (falloc fs) ≡ true
  → AbstractExec.reg-rd {FS} (floc fs) r ≡ true → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl)
  → heapMem (floc fs) (offsetHL hl 0) ≡ just v
  → RecW w → C.FlatCorrespondence.RegsReal
  → BlockStep hv prog fs s (instr-list (l-next r w))
block-step-next-mem {hv} prog fs s r w hl v cc h ft g er ex e lt rr =
  post , exec-eq , subst (λ z → CompiledCorr hv prog z post) (sym (FlatMachine.straight-pass {FS} i fs g))
    (record { dataCorr = dataPost ; pc-off = pco'
            ; ret-eq = subst (λ a → C.FlatCorrespondence.RetAddrs (blk-off prog) (R.writeMem (R.State.memory s) a V) (riscv64-link-claim s) (flink fs)
                                      (C.FlatCorrespondence.frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs))
                             (sym addr1)
                             (ret-heap-store prog fs s (haddr hv cell) V cc
                                (≤-trans (C.FlatCorrespondence.HeapView.dom-below hv live) (C.FlatCorrespondence.HeapView.front-lo hv)))
            ; code-eq = code-eq cc })
  where
    dc = dataCorr cc ; po = pc-off cc
    cp = compile-trace prog
    i = instr-list (l-next r w)
    cell = C.FlatCorrespondence.rec-cell w
    live = C.FlatCorrespondence.HeapView.rec-dom hv w lt
    V = C.FlatCorrespondence.enc-sv hv v
    halt-s : R.State.halted s ≡ false
    halt-s = trans (C.FlatCorrespondence.FlatCorr.halt-eq dc) h
    u1 : R.State
    u1 = record s { regs = R.writeReg (R.State.regs s) t1 R.heap-base ; pc = R.State.pc s + 1 }
    u2 : R.State
    u2 = record u1 { regs = R.writeReg (R.State.regs u1) t2 V ; pc = R.State.pc u1 + 1 }
    f0 : R.fetch cp (R.State.pc s) ≡ just (lla-sym t1 alloc-record-symbol)
    f0 = trans (cong (R.fetch cp) po) (fetch-block-head prog (fpc fs) i ft)
    f1 : R.fetch cp (R.State.pc u1) ≡ just (ld t2 (reg-for r) (slot-to-disp free-link))
    f1 = trans (cong (λ p → R.fetch cp (p + 1)) po) (fetch-block-2nd prog (fpc fs) i ft)
    f2 : R.fetch cp (R.State.pc u2) ≡ just (sd t2 t1 (slot-to-disp w))
    f2 = trans (cong (R.fetch cp) (trans (+-assoc (R.State.pc s) 1 1) (cong (_+ 2) po))) (fetch-block-3rd prog (fpc fs) i ft)
    r-val : R.readReg (R.State.regs u1) (reg-for r) ≡ haddr hv hl
    r-val = trans (C.t1-miss (R.State.regs s) r R.heap-base)
                  (trans (reg-at dc r {C.FlatCorrespondence.reg-rd-valid rr (floc fs) r er}) (cong (C.FlatCorrespondence.enc-sv hv) ex))
    rd : R.readMem (R.State.memory u1) (R.effectiveAddr (R.State.regs u1) (reg-for r) (slot-to-disp free-link)) ≡ just V
    rd = trans (cong (R.readMem (R.State.memory s)) (trans (cong (_+ slot-to-disp free-link) r-val) (sym (C.FlatCorrespondence.haddr-offset hv hl 0))))
               (C.FlatCorrespondence.FlatCorr.heap-eq dc (offsetHL hl 0) (λ ()) e)
    post : R.State
    post = record u2 { memory = R.writeMem (R.State.memory u2) (R.effectiveAddr (R.State.regs u2) t1 (slot-to-disp w)) V
                     ; pc = R.State.pc u2 + 1 }
    st0 : R.step-not-halted cp s ≡ just u1
    st0 = step-lla-sym {cp} {s} {t1} {alloc-record-symbol} f0
    st1 : R.step-not-halted cp u1 ≡ just u2
    st1 = step-ld {cp} {u1} {t2} {reg-for r} {slot-to-disp free-link} {V} f1 rd
    st2 : R.step-not-halted cp u2 ≡ just post
    st2 = step-sd {cp} {u2} {t2} {t1} {slot-to-disp w} f2
    exec-eq : R.exec 3 cp s ≡ just post
    exec-eq = trans (exec-1 {cp} {2} {s} {u1} halt-s st0 halt-s)
              (trans (exec-1 {cp} {1} {u1} {u2} halt-s st1 halt-s)
                     (exec-1 {cp} {0} {u2} {post} halt-s st2 halt-s))
    addr1 : R.effectiveAddr (R.State.regs u2) t1 (slot-to-disp w) ≡ haddr hv cell
    addr1 = sym (C.FlatCorrespondence.rec-cell-addr hv w live)
    smk : R.State
    smk = R.mkstate (R.State.regs s) (R.writeMem (R.State.memory s) (haddr hv cell) V) (R.State.pc s + 1 + 1 + 1) (R.State.halted s)
    post-eq : post ≡ R.mkstate (R.writeReg (R.writeReg (R.State.regs s) t1 R.heap-base) t2 V) (R.writeMem (R.State.memory s) (haddr hv cell) V)
                                (R.State.pc s + 1 + 1 + 1) (R.State.halted s)
    post-eq = cong (λ a → R.mkstate (R.writeReg (R.writeReg (R.State.regs s) t1 R.heap-base) t2 V) (R.writeMem (R.State.memory s) a V)
                                    (R.State.pc s + 1 + 1 + 1) (R.State.halted s)) addr1
    dataPost : C.FlatCorrespondence.FlatCorr hv (FlatMachine.straight-go {FS} i fs) post
    dataPost = subst (C.FlatCorrespondence.FlatCorr hv (FlatMachine.straight-go {FS} i fs)) (sym post-eq)
                 (C.FlatCorrespondence.keep-all
                    (subst (λ z → C.FlatCorrespondence.FlatCorr hv z smk) (FlatMachine.straight-pass {FS} i fs g)
                       (C.FlatCorrespondence.sim-next r w hl v fs s smk dc g er ex e lt (λ ()) (C.sets-mem-riscv64 s _ _ _)))
                    (C.keeps-t1-t2-riscv64 smk R.heap-base V (R.State.pc s + 1 + 1 + 1)))
    pco' : R.State.pc post ≡ blk-off prog (suc (fpc fs))
    pco' = trans (cong (λ p → p + 1 + 1 + 1) po)
                 (trans (+-assoc (blk-off prog (fpc fs) + 1) 1 1)
                 (trans (+-assoc (blk-off prog (fpc fs)) 1 2) (sym (blk-off-suc prog (fpc fs) i ft))))

block-step-next : ∀ {hv : HeapView} prog fs s r w → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-list (l-next r w))
  → FlatMachine.gate-ok {FS} (instr-list (l-next r w)) (floc fs) (falloc fs) ≡ true
  → LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-list (l-next r w)) fs)) ≡ false
  → RecW w → C.FlatCorrespondence.RegsOff fs → C.FlatCorrespondence.RegsReal
  → BlockStep hv prog fs s (instr-list (l-next r w))
block-step-next {hv} prog fs s r w cc h ft g nf lt off rr = go (C.FlatCorrespondence.next-view (dataCorr cc) r w nf)
  where
    go : C.FlatCorrespondence.NextOK fs r → BlockStep hv prog fs s (instr-list (l-next r w))
    go (C.FlatCorrespondence.next-ok hl v er ex e) = block-step-next-mem prog fs s r w hl v cc h ft g er ex e lt rr
