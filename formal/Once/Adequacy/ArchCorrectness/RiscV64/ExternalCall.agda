-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.ExternalCall (plan 0.111 S4 (c))
--
-- An external call on riscv64 (`FlatCore.ExternalOwed`), at the LP64 convention:
-- which registers are whose, and how the call moves the machine (the move of a
-- block answer's destination into `a1`, the argument's into `a0`, the return past the call).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _≤_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Target.RiscV64.Syntax using (slot-size)
open import Once.CCC.Target.RiscV64.RuntimeParams using (rv64-runtime)
open import Once.Memory.RuntimeContract using (module RuntimeContract)
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Spec.Name using (CanonicalName)

import Once.Target.GpOrder
import Once.Target.RiscV64.PhysReg
module Once.Adequacy.ArchCorrectness.RiscV64.ExternalCall
  (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : FrameSemantics.frame-word FS ≡ slot-size)
  (fmt-eq : FrameSemantics.float-format FS ≡ binary64)
  (align-eq : suc (FrameSemantics.frame-align FS) ≡ 2)
  -- a frame is in the stack's region
  (in-stack : ∀ f → FrameSemantics.frame-base FS f ≤ RuntimeContract.stack-upper rv64-runtime)
  -- the caller-saved block (plan 0.166 step 5, D791): an external call may write the order's block
  (sclob-eq : FrameSemantics.fs-sclob FS ≡ Once.Target.GpOrder.sclob Once.Target.RiscV64.PhysReg.gp-order)
  where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (length; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Once.Target.GpOrder using (Kept; kept-by)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just)
import Data.Maybe.Relation.Unary.All as MA
open import Data.Nat.Base using (zero; _+_; _*_; s≤s; z≤n)
open import Data.Nat.Properties using (+-assoc; +-suc)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₁)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Type using (fits-int)
open import Once.CCC.Codegen.SigOpCall using (block-answer)
open import Once.CCC.Codegen.StackDepth using (sigop-need)
open import Once.CCC.Machine.SMCore using (AbstractTrace; instr-sigop; module LocState; Input1; readReg; module AbstractExec)
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.CCC.Target.RiscV64.Semantics as X
import Once.CCC.Target.RiscV64.Syntax as XS
open import Once.CCC.Target.RiscV64.AbstractToRiscV using (compile-trace; compile-abstract; sigop-code-ext; ext-move)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; External)
import Once.Spec.ABI
open import Once.Spec.ABI using (place; by-ref)
import Once.Spec.Signature as S
open S using (BTy)
open import Once.Target.Arch using (arch-numerics; riscv64)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Target.RiscV64.ABI using (lp64-riscv64)
import Once.Target.RiscV64.PhysReg as P
import Once.Target.RiscV64.ABI as G
open import Once.Adequacy.CPU.Callees using (called)
open import Once.Adequacy.CPU.RiscV64.ABIMachine using (machine)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (role-sp; role-clos; role-heap; role-out; role-in1; role-gp; outside-block)
open import Once.Adequacy.ArchCorrectness.RiscV64.RegRoles using (riscv64-roles)
open import Once.Adequacy.ArchCorrectness.RiscV64.FlatComposition FS using (module FlatComposition)
open FlatComposition using (blk-off; blk-len; blk-off-suc)
import Once.Adequacy.ArchCorrectness.RiscV64.FlatSimulation as FSim
private
  module FSr = FSim o FS word-eq fmt-eq using (riscv64-link-claim; module C; module CompiledCorrespondence)
open FSr.CompiledCorrespondence using (CompiledCorr; module CompiledCorr)
open FSr.C.FlatCorrespondence using (HeapView; module HeapView)

open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalCodomain using (ref-block)
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalOwed as EO
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RL
private
  xreg : X.State → P.Reg → ℕ
  xreg s r = X.readReg (X.State.regs s) r
open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalMove machine lp64-riscv64 riscv64-roles xreg using (Moved; Saved; SavedReg)
open RL o FS slot-size word-eq using (RunLow)
open FlatMachine {FS} using (FlatState; fetch; flat-exec-instr; module FlatState)
open FlatState using (floc; fpc)

private
  -- the kept allocatable registers are callee-saved (in `PhysReg.gp-order`'s order, D791)
  kept-saved : Kept SavedReg Once.Target.RiscV64.PhysReg.gp-order
  kept-saved = kept-by (G.s3 , there (there (there (there (there (there (here refl)))))) , λ _ → refl)
               ((G.s4 , there (there (there (there (there (there (there (here refl))))))) , λ _ → refl)
                ∷ (G.s0 , there (there (there (here refl))) , λ _ → refl) ∷ [])

  -- the roles a call keeps are callee-saved registers
  saved : Saved (FrameSemantics.fs-sclob FS)
  saved role-sp   _ _ _ _ = G.sp , here refl , λ _ → refl
  saved role-clos _ _ _ _ = G.s1 , there (there (there (there (here refl)))) , λ _ → refl
  saved role-heap _ _ _ _ = G.s2 , there (there (there (there (there (here refl))))) , λ _ → refl
  saved role-out  _ n _ _ = ⊥-elim (n refl)
  saved role-in1  _ _ n _ = ⊥-elim (n refl)
  saved (role-gp i) _ _ _ nc = Once.Target.GpOrder.kept-at Once.Target.RiscV64.PhysReg.gp-order kept-saved i (outside-block sclob-eq i nc)

module Owedr = EO o FS machine lp64-riscv64 (arch-numerics riscv64) riscv64-roles xreg word-eq X.State.halted X.heap-base FSr.riscv64-link-claim
  X.State.pc XS.Program compile-trace X.find-label blk-off blk-len X.exec X.W.modulus
  (λ _ → refl) (λ _ → refl) saved refl align-eq
  (RuntimeContract.stack-upper rv64-runtime) (λ le → inj₁ (z≤n , le)) in-stack
  using (Steps; module Steps; external; Held; held)
open Owedr using (Steps; external; Held; held)
open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalMeant FS machine lp64-riscv64 (arch-numerics riscv64) using (Meant)

------------------------------------------------------------------------
-- THE CALL: past the moves of a block answer's destination into `a1` and of
-- the argument (the model's `t0`) into `a0`
------------------------------------------------------------------------
mv-step : P.Reg → P.Reg → X.State → X.State
mv-step rd rs s = record s { regs = X.writeReg (X.State.regs s) rd (X.readReg (X.State.regs s) rs)
                           ; pc = X.State.pc s + 1 }

pre-at : Bool → X.State → X.State
pre-at true  s = mv-step P.a0 P.t0 (mv-step P.a1 P.a0 s)
pre-at false s = mv-step P.a0 P.t0 s

halt-past : X.State → X.State
halt-past s = record s { pc = suc (X.State.pc s) ; halted = true }

private
  -- the moves write no register a callee saves
  kept-mv : ∀ d (s : X.State) {r} → r ∈ Once.Spec.ABI.Convention.preserved lp64-riscv64 → Once.Spec.ABI.Machine.reg machine (pre-at d s) r ≡ Once.Spec.ABI.Machine.reg machine s r
  kept-mv true  s (here refl) = refl
  kept-mv true  s (there (here refl)) = refl
  kept-mv true  s (there (there (here refl))) = refl
  kept-mv true  s (there (there (there (here refl)))) = refl
  kept-mv true  s (there (there (there (there (here refl))))) = refl
  kept-mv true  s (there (there (there (there (there (here refl)))))) = refl
  kept-mv true  s (there (there (there (there (there (there (here refl))))))) = refl
  kept-mv true  s (there (there (there (there (there (there (there (here refl)))))))) = refl
  kept-mv true  s (there (there (there (there (there (there (there (there (here refl))))))))) = refl
  kept-mv true  s (there (there (there (there (there (there (there (there (there (here refl)))))))))) = refl
  kept-mv true  s (there (there (there (there (there (there (there (there (there (there (here refl))))))))))) = refl
  kept-mv true  s (there (there (there (there (there (there (there (there (there (there (there (here refl)))))))))))) = refl
  kept-mv true  s (there (there (there (there (there (there (there (there (there (there (there (there (here refl))))))))))))) = refl
  kept-mv true  s (there (there (there (there (there (there (there (there (there (there (there (there (there (here refl)))))))))))))) = refl
  kept-mv true  s (there (there (there (there (there (there (there (there (there (there (there (there (there (there (here refl))))))))))))))) = refl
  kept-mv false s (here refl) = refl
  kept-mv false s (there (here refl)) = refl
  kept-mv false s (there (there (here refl))) = refl
  kept-mv false s (there (there (there (here refl)))) = refl
  kept-mv false s (there (there (there (there (here refl))))) = refl
  kept-mv false s (there (there (there (there (there (here refl)))))) = refl
  kept-mv false s (there (there (there (there (there (there (here refl))))))) = refl
  kept-mv false s (there (there (there (there (there (there (there (here refl)))))))) = refl
  kept-mv false s (there (there (there (there (there (there (there (there (here refl))))))))) = refl
  kept-mv false s (there (there (there (there (there (there (there (there (there (here refl)))))))))) = refl
  kept-mv false s (there (there (there (there (there (there (there (there (there (there (here refl))))))))))) = refl
  kept-mv false s (there (there (there (there (there (there (there (there (there (there (there (here refl)))))))))))) = refl
  kept-mv false s (there (there (there (there (there (there (there (there (there (there (there (there (here refl))))))))))))) = refl
  kept-mv false s (there (there (there (there (there (there (there (there (there (there (there (there (there (here refl)))))))))))))) = refl
  kept-mv false s (there (there (there (there (there (there (there (there (there (there (there (there (there (there (here refl))))))))))))))) = refl

  -- the call is the last instruction of its block
  one-past : ∀ d sym (s : X.State) → suc (X.State.pc (pre-at d s)) ≡ X.State.pc s + length (ext-move d ++ XS.call-sym sym ∷ [])
  one-past true  _ s = trans (cong suc (+-assoc (X.State.pc s) 1 1)) (sym (+-suc (X.State.pc s) 2))
  one-past false _ s = sym (+-suc (X.State.pc s) 1)

  moved-at : ∀ d {b s} → (place b ≡ by-ref → d ≡ true) → Moved b s (pre-at d s)
  moved-at true  {s = s} r = record { mo-reg = kept-mv true s ; mo-arg = refl ; mo-mem = λ _ → refl ; mo-dst = λ _ → refl }
  moved-at false {s = s} r = record { mo-reg = kept-mv false s ; mo-arg = refl ; mo-mem = λ _ → refl ; mo-dst = λ ref → ⊥-elim (no (r ref)) }
    where no : false ≡ true → ⊥
          no ()

  -- where the call returns to, or halts
  steps : ∀ {hv : HeapView} {prog fs s A B} (si : SigOpInfo A B) → External (SigOpInfo.sem si) → CompiledCorr hv prog fs s
        → fetch prog (fpc fs) ≡ just (instr-sigop si)
        → Steps prog (fpc fs) (pre-at (block-answer (SigOpInfo.conB si)) s) halt-past
  steps {prog = prog} {fs} {s} si ext cc ftq = record
    { next     = λ { (p , h) → trans p past , h }
    ; halt-reg = λ _ → refl
    ; halt-mem = λ _ → refl
    ; halt-pc  = past
    ; halt-set = refl }
    where
      d = block-answer (SigOpInfo.conB si)
      past : suc (X.State.pc (pre-at d s)) ≡ blk-off prog (suc (fpc fs))
      past = trans (one-past d (once-symbol-path (SigOpInfo.name si)) s)
               (trans (cong₂ _+_ (CompiledCorr.pc-off cc) (sym (cong length (sigop-code-ext ext d (once-symbol-path (SigOpInfo.name si))))))
                 (sym (blk-off-suc prog (fpc fs) (instr-sigop si) ftq)))

-- ★ the machine, after an external call, from the declaration's half (`Meant`)
external-call : ∀ {hv : HeapView} {prog fs s X} {b : BTy} (si : SigOpInfo X (S.⌜_⌝ {0} b)) {reached}
  → let s₁ = pre-at (block-answer (SigOpInfo.conB si)) s in
    RunLow prog fs → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-sigop si)
  → External (SigOpInfo.sem si) → CompiledCorr hv prog fs s
  → HeapView.hfront hv + sigop-need si * 8 ≤ X.readReg (X.State.regs s) P.sp
  → (∀ x → AbstractExec.decode-at {FS} (SigOpInfo.baseA si) (readReg (LocState.regs (floc fs)) Input1) (floc fs) ≡ just x → Meant (floc fs) s₁ b si reached x)
  → MA.All (CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs)) (called halt-past reached s₁)
external-call {hv} {prog} {fs} {s} {b = b} si rl run ftq ext cc rm meant =
  external si rl run ftq ext cc rm (moved-at _ (ref-block b (SigOpInfo.conB si))) (steps si ext cc ftq) meant

-- ★ …and the argument of its event
external-held : ∀ {hv : HeapView} {prog fs s X} {b : BTy} (si : SigOpInfo X (S.⌜_⌝ {0} b)) {reached}
  → let s₁ = pre-at (block-answer (SigOpInfo.conB si)) s in
    RunLow prog fs → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-sigop si)
  → External (SigOpInfo.sem si) → CompiledCorr hv prog fs s
  → HeapView.hfront hv + sigop-need si * 8 ≤ X.readReg (X.State.regs s) P.sp
  → (∀ x → AbstractExec.decode-at {FS} (SigOpInfo.baseA si) (readReg (LocState.regs (floc fs)) Input1) (floc fs) ≡ just x → Meant (floc fs) s₁ b si reached x)
  → Held fs s₁ si
external-held {hv} {prog} {fs} {s} {b = b} si rl run ftq ext cc rm meant =
  held si rl run ftq ext cc rm (moved-at _ (ref-block b (SigOpInfo.conB si))) (steps si ext cc ftq) meant
