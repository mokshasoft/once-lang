-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-64.ExternalCall (plan 0.111 S4 (c))
--
-- An external call on x86-64 (`FlatCore.ExternalOwed`), at the SysV convention:
-- which registers are whose, and how the call moves the machine (the move of a
-- block answer's destination into `rsi`, the return past the call).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _≤_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Target.X86-64.Syntax using (slot-size)
open import Once.CCC.Target.X86-64.RuntimeParams using (x86-64-runtime)
open import Once.Memory.RuntimeContract using (module RuntimeContract)
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Spec.Name using (CanonicalName)

import Once.Target.GpOrder
import Once.Target.X86-64.PhysReg
module Once.Adequacy.ArchCorrectness.X86-64.ExternalCall
  (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : FrameSemantics.frame-word FS ≡ slot-size)
  (fmt-eq : FrameSemantics.float-format FS ≡ binary64)
  (align-eq : suc (FrameSemantics.frame-align FS) ≡ 2)
  -- a frame is in the stack's region
  (in-stack : ∀ f → FrameSemantics.frame-base FS f ≤ RuntimeContract.stack-upper x86-64-runtime)
  -- the caller-saved block (plan 0.166 step 5, D791): an external call may write the order's block
  (sclob-eq : FrameSemantics.fs-sclob FS ≡ Once.Target.GpOrder.sclob Once.Target.X86-64.PhysReg.gp-order)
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
open import Data.Nat.Properties using (+-comm; +-assoc; ≤-trans)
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
import Once.CCC.Target.X86-64.Semantics as X
import Once.CCC.Target.X86-64.Syntax as XS
open XS using (reg)
open import Once.CCC.Target.X86-64.AbstractToX86 using (compile-trace; compile-abstract; sigop-code-ext; ext-move)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; External)
import Once.Spec.ABI
open import Once.Spec.ABI using (place; by-ref)
import Once.Spec.Signature as S
open S using (BTy)
open import Once.Target.Arch using (arch-numerics; x86-64)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Target.X86-64.ABI using (sysv-x86-64)
open import Once.Target.X86-64.PhysReg using (Reg; rax; rbx; rcx; rdx; rsi; rdi; rbp; rsp; r8; r9; r10; r11; r12; r13; r14; r15)
open import Once.Adequacy.CPU.Callees using (called)
open import Once.Adequacy.CPU.X86-64.ABIMachine using (machine)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (role-sp; role-clos; role-heap; role-out; role-in1; role-gp; outside-block)
open import Once.Adequacy.ArchCorrectness.X86-64.RegRoles using (x86-64-roles)
open import Once.Adequacy.ArchCorrectness.X86-64.FlatComposition FS using (module FlatComposition)
open FlatComposition using (blk-off; blk-len; blk-off-suc)
import Once.Adequacy.ArchCorrectness.X86-64.FlatSimulation as FSim
private
  module FS64 = FSim o FS word-eq fmt-eq using (x86-64-link-claim; module C; module CompiledCorrespondence)
open FS64.CompiledCorrespondence using (CompiledCorr; module CompiledCorr)
open FS64.C.FlatCorrespondence using (HeapView; module HeapView)

open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalCodomain using (ref-block)
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalOwed as EO
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RL
private
  xreg : X.State → Reg → ℕ
  xreg s r = X.readReg (X.State.regs s) r
open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalMove machine sysv-x86-64 x86-64-roles xreg using (Moved; Saved; SavedReg)
open RL o FS slot-size word-eq using (RunLow)
open FlatMachine {FS} using (FlatState; fetch; flat-exec-instr; module FlatState)
open FlatState using (floc; fpc)

private
  preserved-not-dst : ∀ {r : Reg} → r ∈ Once.Spec.ABI.Convention.preserved sysv-x86-64 → ¬ (r ≡ rsi)
  preserved-not-dst (here ())                                                      refl
  preserved-not-dst (there (here ()))                                              refl
  preserved-not-dst (there (there (here ())))                                      refl
  preserved-not-dst (there (there (there (here ()))))                              refl
  preserved-not-dst (there (there (there (there (here ())))))                      refl
  preserved-not-dst (there (there (there (there (there (here ()))))))              refl
  preserved-not-dst (there (there (there (there (there (there (here ())))))))      refl
  preserved-not-dst (there (there (there (there (there (there (there ())))))))     refl

  -- the kept allocatable registers are callee-saved (in `PhysReg.gp-order`'s order, D791)
  kept-saved : Kept SavedReg Once.Target.X86-64.PhysReg.gp-order
  kept-saved = kept-by (rbx , there (here refl) , λ _ → refl)
               ((rbp , there (there (here refl)) , λ _ → refl) ∷ (r13 , there (there (there (there (here refl)))) , λ _ → refl)
                ∷ (r14 , there (there (there (there (there (here refl))))) , λ _ → refl) ∷ [])

  -- the roles a call keeps are callee-saved registers
  saved : Saved (FrameSemantics.fs-sclob FS)
  saved role-sp   _ _ _ _ = rsp , here refl , λ _ → refl
  saved role-clos _ _ _ _ = r12 , there (there (there (here refl))) , λ _ → refl
  saved role-heap _ _ _ _ = r15 , there (there (there (there (there (there (here refl)))))) , λ _ → refl
  saved role-out  _ n _ _ = ⊥-elim (n refl)
  saved role-in1  _ _ n _ = ⊥-elim (n refl)
  saved (role-gp i) _ _ _ nc = Once.Target.GpOrder.kept-at Once.Target.X86-64.PhysReg.gp-order kept-saved i (outside-block sclob-eq i nc)

module Owed64 = EO o FS machine sysv-x86-64 (arch-numerics x86-64) x86-64-roles xreg word-eq X.State.halted X.heap-base FS64.x86-64-link-claim
  X.State.pc XS.Program compile-trace X.find-label blk-off blk-len X.exec X.W.modulus
  (λ _ → refl) (λ _ → refl) saved refl align-eq
  (RuntimeContract.stack-upper x86-64-runtime) (λ le → inj₁ (z≤n , le)) in-stack
  using (Steps; module Steps; external; Held; held)
open Owed64 using (Steps; external; Held; held)
open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalMeant FS machine sysv-x86-64 (arch-numerics x86-64) using (Meant)

------------------------------------------------------------------------
-- THE CALL: past the move of a block answer's destination into `rsi`
------------------------------------------------------------------------
pre-at : Bool → X.State → X.State
pre-at true  s = record (X.writeOperand s (reg rsi) (X.readReg (X.State.regs s) rax)) { pc = X.State.pc s + 1 }
pre-at false s = s

halt-past : X.State → X.State
halt-past s = record s { pc = suc (X.State.pc s) ; halted = true }

private
  -- `rsi` alone changes
  rsi-only : ∀ rf v r → ¬ (r ≡ rsi) → X.readReg (X.writeReg rf rsi v) r ≡ X.readReg rf r
  rsi-only rf v rax n = refl
  rsi-only rf v rbx n = refl
  rsi-only rf v rcx n = refl
  rsi-only rf v rdx n = refl
  rsi-only rf v rsi n = ⊥-elim (n refl)
  rsi-only rf v rdi n = refl
  rsi-only rf v rbp n = refl
  rsi-only rf v rsp n = refl
  rsi-only rf v r8  n = refl
  rsi-only rf v r9  n = refl
  rsi-only rf v r10 n = refl
  rsi-only rf v r11 n = refl
  rsi-only rf v r12 n = refl
  rsi-only rf v r13 n = refl
  rsi-only rf v r14 n = refl
  rsi-only rf v r15 n = refl

  -- the call is the last instruction of its block
  one-past : ∀ d sym (s : X.State) → suc (X.State.pc (pre-at d s)) ≡ X.State.pc s + length (ext-move d ++ XS.call-sym sym ∷ [])
  one-past true  sym s = trans (cong suc (+-comm (X.State.pc s) 1)) (+-comm 2 (X.State.pc s))
  one-past false sym s = +-comm 1 (X.State.pc s)

  moved-at : ∀ d {b s} → (place b ≡ by-ref → d ≡ true) → Moved b s (pre-at d s)
  moved-at true  {s = s} r = record { mo-reg = λ {r} m → rsi-only (X.State.regs s) _ r (preserved-not-dst m) ; mo-arg = refl ; mo-mem = λ _ → refl ; mo-dst = λ _ → refl }
  moved-at false         r = record { mo-reg = λ _ → refl ; mo-arg = refl ; mo-mem = λ _ → refl ; mo-dst = λ ref → ⊥-elim (no (r ref)) }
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
  → HeapView.hfront hv + sigop-need si * 8 ≤ X.readReg (X.State.regs s) rsp
  → (∀ x → AbstractExec.decode-at {FS} (SigOpInfo.baseA si) (readReg (LocState.regs (floc fs)) Input1) (floc fs) ≡ just x → Meant (floc fs) s₁ b si reached x)
  → MA.All (CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs)) (called halt-past reached s₁)
external-call {hv} {prog} {fs} {s} {b = b} si rl run ftq ext cc rm meant =
  external si rl run ftq ext cc rm (moved-at _ (ref-block b (SigOpInfo.conB si))) (steps si ext cc ftq) meant

-- ★ …and the argument of its event
external-held : ∀ {hv : HeapView} {prog fs s X} {b : BTy} (si : SigOpInfo X (S.⌜_⌝ {0} b)) {reached}
  → let s₁ = pre-at (block-answer (SigOpInfo.conB si)) s in
    RunLow prog fs → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-sigop si)
  → External (SigOpInfo.sem si) → CompiledCorr hv prog fs s
  → HeapView.hfront hv + sigop-need si * 8 ≤ X.readReg (X.State.regs s) rsp
  → (∀ x → AbstractExec.decode-at {FS} (SigOpInfo.baseA si) (readReg (LocState.regs (floc fs)) Input1) (floc fs) ≡ just x → Meant (floc fs) s₁ b si reached x)
  → Held fs s₁ si
external-held {hv} {prog} {fs} {s} {b = b} si rl run ftq ext cc rm meant =
  held si rl run ftq ext cc rm (moved-at _ (ref-block b (SigOpInfo.conB si))) (steps si ext cc ftq) meant
