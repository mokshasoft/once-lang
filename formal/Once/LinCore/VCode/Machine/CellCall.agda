-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.CellCall (was `VCellCall`, T4b) — plan 0.159 (D740): ★ A CALL THROUGH A CELL'S
-- CODE WORD (`vcallc p w as rs`) on the VCode machine. One step: the
-- cell's word `w` loaded (`load-at w`, `Input1` the cell's pointer), its
-- code entry (`codeEntry`: `SV-Code ℓ` names `e-thunk ℓ`) found in the
-- program (a fact the caller gives, `o-tfn`'s form), the argument words
-- read, the callee entered (`callS`: its frame, its parameters bound to the
-- words), the caller suspended at the code after the call binding `rs`.
-- The heap and the allocator's blocks are untouched (`Frm` over nothing).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just; maybe′)
open import Data.Bool.Base using (false)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (e-thunk)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Machine.CellCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VCode; vcallc; _⨾_; module Machine; module Step)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords

module CC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; gets; sets; run; withI; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; callS; findFn; enterM; susp; ∅; faultS; codeEntry)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; vld-cell; step-run)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)

  -- the memory after the call: the word loaded, the callee's frame entered
  callM : ℕ → Mem → W → W → Mem
  callM b m x w = enterM b (ldM m x w)

  -- ★★ the step
  cell-call : ∀ fb bl (c : VCode ℕ) st (e : Env) m p w as rs ι ℓ ws g
            → e p ≡ just (cellPtr ι) → LocState.heapMem (Mem.loc m) (cellLoc ι w) ≡ just (SV-Code ℓ)
            → gets e as ≡ just ws → findFn P (e-thunk ℓ) ≡ just g → LocState.halted (Mem.loc m) ≡ false
            → stepS P (vstate fb bl (vcallc p w as rs ⨾ c) e m st)
              ≡ vstate (fr g) (VFun.blocks g) (VFun.entry g) (sets ∅ (VFun.params g) ws)
                       (callM (fr g) m (cellPtr ι) (SV-Code ℓ)) (susp fb bl e c rs ∷ st)
  cell-call fb bl c st e m p w as rs ι ℓ ws g ep hw ga fg h =
    trans (step-run refl h)
      (trans (cong (λ y → maybe′ K (record σ { vmem = faultM m }) y) ep)
        (trans (cong M₁ (vld-cell ι w m hw))
          (trans (cong (λ y → maybe′ (λ ws′ → maybe′ (λ q → callS (record σ { vmem = m₁ }) (findFn P q) ws′ c rs) (faultS σ) (just (e-thunk ℓ)))
                                     (faultS σ) y) ga)
                 (cong (λ y → callS (record σ { vmem = m₁ }) y ws c rs) fg))))
    where
      σ : VState
      σ = vstate fb bl (vcallc p w as rs ⨾ c) e m st
      M₁ : Mem → VState
      M₁ m′ = maybe′ (λ ws′ → maybe′ (λ q → callS (record σ { vmem = m′ }) (findFn P q) ws′ c rs) (faultS σ) (codeEntry m′))
                     (faultS σ) (gets e as)
      K : W → VState
      K x = M₁ (run (load-at w) (withI x m))
      m₁ : Mem
      m₁ = ldM m (cellPtr ι) (SV-Code ℓ)

  -- the call's memory: the heap and the blocks as they were
  frm-call : ∀ b m x w → Frm (LocState.heapMem (Mem.loc m)) (LocState.heapMem (Mem.loc (callM b m x w)))
                            (Mem.alloc m) (Mem.alloc (callM b m x w)) []
  frm-call b m x w = record { h-miss = λ _ _ → refl ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl }

  call-halted : ∀ b m x w → LocState.halted (Mem.loc (callM b m x w)) ≡ LocState.halted (Mem.loc m)
  call-halted b m x w = refl

  call-log : ∀ b m x w → LocState.ev-log (Mem.loc (callM b m x w)) ≡ LocState.ev-log (Mem.loc m)
  call-log b m x w = refl
