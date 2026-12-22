-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.CallReuse — plan 0.159 arm 4 (rev) B2(c): ★ THE OWNED REVERSING WALK'S CALL
-- (`Arm.Walk.Call`'s form): from the caller at `vcall`, the list's word heading a segment of cells, the function's
-- frame entered, its body (`Arm.Walk.LoopReuse.WR.Loop.run`), its `ret` past the frame's gate: the caller's next code,
-- the last cell's word bound, the heap the segment relinked onto the accumulator, the allocator as it was.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Unit.Base using (tt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.Walk.CallReuse
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; vld; vst; vmov; brt; ret; vcall;
  _⨾_; module Step; module Machine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink)
import Once.LinCore.VCode.Machine.Leave
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Arm.Walk.Loop
import Once.LinCore.VCode.Arm.Walk.LoopReuse
import Once.LinCore.VCode.Trace.Residue

module CR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM; leaveM)
  open Once.LinCore.VCode.Machine.Leave fmt {FS} ldConst fr using (leaveM-ok)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LSeg; Cells; step+)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr P using (ret-step; call-step; cells-enter)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+)
  open Once.LinCore.VCode.Arm.Walk.Loop.WL fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-then; steps-then)
  open Once.LinCore.VCode.Arm.Walk.LoopReuse.WR fmt ans bw {FS} U ncty wordOf ldConst fr P using (relinkH; lastP; module Loop)

  module Call (F : VFun ℕ) (g : CanonicalName) (x t acc : ℕ)
              (dxt : ¬ x ≡ t) (dax : ¬ acc ≡ x) (dat : ¬ acc ≡ t)
              (fF : findFn P (e-fn g) ≡ just F)
              (eF : VFun.entry F ≡ brt x 1 [] 0 [])
              (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (vld t x cellLink ⨾ vst x cellLink acc ⨾ vmov acc x ⨾ vmov x t ⨾ brt x 1 [] 0 [])))
              (b1 : blockAt (VFun.blocks F) 1 ≡ just (vblock [] (ret (acc ∷ [])))) where

    -- ★★ THE CALL OF THE REVERSING WALK
    callRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws hs is {xw y}
            → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws x ≡ just xw → sets ∅ (VFun.params F) ws acc ≡ just y
            → LSeg (LocState.heapMem (Mem.loc m₀)) xw hs is → Cells 2 (Mem.alloc m₀) is
            → LocState.halted (Mem.loc m₀) ≡ false
            → Σ ℕ λ N → Σ Mem λ m′ → stepsS P N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
                ≡ vstate frm₀ bl₀ cK (set e₀ r (lastP y is)) m′ st₀
                × (∀ l → LocState.heapMem (Mem.loc m′) l ≡ relinkH (LocState.heapMem (Mem.loc m₀)) is y l)
                × Mem.alloc m′ ≡ Mem.alloc m₀ × LocState.halted (Mem.loc m′) ≡ false
                × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
                × Tr N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r ws hs is {xw} {y} eg ex ea sg C hm =
      suc (N₁ + 1) , mF
      , step+ (N₁ + 1) σ₀ σ₁ S1 (steps-then N₁ 1 σ₁ σR _ R1 (step+ 0 σR _ RT refl))
      , HP , cong (FlatMachine.leave-frame {FS}) {x = Mem.alloc m′} {y = Mem.alloc mE} AL , HL , LG
      , tr-then S1 (λ _ → tt) (tr-+ (subst (λ cd → Tr N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) TR)
          (subst (Tr 1) (sym R1) (tr-then RT (λ _ → tt) (λ _ ()))))
      where
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        σ₀ = vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀
        σ₁ = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        open Loop (fr F) (VFun.blocks F) stF x t acc dxt dax dat b0 b1 using (run)
        FR = run hs is eP mE {xw} {y} ex ea sg (cells-enter C) hm
        N₁ = proj₁ FR
        e′ = proj₁ (proj₂ FR)
        m′ = proj₁ (proj₂ (proj₂ FR))
        RN = proj₁ (proj₂ (proj₂ (proj₂ FR)))
        EA = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ FR))))
        HP = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR)))))
        AL : Mem.alloc m′ ≡ Mem.alloc mE
        AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR))))))
        HL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR)))))))
        LG = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR))))))))
        TR = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR))))))))
        σR = vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) e′ m′ stF
        S1 : stepS P σ₀ ≡ σ₁
        S1 = call-step frm₀ bl₀ cK st₀ g as (r ∷ []) e₀ m₀ fF eg hm
        R1 : stepsS P N₁ σ₁ ≡ σR
        R1 = trans (cong (λ cd → stepsS P N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) eF) RN
        fsm : AllocState.frame-slots (Mem.alloc m′) ≡ fr F
        fsm = cong AllocState.frame-slots AL
        mkm : FlatMachine.by-call {FS} (AllocState.marks (Mem.alloc m′)) ≡ true
        mkm = cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) AL
        mF = mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))
        RT : stepS P σR ≡ vstate frm₀ bl₀ cK (set e₀ r (lastP y is)) mF st₀
        RT = trans (ret-step (fr F) (VFun.blocks F) acc e′ m′ frm₀ bl₀ e₀ cK (r ∷ []) st₀ EA HL)
                   (cong (λ q → vstate frm₀ bl₀ cK (set e₀ r (lastP y is)) q st₀) (leaveM-ok (fr F) m′ mkm fsm))
