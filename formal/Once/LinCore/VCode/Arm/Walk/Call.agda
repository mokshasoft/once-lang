-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.Call — plan 0.159 arm 3 (foldl) B: ★ THE OWNED WALK'S CALL (`Arm.Monoid.Function.Call`'s
-- form): from the caller at `vcall`, the list's word heading a segment of cells, the function's frame entered, its body
-- (`Arm.Walk.Loop.WL.Walk.Fn.fnRun`), its `ret` past the frame's gate: the caller's next code, the accumulator's word
-- bound, the cells freed, every other word kept, the residue along.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe.Base using (just)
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

module Once.LinCore.VCode.Arm.Walk.Call
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; vld; vmov; vfreec; brt; jmp; ret; vcall;
  _⨾_; module Step; module Machine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; module Lowering)
import Once.LinCore.VCode.Machine.Leave
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Arm.Walk.Loop
import Once.LinCore.VCode.Trace.Residue

module WC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM; leaveM)
  open Once.LinCore.VCode.Machine.Leave fmt {FS} ldConst fr using (leaveM-ok)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LSeg; Cells; Freed; module Freed; freed-nil; Kept; step+)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr P using (ret-step; call-step; cells-enter)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+)
  open Once.LinCore.VCode.Arm.Walk.Loop.WL fmt ans bw {FS} U ncty wordOf ldConst fr P using (WalkW; module Walk; tr-then; steps-then)
  open Lowering U ncty using (seqI)

  module Call (F : VFun ℕ) (g : CanonicalName) (xN acc f l : ℕ) (stepC : List (VIns ℕ))
              (dxl : ¬ xN ≡ l) (dax : ¬ acc ≡ xN) (dal : ¬ acc ≡ l) (dfx : ¬ f ≡ xN) (dfl : ¬ f ≡ l) (daf : ¬ acc ≡ f)
              {Sem Acc : Set} (hw : Sem → W) (aw : Acc → W) (StepR : Sem → Acc → Acc → Set)
              (Inv : Mem → Set) (inv-kept : ∀ {m m′} → Kept m m′ → Inv m → Inv m′) (wC : ℕ)
              (stepH : ∀ st → Walk.StepH (fr F) (VFun.blocks F) st xN acc f l stepC dxl dax dal dfx dfl hw aw StepR Inv inv-kept)
              (fF : findFn P (e-fn g) ≡ just F)
              (eF : VFun.entry F ≡ brt xN 3 [] 0 [])
              (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (vmov f xN ⨾ jmp 1 [])))
              (b1 : blockAt (VFun.blocks F) 1 ≡ just (vblock [] (seqI stepC (vmov l xN ⨾ vld xN xN cellLink ⨾ brt xN 2 [] 1 []))))
              (b2 : blockAt (VFun.blocks F) 2 ≡ just (vblock [] (vfreec f l wC ⨾ jmp 3 [])))
              (b3 : blockAt (VFun.blocks F) 3 ≡ just (vblock [] (ret (acc ∷ [])))) where

    -- ★★ THE CALL OF THE WALK
    callRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws xs is {h w xw}
            → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws xN ≡ just xw → sets ∅ (VFun.params F) ws acc ≡ just (aw h)
            → WalkW StepR xs h w → LSeg (LocState.heapMem (Mem.loc m₀)) xw (map hw xs) is → Cells wC (Mem.alloc m₀) is
            → LocState.halted (Mem.loc m₀) ≡ false → Inv (enterM (fr F) m₀)
            → Σ ℕ λ N → Σ Mem λ m′ → stepsS P N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
                ≡ vstate frm₀ bl₀ cK (set e₀ r (aw w)) m′ st₀
                × Freed m₀ m′ is
                × Tr N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r ws xs is {h} {w} {xw} eg ex ea ww sg C hm iv =
      suc (N₁ + 1) , mF
      , step+ (N₁ + 1) σ₀ σ₁ S1 (steps-then N₁ 1 σ₁ σR _ R1 (step+ 0 σR _ RT refl))
      , record { f-miss = Freed.f-miss FD ; f-hit = Freed.f-hit FD ; f-M = Freed.f-M FD
               ; f-al = cong (FlatMachine.leave-frame {FS}) (Freed.f-al FD) ; f-M-miss = Freed.f-M-miss FD
               ; f-hlt = Freed.f-hlt FD ; f-log = Freed.f-log FD }
      , tr-then S1 (λ _ → tt) (tr-+ (subst (λ cd → Tr N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) TR)
          (subst (Tr 1) (sym R1) (tr-then RT (λ _ → tt) (λ _ ()))))
      where
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        σ₀ = vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀
        σ₁ = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        open Walk (fr F) (VFun.blocks F) stF xN acc f l stepC dxl dax dal dfx dfl hw aw StepR Inv inv-kept using (module Fn)
        open Fn (stepH stF) wC daf b0 b1 b2 b3 using (fnRun)
        FR = fnRun xs is eP mE {xw} ww ex ea sg (cells-enter C) hm iv
        N₁ = proj₁ FR
        e′ = proj₁ (proj₂ FR)
        m′ = proj₁ (proj₂ (proj₂ FR))
        FD : Freed mE m′ is
        FD = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR)))))
        TR = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR)))))
        σR = vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) e′ m′ stF
        S1 : stepS P σ₀ ≡ σ₁
        S1 = call-step frm₀ bl₀ cK st₀ g as (r ∷ []) e₀ m₀ fF eg hm
        R1 : stepsS P N₁ σ₁ ≡ σR
        R1 = trans (cong (λ cd → stepsS P N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) eF) (proj₁ (proj₂ (proj₂ (proj₂ FR))))
        fsm : AllocState.frame-slots (Mem.alloc m′) ≡ fr F
        fsm = cong AllocState.frame-slots (Freed.f-al FD)
        mkm : FlatMachine.by-call {FS} (AllocState.marks (Mem.alloc m′)) ≡ true
        mkm = cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) (Freed.f-al FD)
        mF = mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))
        RT : stepS P σR ≡ vstate frm₀ bl₀ cK (set e₀ r (aw w)) mF st₀
        RT = trans (ret-step (fr F) (VFun.blocks F) acc e′ m′ frm₀ bl₀ e₀ cK (r ∷ []) st₀ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ FR))))) (Freed.f-hlt FD))
                   (cong (λ q → vstate frm₀ bl₀ cK (set e₀ r (aw w)) q st₀) (leaveM-ok (fr F) m′ mkm fsm))

  -- ★★ THE LENT WALK'S CALL: as the owned one's, nothing freed
  module CallB (F : VFun ℕ) (g : CanonicalName) (xN acc f l : ℕ) (stepC : List (VIns ℕ))
               (dxl : ¬ xN ≡ l) (dax : ¬ acc ≡ xN) (dal : ¬ acc ≡ l) (dfx : ¬ f ≡ xN) (dfl : ¬ f ≡ l) (daf : ¬ acc ≡ f)
               {Sem Acc : Set} (hw : Sem → W) (aw : Acc → W) (StepR : Sem → Acc → Acc → Set)
               (Inv : Mem → Set) (inv-kept : ∀ {m m′} → Kept m m′ → Inv m → Inv m′)
               (stepH : ∀ st → Walk.StepH (fr F) (VFun.blocks F) st xN acc f l stepC dxl dax dal dfx dfl hw aw StepR Inv inv-kept)
               (fF : findFn P (e-fn g) ≡ just F)
               (eF : VFun.entry F ≡ brt xN 1 [] 0 [])
               (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (seqI stepC (vld f xN cellLink ⨾ vmov xN f ⨾ brt xN 1 [] 0 []))))
               (b1 : blockAt (VFun.blocks F) 1 ≡ just (vblock [] (ret (acc ∷ [])))) where

    callRunB : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws xs is {h w xw}
             → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws xN ≡ just xw → sets ∅ (VFun.params F) ws acc ≡ just (aw h)
             → WalkW StepR xs h w → LSeg (LocState.heapMem (Mem.loc m₀)) xw (map hw xs) is
             → LocState.halted (Mem.loc m₀) ≡ false → Inv (enterM (fr F) m₀)
             → Σ ℕ λ N → Σ Mem λ m′ → stepsS P N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
                 ≡ vstate frm₀ bl₀ cK (set e₀ r (aw w)) m′ st₀
                 × Freed m₀ m′ []
                 × Tr N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
    callRunB frm₀ bl₀ cK st₀ e₀ m₀ as r ws xs is {h} {w} {xw} eg ex ea ww sg hm iv =
      suc (N₁ + 1) , mF
      , step+ (N₁ + 1) σ₀ σ₁ S1 (steps-then N₁ 1 σ₁ σR _ R1 (step+ 0 σR _ RT refl))
      , record { f-miss = Freed.f-miss FD ; f-hit = Freed.f-hit FD ; f-M = Freed.f-M FD
               ; f-al = cong (FlatMachine.leave-frame {FS}) (Freed.f-al FD) ; f-M-miss = Freed.f-M-miss FD
               ; f-hlt = Freed.f-hlt FD ; f-log = Freed.f-log FD }
      , tr-then S1 (λ _ → tt) (tr-+ (subst (λ cd → Tr N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) TR)
          (subst (Tr 1) (sym R1) (tr-then RT (λ _ → tt) (λ _ ()))))
      where
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        σ₀ = vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀
        σ₁ = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        open Walk (fr F) (VFun.blocks F) stF xN acc f l stepC dxl dax dal dfx dfl hw aw StepR Inv inv-kept using (module Lent)
        open Lent (stepH stF) daf b0 b1 using (fnRunB)
        FR = fnRunB xs is eP mE {xw} ww ex ea sg hm iv
        N₁ = proj₁ FR
        e′ = proj₁ (proj₂ FR)
        m′ = proj₁ (proj₂ (proj₂ FR))
        FD : Freed mE m′ []
        FD = freed-nil (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR))))))
        TR = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR)))))
        σR = vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) e′ m′ stF
        S1 : stepS P σ₀ ≡ σ₁
        S1 = call-step frm₀ bl₀ cK st₀ g as (r ∷ []) e₀ m₀ fF eg hm
        R1 : stepsS P N₁ σ₁ ≡ σR
        R1 = trans (cong (λ cd → stepsS P N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) eF) (proj₁ (proj₂ (proj₂ (proj₂ FR))))
        fsm : AllocState.frame-slots (Mem.alloc m′) ≡ fr F
        fsm = cong AllocState.frame-slots (Freed.f-al FD)
        mkm : FlatMachine.by-call {FS} (AllocState.marks (Mem.alloc m′)) ≡ true
        mkm = cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) (Freed.f-al FD)
        mF = mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))
        RT : stepS P σR ≡ vstate frm₀ bl₀ cK (set e₀ r (aw w)) mF st₀
        RT = trans (ret-step (fr F) (VFun.blocks F) acc e′ m′ frm₀ bl₀ e₀ cK (r ∷ []) st₀ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ FR))))) (Freed.f-hlt FD))
                   (cong (λ q → vstate frm₀ bl₀ cK (set e₀ r (aw w)) q st₀) (leaveM-ok (fr F) m′ mkm fsm))
