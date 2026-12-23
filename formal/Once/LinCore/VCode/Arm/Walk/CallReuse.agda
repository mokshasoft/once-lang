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
open import Data.List.Relation.Unary.All using (All)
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
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; vld; vst; vmov; valloc; brt; ret; vcall;
  _⨾_; module Step; module Machine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink)
import Once.LinCore.VCode.Machine.Leave
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Arm.Walk.Loop
import Once.LinCore.VCode.Arm.Walk.LoopReuse
import Once.LinCore.VCode.Arm.Walk.LoopLent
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
  open Once.LinCore.VCode.Arm.Walk.LoopReuse.WR fmt ans bw {FS} U ncty wordOf ldConst fr P using (relinkH; lastP)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr P using (pushH; lastF; alK)
  module LR = Once.LinCore.VCode.Arm.Walk.LoopReuse.WR fmt ans bw {FS} U ncty wordOf ldConst fr P
  module LLm = Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr P

  -- ★ A CALL AROUND A BODY: the frame entered, the body's run from the entry to its `ret`, the frame's gate passed
  module Wrap (F : VFun ℕ) (g : CanonicalName) (acc : ℕ) (fF : findFn P (e-fn g) ≡ just F) where
    wrap : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws → gets e₀ as ≡ just ws → LocState.halted (Mem.loc m₀) ≡ false
         → ∀ N₁ e′ m′ → stepsS P N₁ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀)
                                       (susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀))
                       ≡ vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) e′ m′ (susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀)
         → ∀ {v} → e′ acc ≡ just v → LocState.halted (Mem.loc m′) ≡ false
         → AllocState.frame-slots (Mem.alloc m′) ≡ fr F → FlatMachine.by-call {FS} (AllocState.marks (Mem.alloc m′)) ≡ true
         → Tr N₁ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀))
         → stepsS P (suc (N₁ + 1)) (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
             ≡ vstate frm₀ bl₀ cK (set e₀ r v) (mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))) st₀
           × Tr (suc (N₁ + 1)) (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
    wrap frm₀ bl₀ cK st₀ e₀ m₀ as r ws eg hm N₁ e′ m′ RN {v} EA HL fsm mkm TR =
      step+ (N₁ + 1) σ₀ σ₁ S1 (steps-then N₁ 1 σ₁ σR _ RN (step+ 0 σR _ RT refl))
      , tr-then S1 (λ _ → tt) (tr-+ TR (subst (Tr 1) (sym RN) (tr-then RT (λ _ → tt) (λ _ ()))))
      where
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        σ₀ = vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀
        σ₁ = vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀) stF
        σR = vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) e′ m′ stF
        S1 : stepS P σ₀ ≡ σ₁
        S1 = call-step frm₀ bl₀ cK st₀ g as (r ∷ []) e₀ m₀ fF eg hm
        RT : stepS P σR ≡ vstate frm₀ bl₀ cK (set e₀ r v) (mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))) st₀
        RT = trans (ret-step (fr F) (VFun.blocks F) acc e′ m′ frm₀ bl₀ e₀ cK (r ∷ []) st₀ EA HL)
                   (cong (λ q → vstate frm₀ bl₀ cK (set e₀ r v) q st₀) (leaveM-ok (fr F) m′ mkm fsm))

  -- ★★ THE CALL OF THE REUSING WALK
  module Call (F : VFun ℕ) (g : CanonicalName) (x t acc : ℕ)
              (dxt : ¬ x ≡ t) (dax : ¬ acc ≡ x) (dat : ¬ acc ≡ t)
              (fF : findFn P (e-fn g) ≡ just F)
              (eF : VFun.entry F ≡ brt x 1 [] 0 [])
              (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (vld t x cellLink ⨾ vst x cellLink acc ⨾ vmov acc x ⨾ vmov x t ⨾ brt x 1 [] 0 [])))
              (b1 : blockAt (VFun.blocks F) 1 ≡ just (vblock [] (ret (acc ∷ [])))) where
    open Wrap F g acc fF using (wrap)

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
      suc (N₁ + 1) , mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′)) , proj₁ WR , HP
      , cong (FlatMachine.leave-frame {FS}) {x = Mem.alloc m′} {y = Mem.alloc (enterM (fr F) m₀)} AL , HL , LG , proj₂ WR
      where
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        open LR.Loop (fr F) (VFun.blocks F) stF x t acc dxt dax dat b0 b1 using (run)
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
        WR = wrap frm₀ bl₀ cK st₀ e₀ m₀ as r ws eg hm N₁ e′ m′
               (trans (cong (λ cd → stepsS P N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) eF) RN) EA HL
               (cong AllocState.frame-slots AL) (cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) AL)
               (subst (λ cd → Tr N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) TR)

  -- the bumps keep the frame's fields
  alK-slots : ∀ hs a → AllocState.frame-slots (alK hs a) ≡ AllocState.frame-slots a
  alK-slots []       a = refl
  alK-slots (h ∷ hs) a = alK-slots hs _
  alK-marks : ∀ hs a → AllocState.marks (alK hs a) ≡ AllocState.marks a
  alK-marks []       a = refl
  alK-marks (h ∷ hs) a = alK-marks hs _
  alK-saved : ∀ hs a → AllocState.saved-frames (alK hs a) ≡ AllocState.saved-frames a
  alK-saved []       a = refl
  alK-saved (h ∷ hs) a = alK-saved hs _

  -- …and the frame left after them is the bumps after the frame left
  alK-leave : ∀ hs a {f b fs} → AllocState.saved-frames a ≡ (f , b) ∷ fs
            → FlatMachine.leave-frame {FS} (alK hs a) ≡ alK hs (FlatMachine.leave-frame-aux {FS} ((f , b) ∷ fs) a)
  alK-leave []       a e = cong (λ s → FlatMachine.leave-frame-aux {FS} s a) e
  alK-leave (h ∷ hs) a e = alK-leave hs _ e

  -- ★★ THE CALL OF THE LENT REVERSING WALK
  module CallL (F : VFun ℕ) (g : CanonicalName) (x t m h acc : ℕ)
               (d-xm : ¬ x ≡ m) (d-mh : ¬ m ≡ h) (d-ah : ¬ acc ≡ h) (d-am : ¬ acc ≡ m) (d-xa : ¬ x ≡ acc) (d-xh : ¬ x ≡ h)
               (d-ax : ¬ acc ≡ x) (d-at : ¬ acc ≡ t)
               (fF : findFn P (e-fn g) ≡ just F)
               (eF : VFun.entry F ≡ brt x 1 [] 0 [])
               (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (valloc m 2 ⨾ vld h x LLm.hd ⨾ vst m LLm.hd h ⨾ vst m cellLink acc ⨾ vmov acc m
                                                                ⨾ vld t x cellLink ⨾ vmov x t ⨾ brt x 1 [] 0 [])))
               (b1 : blockAt (VFun.blocks F) 1 ≡ just (vblock [] (ret (acc ∷ [])))) where
    open Wrap F g acc fF using (wrap)

    callRunL : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws hs is {xw y}
             → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws x ≡ just xw → sets ∅ (VFun.params F) ws acc ≡ just y
             → LSeg (LocState.heapMem (Mem.loc m₀)) xw hs is
             → All (λ j → serial j Data.Nat.< AllocState.next-heap-ref (Mem.alloc m₀)) is
             → (∀ b → AllocState.next-heap-ref (Mem.alloc m₀) Data.Nat.≤ b → AllocState.freed (Mem.alloc m₀) b ≡ false)
             → LocState.halted (Mem.loc m₀) ≡ false
             → Σ ℕ λ N → Σ Mem λ m′ → stepsS P N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
                 ≡ vstate frm₀ bl₀ cK (set e₀ r (lastF (AllocState.next-heap-ref (Mem.alloc m₀)) y hs)) m′ st₀
                 × (∀ l → LocState.heapMem (Mem.loc m′) l ≡ pushH (LocState.heapMem (Mem.loc m₀)) (AllocState.next-heap-ref (Mem.alloc m₀)) y hs l)
                 × Mem.alloc m′ ≡ alK hs (Mem.alloc m₀) × LocState.halted (Mem.loc m′) ≡ false
                 × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
                 × Tr N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
    callRunL frm₀ bl₀ cK st₀ e₀ m₀ as r ws hs is {xw} {y} eg ex ea sg bs fz hm =
      suc (N₁ + 1) , mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′)) , proj₁ WR , HP
      , trans (cong (FlatMachine.leave-frame {FS}) AL) (alK-leave hs (Mem.alloc mE) refl) , HL , LG , proj₂ WR
      where
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        open LLm.Loop (fr F) (VFun.blocks F) stF x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at b0 b1 using (run)
        FR = run hs is eP mE {xw} {y} ex ea sg bs fz hm
        N₁ = proj₁ FR
        e′ = proj₁ (proj₂ FR)
        m′ = proj₁ (proj₂ (proj₂ FR))
        RN = proj₁ (proj₂ (proj₂ (proj₂ FR)))
        EA = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ FR))))
        HP = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR)))))
        AL : Mem.alloc m′ ≡ alK hs (Mem.alloc mE)
        AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR))))))
        HL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR)))))))
        LG = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR))))))))
        TR = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR))))))))
        WR = wrap frm₀ bl₀ cK st₀ e₀ m₀ as r ws eg hm N₁ e′ m′
               (trans (cong (λ cd → stepsS P N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) eF) RN) EA HL
               (trans (cong AllocState.frame-slots AL) (alK-slots hs (Mem.alloc mE)))
               (trans (cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) AL) (cong (FlatMachine.by-call {FS}) (alK-marks hs (Mem.alloc mE))))
               (subst (λ cd → Tr N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) TR)
