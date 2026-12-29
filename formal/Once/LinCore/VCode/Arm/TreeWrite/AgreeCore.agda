-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.AgreeCore — plan 0.159, the other tree walks, drop D2: ★ A CORE RUN'S ANSWER HAS
-- THE WALKED TREE'S SHAPE, ITS CHILDREN MOVED (`run-agP`, `AgreeRun.AR`'s at any core run over a cover), given its
-- answer at a nil (`nil-ag`): a node's child slot `j` is, erased, the core's layer of answers' at the variable of its
-- field, `src j` (`MapStatic.kid-src`, `mk`). The lent map's (`MapAgreeB.MAB`) and the copy's (`CopyAgree`) instances.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _<_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Data.List.Membership.Propositional using (_∈_)
import Data.Bool.Base

module Once.LinCore.VCode.Arm.TreeWrite.AgreeCore (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; lentOn; coh)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mpair; mbase)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; nth-len; module SlotsOf)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.MapStatic fmt ans bw using (module MS)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore; NodeMt; module CA)
import Once.LinCore.VCode.Arm.TreeWrite.MapFields
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.AgreeRun


module AGC (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           {G : LF} {x : ℕ} (C : CR.CovR U ncty G x) {E′} {e : MV E′} (M : MapCore (CR.CovR.fG C) e (CR.CovR.c C))
           (nA : NotFn (μt (Kone ⊕f G)))
           (yOf : ∀ {H} → Flat H → MV (LF∙ H (μt (Kone ⊕f G))) → ℕ → MV (LF∙ H (μt (Kone ⊕f G))))
           (nOf : ∀ {H} → Flat H → MV (LF∙ H (μt (Kone ⊕f G))) → ℕ → ℕ)
           (yE : ∀ pv n → MapCore.yOf M pv n ≡ yOf (CR.CovR.fG C) pv n)
           (y-id : ∀ z n → yOf f-id z n ≡ MapCore.run M z n)
           (y-b : ∀ {b} (h : ⟦ b ⟧b) n → Σ ⟦ b ⟧b λ h′ → yOf (f-b {b}) (mbase h) n ≡ mbase h′)
           (y-pair : ∀ {H₁ H₂} (fa : Flat H₁) (fb : Flat H₂) a b n → yOf (f-pair fa fb) (mpair a b) n ≡ mpair (yOf fa a n) (yOf fb b (nOf fa a n)))
           where
  open CR.CovR C using (fG; fs; qs; kE; kidV)
  open CA U ncty C M nA (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) using (T; module CoreAt; nth-fieldAt)
  open MS U ncty x (wCT G) (CR.CovR.p C) qs fs G kE using (kid-has; kid-src)
  open SlotsOf {G} using (sk; slots)
  open Once.LinCore.VCode.Arm.TreeWrite.MapFields.MF fmt ans bw {G} using (fmts-nth; fmts-len; sk-kid; kid-entry)
  src : ℕ → ℕ
  src = Lowering.TreeWrite.src U ncty x (wCT G) (CR.CovR.p C) qs fs
  open Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG src (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) using (AgP)

  -- the answer's child slot `j`: erased, the layer of answers' at the variable of its field, `src j`
  mk : ∀ i pv n (nm : NodeMt M i pv n) j q → nth (slots fG (CoreAt.p′ i pv n nm)) j ≡ just (sk q)
     → Σ ℕ λ j₁ → Σ (MV T) λ v₁ → (src j ≡ j₁) × (nth (slots fG (yOf fG pv n)) j₁ ≡ just (sk v₁)) × (er q ≡ er v₁)
  mk i pv n nm j q nb =
    let lt = subst (j <_) (sym (fmts-len (CoreAt.FM i pv n nm))) (nth-len (slots fG (CoreAt.p′ i pv n nm)) nb)
        kj = trans (kid-has j) (sk-kid fG 0 (CoreAt.p′ i pv n nm) nb)
        fv = kid-src kidV (has-∈ (CR.CovR.p C ∷ qs) j kj)
        mem = CoreAt.mtvar i pv n nm (subst (λ e′ → Mt (CoreAt.σc i pv n nm) e′ T q) fv (fmts-nth (CoreAt.FM i pv n nm) (nth-fieldAt fs j lt) nb))
        (j₁ , e₁ , v₁ , ny₁ , dv₁) = kid-entry fG 0 (MapCore.yOf M pv n) mem
    in j₁ , v₁ , e₁ , subst (λ y → nth (slots fG y) j₁ ≡ just (sk v₁)) (yE pv n) ny₁ , dv₁

  module ARm = Once.LinCore.VCode.Arm.TreeWrite.AgreeRun.AR fmt ans bw fG src (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) (MapCore.run M) yOf nOf y-id y-b y-pair

  -- ★★ the core's answer: of the walked tree's shape, its children moved (every node of the node form)
  run-agP : (∀ i pv n → NodeMt M i pv n) → (∀ i n → AgP (mmu i (minl mone)) (er (MapCore.run M (mmu i (minl mone)) n)))
          → ∀ (v : MV T) n → AgP v (er (MapCore.run M v n))
  run-agP nmt nil-ag = ARm.Run.run-agP nil-ag (λ i pv n → proj₁ (CoreAt.NM i pv n (nmt i pv n))) (λ i pv n → CoreAt.p′ i pv n (nmt i pv n))
                         (λ i pv n → CoreAt.wEq i pv n (nmt i pv n)) (λ i pv n → mk i pv n (nmt i pv n))

  -- ★★ …where a node is either of the node form or cut to the cut's nil (a prune's)
  module Cut (cut : Id → MV (LF∙ G T) → MV T) where
    module ARc = Once.LinCore.VCode.Arm.TreeWrite.AgreeRun.AR fmt ans bw fG src cut (MapCore.run M) yOf nOf y-id y-b y-pair

    run-agC : (∀ i n → Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.AgP fmt ans bw fG src cut (mmu i (minl mone)) (er (MapCore.run M (mmu i (minl mone)) n)))
            → (∀ i pv n → NodeMt M i pv n ⊎ ARc.CutF i pv n)
            → ∀ (v : MV T) n → Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.AgP fmt ans bw fG src cut v (er (MapCore.run M v n))
    run-agC nil-ag side = ARc.RunC.run-agP nil-ag (λ i pv n → nodeF i pv n (side i pv n))
      where
        nodeF : ∀ i pv n → NodeMt M i pv n ⊎ ARc.CutF i pv n → ARc.NodeF i pv n ⊎ ARc.CutF i pv n
        nodeF i pv n (inj₁ nm) = inj₁ (proj₁ (CoreAt.NM i pv n nm) , CoreAt.p′ i pv n nm , CoreAt.wEq i pv n nm , mk i pv n nm)
        nodeF i pv n (inj₂ c)  = inj₂ c
