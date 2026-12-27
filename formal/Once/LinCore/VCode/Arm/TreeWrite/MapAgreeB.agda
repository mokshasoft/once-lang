-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapAgreeB — plan 0.159, the other tree walks, map B45 and mirror M6: ★ THE LENT
-- MAP'S ANSWER HAS THE WALKED TREE'S SHAPE, ITS CHILDREN MOVED (`run-agP`, `AgreeRun.AR`'s at the lent run), as
-- `MapAgree.MA.run-agP` for the owned map's. At a nil the answer is the nil normal form's, a nil (`MapRen.mt-isnil`, the
-- cover's `nz`); a node's child slot `j` is, erased, the core's layer of answers' at the variable of its field, `src j`
-- (`MapStatic.kid-src`, `mk`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _<_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Data.List.Membership.Propositional using (_∈_)
import Data.Bool.Base

module Once.LinCore.VCode.Arm.TreeWrite.MapAgreeB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; lentOn; coh)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mpair)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-inl; m-unit; module Out; normal-sound)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; nth-len; module SlotsOf)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (σT; noT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverB fmt ans bw using (module CNB)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.MapStatic fmt ans bw using (module MS)
open import Once.LinCore.VCode.Arm.TreeWrite.MapRen fmt ans bw using (module MR; mt-isnil)
open import Once.LinCore.VCode.Arm.TreeWrite.MapRunFactsB fmt ans bw using (module MRFB)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (module CA)
import Once.LinCore.VCode.Arm.TreeWrite.MapFields
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.AgreeRun


module MAB {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ))
           {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ Data.Bool.Base.true}
           {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {x : ℕ}
           (CB : CNB.CovNB U ncty ds′ G alg x) (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) (ρ : Id → Id) where
  open CNB.CovNB CB using (fG; nilS; nodeT; fs; qs; kE; kidV; nz)
  module RB = MRFB ds′ pa {p} alg nA fG nilS nodeT e ρ
  open RB using (run; yOf; nOf; core)
  open CA U ncty (CR.ofNB U ncty CB) core nA using (T; module CoreAt; nth-fieldAt)
  open MS U ncty x (wCT G) (CNB.CovNB.p CB) qs fs G kE using (kid-has; kid-src)
  open SlotsOf {G} using (sk; slots)
  open Once.LinCore.VCode.Arm.TreeWrite.MapFields.MF fmt ans bw {G} using (fmts-nth; fmts-len; sk-kid; kid-entry)
  open CR.CovR (CR.ofNB U ncty CB) using (inPl)
  src : ℕ → ℕ
  src = Lowering.TreeWrite.src U ncty x (wCT G) (CNB.CovNB.p CB) qs fs
  open Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG src using (AgP; agp-nil)

  -- a nil's answer: a nil
  nil-ag : ∀ i n → AgP (mmu i (minl mone)) (er (run (mmu i (minl mone)) n))
  nil-ag i n =
    let (i′ , a , q) = mt-isnil nz (Out.mt (normal-sound {σT []} (noT []) alg n nilS (env-mt (mpair (minl mone) e)) (m-inl m-unit)))
    in subst (λ w → AgP (mmu i (minl mone)) (er w)) (sym q) agp-nil

  -- the answer's child slot `j`: erased, the layer of answers' at the variable of its field, `src j`
  mk : ∀ i pv n j q → nth (slots fG (CoreAt.p′ i pv n)) j ≡ just (sk q)
     → Σ ℕ λ j₁ → Σ (MV T) λ v₁ → (src j ≡ j₁) × (nth (slots fG (yOf fG pv n)) j₁ ≡ just (sk v₁)) × (er q ≡ er v₁)
  mk i pv n j q nb =
    let lt = subst (j <_) (sym (fmts-len (CoreAt.FM i pv n))) (nth-len (slots fG (CoreAt.p′ i pv n)) nb)
        kj = trans (kid-has j) (sk-kid fG 0 (CoreAt.p′ i pv n) nb)
        fv = kid-src kidV inPl (has-∈ (CNB.CovNB.p CB ∷ qs) j kj)
        mem = CoreAt.mtvar i pv n (subst (λ e′ → Mt (CoreAt.σc i pv n) e′ T q) fv (fmts-nth (CoreAt.FM i pv n) (nth-fieldAt fs j lt) nb))
        (j₁ , e₁ , v₁ , ny₁ , dv₁) = kid-entry fG 0 (yOf fG pv n) mem
    in j₁ , v₁ , e₁ , ny₁ , dv₁

  module ARm = Once.LinCore.VCode.Arm.TreeWrite.AgreeRun.AR fmt ans bw fG src run yOf nOf (λ z n → refl) (λ h n → _ , refl) (λ fa fb a b n → refl)

  -- ★★ the lent map's answer: of the walked tree's shape, its children moved
  run-agP : ∀ (v : MV T) n → AgP v (er (run v n))
  run-agP = ARm.Run.run-agP nil-ag (λ i pv n → proj₁ (CoreAt.NM i pv n)) CoreAt.p′ CoreAt.wEq mk
