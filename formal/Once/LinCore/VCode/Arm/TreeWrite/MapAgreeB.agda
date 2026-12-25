-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapAgreeB — plan 0.159, the other tree walks, map B45: ★ THE LENT MAP'S ANSWER
-- HAS THE WALKED TREE'S SHAPE (`MapRen.MR.Ag`), as `MapAgree.MA.run-ag` for the owned map's. At a nil the answer is the
-- nil normal form's, a nil (`MapRen.mt-isnil`, the cover's `nz`); at a node a node (`CopyCore.CA.CoreAt.wEq`), its
-- layer the core's layer of answers with each child erased the same (`kid-er`), so of their shape (`MapRen.MR.agL-tr`).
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

private
  sk-inj′ : ∀ {G} {v v′ : MV (μt (Kone ⊕f G))} → just (SlotsOf.sk {G} v) ≡ just (SlotsOf.sk v′) → v ≡ v′
  sk-inj′ refl = refl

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
  open MS U ncty x (wCT G) (CNB.CovNB.p CB) qs fs G kE using (kid-var; kid-has)
  open SlotsOf {G} using (sk; slots)
  open Once.LinCore.VCode.Arm.TreeWrite.MapFields.MF fmt ans bw {G} using (fmts-nth; fmts-len; sk-kid; kid-entry)
  open MR {FS} U ncty wordOf ldConst fr P fG using (Ag; AgL; ag-nil; ag-node; al-id; al-one; al-b; al-pair; agL-tr)

  -- ★ the answer's children: erased, the core's layer's
  kid-er : ∀ i pv nv j q q′ → nth (slots fG (yOf fG pv nv)) j ≡ just (sk q) → nth (slots fG (CoreAt.p′ i pv nv)) j ≡ just (sk q′) → er q ≡ er q′
  kid-er i pv nv j q q′ ny nb =
    let lt = subst (j <_) (sym (fmts-len (CoreAt.FM i pv nv))) (nth-len (slots fG (CoreAt.p′ i pv nv)) nb)
        kj = trans (kid-has j) (sk-kid fG 0 (CoreAt.p′ i pv nv) nb)
        fv = kid-var kidV (has-∈ (CNB.CovNB.p CB ∷ qs) j kj)
        mem = CoreAt.mtvar i pv nv (subst (λ e′ → Mt (CoreAt.σc i pv nv) e′ T q′) fv (fmts-nth (CoreAt.FM i pv nv) (nth-fieldAt fs j lt) nb))
        (j₁ , e₁ , v₁ , ny₁ , dv₁) = kid-entry fG 0 (yOf fG pv nv) mem
    in trans (cong er (sk-inj′ (trans (sym ny) (subst (λ z → nth (slots fG (yOf fG pv nv)) z ≡ just (sk v₁)) (sym e₁) ny₁)))) (sym dv₁)

  -- ★★ the lent map's answer: of the walked tree's shape
  mutual
    run-ag : ∀ (v : MV T) n → Ag v (er (run v n))
    run-ag (mmu i (minl mone)) n =
      let (i′ , a , q) = mt-isnil nz (Out.mt (normal-sound {σT []} (noT []) alg n nilS (env-mt (mpair (minl mone) e)) (m-inl m-unit)))
      in subst (λ w → Ag (mmu i (minl mone)) (er w)) (sym q) ag-nil
    run-ag (mmu i (minr pv)) n =
      subst (λ w → Ag (mmu i (minr pv)) (er w)) (sym (CoreAt.wEq i pv n))
        (ag-node (agL-tr fG pv (yOf fG pv n) (CoreAt.p′ i pv n) (mapL-ag fG pv n) (kid-er i pv n)))

    mapL-ag : ∀ {H} (fH : Flat H) (z : MV (LF∙ H T)) n → AgL fH z (coh H T (er (yOf fH z n)))
    mapL-ag f-id z n = al-id (run-ag z n)
    mapL-ag f-one z n = al-one
    mapL-ag f-b z n = al-b
    mapL-ag (f-pair fa fb) (mpair a b) n = al-pair (mapL-ag fa a n) (mapL-ag fb b (nOf fa a n))
