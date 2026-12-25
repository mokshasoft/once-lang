-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.CoreRunB — plan 0.159 arm 6 (the lent list-map) B: ★★ A LENT LIST WRITE'S FOLD RUNS
-- IN THE CORE, on any list. `Arm.ListMap.CoreRun.Induction`'s form, lent (`Arm.Walk.CoreRun.InductionB`'s rule): the
-- node read where it lies beside the environment (`r-bcata`), the tail folded lent, nothing freed. The algebra's nil
-- and node at the lent environment (the layer beside `E`); a node's step `CoreOpt.NormaliseSound.normal-sound` at the
-- layer of symbols, `v 0` the node's word and `v 1` the tail's answer. The value `CoreRun.MapR`'s: what the machine's
-- fresh list's loop (`Lowering.ListWriteCode.plain`'s `freshF`) computes.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.ListMap.CoreRunB
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTy; LF∙; μt; _⊗t_; lcata; borrows; lentOn)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; envOf; normal)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (m-unit; m-pair; m-inl; m-inr; m-var; module Out;
  normal-sound; nio-++)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mmu)
open import Once.LinCore.Events.Semantics fmt ans bw using (go-on; fm-gives; er; r-bcata; b-id; b-b; b-one; b-inl; b-inr;
  b-pair)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (elems; env-mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (σS; noS)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; rout)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (acc; NotFn)
open import Once.LinCore.VCode.Arm.ListMap.CoreRun fmt ans bw using (MapR; mr-nil; mr-cons; σM; noM; nodeSyms)

module InductionB {Γ} (ds : Defs Γ) {E b₁ A} (pa : SrcPath) {p : lentOn ≡ true}
                  (alg : Tm Γ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (LIST b₁) A) A) (nb : NotFn A)
                  {z c : SV}
                  (nilS  : normal ds alg (envOf (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
                  (nodeS : normal ds alg (envOf (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E)) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just c)
                  (e : MV E) where

  record MOutB (v : MV (μt (LIST b₁))) (n : ℕ) : Set where
    constructor moutB
    field
      ro : RecOutW ds pa (borrows p) alg (mpair v e) mone n
      mr : MapR z c A (elems v) (RecOutW.w ro)

  -- ★★ the lent fold runs on any list, its value `MapR`'s
  foldMB : ∀ (v : MV (μt (LIST b₁))) n → MOutB v n
  foldMB (mmu i (minl mone)) n =
    let o = normal-sound {σS []} (noS []) alg n nilS (env-mt (mpair (minl mone) e)) (m-inl m-unit)
    in moutB (rout (r-bcata (b-inl (fm-gives b-one)) (go-on (Out.run o))) (Out.nio o) (tt , Out.pl o) (Out.r0 o))
             (mr-nil (Out.mt o))
  foldMB (mmu i (minr (mpair (mbase x) tl))) n =
    let r = foldMB tl n
        w = RecOutW.w (MOutB.ro r)
        o = normal-sound {σM (nodeSyms x) A (er w)} (noM (nodeSyms x) A nb (er w)) alg (RecOutW.n′ (MOutB.ro r)) nodeS
              (env-mt (mpair (minr (mpair (mbase x) tl)) e))
              (m-inr (m-pair (m-var (inj₁ (0 , (b₁ , x) , here refl , refl))) (m-var (inj₂ (refl , acc)))))
    in moutB (rout (r-bcata (b-inr (fm-gives (b-pair b-b (go-on (fm-gives (b-id (RecOutW.run (MOutB.ro r)))))))) (go-on (Out.run o)))
                   (nio-++ (RecOutW.t (MOutB.ro r)) (Out.t o) (RecOutW.nio (MOutB.ro r)) (Out.nio o))
                   ((tt , RecOutW.pl (MOutB.ro r)) , Out.pl o)
                   (cong₂ _+_ (RecOutW.r0 (MOutB.ro r)) (Out.r0 o)))
             (mr-cons (MOutB.mr r) (Out.mt o))
