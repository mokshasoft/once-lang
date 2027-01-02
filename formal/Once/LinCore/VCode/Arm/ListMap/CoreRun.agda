-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.CoreRun — plan 0.159 arm 5 (list-map) B2(b): ★★ A LIST WRITE'S FOLD RUNS IN THE
-- CORE, on any list. `Arm.Walk.CoreRun.foldW`'s form, by structural induction on the list: where
-- `CoreOpt.Recognise.ListWrite.listWrite?` read the algebra (a list of words into a list, nil's normal form `z`, a
-- node's `c` at the layer `inr (v 0 , v 1)`), the fold's plain run (`r-cata late`, the list loop's schedule) exists,
-- showing nothing, entering no loop. A node's step is `CoreOpt.NormaliseSound.normal-sound` at the layer of symbols,
-- `v 0` the node's word and `v 1` the tail's answer up to its cells' names (`σM`: what it stands for is its erasure).
-- The value: per node, what `c` stands for at the node's word and the tail's answer (`MapR`) — what the machine's
-- in-place loop computes (B2 c), read by the cover (B2 d).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)

module Once.LinCore.VCode.Arm.ListMap.CoreRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTy; ⟦_⟧; LF∙; μt; lcata; owns)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; envOf; normal)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; Asg₀; erAsg; NoFn; Mt; m-unit; m-pair; m-inl; m-inr;
  m-var; module Out; normal-sound; nio-++)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mmu; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; go-on; fm-gives; er; ios; ios-late; late; r-cata;
  m-id; m-b; m-one; m-inl; m-inr; m-pair)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (elems; env-mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS₀; σS; noS)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; rout)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (AccE; acc; NotFn)

------------------------------------------------------------------------
-- 1. The step's symbols: the node's word, and `v 1` the tail's answer
------------------------------------------------------------------------

σM₀ : Syms → (B : LTy) → ⟦ B ⟧ → Asg₀
σM₀ ss B a k A d = σS₀ ss k A d ⊎ (k ≡ 1 × AccE B a A d)

σM : Syms → (B : LTy) → ⟦ B ⟧ → Asg
σM ss B a = erAsg (σM₀ ss B a)

noM : ∀ ss B → NotFn B → (a : ⟦ B ⟧) → NoFn (σM ss B a)
noM ss B nb a k (inj₁ (_ , _ , _ , ()))
noM ss B nb a k (inj₂ (_ , acc)) = ⊥-elim nb

-- the node's word, symbol 0
nodeSyms : ∀ {b₁} → ⟦ b₁ ⟧b → Syms
nodeSyms {b₁} x = (0 , (b₁ , x)) ∷ []

------------------------------------------------------------------------
-- 2. ★ What the fold computes: per node, what `c` stands for
------------------------------------------------------------------------

data MapR (z c : SV) {b₁ : Base} (A : LTy) : List ⟦ b₁ ⟧b → MV A → Set where
  mr-nil  : ∀ {u} → Mt (σS []) z A u → MapR z c A [] u
  mr-cons : ∀ {x xs w u} → MapR z c A xs w → Mt (σM (nodeSyms x) A (er w)) c A u → MapR z c A (x ∷ xs) u

------------------------------------------------------------------------
-- 3. ★★ The run, by structural induction on the list
------------------------------------------------------------------------

module Induction {Γ} (ds : Defs Γ) {E b₁ A} (pa : SrcPath) (alg : Tm Γ E (LF∙ (LIST b₁) A) A) (nb : NotFn A)
                 {z c : SV}
                 (nilS  : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
                 (nodeS : normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just c)
                 (e : MV E) where

  record MOut (v : MV (μt (LIST b₁))) (n : ℕ) : Set where
    constructor mout
    field
      ro : RecOutW ds pa owns alg e v n
      mr : MapR z c A (elems v) (RecOutW.w ro)

  -- ★★ the fold runs on any list, its value `MapR`'s
  foldM : ∀ (v : MV (μt (LIST b₁))) n → MOut v n
  foldM (mmu i (minl mone)) n =
    let o = normal-sound {σS []} (noS []) alg n nilS (env-mt e) (m-inl m-unit)
    in mout (rout (r-cata late (m-inl (fm-gives m-one)) (go-on (Out.run o)))
                  (trans (ios-late (Out.t o) i (gives (Out.w o) (Out.n′ o))) (Out.nio o)) ((_ , refl) , (tt , Out.pl o)) (Out.r0 o))
            (mr-nil (Out.mt o))
  foldM (mmu i (minr (mpair (mbase x) tl))) n =
    let r = foldM tl n
        w = RecOutW.w (MOut.ro r)
        o = normal-sound {σM (nodeSyms x) A (er w)} (noM (nodeSyms x) A nb (er w)) alg (RecOutW.n′ (MOut.ro r)) nodeS (env-mt e)
              (m-inr (m-pair (m-var (inj₁ (0 , (b₁ , x) , here refl , refl))) (m-var (inj₂ (refl , acc)))))
    in mout (rout (r-cata late (m-inr (fm-gives (m-pair m-b (go-on (fm-gives (m-id (RecOutW.run (MOut.ro r)))))))) (go-on (Out.run o)))
                  (trans (ios-late (RecOutW.t (MOut.ro r) ++ Out.t o) i (gives (Out.w o) (Out.n′ o)))
                         (nio-++ (RecOutW.t (MOut.ro r)) (Out.t o) (RecOutW.nio (MOut.ro r)) (Out.nio o)))
                  ((_ , refl) , ((tt , RecOutW.pl (MOut.ro r)) , Out.pl o))
                  (cong₂ _+_ (RecOutW.r0 (MOut.ro r)) (Out.r0 o)))
            (mr-cons (MOut.mr r) (Out.mt o))
