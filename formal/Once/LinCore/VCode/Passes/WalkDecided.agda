-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.WalkDecided — plan 0.159, the other tree walks W7: ★ THE WALK LANDING'S DECISIONS at a
-- program, as text (`Passes.Decided`'s `walkCov`). Each walk key (`walkOn`) is run down the same chain
-- `Shape.WalkLands.WL.Lands.walk-lands` takes: the recursion reader's form (`recursion?`, `rec-inv`'s layered form at an
-- `Int` answer), the node's normal form, the tree sum's cover (`CoverSum.CS.covT?`), its op an add, its terms plain,
-- and, owned, the first child's offset off the link word. `true` at every walk key: no walk's landing reaches
-- `walk-fn-owed`, `walk-fn-owedB` or `arm-lands-owed`. Nothing here is proved: it only runs the decisions.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)

module Once.LinCore.VCode.Passes.WalkDecided (FS : FrameSemantics) where

open import Data.Nat.Base using (ℕ; suc)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (does)
open import Once.LinCore.Core.FlatTypes using (int)
open import Once.LinCore.Compile.Loader using (bw)
open import Once.LinCore.Machine.Literals FS bw using (ldConst)
open import Once.LinCore.Core.Syntax (fs-numerics FS) using (Defs; LTm; Tm; One; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; Bt)
open import Once.LinCore.Image.Universe (fs-numerics FS) bw using (univ; allK; module ProgramW)
open import Once.LinCore.Image.Machine (fs-numerics FS) bw using (Key; kfold; kbfold)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics FS) bw using (walkOn; module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun (fs-numerics FS) (fs-ffi FS) bw using (RecInv; rinv; layered; w-bt; rec-inv)
open import Once.LinCore.CoreOpt.Recognise.Recursion (fs-numerics FS) using (recursion?)
open import Once.LinCore.CoreOpt.Recognise.Tree (fs-numerics FS) using (layIn)
open import Once.LinCore.CoreOpt.Normalise (fs-numerics FS) using (SV; normal; envOf; sv-inr)
open import Once.LinCore.CoreOpt.Rewrite (fs-numerics FS) using (isAdd)
open import Once.LinCore.Core.Values (fs-numerics FS) bw using (wsz)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum (fs-numerics FS) (fs-ffi FS) bw using (module CS; wCT)
import Once.LinCore.VCode.Arm.Recursion.Expr

module _ {Γ} (ds : Defs Γ) (f : LTm Γ One One) where
  private
    V = univ ds f
    NCTY = ProgramW.ncty ds f V refl
    open CS V NCTY using (CovT; module CovT; covT?)
    open Lowering V NCTY using (cellOff)

    plainE : SV → Bool
    plainE = Once.LinCore.VCode.Arm.Recursion.Expr.PL.plainE (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst

    -- the tree sum's side conditions, at the cover's reading
    ownC : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (Bt int)} {x} → Maybe (CovT ds′ G alg x true) → Bool
    ownC {G = G} (just C) = isAdd (CovT.s C) ∧ (all plainE (CovT.es C) ∧ does (cellOff (wCT G) (CovT.p C) Data.Nat.≟ suc (CovT.p C)))
    ownC nothing          = false

    lentC : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (Bt int)} {x} → Maybe (CovT ds′ G alg x false) → Bool
    lentC (just C) = isAdd (CovT.s C) ∧ all plainE (CovT.es C)
    lentC nothing  = false

    -- ★ an owned walk key, down `walk-ownR`, `walk-own`, `walk-ownM`, `walk-fn`
    ownI : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ E (LF∙ F A) A) → RecInv ds′ F alg → Bool
    ownI ds′ {E = E} alg (rinv {G} (layered fG kids) (w-bt {int}) nilS nodeS) = byN (normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))))
      where
        byN : Maybe SV → Bool
        byN (just c) = ownC (covT? ds′ G alg (wsz E) true fG kids)
        byN nothing  = false
    {-# CATCHALL #-}
    ownI ds′ alg I = false

    ownR : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ E (LF∙ F A) A) → ∀ m → recursion? ds′ F alg ≡ m → Bool
    ownR ds′ {F} alg (just rc) er = ownI ds′ alg (rec-inv ds′ F alg er)
    ownR ds′ alg nothing   er = false

    -- ★ a lent walk key, down `walk-lentR`, `walk-lent`, `walk-lentM`, `walk-fnB`
    lentI : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → RecInv ds′ F alg → Bool
    lentI ds′ {E = E} alg (rinv {G} (layered fG kids) (w-bt {int}) nilS nodeS) =
      byN (normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (proj₁ (layIn G 0))))
      where
        byN : Maybe SV → Bool
        byN (just c) = lentC (covT? ds′ G alg (wsz E) false fG kids)
        byN nothing  = false
    {-# CATCHALL #-}
    lentI ds′ alg I = false

    lentR : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → ∀ m → recursion? ds′ F alg ≡ m → Bool
    lentR ds′ {F} alg (just rc) er = lentI ds′ alg (rec-inv ds′ F alg er)
    lentR ds′ alg nothing   er = false

    keyOK : ∀ {σ} → Key σ → Bool
    keyOK κ@(kfold ds′ F alg)    = if walkOn κ then ownR ds′ alg (recursion? ds′ F alg) refl else true
    keyOK κ@(kbfold ds′ F p alg) = if walkOn κ then lentR ds′ alg (recursion? ds′ F alg) refl else true
    {-# CATCHALL #-}
    keyOK κ = true

  -- ★ every walk key lands on the proved path
  walkCov? : Bool
  walkCov? = all (λ x → keyOK (proj₂ x)) (allK V)
